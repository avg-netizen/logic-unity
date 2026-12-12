#!/usr/bin/env python3
"""Continue existing interactive Codex session on projects/logic-unity-continuation."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]  # /home/other/storage/projects/palace2
SID = '01a2629e-d9d7-7390-a3cb-ef88a82e21c5'
MODEL = 'gpt-6.3-astra'
ALLOWED_MODELS = {'gpt-6.3-astra', 'gpt-6.3-sol', 'gpt-6.2-sol', 'gpt-6.2-astra'}
TMUX_SESSION = 'lefttosolve'
PANE = '%20'
TTY = '/dev/pts/15'
TRANSCRIPT = Path(
    '/home/other/.codex/sessions/2026/12/10/'
    'rollout-2026-12-10T19-01-47-01a2629e-d9d7-7390-a3cb-ef88a82e21c5.jsonl'
)
RUNTIME = HERE / 'runtime'
STATE = RUNTIME / 'state.json'
STATUS = RUNTIME / 'status.json'
PAUSE = RUNTIME / 'PAUSE'
PROGRESS = RUNTIME / 'PROGRESS.json'
BRIEF = str(HERE.relative_to(ROOT) / 'BRIEF.md')
STEERING = str(RUNTIME.relative_to(ROOT) / 'STEERING.md')
POLL = 15
STABLE = 25

LIMIT_PATTERNS = (
    re.compile(r"\byou(?:'ve| have)\s+hit\s+your\b", re.I),
    re.compile(r"\b(?:weekly|session|usage|plan|spending)\s+limit\s+(?:reached|exceeded)\b", re.I),
    re.compile(r"\bout\s+of\s+(?:extra\s+)?usage\b", re.I),
    re.compile(r"\brate_limit_error\b", re.I),
    re.compile(r"\b(?:api|request|openai|codex)\s+rate\s+limit\b", re.I),
    re.compile(r"\b(?:limit|usage)\s+resets\b", re.I),
    re.compile(r"\bquota\s+exceeded\b", re.I),
    re.compile(r"\btry\s+again\s+(?:at|in|after)\b", re.I),
)

AUTO_RESET_RE = re.compile(r'(?:continuing|set to continue|resuming)\s+automatically\s+at\s+\S+', re.I)


def read_json(path, default=None):
    try:
        return json.loads(path.read_text())
    except FileNotFoundError:
        return default


def write_json(path, value):
    tmp = path.with_suffix('.tmp')
    with tmp.open('w') as handle:
        handle.write(json.dumps(value, indent=2) + '\n')
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(tmp, path)


def timestamp():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


class CodexTranscript:
    """Follow complete Codex rollout JSONL records without storing large payloads."""
    def __init__(self, path):
        self.path = path
        self.offset = 0
        self.identity = None
        self.session_id = None
        self.model = None
        self.cwd = None
        self.last = None
        self.user_text = ''
        self.last_agent_message = ''
        self.pending_seen = set()

    def update(self, pending_marker=None):
        stat = self.path.stat()
        identity = (stat.st_dev, stat.st_ino)
        if self.identity not in (None, identity) or stat.st_size < self.offset:
            raise RuntimeError('transcript replaced or truncated; inspect before resuming')
        self.identity = identity
        with self.path.open('rb') as handle:
            handle.seek(self.offset)
            while True:
                line = handle.readline()
                if not line or not line.endswith(b'\n'):
                    break
                self.offset = handle.tell()
                row = json.loads(line)
                rtype = row.get('type')
                pay = row.get('payload')
                if not isinstance(pay, dict):
                    continue
                if rtype == 'session_meta':
                    sid = pay.get('session_id') or pay.get('id')
                    if sid:
                        self.session_id = sid
                elif rtype == 'turn_context':
                    if pay.get('model'):
                        self.model = pay['model']
                    if pay.get('cwd'):
                        self.cwd = pay['cwd']
                elif rtype == 'response_item':
                    if pay.get('type') == 'message' and pay.get('role') == 'user':
                        chunks = []
                        for item in pay.get('content') or []:
                            if isinstance(item, dict) and item.get('type') in ('input_text', 'text'):
                                txt = item.get('text', '')
                                if (
                                    '<environment_context>' in txt
                                    or '# AGENTS.md' in txt
                                    or '<permissions instructions>' in txt
                                    or '<turn_aborted>' in txt
                                ):
                                    continue
                                chunks.append(txt)
                        body = '\n'.join(chunks).strip()
                        if body:
                            self.user_text = body
                            if pending_marker and pending_marker in body:
                                self.pending_seen.add(pending_marker)
                elif rtype == 'event_msg':
                    ev = pay.get('type')
                    if ev == 'task_started':
                        turn_id = pay.get('turn_id') or (pay.get('turn_attribution') or {}).get('turn_id')
                        self.last = {'kind': 'active', 'id': turn_id or row.get('timestamp')}
                    elif ev == 'task_complete':
                        turn_id = pay.get('turn_id') or row.get('timestamp')
                        msg = pay.get('last_agent_message') or ''
                        self.last_agent_message = msg
                        self.last = {
                            'kind': 'complete',
                            'id': turn_id,
                            'hash': hashlib.sha256(msg.encode()).hexdigest(),
                        }
                    elif ev == 'turn_aborted':
                        turn_id = pay.get('turn_id') or row.get('timestamp')
                        self.last = {'kind': 'aborted', 'id': turn_id}


ANSI = re.compile(r'\x1b\[[0-?]*[ -/]*[@-~]')


def styled_lines(screen):
    """Keep SGR faint styling: Codex renders placeholder text faint."""
    lines = [[]]
    faint = False
    offset = 0
    for match in ANSI.finditer(screen):
        for char in screen[offset:match.start()]:
            if char == '\n':
                lines.append([])
            else:
                lines[-1].append((char, faint))
        command = match.group()
        if command.endswith('m'):
            codes = [int(code or '0') for code in command[2:-1].split(';')]
            index = 0
            while index < len(codes):
                code = codes[index]
                if code in (38, 48, 58) and index + 1 < len(codes):
                    mode = codes[index + 1]
                    index += 2 if mode == 5 else 4 if mode == 2 else 1
                elif code in (0, 22):
                    faint = False
                elif code == 2:
                    faint = True
                index += 1
        offset = match.end()
    for char in screen[offset:]:
        if char == '\n':
            lines.append([])
        else:
            lines[-1].append((char, faint))
    return lines


def active_limit_tail(screen):
    plain = ANSI.sub('', screen)
    recent = '\n'.join(plain.splitlines()[-18:])
    parts = re.split(r'(?:usage\s+limit\s+reset|set\s+model\s+to)', recent, flags=re.I)
    return parts[-1]


def detect_usage_limit(screen):
    recent_screen = active_limit_tail(screen)
    for pattern in LIMIT_PATTERNS:
        match = pattern.search(recent_screen)
        if match:
            return match.group(0)
    return None


def detect_auto_reset(screen):
    match = AUTO_RESET_RE.search(active_limit_tail(screen))
    return match.group(0) if match else None


def is_footer_line(text):
    stripped = text.strip()
    if not stripped:
        return False
    return (
        re.match(r'^GPT-\d', stripped) is not None
        or 'for shortcuts' in stripped
        or 'for agents' in stripped
        or stripped.startswith('[default]')
        or '· ~/' in stripped
    )


def empty_prompt(screen):
    styled = styled_lines(screen)
    lines = [''.join(char for char, _ in line) for line in styled]
    positions = [i for i, line in enumerate(lines) if re.match(r'^\s*›', line)]
    if not positions:
        return False
    index = positions[-1]
    # Check lines above the prompt for active work, background terminals, or approval gates.
    above = '\n'.join(lines[max(0, index - 12):index]).lower()
    active_markers = (
        'esc to interrupt',
        'esc to cancel',
        'ctrl+c to interrupt',
        '• working (',
        'background terminal',
        'allow once',
        'allow always',
        'allow this',
        'permission',
        'approve',
        'press enter to confirm',
        'would you like to',
        'do you want to',
        'select an option',
        'sign in',
        'log in',
        'reconnecting',
    )
    if any(tok in above for tok in active_markers):
        return False
    # Find where the input box ends (before footer).
    end = len(lines)
    for i in range(index + 1, len(lines)):
        if is_footer_line(lines[i]):
            end = i
            break
    start = lines[index].index('›') + 1
    input_chars = styled[index][start:]
    for line in styled[index + 1:end]:
        input_chars.extend(line)
    # Any non-faint, non-space character means there's a user draft in the box.
    if any(not char.isspace() and not faint for char, faint in input_chars):
        return False
    tail = '\n'.join(lines[end:]).lower()
    tail_blockers = (
        'esc to interrupt',
        'esc to cancel',
        'allow once',
        'permission',
        'hit your limit',
        'weekly limit',
        'usage limit',
        'rate limit',
        'sign in',
        'log in',
        'select an option',
    )
    if any(tok in tail for tok in tail_blockers):
        return False
    return True


def extract_prompt_box(screen):
    """Return non-faint text currently inside the Codex › input box, or None."""
    styled_now = styled_lines(screen)
    plain_lines = [''.join(ch for ch, _ in ln) for ln in styled_now]
    positions = [i for i, ln in enumerate(plain_lines) if re.match(r'^\s*›', ln)]
    if not positions:
        return None
    idx = positions[-1]
    end = len(plain_lines)
    for i in range(idx + 1, len(plain_lines)):
        if is_footer_line(plain_lines[i]):
            end = i
            break
    start = plain_lines[idx].index('›') + 1
    chars = styled_now[idx][start:]
    for ln in styled_now[idx + 1:end]:
        chars.extend(ln)
    return ''.join(ch for ch, faint in chars if not faint)


def submit_and_verify(transcript, marker, prompt):
    """Type prompt, wait past Codex paste-burst window, send Enter, and verify submission."""
    run_tmux('send-keys', '-t', PANE, '-l', '--', prompt)
    verified = False
    compact_prompt = re.sub(r'\s+', '', prompt)
    compact_marker = re.sub(r'\s+', '', marker)
    for _ in range(16):
        time.sleep(0.25)
        typed = extract_prompt_box(capture())
        if typed is None:
            continue
        compact_typed = re.sub(r'\s+', '', typed)
        if compact_typed == compact_prompt or (
            compact_marker in compact_typed
            and compact_prompt[-24:] in compact_typed
        ):
            verified = True
            break
    if not verified:
        return False, 'Inserted text could not be verified; Enter was NOT sent.'
    # Wait past Codex TUI's paste-burst debounce window so Enter submits instead of inserting a newline.
    time.sleep(1.5)
    for attempt in range(3):
        run_tmux('send-keys', '-t', PANE, 'Enter')
        for _ in range(10):
            time.sleep(0.3)
            transcript.update(marker)
            if marker in transcript.pending_seen:
                return True, 'Continuation submitted and acknowledged in transcript.'
            scr = capture()
            typed = extract_prompt_box(scr)
            compact_typed = re.sub(r'\s+', '', typed or '')
            if compact_marker not in compact_typed:
                return True, 'Continuation submitted (input box cleared); waiting for transcript acknowledgment.'
        # Marker is still sitting unsubmitted in the › input box; wait before another Enter-only retry.
        time.sleep(1.0)
    return False, 'Prompt remained unsubmitted in input box after 3 Enter attempts.'


def run_tmux(*args):
    return subprocess.check_output(['tmux', *args], text=True, timeout=8)


def live_session():
    info = run_tmux(
        'display-message', '-p', '-t', PANE,
        '#{session_name}|#{pane_id}|#{pane_tty}|#{pane_current_command}|#{pane_pid}',
    ).strip()
    parts = info.split('|')
    if len(parts) != 5:
        raise RuntimeError(f'unexpected tmux pane info: {info!r}')
    sess_name, pane_id, tty, cmd, pane_pid = parts
    if sess_name != TMUX_SESSION or pane_id != PANE or tty != TTY:
        raise RuntimeError(f'tmux pane mismatch: got {info!r}')
    if cmd not in ('node', 'codex'):
        raise RuntimeError(f'tmux pane command is {cmd!r}, expected node/codex')
    pts = tty.replace('/dev/', '')
    ps_out = subprocess.check_output(
        ['ps', '-t', pts, '-o', 'pid=,cmd='], text=True, timeout=5
    )
    codex_pids = []
    for line in ps_out.splitlines():
        line = line.strip()
        if not line:
            continue
        pid_str, _, cmdline = line.partition(' ')
        if 'codex' in cmdline and 'codex-linux-sandbox' not in cmdline:
            codex_pids.append(int(pid_str))
    if not codex_pids:
        raise RuntimeError(f'no live codex process found on {tty}')
    return {'pid': min(codex_pids), 'pane_pid': int(pane_pid), 'tty': tty}


def capture():
    return run_tmux('capture-pane', '-p', '-e', '-J', '-t', PANE, '-S', '-80')


def continuation(round_id, switch):
    if switch:
        steering = (
            'Two rounds without a DEFINITION/CONSTRAINT/CALIBRATION advance: record the exact '
            'obstruction and switch tracks between Track A and Track C. '
        )
    else:
        steering = (
            'Continue substantive Lean 4 research on projects/logic-unity-transfer '
            '(branch work/unity-transfer-20261211; focus on 2-3 deep fronts per round; '
            'collaborating 6.3 Astra high and 6.2 Sol xhigh agents authorized). '
        )
    return (
        f'[Codex continuation {round_id}] Read {STEERING} and {BRIEF}. '
        f'{steering}Verify all new Lean proofs with '
        f'python3 lean/verification/check_formalization.py --transfer '
        f'--receipt lean/verification/results/transfer.json, '
        f'update notes/WORKLOG/CONJECTURES/README, commit locally, and write '
        f'{PROGRESS.relative_to(ROOT)} with round_id={round_id}.'
    )


def route(state, final_hash):
    receipt = read_json(PROGRESS, {})
    matching = receipt.get('round_id') == state.get('last_round') and state.get('last_round')
    unchanged = matching and receipt.get('advance') is False
    unchanged = unchanged or final_hash == state.get('last_hash')
    stagnation = state.get('stagnation', 0) + 1 if unchanged else 0
    return stagnation, stagnation >= 2


class Supervisor:
    def __init__(self):
        self.transcript = CodexTranscript(TRANSCRIPT)
        self.state = read_json(STATE, {})
        self.stable_key = None
        self.stable_since = 0

    def status(self, phase, detail=''):
        value = {
            'time': timestamp(),
            'pid': os.getpid(),
            'session': SID,
            'model': self.transcript.model or MODEL,
            'pane': PANE,
            'tmux_session': TMUX_SESSION,
            'phase': phase,
            'detail': detail,
            'last_round': self.state.get('last_round'),
            'continuations': self.state.get('continuations', 0),
        }
        previous = read_json(STATUS, {})
        write_json(STATUS, value)
        if (phase, detail) != (previous.get('phase'), previous.get('detail')):
            with (RUNTIME / 'events.jsonl').open('a') as handle:
                handle.write(json.dumps(value) + '\n')

    def step(self, now):
        if PAUSE.exists():
            self.status('paused', 'No further prompts; current Codex turn is untouched.')
            return False
        pending = self.state.get('pending')
        marker = pending.get('marker') if pending else None
        self.transcript.update(marker)
        if self.transcript.session_id and self.transcript.session_id != SID:
            raise RuntimeError(f'transcript session_id {self.transcript.session_id!r} != {SID!r}')
        if self.transcript.model and self.transcript.model not in ALLOWED_MODELS:
            raise RuntimeError(f'transcript model {self.transcript.model!r} differs from authorized models')
        if pending:
            if marker in self.transcript.pending_seen:
                self.state.pop('pending')
                write_json(STATE, self.state)
            else:
                self.stable_key = None
                self.status('waiting_ack', 'One durable send intent exists; no retry is permitted.')
                return True
        last = self.transcript.last
        if not last or last['kind'] == 'active':
            self.stable_key = None
            self.status('working', 'Waiting for the current Codex turn to finish; no input sent.')
            return True
        if last['kind'] == 'aborted':
            self.stable_key = None
            self.status('paused_abort', 'Last turn was aborted/interrupted; waiting for human guidance.')
            return True
        if last['id'] == self.state.get('sent_for'):
            self.status('waiting_ack', 'This completion already received a continuation.')
            return True
        user_text = self.transcript.user_text.strip().lower()
        if not user_text.startswith('[codex continuation') and re.match(
            r'^(?:please\s+)?(?:stop|pause|cancel|do not continue|don.t continue)\b', user_text
        ):
            PAUSE.write_text('Human stop instruction detected.\n')
            self.status('paused', 'Human stop instruction; no successor prompt.')
            return False
        session = live_session()
        screen = capture()
        limit_hit = detect_usage_limit(screen)
        if limit_hit:
            auto_reset = detect_auto_reset(screen)
            if auto_reset:
                self.stable_key = None
                self.status('waiting_reset', f'Temporary limit ({limit_hit}); {auto_reset}. Waiting for automatic reset.')
                return True
            PAUSE.write_text(f'Usage/rate limit detected: {limit_hit}\n')
            self.status('usage_limit', f'Stopped cleanly on detected limit: {limit_hit}')
            return False
        if not empty_prompt(screen):
            self.stable_key = None
            self.status('waiting_terminal', 'Terminal is busy, contains a draft, or needs attention.')
            return True
        key = (last['id'], session['pid'], self.transcript.offset)
        if self.stable_key != key:
            self.stable_key, self.stable_since = key, now
        if now - self.stable_since < STABLE:
            self.status('waiting_stable', 'Verified completion and empty prompt; waiting for stability.')
            return True
        # Final checks immediately before input. No action follows a changed turn.
        self.transcript.update()
        if (
            not self.transcript.last
            or self.transcript.last['kind'] != 'complete'
            or (self.transcript.last['id'], session['pid'], self.transcript.offset) != key
        ):
            self.stable_key = None
            return True
        fresh = live_session()
        fresh_screen = capture()
        limit_hit = detect_usage_limit(fresh_screen)
        if limit_hit:
            auto_reset = detect_auto_reset(fresh_screen)
            if auto_reset:
                self.stable_key = None
                self.status('waiting_reset', f'Temporary limit ({limit_hit}); {auto_reset}. Waiting for automatic reset.')
                return True
            PAUSE.write_text(f'Usage/rate limit detected: {limit_hit}\n')
            self.status('usage_limit', f'Stopped cleanly on detected limit: {limit_hit}')
            return False
        if fresh['pid'] != session['pid'] or not empty_prompt(fresh_screen):
            self.stable_key = None
            return True
        if PAUSE.exists():
            return False
        first_round = self.state.get('continuations', 0) == 0
        stagnation, switch = (0, False) if first_round else route(self.state, last['hash'])
        round_id = 'X%04d-%s' % (self.state.get('continuations', 0) + 1, uuid.uuid4().hex[:8])
        marker = '[Codex continuation ' + round_id + ']'
        prompt = continuation(round_id, switch)
        self.state.update(
            sent_for=last['id'],
            last_hash=last['hash'],
            last_round=round_id,
            stagnation=0 if switch else stagnation,
            continuations=self.state.get('continuations', 0) + 1,
            pending={'marker': marker, 'time': timestamp()},
        )
        write_json(STATE, self.state)
        ok, msg = submit_and_verify(self.transcript, marker, prompt)
        if not ok:
            self.status('blocked', msg)
            return False
        self.stable_key = None
        self.status('waiting_ack', msg)
        return True


def monitor():
    RUNTIME.mkdir(exist_ok=True)
    with (RUNTIME / 'monitor.lock').open('w') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        supervisor = Supervisor()
        while True:
            try:
                if not supervisor.step(time.monotonic()):
                    return
            except Exception as error:
                supervisor.stable_key = None
                supervisor.status('blocked', str(error))
            time.sleep(POLL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['start', 'monitor', 'status', 'pause', 'selftest'])
    args = parser.parse_args()
    if args.action == 'status':
        print(json.dumps(read_json(STATUS, {'phase': 'not_started'}), indent=2))
    elif args.action == 'pause':
        RUNTIME.mkdir(exist_ok=True)
        PAUSE.write_text('User/coordinator pause; leave current turn undisturbed.\n')
        print('Future Codex continuation prompts paused.')
    elif args.action == 'selftest':
        tr = CodexTranscript(TRANSCRIPT)
        tr.update()
        sess = live_session()
        scr = capture()
        print(json.dumps({
            'session_id': tr.session_id,
            'model': tr.model,
            'cwd': tr.cwd,
            'last': tr.last,
            'live_session': sess,
            'empty_prompt_pane20': empty_prompt(scr),
            'limit_hit_pane20': detect_usage_limit(scr),
        }, indent=2))
    elif args.action == 'monitor':
        monitor()
    else:
        RUNTIME.mkdir(exist_ok=True)
        if PAUSE.exists():
            raise SystemExit('PAUSE exists; remove it explicitly before relaunch.')
        with (RUNTIME / 'launcher.lock').open('w') as launch_lock:
            fcntl.flock(launch_lock, fcntl.LOCK_EX)
            with (RUNTIME / 'monitor.lock').open('a') as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    print('Codex supervisor already running.')
                    return
            with (RUNTIME / 'daemon.log').open('a') as log:
                child = subprocess.Popen(
                    [sys.executable, str(Path(__file__).resolve()), 'monitor'],
                    cwd=str(ROOT),
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                )
            time.sleep(1)
            if child.poll() is not None:
                raise SystemExit('Codex supervisor failed to remain running; inspect runtime/daemon.log')
            print('Codex supervisor started, PID', child.pid)
            print(json.dumps(read_json(STATUS, {}), indent=2))


if __name__ == '__main__':
    main()
