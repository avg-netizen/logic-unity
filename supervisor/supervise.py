#!/usr/bin/env python3
"""Continue existing interactive Fable 5.2 session on projects/logic-unity."""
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
ROOT = HERE.parents[2]
SID = 'c9867e27-8c9d-43a2-8fbd-7a851679f869'
MODEL = 'claude-opus-5-5'
ALLOWED_MODELS = {'claude-opus-5-5', 'opus', 'claude-fable-5-2', 'fable'}
PANE = '%8'
TTY = '/dev/pts/10'
TRANSCRIPT = Path('/home/other/.claude/projects/-home-other-storage-projects-palace2') / (SID + '.jsonl')
SESSIONS = Path('/home/other/.claude/sessions')
RUNTIME = HERE / 'runtime'
STATE = RUNTIME / 'state.json'
STATUS = RUNTIME / 'status.json'
PAUSE = RUNTIME / 'PAUSE'
BRIEF = str(HERE.relative_to(ROOT) / 'BRIEF.md')
STEERING = str(HERE.relative_to(ROOT) / 'runtime' / 'STEERING.md')
POLL = 15
STABLE = 20

LIMIT_PATTERNS = (
    re.compile(r"\byou(?:'ve| have)\s+hit\s+your\b", re.I),
    re.compile(r"\b(?:weekly|session|usage)\s+limit\s+(?:reached|exceeded)\b", re.I),
    re.compile(r"\bout\s+of\s+extra\s+usage\b", re.I),
    re.compile(r"\brate_limit_error\b", re.I),
    re.compile(r"\b(?:api|request|anthropic)\s+rate\s+limit\b", re.I),
    re.compile(r"\b(?:limit|usage)\s+resets\b", re.I),
)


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


class Transcript:
    """Follow complete JSONL records. Never retain thinking/request payloads."""
    def __init__(self, path):
        self.path = path
        self.offset = 0
        self.identity = None
        self.last = None
        self.model = None
        self.user_text = ''
        self.user_id = None
        self.last_assistant_text = ''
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
                if row.get('isSidechain'):
                    continue
                kind = row.get('type')
                message = row.get('message') or {}
                if not isinstance(message, dict):
                    continue
                content = message.get('content', '')
                if isinstance(content, list):
                    body = '\n'.join(x.get('text', '') for x in content
                                     if isinstance(x, dict) and x.get('type') == 'text')
                else:
                    body = content if isinstance(content, str) else ''
                if kind == 'user':
                    if row.get('isMeta') or re.search(
                        r'<(?:command-name|local-command-stdout|local-command-caveat)>', body
                    ):
                        continue
                    if isinstance(content, list) and any(
                        x.get('type') == 'tool_result' for x in content if isinstance(x, dict)
                    ):
                        continue
                    self.user_text = body
                    self.user_id = row.get('uuid') or row.get('timestamp')
                    if pending_marker and pending_marker in body:
                        self.pending_seen.add(pending_marker)
                    self.last = {'kind': 'active', 'id': self.user_id}
                elif kind == 'api-request':
                    self.last = {'kind': 'active', 'id': row.get('timestamp')}
                elif kind == 'assistant':
                    msg_model = message.get('model')
                    if msg_model and msg_model != '<synthetic>':
                        self.model = msg_model
                    self.last_assistant_text = body
                    complete = message.get('stop_reason') == 'end_turn'
                    self.last = {
                        'kind': 'complete' if complete else 'active',
                        'id': row.get('uuid') or row.get('timestamp'),
                        'hash': hashlib.sha256(body.encode()).hexdigest(),
                    }


ANSI = re.compile(r'\x1b\[[0-?]*[ -/]*[@-~]')


def styled_lines(screen):
    """Keep SGR faint styling: the CLI renders unaccepted suggestions faint."""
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


AUTO_RESET_RE = re.compile(r'(?:continuing|set to continue)\s+automatically\s+at\s+\S+', re.I)


def active_limit_tail(screen):
    plain = ANSI.sub('', screen)
    # Check only actual CLI status/error lines (avoid matching math prose like "degenerate limits").
    recent = '\n'.join(plain.splitlines()[-15:])
    # Ignore limit notices already superseded by a reset or model switch banner.
    parts = re.split(r'(?:usage\s+limit\s+reset|set\s+model\s+to)', recent, flags=re.I)
    return parts[-1]


def detect_usage_limit(screen, assistant_text=''):
    recent_screen = active_limit_tail(screen)
    for pattern in LIMIT_PATTERNS:
        m = pattern.search(recent_screen)
        if m:
            return m.group(0)
    return None


def detect_auto_reset(screen):
    m = AUTO_RESET_RE.search(active_limit_tail(screen))
    return m.group(0) if m else None


def empty_prompt(screen):
    styled = styled_lines(screen)
    lines = [''.join(char for char, _ in line) for line in styled]
    positions = [i for i, line in enumerate(lines) if re.match(r'^\s*❯', line)]
    if not positions:
        return False
    index = positions[-1]
    end = next((i for i in range(index + 1, len(lines))
                if len(lines[i].strip()) >= 3 and
                set(lines[i].strip()) <= set('─━═-')), None)
    if end is None:
        return False
    start = lines[index].index('❯') + 1
    input_chars = styled[index][start:]
    for line in styled[index + 1:end]:
        input_chars.extend(line)
    if any(not char.isspace() and not faint for char, faint in input_chars):
        return False
    tail = '\n'.join(lines[end:]).lower()
    blockers = ('esc to interrupt', 'esc to cancel', 'ctrl+c to interrupt',
                'allow once', 'allow this', 'permission', 'do you want to',
                'hit your limit', 'weekly limit', 'usage limit', 'rate limit',
                'sign in', 'log in', 'select an option', 'esc to close')
    if any(word in tail for word in blockers):
        return False
    for line in lines[end:]:
        line = line.strip()
        if not line or set(line) <= set('─━═-│┌┐└┘ '):
            continue
        if any(token in line for token in ('auto mode on', 'Update installed',
                                           'Context left', 'context left',
                                           'shift+tab', '/restart', 'ctrl+g',
                                           '? for shortcuts', 'bypass permissions')):
            continue
        return False
    return True


def run_tmux(*args):
    return subprocess.check_output(['tmux', *args], text=True, timeout=8)


def live_session():
    matches = []
    for path in SESSIONS.glob('*.json'):
        try:
            row = read_json(path)
        except (ValueError, OSError):
            continue
        if row and row.get('sessionId') == SID and Path('/proc', str(row.get('pid'))).exists():
            matches.append(row)
    if len(matches) != 1:
        raise RuntimeError('expected exactly one live process for the authorized session')
    row = matches[0]
    if row.get('cwd') != str(ROOT):
        raise RuntimeError('session working directory changed')
    pid = str(row['pid'])
    if os.readlink('/proc/' + pid + '/fd/0') != TTY:
        raise RuntimeError('session process moved to another terminal')
    if os.readlink('/proc/' + pid + '/cwd') != str(ROOT):
        raise RuntimeError('live process working directory changed')
    command = Path('/proc/' + pid + '/cmdline').read_bytes().split(b'\0')[0].decode()
    if Path(command).name != 'claude':
        raise RuntimeError('session owner is not the expected CLI')
    pane = run_tmux('display-message', '-p', '-t', PANE,
                    '#{pane_id}|#{pane_tty}|#{pane_current_command}').strip()
    if pane != PANE + '|' + TTY + '|claude':
        raise RuntimeError('tmux pane no longer matches the authorized CLI')
    return row


def capture():
    return run_tmux('capture-pane', '-p', '-e', '-J', '-t', PANE, '-S', '-80')


def continuation(round_id, switch, first_round):
    if first_round:
        steering = (
            'Do NOT launch Codex lanes and do NOT use Opus (Opus is reserved until '
            'Fable weekly usage is gone). Stay on Fable 5.2 High (prose, Python, or '
            'Lean; Fable subagents OK if helpful). Pick any track (A, B, or C) and '
            'begin Round 2 immediately following the priority agenda in the brief '
            '(starting with the high-leverage kill-tests: A-Q3/A-E3/D3, B-Q1 + full '
            'Garlik/Atserias-Bonet reads, or C-Q2/C-Q3). '
        )
    elif switch:
        steering = (
            'Two rounds without a DEFINITION/CONSTRAINT/CALIBRATION advance: save the '
            'obstruction and switch to a DIFFERENT track among A, B, C. '
        )
    else:
        steering = (
            'Continue substantive Lean 4 research on the next highest-leverage DEFINITION, '
            'CONSTRAINT, or CALIBRATION step across tracks A or C (any order; '
            'Opus 5.5 High + Codex/Astra collaboration authorized; no gh repo create). '
        )
    return (
        f'[Opus continuation {round_id}] Read {STEERING} (current steering priorities, '
        f'if present) and {BRIEF}. '
        f'{steering}Follow CHARTER.md (only DEFINITION/CONSTRAINT/CALIBRATION count). '
        f'Update notes, CONJECTURES.md, BRIDGES.md, WORKLOG.md, run lake build + pytest, commit '
        f'locally, and write projects/logic-unity/supervisor/PROGRESS.json with '
        f'round_id={round_id}.'
    )


def route(state, final_hash):
    receipt = read_json(HERE / 'PROGRESS.json', {})
    matching = receipt.get('round_id') == state.get('last_round') and state.get('last_round')
    unchanged = matching and receipt.get('advance') is False
    unchanged = unchanged or final_hash == state.get('last_hash')
    stagnation = state.get('stagnation', 0) + 1 if unchanged else 0
    return stagnation, stagnation >= 2


class Supervisor:
    def __init__(self):
        self.transcript = Transcript(TRANSCRIPT)
        self.state = read_json(STATE, {})
        self.stable_key = None
        self.stable_since = 0

    def status(self, phase, detail=''):
        value = {'time': timestamp(), 'pid': os.getpid(), 'session': SID,
                 'model': MODEL, 'pane': PANE, 'phase': phase, 'detail': detail,
                 'last_round': self.state.get('last_round'),
                 'continuations': self.state.get('continuations', 0)}
        previous = read_json(STATUS, {})
        write_json(STATUS, value)
        if (phase, detail) != (previous.get('phase'), previous.get('detail')):
            with (RUNTIME / 'events.jsonl').open('a') as handle:
                handle.write(json.dumps(value) + '\n')

    def step(self, now):
        if PAUSE.exists():
            self.status('paused', 'No further prompts; current Fable turn is untouched.')
            return False
        pending = self.state.get('pending')
        marker = pending.get('marker') if pending else None
        self.transcript.update(marker)
        if pending:
            if marker in self.transcript.pending_seen:
                self.state.pop('pending')
                write_json(STATE, self.state)
            else:
                self.stable_key = None
                self.status('waiting_ack', 'One durable send intent exists; no retry is permitted.')
                return True
        if self.transcript.model not in ALLOWED_MODELS:
            raise RuntimeError(f'transcript model {self.transcript.model!r} differs from authorized models')
        last = self.transcript.last
        if not last or last['kind'] != 'complete':
            self.stable_key = None
            self.status('working', 'Waiting for the current turn to finish; no input sent.')
            return True
        if last['id'] == self.state.get('sent_for'):
            self.status('waiting_ack', 'This completion already received a continuation.')
            return True
        user_text = self.transcript.user_text.strip().lower()
        if not (user_text.startswith('[fable continuation') or user_text.startswith('[opus continuation')) and re.match(
            r'^(?:please\s+)?(?:stop|pause|cancel|do not continue|don.t continue)\b', user_text
        ):
            PAUSE.write_text('Human stop instruction detected.\n')
            self.status('paused', 'Human stop instruction; no successor prompt.')
            return False
        session = live_session()
        screen = capture()
        limit_hit = detect_usage_limit(screen, self.transcript.last_assistant_text)
        if limit_hit:
            auto_reset = detect_auto_reset(screen)
            if auto_reset:
                self.stable_key = None
                self.status('waiting_reset', f'Temporary limit ({limit_hit}); {auto_reset}. Waiting for automatic reset.')
                return True
            PAUSE.write_text(f'Usage/rate limit detected: {limit_hit}\n')
            self.status('usage_limit', f'Stopped cleanly on detected limit: {limit_hit}')
            return False
        if session.get('status') != 'idle' or not empty_prompt(screen):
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
        if (self.transcript.last['id'], session['pid'], self.transcript.offset) != key:
            self.stable_key = None
            return True
        fresh = live_session()
        fresh_screen = capture()
        limit_hit = detect_usage_limit(fresh_screen, self.transcript.last_assistant_text)
        if limit_hit:
            auto_reset = detect_auto_reset(fresh_screen)
            if auto_reset:
                self.stable_key = None
                self.status('waiting_reset', f'Temporary limit ({limit_hit}); {auto_reset}. Waiting for automatic reset.')
                return True
            PAUSE.write_text(f'Usage/rate limit detected: {limit_hit}\n')
            self.status('usage_limit', f'Stopped cleanly on detected limit: {limit_hit}')
            return False
        if fresh['pid'] != session['pid'] or fresh.get('status') != 'idle' or not empty_prompt(fresh_screen):
            self.stable_key = None
            return True
        if PAUSE.exists():
            return False
        first_round = self.state.get('continuations', 0) == 0
        stagnation, switch = (0, False) if first_round else route(self.state, last['hash'])
        round_id = 'C%04d-%s' % (self.state.get('continuations', 0) + 1, uuid.uuid4().hex[:8])
        marker = '[Opus continuation ' + round_id + ']'
        prompt = continuation(round_id, switch, first_round)
        self.state.update(sent_for=last['id'], last_hash=last['hash'], last_round=round_id,
                          stagnation=0 if switch else stagnation,
                          continuations=self.state.get('continuations', 0) + 1,
                          pending={'marker': marker, 'time': timestamp()})
        write_json(STATE, self.state)
        run_tmux('send-keys', '-t', PANE, '-l', '--', prompt)
        verified = False
        for _ in range(10):
            time.sleep(0.25)
            screen_now = ANSI.sub('', capture())
            tail = re.split(r'^\s*❯', screen_now, flags=re.M)[-1]
            tail = re.split(r'\n\s*[─━═]{3,}', tail)[0]
            if re.sub(r'\s+', '', tail) == re.sub(r'\s+', '', prompt):
                verified = True
                break
        if not verified:
            self.status('blocked', 'Inserted text could not be verified; Enter was NOT sent.')
            return False
        run_tmux('send-keys', '-t', PANE, 'Enter')
        self.stable_key = None
        self.status('waiting_ack', 'Continuation submitted; waiting for transcript acknowledgment.')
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
    parser.add_argument('action', choices=['start', 'monitor', 'status', 'pause'])
    args = parser.parse_args()
    if args.action == 'status':
        print(json.dumps(read_json(STATUS, {'phase': 'not_started'}), indent=2))
    elif args.action == 'pause':
        RUNTIME.mkdir(exist_ok=True)
        PAUSE.write_text('User/coordinator pause; leave current turn undisturbed.\n')
        print('Future continuation prompts paused.')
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
                    print('Supervisor already running.')
                    return
            with (RUNTIME / 'daemon.log').open('a') as log:
                child = subprocess.Popen([sys.executable, str(Path(__file__).resolve()), 'monitor'],
                                         cwd=str(ROOT), stdin=subprocess.DEVNULL, stdout=log,
                                         stderr=subprocess.STDOUT, start_new_session=True)
            time.sleep(1)
            if child.poll() is not None:
                raise SystemExit('Supervisor failed to remain running; inspect runtime/daemon.log')
            print('Supervisor started, PID', child.pid)
            print(json.dumps(read_json(STATUS, {}), indent=2))


if __name__ == '__main__':
    main()
