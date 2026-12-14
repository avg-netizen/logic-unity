#!/usr/bin/env python3
"""Declaration-subset port of the December 13 results of logic-unity into Lineages
(note A-R984), on top of the two earlier ports in `lean/Proofs/Dec12/I1/` (the seven
general I-1 reductions, L5; the rank theorem for p_BO, L6).

This is `../../claudep/L6-boport/port_bo.py` with these changes, and nothing else:

  * the cone is `cone_dec13_output.txt` here (written by `ConeDec13.lean`), labels
    CALIB (A-R971 to A-R983), CLOSE (the lanes' December 13 closeout endpoints), GEN
    (A-R965, A-R966), BO4 and ALL7 (the two earlier ports, measured again);
  * imports that are neither Unity nor generated here are carried over whatever their
    root (the earlier cones only met Mathlib; this one also meets Lineages' own
    `Proofs.*` and `OriginalProblems.*`);
  * a file already in the port directory keeps its file name; a new module whose last
    name component is taken gets its directory name in front;
  * any existing file whose kept declarations and source SHA-256 are unchanged is left
    untouched ("frozen"), whichever generator wrote it;
  * a file that changes is first copied to `superseded/genNN/` here.

The source splitter, the `.ilean` reader and the closure under source references are
those of `../../claudep/L5-i1subset/port_subset.py`, loaded from its source with one
change made in memory (`PREFIX_PATCHES`, `SECTION_PATCHES`: more `... in` prefixes and
`noncomputable section` are recognised; `CONTEXT_PATCHES`, `MUTUAL_PATCHES`: standalone
`include`/`omit` lines and `mutual ... end` blocks).

Usage:
  port_dec13.py --dry-run
  port_dec13.py
"""
import argparse
import hashlib
import importlib.util
import os
import re
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_PS_PATH = os.path.join(HERE, '..', '..', 'claudep', 'L5-i1subset', 'port_subset.py')
_ps_src = open(_PS_PATH, encoding='utf-8').read()
# The splitter knows the prefixes `set_option ... in` and `open ... in`.  This cone
# also has `omit [...] in` (and may have `include ... in`): the tuple of prefix
# keywords is widened in the loaded copy.  The L5 file itself is not changed.
PREFIX_PATCHES = [("('set_option', 'open')", "('set_option', 'open', 'omit', 'include')")]
for _a, _b in PREFIX_PATCHES:
    assert _ps_src.count(_a) == 2, _a
    _ps_src = _ps_src.replace(_a, _b)
# `noncomputable section` is a context command (a section) for the splitter.
SECTION_PATCHES = [
    ("        if tok in CONTEXT:\n            starts.append((pending if pending is not None else i, 'context', tok))",
     "        if line.split()[:2] == ['noncomputable', 'section']:\n"
     "            starts.append((pending if pending is not None else i, 'context', 'section'))\n"
     "            pending = None\n"
     "            continue\n"
     "        if tok in CONTEXT:\n            starts.append((pending if pending is not None else i, 'context', tok))"),
    ("            cmd = next(l for l in c.lines if l and l.split()[0] == c.head)",
     "            cmd = next(l for l in c.lines if l and (l.split()[0] == c.head or\n"
     "                       l.split()[:2] == ['noncomputable', c.head]))"),
]
for _a, _b in SECTION_PATCHES:
    assert _ps_src.count(_a) == 1, _a
    _ps_src = _ps_src.replace(_a, _b)
# `include` and `omit` on their own line are context commands.
CONTEXT_PATCHES = [("CONTEXT = {'namespace', 'end', 'open',", "CONTEXT = {'include', 'omit', 'namespace', 'end', 'open',")]
for _a, _b in CONTEXT_PATCHES:
    assert _ps_src.count(_a) == 1, _a
    _ps_src = _ps_src.replace(_a, _b)
# A `mutual ... end` block is one declaration chunk; its closing `end` is not a
# namespace or section end.
MUTUAL_PATCHES = [
    ("    starts = []   # (line index, kind, head token)\n    pending = None\n",
     "    starts = []   # (line index, kind, head token)\n    pending = None\n    in_mutual = False\n"),
    ("        tok = line.split()[0]\n        if tok == 'import':",
     "        if in_mutual:\n            if line.strip() == 'end':\n                in_mutual = False\n"
     "            continue\n        tok = line.split()[0]\n        if tok == 'import':"),
    ("        if head in DECL_KINDS:\n            starts.append((pending if pending is not None else i, 'decl', head))\n",
     "        if head in DECL_KINDS:\n            starts.append((pending if pending is not None else i, 'decl', head))\n"
     "            if head == 'mutual':\n                in_mutual = True\n"),
]
for _a, _b in MUTUAL_PATCHES:
    assert _ps_src.count(_a) == 1, _a
    _ps_src = _ps_src.replace(_a, _b)
import types
ps = types.ModuleType('port_subset')
ps.__file__ = _PS_PATH
exec(compile(_ps_src, _PS_PATH, 'exec'), ps.__dict__)

CONE = os.path.join(HERE, 'cone_dec13_output.txt')
OUT_DIR = ps.OUT_DIR
OUT_MOD = ps.OUT_MOD

# module -> list of (declaration short name or source line number, reason)
EXTRA_KEEP = {
}

# module -> list of (import, reason)
EXTRA_IMPORT = {
}


def read_cone(labels):
    """Modules and constants of the cone: the union over `labels`."""
    mods, consts = [], {}
    for line in open(CONE, encoding='utf-8'):
        m = re.match(r'(\S+) U (\S+) (\d+)', line)
        if m and m.group(1) in labels:
            if m.group(2) not in mods:
                mods.append(m.group(2))
            continue
        m = re.match(r'(\S+) C (\S+) :: (\S+)', line)
        if m and m.group(1) in labels:
            consts.setdefault(m.group(2), set()).add(m.group(3))
    return sorted(mods), consts


def select(mods, consts):
    """Decide which declaration chunks are kept (see the module docstring)."""
    sel = ps.Selection()
    work = []
    for mod in mods:
        sel.get(mod)
        for k in sorted(consts.get(mod, set())):
            c = sel.chunk_of(mod, k)
            if c is not None and not getattr(c, 'cone', False):
                c.cone = True
                work.append((mod, c, None))
    for mod, items in EXTRA_KEEP.items():
        lines, chunks = sel.get(mod)
        for item, why in items:
            hit = [c for c in chunks if c.kind == 'decl' and
                   (c.name == item or (isinstance(item, int) and c.start <= item <= c.end))]
            if not hit:
                raise SystemExit(f'EXTRA_KEEP {mod} {item}: no such declaration')
            for c in hit:
                work.append((mod, c, why))
    # cone members first, so that a declaration is recorded as an extra only if
    # the constant traversal really did not list it
    sel.close(work[::-1])
    return sel


def existing_port(name):
    """Header data of a file already in the port directory, or None."""
    p = os.path.join(OUT_DIR, name + '.lean')
    if not os.path.exists(p):
        return None
    text = open(p, encoding='utf-8').read()
    m = re.search(r'/- Ported from logic-unity `([^`]+)`(.*?)-/\n', text, re.S)
    if not m:
        raise SystemExit(f'{p}: no provenance header')
    hdr = m.group(2)
    rm = re.search(r'Source\s+lines\s+(.*?)\s+are\s+kept', hdr, re.S)
    nums = set()
    for part in rm.group(1).replace('\n', ' ').split(','):
        x, _, y = part.strip().partition('-')
        nums.update(range(int(x), int(y or x) + 1))
    sha = re.search(r'SHA-256\s+([0-9a-f]{64})', hdr).group(1)
    imps = re.findall(r'^import ' + re.escape(OUT_MOD) + r'\.(\S+)', text, re.M)
    kept = re.search(r'not a full copy: (\d+) of (\d+)', hdr)
    gen = re.search(r'Generated\s+by\s+logic-unity\s+`([^`]+)`', hdr).group(1)
    ext = re.search(r'Extends\s+the\s+earlier\s+port\s+of\s+this\s+file\s+\((\d+)', hdr)
    k = int(kept.group(1)) if kept else None
    earlier = True
    # the number of declarations the existing file keeps
    prior = k
    return {'text': text, 'rel': m.group(1), 'lines': nums, 'sha': sha, 'imports': imps,
            'kept': k, 'earlier': earlier, 'prior': prior}


def tracked_in_lineages(name):
    import subprocess
    r = subprocess.run(['git', '-C', ps.LINEAGES, 'ls-files', '--error-unmatch',
                        os.path.join('lean/Proofs/Dec12/I1', name + '.lean')],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return r.returncode == 0


def same_but_head(a, b):
    """Equal up to the `Unity HEAD at generation` field of the header."""
    pat = r'Unity HEAD at generation [0-9a-f]{12}'
    return re.sub(pat, '', a, count=1) == re.sub(pat, '', b, count=1)


def free_path(path):
    """`path`, or `path.N` with the first free N: nothing is overwritten."""
    out, k = path, 2
    while os.path.exists(out):
        out = f'{path}.{k}'
        k += 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--labels', default='CALIB,CLOSE,GEN,BO4,ALL7',
                    help='cone labels of cone_dec13_output.txt to take the union of')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    labels = args.labels.split(',')
    full_run = set(labels) == {'CALIB', 'CLOSE', 'GEN', 'BO4', 'ALL7'}
    if not full_run and not args.dry_run:
        raise SystemExit('only the union of all five labels may be written; use --dry-run')

    cone_mods, consts = read_cone(labels)
    sel = select(cone_mods, consts)
    parsed = sel.parsed
    for m in cone_mods:
        sel.get(m)
    new_mods = sorted(m for m in parsed if m not in cone_mods)
    all_mods = cone_mods + new_mods
    ported = [m for m in all_mods if any(c.keep for c in parsed[m][1])]
    skipped = [m for m in cone_mods if m not in ported]
    # a file already in the port keeps its name
    existing_name = {}
    if os.path.isdir(OUT_DIR):
        for fn in sorted(os.listdir(OUT_DIR)):
            if fn.endswith('.lean'):
                e = existing_port(fn[:-5])
                existing_name[e['rel']] = fn[:-5]
    short = {}
    renamed = {}
    used = set(existing_name.values())
    fresh = []
    for m in ported:
        rel = 'lean/' + m.replace('.', '/') + '.lean'
        if rel in existing_name:
            short[m] = existing_name[rel]
        else:
            fresh.append(m)
    last_part = [m.split('.')[-1] for m in fresh]
    for m in fresh:
        parts = m.split('.')
        cand = parts[-1]
        k = 2
        if last_part.count(parts[-1]) > 1 or cand in used:
            cand = ''.join(parts[-k:])
            while cand in used:
                k += 1
                cand = ''.join(parts[-k:])
            renamed[m] = cand
        used.add(cand)
        short[m] = cand
    assert len(set(short.values())) == len(ported), 'file name clash'
    for m in ported:
        if short[m] != m.split('.')[-1]:
            renamed[m] = short[m]
    orphans = sorted(set(existing_name.values()) - set(short.values()))
    if orphans:
        raise SystemExit('existing files outside the cone now: ' + ', '.join(orphans))
    by_short = {v: k for k, v in short.items()}

    head_commit = ps.git('log', '-1', '--format=%H')
    dirty = ps.git('status', '--porcelain', '--', 'lean/LogicUnity')

    # files of the earlier port that can stay as they are
    old = {}
    frozen = set()
    for m in ported:
        e = existing_port(short[m])
        if e is None:
            continue
        rel = 'lean/' + m.replace('.', '/') + '.lean'
        if e['rel'] != rel:
            raise SystemExit(f'{short[m]}.lean exists and comes from {e["rel"]}, not {rel}')
        old[m] = e
        lines, chunks = parsed[m]
        decl_lines = set()
        keep_lines = set()
        for c in chunks:
            if c.kind == 'decl':
                decl_lines.update(range(c.start, c.end + 1))
                if c.keep:
                    keep_lines.update(range(c.start, c.end + 1))
        sha = hashlib.sha256(open(ps.src_path(m), 'rb').read()).hexdigest()
        # only a file of the earlier (L5) port can be frozen; a file this
        # script wrote is generated again and rewritten if it differs
        # only a file committed in Lineages is frozen; an uncommitted file of an earlier
        # run of this generator is generated again (and rewritten only if it differs)
        if e['lines'] & decl_lines == keep_lines and e['sha'] == sha and \
                tracked_in_lineages(short[m]):
            frozen.add(m)
    for m in frozen:
        for x in old[m]['imports']:
            if x not in by_short:
                raise SystemExit(f'{short[m]}.lean imports {x}, which is not in the port now')

    # ported modules in the Unity import closure
    clo = {m: (ps.unity_closure(m) & set(ported)) - {m} for m in ported}
    # what a file really imports, transitively: a frozen file keeps its old imports
    actual = {}

    def actual_clo(m):
        if m not in actual:
            if m in frozen:
                r = set()
                for x in old[m]['imports']:
                    y = by_short[x]
                    r.add(y)
                    r |= actual_clo(y)
                actual[m] = r
            else:
                actual[m] = clo[m]
        return actual[m]

    direct = {}
    for m in ported:
        if m in frozen:
            direct[m] = sorted(by_short[x] for x in old[m]['imports'])
            continue
        d = set(clo[m])
        for x in clo[m]:
            d -= actual_clo(x)
        direct[m] = sorted(d)
    # namespaces with ported content, per module
    own_ns = {}
    for m in ported:
        s = set()
        for c in parsed[m][1]:
            if c.kind == 'decl' and c.keep and c.full:
                parts = c.full.split('.')
                for k in range(1, len(parts)):
                    s.add('.'.join(parts[:k]))
            if c.kind == 'context' and c.head == 'namespace':
                parts = ((c.ns + '.') if c.ns else '') + \
                    next(l for l in c.lines if l.startswith('namespace')).split()[1]
                parts = parts.split('.')
                for k in range(1, len(parts) + 1):
                    s.add('.'.join(parts[:k]))
        own_ns[m] = s
    # every namespace Unity declares anywhere in the import closure of the cone
    unity_ns = set()
    all_unity = set()
    for m in all_mods:
        all_unity |= ps.unity_closure(m)
    for m in sorted(all_unity):
        stack = []
        for line in open(ps.src_path(m), encoding='utf-8'):
            mm = re.match(r'namespace (\S+)', line)
            if mm:
                stack.append(mm.group(1))
                parts = '.'.join(stack).split('.')
                for k in range(1, len(parts) + 1):
                    unity_ns.add('.'.join(parts[:k]))
            elif re.match(r'end\b', line) and stack:
                stack.pop()
    for m in all_mods:
        for c in parsed[m][1]:
            if c.kind == 'decl' and c.full:
                parts = c.full.split('.')
                for k in range(1, len(parts)):
                    unity_ns.add('.'.join(parts[:k]))

    def matches(ident, pool):
        return any(x == ident or x.endswith('.' + ident) for x in pool)

    # Mathlib imports of the Unity closure
    def mathlib_of(m):
        s = set()
        for x in ps.unity_closure(m):
            s |= {i for i in ps.read_imports(x) if not i.startswith('LogicUnity')}
        return s

    what = ('the December 13 results, the seven general I-1 reductions and the rank theorem '
            'for p_BO')
    report = []
    outputs = {}
    tot_decl = tot_lines = tot_cone_decl = 0
    for m in ported:
        lines, chunks = parsed[m]
        avail = set(own_ns[m])
        for x in clo[m]:
            avail |= own_ns[x]
        ml = mathlib_of(m)
        for x in direct[m]:
            ml -= mathlib_of(x)
        ml |= set(i for i, _ in EXTRA_IMPORT.get(m, []))
        kept_full = set()
        for x in clo[m] | {m}:
            kept_full |= {c.full for c in parsed[x][1] if c.kind == 'decl' and c.keep and c.full}

        def known(full):
            return any(full == f or full.startswith(f + '.') for f in kept_full)

        body = []
        kept_lines = []
        open_edits = []
        first_real = next((c.start for c in chunks if c.kind in ('decl', 'context')), 10**9)
        for c in chunks:
            if c.kind == 'moddoc' and c.start < first_real:
                body.append(('\n'.join(c.lines), c))
                kept_lines.extend(range(c.start, c.end + 1))
            elif c.kind == 'context':
                if c.head == 'open':
                    new = []
                    for l in c.lines:
                        w = l.split()
                        # `open NS (a b c)`: a name with no ported declaration is
                        # removed from the list (Lean rejects an unknown name there)
                        mm = re.match(r'open\s+(\S+)\s*\(([^)]*)\)\s*$', l)
                        if mm:
                            ns, ids = mm.group(1), mm.group(2).split()
                            cands = [x for x in unity_ns if x == ns or x.endswith('.' + ns)]
                            keep_ids = [i for i in ids if not cands or
                                        any(known(cn + '.' + i) for cn in cands)]
                            gone = [i for i in ids if i not in keep_ids]
                            if gone:
                                open_edits.append((c.start, [f'{ns}.{i}' for i in gone]))
                            if keep_ids:
                                new.append(f'open {ns} ({" ".join(keep_ids)})' if gone else l)
                            continue
                        if w and w[0] == 'open' and not any(
                                t in ('in', 'hiding', 'renaming', 'scoped') or '(' in t for t in w):
                            ids = w[1:]
                            keep_ids = [i for i in ids
                                        if not matches(i, unity_ns) or matches(i, avail)]
                            gone = [i for i in ids if i not in keep_ids]
                            if gone:
                                open_edits.append((c.start, gone))
                            if keep_ids:
                                new.append('open ' + ' '.join(keep_ids) if gone else l)
                        else:
                            new.append(l)
                    if new:
                        body.append(('\n'.join(new), c))
                        kept_lines.extend(range(c.start, c.end + 1))
                else:
                    body.append(('\n'.join(c.lines), c))
                    kept_lines.extend(range(c.start, c.end + 1))
            elif c.kind == 'decl' and c.keep:
                body.append(('\n'.join(c.lines), c))
                kept_lines.extend(range(c.start, c.end + 1))
        decls = [c for c in chunks if c.kind == 'decl']
        kept = [c for c in decls if c.keep]
        omitted = [c for c in decls if not c.keep]
        extra = sel.extra.get(m, [])
        nlines = sum(c.end - c.start + 1 for c in kept)
        tot_decl += len(kept)
        tot_lines += nlines
        tot_cone_decl += len(kept) - len(extra)
        rel = 'lean/' + m.replace('.', '/') + '.lean'
        sha = hashlib.sha256(open(ps.src_path(m), 'rb').read()).hexdigest()
        last = ps.git('log', '-1', '--format=%H', '--', rel)
        if not last:
            raise SystemExit(f'{rel}: not in a Unity commit')
        hdr = []
        hdr.append(f'/- Ported from logic-unity `{rel}`')
        hdr.append(f'(Unity file commit {last}, the last commit that')
        hdr.append(f'changed this file; Unity HEAD at generation {head_commit[:12]}; source SHA-256')
        hdr.append(f'{sha}).')
        hdr.append(f'DECLARATION SUBSET, not a full copy: {len(kept)} of {len(decls)} declarations.')
        hdr.extend(ps.wrap(('Source lines ' + ', '.join(ps.ranges(kept_lines)) +
                            ' are kept verbatim and in order; the import lines were replaced.').split()))
        if open_edits:
            hdr.extend(ps.wrap(('On the `open` lines, these namespaces or names have no declaration in this port '
                                'and were removed from the list: ' +
                                '; '.join(f'line {a}: {", ".join(g)}' for a, g in open_edits) + '.').split()))
        if omitted:
            names = [c.name or f'({c.head} at line {c.start})' for c in omitted]
            hdr.extend(ps.wrap((f'Omitted (outside the cone of {what}): '
                                + ', '.join(f'`{x}`' for x in names) + '.').split()))
        if extra:
            hdr.extend(ps.wrap(('Kept although the constant traversal does not list them: ' +
                                '; '.join(f'`{c.name or c.start}` ({w})' for c, w in extra) + '.').split()))
        if m in renamed:
            hdr.extend(ps.wrap((f'The file is named `{short[m]}.lean` because the port holds more '
                                f'than one module whose Unity file name is `{m.split(".")[-1]}.lean`.').split()))
        prior = old[m]['prior'] if m in old and m not in frozen else None
        # "extends the earlier port" is said only of a file committed in Lineages; a file
        # of an earlier uncommitted run of this generator is simply written again
        if prior is not None and not tracked_in_lineages(short[m]):
            prior = None
        if prior is not None:
            hdr.extend(ps.wrap((f'Extends the earlier port of this file ({prior} declarations); '
                                'that version is kept in '
                                'logic-unity `lanes/main/L7-dec13port/superseded/`.').split()))
        hdr.append('Generated by logic-unity `lanes/main/L7-dec13port/port_dec13.py`.')
        hdr[-1] += ' -/'
        imps = [f'import {OUT_MOD}.{short[x]}' for x in direct[m]] + \
               [f'import {i}' for i in sorted(ml)]
        out = '\n'.join(imps) + '\n\n' + '\n'.join(hdr) + '\n\n'
        prev = None
        for text, c in body:
            # blank line between declarations, none inside a run of context lines
            if prev is not None and (c.kind != 'context' or prev.kind != 'context'):
                out += '\n'
            out += text + '\n'
            prev = c
        outputs[m] = out
        # cone constants of this module that no kept declaration owns (by
        # recorded position, then by name)
        un = []
        for k in sorted(consts.get(m, set())):
            t = sel.chunk_of(m, k)
            if t is None or not t.keep:
                un.append(k)
        state = 'frozen' if m in frozen else ('extended' if prior is not None else 'new')
        report.append((m, len(kept), len(decls), nlines, len(lines), direct[m], sorted(ml),
                       open_edits, un, state))

    log = []
    log.append(f'labels {",".join(labels)}; Unity HEAD {head_commit}')
    log.append('working tree under lean/LogicUnity: ' + (dirty.replace('\n', ' | ') or 'clean'))
    log.append(f'ported modules {len(ported)}; kept declarations {tot_decl} '
               f'(of which {tot_decl - tot_cone_decl} outside the constant traversal); '
               f'declaration lines {tot_lines}')
    for st in ('frozen', 'extended', 'new'):
        rows = [r for r in report if r[9] == st]
        log.append(f'{st}: {len(rows)} modules, {sum(r[1] for r in rows)} kept declarations, '
                   f'{sum(r[3] for r in rows)} declaration lines')
    log.append('cone modules without a kept source declaration: ' + (', '.join(skipped) or 'none'))
    log.append('modules outside the cone list reached by source references: '
               + (', '.join(new_mods) or 'none'))
    for m, v in sorted(renamed.items()):
        log.append(f'RENAMED {m} -> {v}.lean')
    for m, items in sorted(sel.extra.items()):
        for c, w in items:
            log.append(f'X {m} :: {c.name or c.start} lines {c.start}-{c.end}: {w}')
    for x in sel.stale:
        log.append(f'STALE {x}')
    for x in sorted(set(sel.unresolved)):
        log.append(f'UNRESOLVED {x}')
    for m, k, d, nl, fl, di, ml, oe, un, state in report:
        was = f' (earlier port: {old[m]["prior"]})' if state == 'extended' else ''
        log.append(f'M {m} [{state}] kept={k}/{d}{was} decl_lines={nl} file_lines={fl}')
        log.append('    imports: ' + ', '.join([short[x] for x in di] + (ml if state != 'frozen' else [])))
        for a, g in oe:
            if state != 'frozen':
                log.append(f'    open line {a}: removed {" ".join(g)}')
        if un:
            log.append('    cone constants not under a kept declaration: ' + ', '.join(un))
    for m in skipped:
        log.append(f'S {m}: cone constants ' + ', '.join(sorted(consts.get(m, []))))
    text = '\n'.join(log) + '\n'
    tag = '_'.join(labels) + ('_dryrun' if args.dry_run else '')
    log_path = free_path(os.path.join(HERE, f'port_log_{tag}.txt'))
    with open(log_path, 'w', encoding='utf-8') as f:
        f.write(text)
    print('\n'.join(l for l in log if not l.startswith(('M ', '    '))))
    print(f'log: {log_path}')
    if args.dry_run:
        return
    os.makedirs(OUT_DIR, exist_ok=True)
    stamp = None
    written = 0
    for m in ported:
        if m in frozen:
            continue
        p = os.path.join(OUT_DIR, short[m] + '.lean')
        if os.path.exists(p):
            prev_text = open(p, encoding='utf-8').read()
            if same_but_head(prev_text, outputs[m]):
                continue
            # archive the superseded generated file; never delete
            if stamp is None:
                k = 1
                while os.path.exists(os.path.join(HERE, 'superseded', f'gen{k:02d}')):
                    k += 1
                stamp = os.path.join(HERE, 'superseded', f'gen{k:02d}')
                os.makedirs(stamp)
            shutil.copy2(p, os.path.join(stamp, short[m] + '.lean'))
        with open(p, 'w', encoding='utf-8') as f:
            f.write(outputs[m])
        written += 1
    print(f'written {written} files' + (f'; superseded versions in {stamp}' if stamp else ''))


if __name__ == '__main__':
    main()
