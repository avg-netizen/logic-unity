#!/usr/bin/env python3
"""Declaration-subset port of logic-unity's general I-1 reductions into Lineages.

For every Unity module that owns a source declaration in the constant cone
(`../L4-i1port/cone_unity_output.txt`, lines `ALL7 C <module> :: <constant>`),
emit `lean/Proofs/Dec12/I1/<Name>.lean` in logic-lineages containing

  * a provenance header,
  * imports: the ported cone modules in the Unity import closure of the module
    (transitively reduced) and the Mathlib imports of that closure,
  * the module's context commands (`namespace`, `end`, `open`, `universe`,
    `variable`, `section`, `set_option`, notation, `attribute`),
  * the kept declarations, verbatim and in source order, each with its doc
    comment, attribute lines and `set_option ... in` prefix.

Which declarations are kept:

  1. every declaration that owns a constant of the Lean-checked cone;
  2. closed under *source references*: Lean recorded, in the `.ilean` file it
     wrote beside each compiled Unity module, every constant each declaration
     names in its source.  A kept declaration can name a constant that left no
     trace in its compiled term (a `rfl` lemma given to `simp`, a definition
     unfolded by name).  The constant traversal cannot see those, the
     elaborator needs them.  The `.ilean` files are read, nothing is built;
  3. `EXTRA_KEEP`: items neither (1) nor (2) finds (instances, simp lemmas
     used without being named), added only after a build failure showed the
     need.  Each entry says why.

Nothing inside a declaration is edited.  The only edits to kept lines are on
`open` lines: a namespace that belongs to Unity but has no ported content in
the import closure is removed from the list (Lean rejects `open` of an unknown
namespace).  The declaration namespaces (`LogicUnity. ...`) are kept as in the
earlier ports (`Proofs/Dec12/IV6`); only module paths are renamed.

Usage:
  port_subset.py --stage pwa    # the cone of pointer_words_accessible alone
  port_subset.py --stage all    # the cone of all seven theorems
  port_subset.py --stage all --dry-run

A generated file that would be overwritten with different content is first
copied to `superseded/genNN/` beside this script.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

UNITY = '/home/other/storage/projects/palace2/projects/logic-unity'
LINEAGES = '/home/other/storage/projects/palace2/projects/inverse/logic-lineages'
HERE = os.path.dirname(os.path.abspath(__file__))
CONE = os.path.join(UNITY, 'lanes/claudep/L4-i1port/cone_unity_output.txt')
ILEAN_DIR = os.path.join(UNITY, 'lean/.lake/build/lib/lean')
OUT_DIR = os.path.join(LINEAGES, 'lean/Proofs/Dec12/I1')
OUT_MOD = 'Proofs.Dec12.I1'

# module -> list of (declaration short name or source line number, reason)
EXTRA_KEEP = {
}

# module -> list of (import, reason)
EXTRA_IMPORT = {
}

PWA_ROOT = ('LogicUnity.CrossRepo.RawPointerAccessible', 'pointer_words_accessible')

DECL_KINDS = {'theorem', 'lemma', 'def', 'abbrev', 'structure', 'inductive',
              'instance', 'class', 'example', 'opaque', 'axiom', 'mutual'}
MODIFIERS = {'private', 'protected', 'noncomputable', 'unsafe', 'partial',
             'nonrec', 'public'}
CONTEXT = {'namespace', 'end', 'open', 'universe', 'variable', 'section',
           'set_option', 'notation', 'local', 'scoped', 'attribute', 'macro',
           'syntax', 'infix', 'infixl', 'infixr', 'prefix', 'postfix',
           'macro_rules', 'elab'}
CONTINUATION = {'termination_by', 'decreasing_by', 'deriving', 'where', '|',
                'with'}
DROP = {'#print', '#eval', '#check', '#guard', '#reduce'}


def src_path(mod):
    return os.path.join(UNITY, 'lean', mod.replace('.', '/') + '.lean')


def read_cone():
    mods, consts = [], {}
    for line in open(CONE, encoding='utf-8'):
        m = re.match(r'ALL7 U (\S+) (\d+)', line)
        if m:
            mods.append(m.group(1))
            continue
        m = re.match(r'ALL7 C (\S+) :: (\S+)', line)
        if m:
            consts.setdefault(m.group(1), set()).add(m.group(2))
    return mods, consts


def read_imports(mod, cache={}):
    if mod not in cache:
        r = []
        p = src_path(mod)
        if os.path.exists(p):
            for line in open(p, encoding='utf-8'):
                m = re.match(r'import (\S+)', line)
                if m:
                    r.append(m.group(1))
        cache[mod] = r
    return cache[mod]


def unity_closure(mod, cache={}):
    """All Unity modules in the import closure of `mod`, including itself."""
    if mod not in cache:
        seen = set()
        stack = [mod]
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            stack.extend(i for i in read_imports(x) if i.startswith('LogicUnity'))
        cache[mod] = seen
    return cache[mod]


class Chunk:
    def __init__(self, kind, start, end, lines):
        self.kind = kind          # decl / context / moddoc / comment / drop
        self.start = start        # 1-based, inclusive
        self.end = end
        self.lines = lines
        self.head = ''            # first keyword of the command line
        self.name = None          # declared short name (decl)
        self.full = None          # full name (decl)
        self.private = False
        self.ns = ''              # namespace in force at the chunk
        self.keep = False


def parse(mod):
    """Split a source file into top-level chunks."""
    text = open(src_path(mod), encoding='utf-8').read()
    lines = text.split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    n = len(lines)
    # comment depth at the start of each line
    depth_at = []
    depth = 0
    for line in lines:
        depth_at.append(depth)
        i = 0
        while i < len(line):
            two = line[i:i + 2]
            if two == '/-':
                depth += 1
                i += 2
            elif two == '-/' and depth > 0:
                depth -= 1
                i += 2
            elif two == '--' and depth == 0:
                break
            else:
                i += 1
    starts = []   # (line index, kind, head token)
    pending = None
    for i, line in enumerate(lines):
        if depth_at[i] > 0 or not line or line[0] in ' \t':
            continue
        tok = line.split()[0]
        if tok == 'import':
            starts.append((i, 'drop', tok))
            pending = None
            continue
        if tok.startswith('/-!'):
            starts.append((i, 'moddoc', tok))
            pending = None
            continue
        if tok.startswith('/--') or tok.startswith('@['):
            if pending is None:
                pending = i
            if tok.startswith('/--') or line.rstrip().endswith(']'):
                continue
        elif tok.startswith('/-'):
            starts.append((i, 'comment', tok))
            pending = None
            continue
        elif tok.startswith('--'):
            starts.append((i, 'comment', tok))
            pending = None
            continue
        if tok in ('set_option', 'open') and line.rstrip().endswith(' in'):
            if pending is None:
                pending = i
            continue
        if tok in CONTINUATION:
            continue
        if tok in DROP:
            starts.append((i, 'drop', tok))
            pending = None
            continue
        words = re.sub(r'@\[[^\]]*\]', ' ', line).split()
        k = 0
        while k < len(words) and words[k] in MODIFIERS:
            k += 1
        head = words[k] if k < len(words) else ''
        if head in DECL_KINDS:
            starts.append((pending if pending is not None else i, 'decl', head))
            pending = None
            continue
        if tok in CONTEXT:
            starts.append((pending if pending is not None else i, 'context', tok))
            pending = None
            continue
        raise SystemExit(f'{mod}:{i + 1}: unrecognised top-level line: {line!r}')
    chunks = []
    for j, (i, kind, head) in enumerate(starts):
        end = starts[j + 1][0] if j + 1 < len(starts) else n
        while end > i and lines[end - 1].strip() == '':
            end -= 1
        c = Chunk(kind, i + 1, end, lines[i:end])
        c.head = head
        chunks.append(c)
    # names and namespaces
    stack = []
    for c in chunks:
        c.ns = '.'.join(s for s in stack if s)
        if c.kind == 'context':
            cmd = next(l for l in c.lines if l and l.split()[0] == c.head)
            w = cmd.split()
            if c.head == 'namespace':
                stack.append(w[1])
            elif c.head == 'section':
                stack.append('')
            elif c.head == 'end':
                if not stack:
                    raise SystemExit(f'{mod}:{c.start}: unbalanced end')
                stack.pop()
        elif c.kind == 'decl':
            # the command line is the first column-0 line that is neither doc
            # comment, attribute nor `... in` prefix
            cmd = None
            in_doc = False
            for l in c.lines:
                if in_doc:
                    if '-/' in l:
                        in_doc = False
                    continue
                if l.startswith('/--'):
                    in_doc = '-/' not in l
                    continue
                if l.startswith('@[') and l.rstrip().endswith(']'):
                    continue
                if l.split() and l.split()[0] in ('set_option', 'open') \
                        and l.rstrip().endswith(' in'):
                    continue
                cmd = l
                break
            w = re.sub(r'@\[[^\]]*\]', ' ', cmd).split()
            k = 0
            while w[k] in MODIFIERS:
                if w[k] == 'private':
                    c.private = True
                k += 1
            assert w[k] == c.head, (mod, c.start, cmd)
            rest = cmd.split(c.head, 1)[1].strip()
            if c.head in ('example', 'mutual'):
                c.name = None
            else:
                m = re.match(r'(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]+)', rest)
                if c.head == 'instance' and (not m or rest[:1] in ':({[⦃'):
                    c.name = None
                else:
                    c.name = m.group(1)
            if c.name:
                nm = c.name
                if nm.startswith('_root_.'):
                    c.full = nm[len('_root_.'):]
                else:
                    c.full = (c.ns + '.' if c.ns else '') + nm
    return lines, chunks


def load_ilean(mod, cache={}):
    """Source references Lean recorded when Unity compiled the module.
    Returns (definitions: name -> 1-based line,
             usages: list of (1-based line, module of the constant, name))."""
    if mod not in cache:
        d = json.load(open(os.path.join(ILEAN_DIR, mod.replace('.', '/') + '.ilean'),
                           encoding='utf-8'))
        defs, uses = {}, []
        for key, val in d['references'].items():
            k = json.loads(key)
            if 'c' not in k:
                continue
            rm, rn = k['c']['m'], k['c']['n']
            if val.get('definition'):
                defs[rn] = val['definition'][0] + 1
            for u in val.get('usages', []):
                uses.append((u[0] + 1, rm, rn))
        cache[mod] = (defs, uses)
    return cache[mod]


def strip_private(name):
    return re.sub(r'^_private[.](.+?)[.]0[.]', '', name)


class Selection:
    def __init__(self):
        self.parsed = {}      # module -> (lines, chunks)
        self.extra = {}       # module -> list of (chunk, reason)
        self.stale = []       # kept declarations whose .ilean position disagrees with the source
        self.unresolved = []  # references that could not be mapped to a declaration

    def get(self, mod):
        if mod not in self.parsed:
            self.parsed[mod] = parse(mod)
        return self.parsed[mod]

    def chunk_of(self, mod, name):
        """The declaration chunk of `mod` that declares constant `name`."""
        lines, chunks = self.get(mod)
        defs, _ = load_ilean(mod)
        line = defs.get(name)
        if line is not None:
            for c in chunks:
                if c.kind == 'decl' and c.start <= line <= c.end:
                    return c
        base = strip_private(name)
        best = None
        for c in chunks:
            if c.kind == 'decl' and c.full and (base == c.full or base.startswith(c.full + '.')):
                if best is None or len(c.full) > len(best.full):
                    best = c
        return best

    def close(self, work):
        """Close the kept set under source references: `.ilean` usages inside
        kept chunks, and inside the context lines every ported file keeps."""
        seen_ctx = set()
        while work:
            mod, c, why = work.pop()
            if c.keep:
                continue
            c.keep = True
            if why and not getattr(c, 'cone', False):
                self.extra.setdefault(mod, []).append((c, why))
            lines, chunks = self.get(mod)
            defs, uses = load_ilean(mod)
            spans = [(c.start, c.end, c.name or f'line {c.start}')]
            for nm in (c.full, f'_private.{mod}.0.{c.full}'):
                if c.full and nm in defs and not (c.start <= defs[nm] <= c.end):
                    self.stale.append((mod, c.full, defs[nm], c.start, c.end))
            if mod not in seen_ctx:
                seen_ctx.add(mod)
                for x in chunks:
                    if x.kind == 'context' and x.head not in ('namespace', 'end', 'open'):
                        spans.append((x.start, x.end, f'the {x.head} line {x.start}'))
            for a, b, label in spans:
                for line, rm, rn in uses:
                    if not (a <= line <= b) or not rm.startswith('LogicUnity'):
                        continue
                    t = self.chunk_of(rm, rn)
                    if t is None:
                        self.unresolved.append((mod, label, rm, rn))
                    elif not t.keep:
                        work.append((rm, t, f'named in the source of {label}'
                                     + (f' in {mod.split(".")[-1]}' if rm != mod else '')))


def select(mods, consts, stage):
    """Decide which declaration chunks are kept (see the module docstring)."""
    sel = Selection()
    work = []
    if stage == 'all':
        for mod in mods:
            lines, chunks = sel.get(mod)
            cs = consts.get(mod, set())
            for c in chunks:
                if c.kind == 'decl' and c.full and \
                        (c.full in cs or f'_private.{mod}.0.{c.full}' in cs):
                    c.cone = True
                    work.append((mod, c, None))
    else:
        lines, chunks = sel.get(PWA_ROOT[0])
        work.append((PWA_ROOT[0], next(c for c in chunks if c.name == PWA_ROOT[1]), None))
    for mod, items in EXTRA_KEEP.items():
        if stage == 'pwa':
            continue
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


def coverage(mod, chunks, cs):
    kept = [c.full for c in chunks if c.keep and c.full]
    un = []
    for k in sorted(cs):
        base = strip_private(k)
        if not any(base == f or base.startswith(f + '.') for f in kept):
            un.append(k)
    return un


def git(*args):
    return subprocess.run(['git', '-C', UNITY] + list(args), check=True,
                          capture_output=True, text=True).stdout.strip()


def wrap(words, width=76, sep=' '):
    out, cur = [], ''
    for w in words:
        if cur and len(cur) + len(sep) + len(w) > width:
            out.append(cur)
            cur = w
        else:
            cur = (cur + sep + w) if cur else w
    if cur:
        out.append(cur)
    return out


def ranges(nums):
    out = []
    for a in sorted(nums):
        if out and out[-1][1] == a - 1:
            out[-1][1] = a
        else:
            out.append([a, a])
    return [f'{a}-{b}' if a != b else f'{a}' for a, b in out]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--stage', choices=['pwa', 'all'], required=True)
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()

    cone_mods, consts = read_cone()
    sel = select(cone_mods, consts, args.stage)
    parsed = sel.parsed
    for m in cone_mods:
        sel.get(m)
    new_mods = sorted(m for m in parsed if m not in cone_mods)
    all_mods = cone_mods + new_mods
    ported = [m for m in all_mods if any(c.keep for c in parsed[m][1])]
    skipped = [m for m in cone_mods if m not in ported]
    short = {m: m.split('.')[-1] for m in ported}
    assert len(set(short.values())) == len(ported), 'file name clash'

    head_commit = git('log', '-1', '--format=%H')
    dirty = git('status', '--porcelain', '--', 'lean/LogicUnity')

    # ported imports: cone modules in the Unity import closure, transitively reduced
    clo = {m: (unity_closure(m) & set(ported)) - {m} for m in ported}
    direct = {}
    for m in ported:
        d = set(clo[m])
        for x in clo[m]:
            d -= clo[x]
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
        all_unity |= unity_closure(m)
    for m in sorted(all_unity):
        stack = []
        for line in open(src_path(m), encoding='utf-8'):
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
        for x in unity_closure(m):
            s |= {i for i in read_imports(x) if i.startswith('Mathlib')}
        return s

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
        sha = hashlib.sha256(open(src_path(m), 'rb').read()).hexdigest()
        last = git('log', '-1', '--format=%H', '--', rel)
        hdr = []
        hdr.append(f'/- Ported from logic-unity `{rel}`')
        hdr.append(f'(Unity file commit {last}, the last commit that')
        hdr.append(f'changed this file; Unity HEAD at generation {head_commit[:12]}; source SHA-256')
        hdr.append(f'{sha}).')
        hdr.append(f'DECLARATION SUBSET, not a full copy: {len(kept)} of {len(decls)} declarations.')
        hdr.extend(wrap(('Source lines ' + ', '.join(ranges(kept_lines)) +
                         ' are kept verbatim and in order; the import lines were replaced.').split()))
        if open_edits:
            hdr.extend(wrap(('On the `open` lines, these namespaces have no declaration in this port '
                             'and were removed from the list: ' +
                             '; '.join(f'line {a}: {", ".join(g)}' for a, g in open_edits) + '.').split()))
        if omitted:
            names = [c.name or f'({c.head} at line {c.start})' for c in omitted]
            hdr.extend(wrap(('Omitted (outside the cone of the seven general I-1 '
                             'reductions): ' + ', '.join(f'`{x}`' for x in names) + '.').split()))
        if extra and args.stage == 'all':
            hdr.extend(wrap(('Kept although the constant traversal does not list them: ' +
                             '; '.join(f'`{c.name or c.start}` ({w})' for c, w in extra) + '.').split()))
        hdr.append('Generated by logic-unity `lanes/claudep/L5-i1subset/port_subset.py`'
                   + (' (stage: pointer_words_accessible only).' if args.stage == 'pwa' else '.'))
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
        un = coverage(m, chunks, consts.get(m, set())) if args.stage == 'all' else []
        report.append((m, len(kept), len(decls), nlines, len(lines), direct[m], sorted(ml),
                       open_edits, un))

    log = []
    log.append(f'stage {args.stage}; Unity HEAD {head_commit}')
    log.append('working tree under lean/LogicUnity: ' + (dirty.replace('\n', ' | ') or 'clean'))
    log.append(f'ported modules {len(ported)}; kept declarations {tot_decl} '
               f'(of which {tot_decl - tot_cone_decl} outside the constant traversal); '
               f'declaration lines {tot_lines}')
    log.append('cone modules without a kept source declaration: ' + (', '.join(skipped) or 'none'))
    log.append('modules outside the cone list reached by source references: '
               + (', '.join(new_mods) or 'none'))
    for m, items in sorted(sel.extra.items()):
        for c, w in items:
            log.append(f'X {m} :: {c.name or c.start} lines {c.start}-{c.end}: {w}')
    for x in sel.stale:
        log.append(f'STALE {x}')
    for x in sorted(set(sel.unresolved)):
        log.append(f'UNRESOLVED {x}')
    for m, k, d, nl, fl, di, ml, oe, un in report:
        log.append(f'M {m} kept={k}/{d} decl_lines={nl} file_lines={fl}')
        log.append('    imports: ' + ', '.join([short[x] for x in di] + ml))
        for a, g in oe:
            log.append(f'    open line {a}: removed {" ".join(g)}')
        if un:
            log.append('    cone constants not under a kept declaration: ' + ', '.join(un))
    for m in skipped:
        if args.stage == 'all':
            log.append(f'S {m}: cone constants ' + ', '.join(sorted(consts.get(m, []))))
    text = '\n'.join(log) + '\n'
    sys.stdout.write(text)
    if args.dry_run:
        return
    os.makedirs(OUT_DIR, exist_ok=True)
    stamp = None
    for m in ported:
        p = os.path.join(OUT_DIR, short[m] + '.lean')
        if os.path.exists(p):
            old = open(p, encoding='utf-8').read()
            if old == outputs[m]:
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
    with open(os.path.join(HERE, f'port_log_{args.stage}.txt'), 'w', encoding='utf-8') as f:
        f.write(text)


if __name__ == '__main__':
    main()
