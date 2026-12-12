#!/usr/bin/env python3
"""Write the ported copies for L2-cones. Refuses to overwrite an existing file.

Each entry: destination module, Unity source module, new import list, and
either None (full copy: every non-import line kept) or a list of 1-based
inclusive source line ranges to keep (declaration subset) with a note.
"""
import hashlib, pathlib, sys

UNITY = pathlib.Path('/home/other/storage/projects/palace2/projects/logic-unity/lean')
LIN = pathlib.Path('/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean')
COMMIT = '5ed3adab2496fb52dd842336ff178e0f3b35ff1c'
A = 'Proofs.Dec12.IV6Core.'
B = 'Proofs.Dec12.II6.'
P = 'Proofs.'

def L(*names): return [P + n for n in names]

PORTS = [
 (A + 'HigherSourceTransfer', 'HigherSourceTransfer',
  L('Dec8.IV6HigherBandCaps', 'N61.HighRowConservativity', 'N61.HigherIncoming'), None, None),
 (A + 'LevelCore', 'LevelCore',
  ['Proofs.Dec12.IV6.CapClosure', A + 'HigherSourceTransfer'] +
  L('N61.FiniteSourceBridge', 'Dec8.IV6LocalClosureObstruction', 'N27.Presents',
    'N61.AdditiveAnchors', 'N61.AdditiveSuccessor', 'N61.CoreBridge', 'N61.CoreExtraction',
    'N61.EpsilonBoundary', 'N61.IV6Levels', 'N61.IV6LimitClosure',
    'N61.InitialConservativity', 'N61.Reflection'), None, None),
 # Mathlib.Tactic.IntervalCases: `interval_cases` reached the Unity source
 # through a dropped Unity import; without it the copy fails at line 99.
 (A + 'FirstAdditivePair', 'FirstAdditivePair',
  ['Mathlib.Tactic.IntervalCases', A + 'LevelCore'] +
  L('N61.PureThirdSourceInterval', 'N61.CarlsonAdditiveCoreBridge', 'Dec8.IV6HigherBandCaps',
    'N27.Presents', 'N61.AdditiveAnchors', 'N61.AdditiveShort', 'N61.AdditiveSuccessor',
    'N61.CarlsonIV6Bridge', 'N61.CoreExtraction', 'N61.FiniteSourceBridge',
    'N61.HigherIncoming', 'N61.IV6Levels', 'N61.IV6LimitClosure', 'N61.StrictRows'), None, None),
 (A + 'GlobalCaps', 'GlobalCaps',
  ['Proofs.Dec12.IV6.CapCeiling'] +
  L('Dec8.IV6EpsilonTermOrder', 'Dec8.IV6HigherBandCaps', 'N61.EpsilonBoundary',
    'N61.IV6LimitClosure', 'N61.StrictRows'), None, None),
 (A + 'GlobalImage', 'GlobalImage',
  [A + 'LevelCore'] +
  L('Dec8.IV6AdmissibleFiniteMatching', 'Dec8.IV6BandTerms', 'Dec8.IV6EpsilonSupport',
    'Dec8.IV6EpsilonTermArithmetic', 'Dec8.IV6EpsilonTermOrder', 'Dec8.IV6FiniteEpsilonMoves',
    'Dec8.IV6ShortTerminal', 'N27.Presents', 'N61.CoreExtraction', 'N61.IV6CertifiedRank',
    'N61.IV6Levels'), None, None),
 (A + 'GlobalMove', 'GlobalMove',
  [A + 'GlobalCaps', A + 'FirstAdditivePair'] +
  L('Dec8.IV6AdmissibleFiniteMatching', 'Dec8.IV6EpsilonSupport', 'Dec8.IV6EpsilonTermOrder',
    'Dec8.IV6FiniteEpsilonMoves', 'Dec8.IV6HigherBandCaps', 'Dec8.IV6LocalClosureObstruction',
    'Dec8.IV6RelativeTraces', 'Dec8.IV6ShortTerminal', 'Dec8.IV6UnboundedClosure',
    'N27.Presents', 'N61.AdditiveSuccessor', 'N61.CoreExtraction', 'N61.EpsilonBoundary',
    'N61.FiniteSourceBridge', 'N61.IV6Levels', 'N61.IV6LimitClosure', 'N61.StrictRows'),
  None, None),
 (A + 'OneRowCore', 'OneRowCore',
  [A + 'GlobalMove', A + 'GlobalImage'] +
  L('N27.Presents', 'N61.AdditiveSuccessor', 'N61.CoreBridge', 'N61.CoreExtraction',
    'N61.II3Reduction', 'N61.IV6Levels', 'N61.PureThirdSourceInterval', 'N61.StrictRows'),
  None, None),
 (B + 'FirstTarget', 'FirstTarget',
  [A + 'FirstAdditivePair'] +
  L('N61.TwoBlockReflection', 'Dec8.IV6HigherBandCaps', 'N27.Presents', 'N61.AdditiveSuccessor',
    'N61.EpsilonBoundary', 'N61.HigherIncoming', 'N61.IV6Levels', 'N61.IV6LimitClosure',
    'N61.PureThirdSourceInterval', 'N61.RespectContinuity', 'N61.ZeroLanguage'), None, None),
 (B + 'OrdinarySpectrum', 'OrdinarySpectrum',
  [B + 'FirstTarget'] +
  L('N27.Presents', 'N61.AdditiveSuccessor', 'N61.DiagramRecursion', 'N61.FiniteReflection',
    'N61.HighRowConservativity', 'N61.IV6Levels', 'N61.IV6LimitClosure',
    'N61.PureThirdSourceInterval', 'N61.StrictRows', 'N61.TwoBlockReflection',
    'N61.ZeroLanguage'),
  [(3, 13), (27, 188), (202, 202)],
  'Omitted: `first_pair_witness_cut`, `first_pair_witness_support` (source lines\n'
  '14-26) and `limit_witness_iff_first_source` (source lines 189-201). They need\n'
  'Unity `CompressAtLimit` and `BoundedImage`, which are outside the cone of\n'
  '`first_source_iff_finite_levels`.'),
 (B + 'LimitExtension', 'LimitExtension',
  # Dec8.IV6HigherBandCaps: the kept `open ... Proofs.Dec8` line needs some
  # Dec8 module in scope, or the namespace is unknown.
  ['OriginalProblems.Patterns'] +
  L('Dec8.IV6HigherBandCaps', 'N27.Presents', 'N61.FiniteReflection', 'N61.ZeroLanguage'),
  [(5, 22), (205, 205)],
  'Only the definition `UniformExtensionTest` is kept. Omitted: every theorem of\n'
  'the source (source lines 23-204). They need Unity `AtomSubstitution`,\n'
  '`MatrixMove`, `RaiseAnchor`, `IV6LocalSelectedBrackets` and the II6 copy of\n'
  '`OrdinarySpectrum`; the cone of `first_source_iff_finite_levels` contains the\n'
  'definition only (it occurs in the statement of `extension_iSup_iff`).'),
 (B + 'FiniteLevelExtension', 'FiniteLevelExtension',
  [B + 'OrdinarySpectrum', B + 'LimitExtension'] +
  L('N27.Presents', 'N61.IV6Levels', 'N61.IV6LimitClosure', 'N61.PureThirdSourceInterval'),
  [(2, 71), (151, 151)],
  'Omitted: `first_source_gt_iff_failed_step`, `prefix_gap_at_positive_level`,\n'
  '`first_pair_of_uniform_step` (source lines 72-150). They need Unity\n'
  '`ZetaExtension` and its closure, which are outside the cone of\n'
  '`first_source_iff_finite_levels`.'),
]

def path(root, mod): return root / (mod.replace('.', '/') + '.lean')

for dest, srcname, imps, keep, note in PORTS:
    src = path(UNITY, 'LogicUnity.CrossRepo.' + srcname)
    raw = src.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    lines = raw.decode().split('\n')
    if lines and lines[-1] == '': lines.pop()
    seen, imports = set(), []
    for i in imps:
        if i in seen: continue
        seen.add(i); imports.append(i)
        this_batch = {d for d, *_ in PORTS}
        assert path(LIN, i).exists() or i in this_batch or i.startswith('Mathlib.'), i
    rel = f'lean/LogicUnity/CrossRepo/{srcname}.lean'
    if keep is None:
        body = [l for l in lines if not l.startswith('import ')]
        while body and body[0] == '': body.pop(0)
        srcimps = [l[7:].strip() for l in lines if l.startswith('import ')]
        what = ('The import lines are unchanged.' if srcimps == imports
                else 'Only the import lines were changed.')
        head = (f'/- Ported verbatim from logic-unity `{rel}`\n'
                f'(Unity commit {COMMIT}, source SHA-256\n{sha}).\n{what} -/')
    else:
        body = []
        for a, b in keep:
            seg = lines[a - 1:b]
            assert not any(l.startswith('import ') for l in seg)
            body += seg
        while body and body[0] == '': body.pop(0)
        ranges = ', '.join(f'{a}-{b}' if a != b else f'{a}' for a, b in keep)
        head = (f'/- Ported from logic-unity `{rel}`\n'
                f'(Unity commit {COMMIT}, source SHA-256\n{sha}).\n'
                f'DECLARATION SUBSET, not a full copy. Source lines {ranges} are kept\n'
                f'verbatim and in order; the import lines were replaced.\n{note} -/')
    out = '\n'.join('import ' + i for i in imports) + '\n\n' + head + '\n\n' + '\n'.join(body) + '\n'
    dp = path(LIN, dest)
    if dp.exists():
        print('EXISTS, not overwritten:', dp); continue
    if '--write' in sys.argv:
        dp.parent.mkdir(parents=True, exist_ok=True)
        dp.write_text(out)
    print('wrote' if '--write' in sys.argv else 'would write', dp, len(out.split('\n')) - 1, 'lines', sha)
