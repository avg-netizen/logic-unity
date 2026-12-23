# CROSS-ROOT — exact deletion normalization and a real obstruction

**Lean-checked.** `DotCrossRootJunkCompactRank`: `normalize_iff` proves exact rank-preserving compression of every valid colored pointer tape in which all pointers target live rows; `compact_pure` gives a pure node tape. No forest/nesting restriction, arbitrary crossing and copy counts. The pure projected tape is a valid ranked tape.

**Lean-checked.** `DotCrossRootJunkAttach`: ordinal addition for ANY two independent colored words (crossing pointers permitted internally, including pointers into junk), and total dyadic repetition implements exactly multiplication by ω. No rank-existence hypothesis on the rest of general I-1.

**Lean-checked.** `DotCrossRootJunkReactivation`: a concrete structural obstruction to discarding dormant pointers. The valid word `outer = [1,3,0,4]` has exact rank ω^ω, while deleting the junk and the apparently dormant pointer and retargeting the last pointer gives `[0,3]`, rank ω. The reason is not a finite test: its E-children are the chains `[1] ++ [3,0]^k`, k=2^(m+1); each additional block transforms the previous rank x to x·ω+1. All ranks of that family and their exact supremum are proved. The external pointer 3 is dormant only in the first copy, and later sees a live root. This is a genuine rank-changing reactivation of junk, not a width anomaly. The ordinal values are Qi ranks, not Carlson R1 endpoints, so the native R1 calculator would measure a different quantity; the values are derived by exact ordinal calculus in Lean.

**Lean-checked.** `DotCrossRootJunkColor`/`ColorMove`/`ColorRank`: EVERY valid raw tape whose actual cone contains no M case has precisely the ordinal rank of its decoded colored word (`color_rank_iff`). This holds for wide raw deletion rows as well as the literal three-entry marker. `clear_ranked` gives unconditional rank existence on that class, and under the live-target condition `compact_color_rank_iff` and `compact_color_no_del` produce an actual deletion-free tape of identical rank and no deletion anywhere in its cone. The M-free condition is semantic, not claimed decidable.

**Lean-checked.** `DotCrossRootJunkTranslator`: `normalize` is an actual finite-check normalizer from raw literal rows (not a supplied word), `normalize_sound`/`complete` check exact rank and purity; `nameJ` invokes the existing recursive composite + one-function translator on the normalized tape. Sound on every input and fuel, halts when the normalized tape lies in CompositeInput or AllW. Not a claim that all pure tapes below H are named. This is an actual new entry point, no scans over huge derivation codes.

Absolute path checks exit 0 for all seven modules. Exact axiom receipts follow:
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rank_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compact_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.normalize_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rank_attach' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rank_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rank_times_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.chain_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.outer_rank_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.naive_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.strict_resurrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.label_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colorWord_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colorWord_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colored_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colored_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colored_del' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.colored_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clear_ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.color_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compact_color_rank_iff' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compact_color_no_del' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.normalize_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.normalize_complete' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotCrossRootJunkWord.nameJ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.nameJ_halts' depends on axioms: [propext, Classical.choice, Quot.sound]

All only propext, Classical.choice, Quot.sound. No repository files edited. This round continues: test a finite higher-order state semantics for all arbitrary pointer words, not merely live-target words, so actual crossed pointers can be handled without expanding every dyadic child. The semantic operator limit itself would not yet supply a decidable comparison or ordinal names; those must be dealt with separately.
