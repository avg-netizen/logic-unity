# CROSS-ROOT — arbitrary internal inert-row erasure, actual rank equivalence (Lean receipt)

Claim 0045. **Lean-checked** all seven modules in dependency order:
DotCrossRootMJunkEntry, Block, Actual, Completion, Case, Moves, Rank.
Each checked standalone at its absolute shared inbox path with the prescribed lean -j2 binary and checked-dependency overlay; exit 0, only standard axioms. No repo edits.

## Exact statement and consumer

PadMap f means f is strictly monotone on ℕ and fixes 0,1,2,3. padFrom f 1 P encodes every live row at own address f(i), mapping its non-next entries by f, repairing its forced next entry to f(i)+1, and filling all skipped own addresses with the literal junk row ([0,j,j+1],1). This is arbitrary finite padding, not merely an affine shift or suffix.

For any valid compact P, **PositiveCone P** says every actual reached M tag has strictly positive first entry. It does not constrain width, degree, length, number of completion operations or ranks. Then for every x:
  HasRankRaw (padFrom f 1 P) x ↔ HasRankRaw P x   (pad_rank_iff).

Crucially rankedness reflects back, so this is a computable rank-preserving erasure of the specified dormant rows once the cone condition holds. The promise concerns the compact source cone, not every input; a general decidable syntactic sufficient condition is being investigated. This does NOT prove all deletion-bearing patterns normalize or solve general I-1; the previously refuted arbitrary erasure remains false.

## Mechanism

- Entry: actual ap on live names commutes with a new *non-affine* copyEmbedding. Physical next names are corrected, not mapped as ordinary live names. Actual remap of the entire live row commutes. Every copied junk row under a positive-head tag remains exactly junk at its new own address.
- Block and Actual: the entire literal Copied spans the same live interval and duplicates exactly its holes; exact option-valued copy law, valid padding. No assumptions of stability or rankedness.
- Completion: predecessor/inserted-chain transport, sorting, exact expanded compBlock, shifting later junk and live rows, and new compEmbedding after each true completion. The full canonical normal form of a padded tape is a padded canonical compact tape for a new PadMap. Hence actual M (copy then canonical) commutes on positive heads. Stability preserved.
- Case: even zero-head tags have the same success/failure of Copied on padded inputs, since a junk row can be copied (although it may cease to be junk). Full Raw.case unchanged on the live tagged prefix.
- Moves: every actual Eiter child transports with preserved pointer index, no stability hypotheses; trailing junk deletes to core, exactly rank-neutral.
- Rank: forward rank construction uses actual HasRankRaw induction. Reverse uses nonempty literal-call simulation (peel trailing junk then perform the call), accessibility for the transitive call relation, and ranked_iff_acc; source rank recovered, then forward uniqueness identifies it exactly. Thus no circular assumption of rank.

All numerical names here are physical natural row indices, not ordinal calibration examples. No values below ε₀ introduced needing the R1Calculator.

## Standalone outputs (dependency-ordered)
### . — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_apEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootMJunkEntry.lean:234:56: warning: This simp argument is unused:
  List.getElem?_append_right
'LogicUnity.CrossRepo.DotCrossRootMJunk.padRow_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_remap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.remap_junk' depends on axioms: [propext, Classical.choice, Quot.sound]
### block — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.padFrom_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
### actual — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_copied' depends on axioms: [propext, Classical.choice, Quot.sound]
### completion — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_inserted' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.compEmb_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.padFrom_later' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.completedCore_pad' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_compBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.padFrom_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_fullcomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_normalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_M' depends on axioms: [propext, Classical.choice, Quot.sound]
### case — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_copied_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_case' depends on axioms: [propext, Classical.choice, Quot.sound]
### moves — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_Eiter' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_snoc_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
### rank — exit 0
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_rank_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.pad_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
