import LogicUnity.CrossRepo.PointerCoverNormalOrder

/-!
# FINITE PROOF: the two reductions as explicit maps of sequences

Rendering of "in a weak base" used here: an explicit map of sequences and a correctness
proof that uses induction on `ℕ` for a bounded statement plus named arithmetic lemmas about
the executable relations. Nothing here is a derivation in the formal theory RCA₀.

Forward (tape WQO ⇒ code WO). A canonical code is itself a recognized tape
(`std_recognized`), so the map on sequences is the identity. Correctness needs exactly

* `L1`  `before_trans`  : the executable order on `QiCode` is transitive;
* `L2`  `covers_clash`  : `covers u v` excludes `before v u`.

`Compatible` packages the two. `chain`, `bad_pair`, `bad_of_descending`, `break_of_good`
and `wo_of_wqo` are proved from `Compatible` alone, for arbitrary relations: they use no
ordinal and no comprehension, only induction on the distance `j - i`.

In this module `L1` and `L2` are proved in the ambient logic through ordinal ranks
(`qiWellOrder`, `Parse.covers_mono`). That is the only place where ordinals enter the
forward direction.

Converse (structural WQO ⇒ tape WQO). The map is `f ↦ Parse.source (epsStep 5) ∘ f`, the
deterministic parse. Correctness is `Parse.covers_iff` (`cover_iff_covers`) and legality of
the parse (`source_legal`).
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Reduce

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product

/-! ## The reduction for arbitrary relations -/

section abstract
variable {α : Type*} {lt cov : α → α → Prop}

/-- The two facts the reduction uses. Both are universal statements about single pairs or
triples, with decidable matrix when `lt` and `cov` are decidable. -/
structure Compatible (lt cov : α → α → Prop) : Prop where
  trans : ∀ a b c, lt a b → lt b c → lt a c
  clash : ∀ a b, cov a b → ¬ lt b a

/-- Descent on the interval `[i, i+d]` gives `a (i+d+1)` below `a i`. Induction on `d` for a
statement about finitely many terms of the sequence. -/
theorem chain (tr : ∀ a b c, lt a b → lt b c → lt a c) (a : ℕ → α) (i : ℕ) :
    ∀ d, (∀ n, i ≤ n → n < i + d + 1 → lt (a (n+1)) (a n)) → lt (a (i+d+1)) (a i)
  | 0, h => h i le_rfl (by omega)
  | d+1, h => tr _ _ _ (h (i+d+1) (by omega) (by omega))
      (chain tr a i d (fun n p q => h n p (by omega)))

/-- A pair `i < j` of a sequence that descends on `[i, j)` is not covered. -/
theorem bad_pair (h : Compatible lt cov) (a : ℕ → α) {i j : ℕ} (l : i < j)
    (desc : ∀ n, i ≤ n → n < j → lt (a (n+1)) (a n)) : ¬ cov (a i) (a j) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  exact fun c => h.clash _ _ c (chain h.trans a i d desc)

/-- **Forward reduction.** A descending sequence is a bad sequence; the map is the identity. -/
theorem bad_of_descending (h : Compatible lt cov) (a : ℕ → α)
    (desc : ∀ n, lt (a (n+1)) (a n)) : ∀ i j, i < j → ¬ cov (a i) (a j) :=
  fun _ _ l => bad_pair h a l (fun n _ _ => desc n)

/-- The same with the search made explicit: a good pair `i < j` of any sequence bounds a
place in `[i, j)` where descent fails. -/
theorem break_of_good (h : Compatible lt cov) (a : ℕ → α) {i j : ℕ} (l : i < j)
    (g : cov (a i) (a j)) : ∃ n, i ≤ n ∧ n < j ∧ ¬ lt (a (n+1)) (a n) := by
  by_contra t
  exact bad_pair h a l (fun n p q => Classical.byContradiction fun k => t ⟨n, p, q, k⟩) g

/-- WQO for the sequences of a class `S` gives no descending sequence in `S`. The class is the
same on both sides: no sequence is constructed. -/
theorem wo_of_wqo (h : Compatible lt cov) (S : Set (ℕ → α))
    (w : ∀ f ∈ S, ∃ i j, i < j ∧ cov (f i) (f j)) :
    ¬ ∃ a ∈ S, ∀ n, lt (a (n+1)) (a n) := by
  rintro ⟨a, m, desc⟩
  obtain ⟨i, j, l, c⟩ := w a m
  exact bad_of_descending h a desc i j l c

end abstract

/-! ## Forward direction for canonical codes and recognized tapes -/

/-- The covering of the roadmap entry: both blocks fixed at `epsStep 5`. -/
def Covers (U V : Pat) : Prop := Parse.covers (epsStep 5) (epsStep 5) U V = true

instance (U V : Pat) : Decidable (Covers U V) :=
  inferInstanceAs (Decidable (Parse.covers (epsStep 5) (epsStep 5) U V = true))

/-- Recognized tapes at the block `epsStep 5`. -/
def Recognized (U : Pat) : Prop := (Parse.decode (epsStep 5) U).isSome = true

instance (U : Pat) : Decidable (Recognized U) :=
  inferInstanceAs (Decidable ((Parse.decode (epsStep 5) U).isSome = true))

/-- A standard tape is recognized: unfolding of the definitions. -/
theorem std_recognized {B U : Pat} (h : standard B U) : (Parse.decode B U).isSome = true := by
  unfold standard rewriteTape at h
  cases e : Parse.decode B U with
  | none => rw [e] at h; simp at h
  | some p => rfl

theorem code_recognized (u : QiCode) : Recognized u.val := std_recognized u.property

/-- `L1`. Proved here from `qiWellOrder`, that is through ordinal ranks. -/
theorem before_trans (u v w : QiCode) (a : before u v) (b : before v w) : before u w :=
  (inferInstance : IsTrans QiCode before).trans u v w a b

/-- `L2`. Proved here from `Parse.covers_mono`, that is through ordinal ranks. -/
theorem covers_clash (u v : QiCode) (h : Covers u.val v.val) : ¬ before v u := by
  intro b
  have le := Parse.covers_mono epsilon_jump epsilon_jump le_rfl h
    (represents epsilon_jump u).2 (represents epsilon_jump v).2
  exact (not_lt_of_ge le) ((before_iff epsilon_jump v u).mp b)

theorem compatible :
    Compatible (before : QiCode → QiCode → Prop) (fun u v => Covers u.val v.val) :=
  ⟨before_trans, covers_clash⟩

/-- **Forward direction.** A descending sequence of canonical codes is, read as a sequence
of tapes, a bad sequence of recognized tapes. -/
theorem forward (a : ℕ → QiCode) (desc : ∀ n, before (a (n+1)) (a n)) :
    (∀ n, Recognized (a n).val) ∧ ∀ i j, i < j → ¬ Covers (a i).val (a j).val :=
  ⟨fun n => code_recognized (a n), bad_of_descending compatible a desc⟩

/-- The finite form: every good pair of a sequence of canonical codes bounds a failure of
descent. This statement quantifies over finite segments only. -/
theorem forward_finite (a : ℕ → QiCode) {i j : ℕ} (l : i < j)
    (g : Covers (a i).val (a j).val) : ∃ n, i ≤ n ∧ n < j ∧ ¬ before (a (n+1)) (a n) :=
  break_of_good compatible a l g

/-- **WQO of recognized tapes ⇒ no descending sequence of canonical codes**, relative to any
class `S` of sequences of tapes. -/
theorem wo_of_tape_wqo (S : Set (ℕ → Pat))
    (w : ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n+1)) (a n) := by
  rintro ⟨a, m, desc⟩
  obtain ⟨i, j, l, c⟩ := w _ m (fun n => code_recognized (a n))
  exact (forward a desc).2 i j l c

/-! ### Number codes -/

/-- The tape with number code `n`. -/
def tape (n : ℕ) : Pat := (Encodable.decode n).getD []

theorem tape_encode (U : Pat) : tape (Encodable.encode U) = U := by
  simp [tape]

/-- Forward direction on number codes. The output sequence is the input sequence `c`: the
map on codes is `id`, which is primitive recursive (`Primrec.id`). -/
theorem coded_forward (c : ℕ → ℕ) (std : ∀ n, standard (epsStep 5) (tape (c n)))
    (desc : ∀ n, before (B := epsStep 5) ⟨tape (c (n+1)), std (n+1)⟩ ⟨tape (c n), std n⟩) :
    (∀ n, Recognized (tape (c n))) ∧ ∀ i j, i < j → ¬ Covers (tape (c i)) (tape (c j)) :=
  forward (fun n => ⟨tape (c n), std n⟩) desc

/-! ## Converse: from the structural covering by deterministic parsing -/

section segment
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open LogicUnity.Lanes.AstraA8
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport
open RawAncestrySignatures
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOGainMultiplication

/-- The epsilon block is a segment. Same computation as in `base_step`, without the ordinal
clauses of `Advances`. -/
theorem eps_segment : LogicUnity.CrossRepo.BOPath.Above.Product.Segment epsStep := by
  refine ⟨fun j _ => ⟨_, rfl⟩, ?_⟩
  intro j g c e l d
  simp [epsStep,stub,liftAt,nodeRow,mapRow,sh,show j≠0 by omega,
    show ¬j<c by omega,show ¬j+1<c by omega,show ¬j+2<c by omega,
    show 3<c by omega,e]
  omega

end segment

/-- The parse of a recognized tape is a legal source. -/
theorem source_legal {U : Pat} (h : Recognized U) : (Parse.source (epsStep 5) U).legal :=
  (Parse.source_tape eps_segment ((Parse.decode_spec eps_segment U).mp h)).1

/-- On recognized tapes the literal covering is the structural covering of the parses. -/
theorem cover_iff_covers {U V : Pat} (hU : Recognized U) (hV : Recognized V) :
    Mixed.Cover (Parse.source (epsStep 5) U) (Parse.source (epsStep 5) V) ↔ Covers U V :=
  ⟨fun c => Parse.covers_iff.mpr ⟨hU, hV, c⟩, fun c => (Parse.covers_iff.mp c).2.2⟩

/-- **Converse reduction.** A bad sequence of recognized tapes is sent by the parser to a bad
sequence of legal sources. -/
theorem converse (f : ℕ → Pat) (r : ∀ n, Recognized (f n))
    (bad : ∀ i j, i < j → ¬ Covers (f i) (f j)) :
    (∀ n, (Parse.source (epsStep 5) (f n)).legal) ∧
      ∀ i j, i < j →
        ¬ Mixed.Cover (Parse.source (epsStep 5) (f i)) (Parse.source (epsStep 5) (f j)) :=
  ⟨fun n => source_legal (r n),
    fun i j l c => bad i j l ((cover_iff_covers (r i) (r j)).mp c)⟩

/-- **Structural WQO ⇒ WQO of recognized tapes**, relative to classes `S` of tape sequences and
`G` of source sequences. The one instance of set existence is `closed`: the sequence of
parses of a sequence in `S` lies in `G`. -/
theorem tape_wqo_of_struct_wqo (S : Set (ℕ → Pat)) (G : Set (ℕ → Mixed))
    (closed : ∀ f ∈ S, (fun n => Parse.source (epsStep 5) (f n)) ∈ G)
    (w : ∀ g ∈ G, (∀ n, (g n).legal) → ∃ i j, i < j ∧ Mixed.Cover (g i) (g j)) :
    ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j) := by
  intro f m r
  obtain ⟨i, j, l, c⟩ := w _ (closed f m) (fun n => source_legal (r n))
  exact ⟨i, j, l, (cover_iff_covers (r i) (r j)).mp c⟩

/-- Both steps together: structural WQO gives no descending sequence of canonical codes. -/
theorem wo_of_struct_wqo (S : Set (ℕ → Pat)) (G : Set (ℕ → Mixed))
    (closed : ∀ f ∈ S, (fun n => Parse.source (epsStep 5) (f n)) ∈ G)
    (w : ∀ g ∈ G, (∀ n, (g n).legal) → ∃ i j, i < j ∧ Mixed.Cover (g i) (g j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n+1)) (a n) :=
  wo_of_tape_wqo S (tape_wqo_of_struct_wqo S G closed w)

end LogicUnity.CrossRepo.RoadFiniteProof.Reduce

#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.chain
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.bad_of_descending
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.break_of_good
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.wo_of_wqo
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.std_recognized
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.before_trans
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.covers_clash
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.forward
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.forward_finite
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.wo_of_tape_wqo
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.coded_forward
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.eps_segment
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.source_legal
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.cover_iff_covers
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.converse
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.tape_wqo_of_struct_wqo
#print axioms LogicUnity.CrossRepo.RoadFiniteProof.Reduce.wo_of_struct_wqo
