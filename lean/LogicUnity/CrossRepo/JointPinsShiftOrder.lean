import LogicUnity.CrossRepo.JointPinsApplicationDomain

/-!
# Pointwise comparison of increasing shifts on least supports

Expand one finite interval into one column of a lexicographic product.
An increasing self-map of that product can move one specified index
while fixing every index outside the interval. The lifted self-map
on a well-order is inflationary. Interpolate finitely many times.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M

namespace ShiftOrder
open MixedIter (prefixIso prefix_shift liftIndex lift_comp)

def column (a b t : ℕ) : ℕ ×ₗ ℕ :=
  toLex (if a ≤ t ∧ t ≤ b then a else t,t)

theorem column_strict (a b : ℕ) : StrictMono (column a b) := by
  intro x y l
  simp only [Prod.Lex.lt_iff,column,ofLex_toLex]
  split_ifs <;> omega

def slide (a d : ℕ) (t : ℕ ×ₗ ℕ) : ℕ ×ₗ ℕ :=
  toLex ((ofLex t).1,(ofLex t).2 + if (ofLex t).1 = a then d else 0)

theorem slide_strict (a d : ℕ) : StrictMono (slide a d) := by
  intro x y l
  simp only [Prod.Lex.lt_iff,slide,ofLex_toLex] at l ⊢
  split_ifs <;> omega

theorem one (a : StrictMono q) (b : StrictMono r) (i : ℕ) (l : q i ≤ r i)
    (e : ∀ z, z ≠ i → q z = r z) (x : I) : shift M q a x ≤ shift M r b x := by
  let c := OrderEmbedding.ofStrictMono _ (column_strict (q i) (r i))
  let d := OrderEmbedding.ofStrictMono _ (slide_strict (q i) (r i-q i))
  have eq : ((OrderEmbedding.ofStrictMono q a).trans c).trans d =
      (OrderEmbedding.ofStrictMono r b).trans c := by
    ext z
    change slide _ _ (column _ _ (q z)) = column _ _ (r z)
    rcases lt_trichotomy z i with h|rfl|h
    · have t := a h
      rw [←e z h.ne]
      simp [slide,column,t.ne,t.not_ge]
    · simp [slide,column,l,Nat.add_sub_of_le l]
    have t := b h
    rw [e z h.ne']
    simp [slide,column,t.not_ge,(l.trans_lt t).ne']
  apply (prefixIso M).le_iff_le.mp
  rw [prefix_shift,prefix_shift]
  apply (liftIndex M c).le_iff_le.mp
  rw [←lift_comp,←lift_comp,←eq,lift_comp M d]
  exact (liftIndex M d).strictMono.le_apply

def splice (q r : ℕ → ℕ) (n i : ℕ) := if i < n then q i else r i

theorem splice_strict (a : StrictMono q) (b : StrictMono r) (l : ∀ i, q i ≤ r i)
    (n : ℕ) : StrictMono (splice q r n) := by
  intro i z h
  have h₁ := a h
  have h₂ := b h
  specialize l z
  unfold splice
  split_ifs <;> omega

theorem by_prefix (a : StrictMono q) (b : StrictMono r) (l : ∀ i, q i ≤ r i)
    (n : ℕ) (x : I) : shift M _ (splice_strict a b l n) x ≤ shift M r b x := by
  induction n with
  | zero =>
    exact ((slot_agree _ _ _).mpr (by simp [splice])).le
  | succ n ih =>
    refine (one _ _ n (by simpa [splice] using l n) ?_ _).trans ih
    intro i h
    unfold splice
    split_ifs <;> first | rfl | omega

theorem all (a : StrictMono q) (b : StrictMono r) (l : ∀ i, q i ≤ r i)
    (x : I) : shift M q a x ≤ shift M r b x := by
  let n := (slots x).sup id + 1
  refine Eq.trans_le ((slot_agree a (splice_strict a b l n) x).mpr ?_) (by_prefix a b l n x)
  intro i m
  exact (if_pos (show i < n from Nat.lt_succ_of_le (Finset.le_sup (f:=id) m))).symm

theorem on_slots (a : StrictMono q) (b : StrictMono r) (x : I)
    (l : ∀ i ∈ slots x, q i ≤ r i) : shift M q a x ≤ shift M r b x := by
  have m : StrictMono (fun i => min (q i) (r i)) :=
    fun _ _ h => lt_min ((min_le_left _ _).trans_lt (a h)) ((min_le_right _ _).trans_lt (b h))
  refine Eq.trans_le ((slot_agree a m x).mpr ?_) (all m b (fun _ => min_le_right _ _) x)
  exact fun i h => (min_eq_left (l i h)).symm

theorem strict_on_slots (a : StrictMono q) (b : StrictMono r) (x : I)
    (l : ∀ i ∈ slots x, q i ≤ r i) :
    shift M q a x < shift M r b x ↔ ∃ i ∈ slots x, q i < r i := by
  rw [lt_iff_le_and_ne, and_iff_right (on_slots a b x l),ne_eq,slot_agree]
  push Not
  exact exists_congr fun i => and_congr_right fun h => (l i h).lt_iff_ne.symm

end ShiftOrder

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftOrder.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftOrder.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftOrder.on_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ShiftOrder.strict_on_slots
