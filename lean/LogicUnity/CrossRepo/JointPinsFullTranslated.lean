import LogicUnity.CrossRepo.JointPinsFullLeast

/-!
# The critical split at every translated gap

The shift, its square and its next translate are strictly ordered
at the intermediate image. Thus prescribed agreement on the whole
domain would require three consecutive coordinates at every gap.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] {B : EmbeddingAlgebra Y} (z : B.A)
local notation "U" => uWord B z
local notation "ax" => kappa B z


open RealizeFresh (K R gapPoint)
namespace Translated

theorem tail (n i : ℕ) : kappa B (U n) i = ax (n+i) := by
  induction i with
  | zero => exact crit_uWord B z n
  | succ i ih => rw [kappa,ih,orbit_shift,if_neg (by omega),Nat.add_assoc]

theorem next (n : ℕ) : K (U n) = U (n+1) := Products.Abstract.jj z le_rfl

theorem later (n : ℕ) : B.app (U n) (K (U n)) = U (n+2) := by
  rw [next]
  exact Products.Abstract.jj z (Nat.le_succ _)

def middle (n : ℕ) := gapPoint (U n)

theorem gap (n : ℕ) : ax (n+2) < middle z n ∧ middle z n < ax (n+3) := by
  rw [←tail z n 2,←tail z n 3]
  exact RealizeFresh.gap _

theorem application (n : ℕ) :
    middle z n = B.act (Products.Abstract.prev z n) (ax (n+1)) := by
  rw [middle,gapPoint,R,next,tail]
  rfl

theorem split (n : ℕ) :
    B.act (U (n+2)) (middle z n) < B.act (U (n+1)) (middle z n) ∧
    B.act (U (n+1)) (middle z n) < B.act (U n) (middle z n) := by
  have t := CriticalPair.ordered (U n)
  obtain ⟨l,g⟩ := CriticalPair.addresses (U n)
  rw [later] at g
  rw [l,←g,next] at t
  exact t

theorem slots_iff {a : I} (i : ℕ) :
    omitSlot M (i+1) a < omitSlot M i a ↔ i ∈ slots a := by
  rw [omitSlot,omitSlot,ShiftOrder.strict_on_slots]
  · constructor
    · rintro ⟨n,m,h⟩
      have b : n = i := by unfold skipAt at h; split_ifs at h <;> omega
      exact b ▸ m
    exact fun m => ⟨i,m,by simp [skipAt]⟩
  intro l _
  unfold skipAt
  split_ifs <;> omega

theorem requires {D : EmbeddingAlgebra A} {z : D.A} (v : Pattern H A D z)
    (n : ℕ) (t : ∀ i, n ≤ i → i ≤ n+2 →
      (D.act (uWord D z i) (middle z n)).val = omitSlot M i (middle z n).val) :
    let S := slots (middle z n).val
    n ∈ S ∧ n+1 ∈ S ∧ n+2 ∈ S ∧ ∀ i ∈ S, i ≤ n+2 := by
  obtain ⟨b,d⟩ := split z n
  have u := (Subtype.strictMono_coe _ b)
  have w := (Subtype.strictMono_coe _ d)
  rw [t _ (by omega) (by omega),t _ (by omega) (by omega),slots_iff] at u w
  have h := gap z n
  have m := Subtype.strictMono_coe _ h.1
  have k := Subtype.strictMono_coe _ h.2
  rw [v.seeds] at m k
  have g := (RealizePair.slots_below _ _).mp k
  refine ⟨w,u,?_,fun i a => Nat.le_of_lt_succ (g i a)⟩
  by_contra hn
  apply m.asymm
  apply (RealizePair.slots_below _ _).mpr
  intro i a
  exact lt_of_le_of_ne (Nat.le_of_lt_succ (g i a)) (fun e => hn (e ▸ a))

theorem carry (l : i ≤ n) :
    B.act (U i) (middle z n) = middle z (n+1) := by
  rw [application,application,←Products.Abstract.jr z l,←B.act_app (U i) (Products.Abstract.prev z n),orbit_shift,if_neg (by omega)]

theorem exact_slots {D : EmbeddingAlgebra A} {z : D.A} (v : Pattern H A D z)
    (n : ℕ) (t : ∀ i, i ≤ n+2 →
      (D.act (uWord D z i) (middle z n)).val = omitSlot M i (middle z n).val) :
    slots (middle z n).val = {n,n+1,n+2} := by
  obtain ⟨l,u,b,g⟩ := requires v n (fun i _ => t i)
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have m := g i h
    by_cases k : i < n
    · have c := (slots_iff i).mpr h
      rw [←t (i+1) (by omega),←t i (by omega),carry z k,carry z k.le] at c
      exact c.false.elim
    omega
  rintro (rfl|rfl|rfl) <;> assumption

end Translated

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.slots_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.requires
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.carry
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Translated.exact_slots
