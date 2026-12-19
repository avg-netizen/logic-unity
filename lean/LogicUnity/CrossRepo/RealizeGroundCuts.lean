import LogicUnity.CrossRepo.RealizeGroundDescent
import LogicUnity.CrossRepo.RealizeMixedCofinality

/-!
# Forcing F-total with sparse tests on the dyadic critical points

No compatibility of the rest of the action is assumed. The measures
may change from slot to slot.
-/

namespace LogicUnity.CrossRepo.RealizeGround

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w t
variable {Ω : Type u} [LinearOrder Ω]
  {S : ℕ → NormalMeasure Ω}
  {Y : Type t} [LinearOrder Y] [WellFoundedLT Y] (e : Y ≃o Ult S)
  (E : EmbeddingAlgebra.{t,w} Y)
open AppDyadicCritical RealizeClosedShifts
variable (j : E.A)

def Cut (p : Y) : Prop :=
  (∀ c, konst S c < e p) ∧ ∀ y < e p, ∀ f, unary S f y < e p

omit [WellFoundedLT Y] in
theorem cut_iff (p : Y) : Cut e p ↔ p ∈ Set.range (mark e) := by
  change (_ ∧ _) ↔ _
  rw [←lower_iff]
  exact ⟨by rintro ⟨i,h⟩;exact ⟨i,e.symm_apply_eq.mpr h⟩,
    by rintro ⟨i,h⟩;exact ⟨i,e.symm_apply_eq.mp h⟩⟩

omit [WellFoundedLT Y] in
theorem above (y : Y) : ∃ i, y < mark e i := by
  let i := (support S (e y)).sup id + 1
  refine ⟨i,e.lt_symm_apply.mpr ((lt_seed_iff S _ _).mpr ?_)⟩
  exact fun j h => Nat.lt_succ_of_le (Finset.le_sup (f:=id) h)

omit [WellFoundedLT Y] in
theorem selects {a : ℕ → Y} (m : StrictMono a)
    (h : ∀ n, ∃ k ≥ n, Cut e (a k)) (y : Y) : ∃ k, y < a k := by
  have r : ∀ n, ∃ k i, n ≤ i ∧ mark e i = a k := by
    intro n
    induction n with
    | zero =>
      obtain ⟨k,_,c⟩ := h 0
      obtain ⟨i,u⟩ := (cut_iff e _).mp c
      exact ⟨k,i,Nat.zero_le _,u⟩
    | succ n ih =>
      obtain ⟨k,i,l,u⟩ := ih
      obtain ⟨t,v,c⟩ := h (k+1)
      obtain ⟨q,d⟩ := (cut_iff e _).mp c
      have z : i < q := (increasing e).lt_iff_lt.mp (by rw [u,d];exact m v)
      exact ⟨t,q,by omega,d⟩
  obtain ⟨n,l⟩ := above e y
  obtain ⟨k,i,t,u⟩ := r n
  exact ⟨k,(l.trans_le ((increasing e).monotone t)).trans_eq u⟩

def DyadicCuts := ∀ n, ∃ k ≥ n, Cut e (gamma E j k)

def DyadicActions := ∀ n, ∃ k ≥ n, Respects e (E.act (num E j (2^k)))

theorem forces (h : DyadicCuts e E j) : FTotal :=
  (cofinal_iff E j).mpr fun _ => selects e (strict E j) h _

theorem by_actions (h : DyadicActions e E j) : DyadicCuts e E j := by
  intro n
  obtain ⟨k,l,r⟩ := h n
  exact ⟨k,l,(cut_iff e _).mpr (first_mark r (E.crit_fix _) (E.crit_lt _))⟩

theorem by_all (h : Compatible e E) : DyadicActions e E j :=
  fun n => ⟨n,le_rfl,h _⟩

theorem cofinal_gamma (h : Compatible e E) (y : Y) : ∃ k, y < gamma E j k :=
  selects e (strict E j) (by_actions e E j (by_all e E j h)) y

include e in
theorem sparse (h : Compatible e E) : RealizePair.LocallyFinite (Set.range E.crit) := by
  have p : RealizePair.LocallyFinite (Set.range (mark e)) :=
    (RealizePair.finite_range (increasing e)).mpr (above e)
  intro y
  refine (p y).subset ?_
  rintro _ ⟨⟨a,rfl⟩,m⟩
  exact ⟨h.crit_mark a,m⟩

end LogicUnity.CrossRepo.RealizeGround

#print axioms LogicUnity.CrossRepo.RealizeGround.cut_iff
#print axioms LogicUnity.CrossRepo.RealizeGround.selects
#print axioms LogicUnity.CrossRepo.RealizeGround.forces
#print axioms LogicUnity.CrossRepo.RealizeGround.by_actions
#print axioms LogicUnity.CrossRepo.RealizeGround.cofinal_gamma
#print axioms LogicUnity.CrossRepo.RealizeGround.sparse
