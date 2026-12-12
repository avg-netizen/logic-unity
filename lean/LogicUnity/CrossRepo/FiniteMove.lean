import LogicUnity.CrossRepo.GlobalMove
import LogicUnity.CrossRepo.FiniteCeiling

/-! Signed moves into finite levels while fixing an open initial segment. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- Every source strictly below the cut that reaches it is unbounded. -/
def ClosedBelow (R : Rows) (y : O) : Prop :=
  ∀ x<y, R 1 x y → x∈unboundedRowOne R

/-- Only the selected sources at or above the cut cost levels. The number
of extra atoms appearing in the sample and its endpoint terms is unrestricted. -/
theorem finite_epsilon_move_sharp (hR : presents (· ≤ 1) true R) {y B : O} {n : ℕ}
    (Y : ClosedBelow R y) (yp : 0<y) (yB : y≤B) (b : B∈level R n)
    (hn : 0<n) (F : Finset O) (size : (F.filter (y≤·)).card≤n) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, g i < B) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ i, i.val.val < y → g i = i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ z ∈ F, (ω : O)^x=x →
        (R 1 x z ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g z))) := by
  let L (x z : O) := z<B ∧ z≤x ∧ (x<y → z=x)
  refine Exists.imp (fun E => ?_) (signed_epsilon_placement_of_mem hR F L ?_)
  · rintro ⟨g,gm,ge,K,supp,signed⟩
    exact ⟨g,gm,ge,fun i=>(K i).1,fun i=>(K i).2.1,fun i=>(K i).2.2,supp,signed⟩
  intro ι _ _ f S U t fm fe tv caps _ orig mem
  let D := Finset.univ.filter (fun i => f i < y)
  let p := D.sup f
  have py : p < y := (Finset.sup_lt_iff yp).mpr fun _ hi => (Finset.mem_filter.mp hi).2
  have low (i : ι) (iy : f i<y) : f i≤p :=
    Finset.le_sup (f:=f) (show i∈D from Finset.mem_filter.mpr ⟨Finset.mem_univ _,iy⟩)
  obtain ⟨g,gm,ge,pos,le,fix,high,minimal⟩ := positive_minimal (p:=p) (S∪U) t fm fe orig
  have count : ((S∪U).filter (fun i=>p<g i)).card < n := by
    let H := F.filter (y≤·)
    have large (i : ι) (pi : p<g i) : y≤f i := le_of_not_gt fun iy =>
      pi.not_ge ((le i).trans (low i iy))
    by_cases h : H.Nonempty
    · have smaller := (Finset.card_erase_lt_of_mem (H.max'_mem h)).trans_le size
      refine lt_of_le_of_lt (Finset.card_le_card_of_injOn f ?_ fm.injective.injOn) smaller
      intro i hi
      obtain ⟨si,pi⟩ := Finset.mem_filter.mp hi
      obtain ⟨fi,z,hz,iz⟩ := mem i si
      have zm := H.le_max' z (Finset.mem_filter.mpr ⟨hz,(large i pi).trans iz.le⟩)
      exact Finset.mem_erase.mpr ⟨(iz.trans_le zm).ne,Finset.mem_filter.mpr ⟨fi,large i pi⟩⟩
    refine lt_of_eq_of_lt (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)) hn
    intro i hi
    obtain ⟨si,pi⟩ := Finset.mem_filter.mp hi
    exact h ⟨f i, Finset.mem_filter.mpr ⟨(mem i si).1,large i pi⟩⟩
  have below := minimal_card_ceiling hR (S∪U) t gm ge
    (fun i hi=>EpsTerm.transfer_valid fm gm fe ge _ (tv i hi)) pos minimal
    n (py.trans_le yB) b count
  have fixed (i : ι) (iy : f i<y) := fix i (low i iy)
  refine ⟨g,gm,ge,fun i=>⟨below i,le i,fixed i⟩,pos,?_⟩
  intro i si
  have iu := Finset.mem_union_left U si
  have cap := caps i si
  rcases lt_or_ge (f i) y with iy|yi
  · have small : (t i).val f < y := by
      by_contra! yc
      have ub := Y _ iy ((cap.2 _ iy.le).mpr yc)
      have next := cap.1.trans (le_succ _)
      exact (lt_succ _).not_ge ((cap.2 _ next).mp (ub _ next))
    have eq : (t i).val g = (t i).val f := EpsTerm.val_congr_support _ fun j hj =>
      fixed j ((EpsTerm.atom_le_val _ (tv i iu) hj).trans_lt small)
    rw [fixed i iy,eq]
    exact cap
  exact selected_exact_of_minimal hR (S∪U) t fm fe tv orig gm ge pos minimal i iu cap
    (high i (py.trans_le yi))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_epsilon_move_sharp
