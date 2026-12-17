import LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth

namespace LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth

theorem canonical_val_lt_of_front {sel : O → O → O} {τ : O} {c : Code} (h : Canon sel τ c)
    {B : O} (p : IsPrincipal (· + ·) B) (pos : 0< B) (lt : front c< B) : val c< B := by
  induction h with
  | nil τ => exact pos
  | @cons τ a r e q d s ha hr ord ia ir =>
    change a.value< B at lt
    change a.value+val r< B
    exact p lt (ir (ord.trans_lt lt))

theorem intrinsic_additive_cut (s : State) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    let C := chosenCut s z p
    C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x := by
  let C := chosenCut s z p
  have nz := C.principal.2
  obtain ⟨e,ee⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 C.principal.1).resolve_left nz
  have ed : ω^e=C.g := ee
  have gLT : C.g<ω^(e+1) := by
    rw [← ed]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  obtain ⟨r,hr,rv,fr⟩ := C.ordered
  have I : C.d<ω^(e+1) := by
    rw [← rv]
    exact canonical_val_lt_of_front hr (isPrincipal_add_omega0_opow _)
      (opow_pos _ omega0_pos) (fr.trans_lt gLT)
  have hX : s.x<ω^(e+1) := by
    rw [← C.sum_eq]
    exact isPrincipal_add_omega0_opow _ gLT I
  have eq : log ω s.x=e := (log_eq_iff one_lt_omega0 z _).2 ⟨ed ▸ C.gle,hX⟩
  rw [eq]
  refine ⟨ee.symm,?_⟩
  rw [ed]
  exact (Ordinal.add_sub_cancel C.g C.d).symm.trans (congrArg (· - C.g) C.sum_eq)

theorem intrinsic_children_lt (s : State) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    (chosenCut s z p).g< s.x ∧ (chosenCut s z p).d< s.x := by
  let C := chosenCut s z p
  obtain ⟨g,d⟩ := intrinsic_additive_cut s z p
  refine ⟨C.gle.lt_of_ne (fun e => p (e ▸ C.principal)),?_⟩
  rw [d]
  exact sub_omega0_opow_log_lt z

theorem cut_same_ordinal {s t : State} (e : s.x=t.x)
    (sz : s.x≠0) (sp : ¬ IsAddPrincipal s.x) (tz : t.x≠0) (tp : ¬ IsAddPrincipal t.x) :
    (chosenCut s sz sp).g=(chosenCut t tz tp).g ∧
      (chosenCut s sz sp).d=(chosenCut t tz tp).d := by
  have ⟨sg,sd⟩ := intrinsic_additive_cut s sz sp
  have ⟨tg,td⟩ := intrinsic_additive_cut t tz tp
  rw [sg,sd,tg,td,e]
  exact ⟨rfl,rfl⟩

end LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit

open LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit
#print axioms canonical_val_lt_of_front
#print axioms intrinsic_additive_cut
#print axioms intrinsic_children_lt
#print axioms cut_same_ordinal
