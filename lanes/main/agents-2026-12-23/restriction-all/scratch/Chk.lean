import LogicUnity.CrossRepo.RoadWeakBaseReaSen
/-! ω² is a well-order in every model of RCA₀, so with ACA₀ also ω^(ω²); then the restriction theorem holds for all m. -/
namespace LogicUnity.CrossRepo.WeakBase.Rea
open LogicUnity.CrossRepo.WeakBase Res RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem e2_wo : WO (E2 𝔐) (L2 𝔐) := by
  refine ⟨e2_lin, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  obtain ⟨a, ⟨n, hn⟩, least⟩ := sig_least (P := fun a => ∃ n, fst (f.val n) = a) (Sig1.mk (R := fun v n => fst (f.val n) = v 0) (by rdd [hf.app1])) ⟨0, rfl⟩
  have key : ∀ i, fst (f.val (n + i)) = a := by
    refine induction _ (Sig0.sig1 (by rdd [hf.app1])) (by rw [_root_.add_zero]; exact hn) fun i ih => ?_
    refine le_antisymm ?_ (not_lt.mp fun c => least _ c ⟨_, rfl⟩)
    rcases l2.mp (fs (n + i)) with h | h
    · rw [← ih, ← _root_.add_assoc]; exact h.le
    · rw [← ih, ← _root_.add_assoc]; exact h.1.le
  refine wo_no (nat_wo (𝔐 := 𝔐)) (g := fun i => snd (f.val (n + i))) (by rdd [hf.app1]) (fun _ => Set.mem_univ _) fun i => nlt.mpr ?_
  rcases l2.mp (fs (n + i)) with h | h
  · rw [_root_.add_assoc, key, key] at h; exact absurd h (RCA0.irrefl _)
  · rw [← _root_.add_assoc]; exact h.2
theorem all_of_ca (A : SigmaCA 𝔐) (m : 𝔐.N) : ResB 𝔐 m ∧ ResM 𝔐 m := have W : WOq 𝔐 := pw_wo A e2_wo; ⟨rea_up W m, reaM_up W m⟩
#print axioms e2_wo
#print axioms all_of_ca
#print axioms box_no
#print axioms good_all
#print axioms good_allM
#print axioms rea_iff
#print axioms reaM_iff
#print axioms Syn.tru_rea
#print axioms Syn.tru_reaM
#print axioms Syn.tru_owq
#print axioms Syn.rea_prv
#print axioms Syn.reaM_prv
#print axioms Syn.rea_reaM_prv
#print Tpl
#print WOq
end LogicUnity.CrossRepo.WeakBase.Rea
