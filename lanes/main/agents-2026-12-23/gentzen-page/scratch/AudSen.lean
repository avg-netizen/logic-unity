import LogicUnity.CrossRepo.RoadWeakBaseGtzSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzCtl
/-! Second reader's checks for `GtzSen`. -/
namespace AudSen
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Gtz RCA0
universe u

/-- The two sentences, with everything written out: no further hypothesis. -/
theorem eps : Prv RCA (epsSent ⟹ patSent) := eps_pat_prv
theorem nd : Prv RCA (ndSent ⟹ patSent) := nd_pat_prv
/-- In every model of the list `RCA`: every derivation has a formula in its end sequent. -/
theorem meaning (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 patSent ↔ ∀ d : 𝔐.N, Der d → ∃ X, Mem X (need d) := by
  rw [tru_patSent]
  constructor
  · intro h d hd; by_contra c; exact h ⟨d, hd, nil_iff.mpr fun X m => c ⟨X, m⟩⟩
  · rintro h ⟨d, hd, e⟩; obtain ⟨X, m⟩ := h d hd; rw [e] at m; exact mem_nil m
/-- The formula for `Der` says `Der` at every number of every model, not only on ℕ. -/
theorem formula (𝔐 : Model.{0}) [RCA0 𝔐] (d : 𝔐.N) : Syn.Sat (𝔐 := 𝔐) dDer.φ (fun _ => d) Fin.elim0 ↔ Der d := dDer.sat 𝔐 _ _

variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- `Loose` is closed under the rules without the conditions, in the sense of `Ctl.RulesFree` … -/
theorem loose_free : Ctl.RulesFree (𝔐 := 𝔐) Loose where
  ax j s t u v hj hs ht hu hv := by rw [loose_iff]; simp [StepT, hj, hs, ht, hu, hv]
  or i A B d hi h k := by rw [loose_iff]; simp [StepT, hi, h, k, -fm_Or]
  and A B d e h k l := by rw [loose_iff]; simp [StepT, h, k, l, -fm_An]
  ex A t d h ht k := by rw [loose_iff]; simp [StepT, h, ht, k, -fm_Ex]
  all A a d h k := by rw [loose_iff]; simp [StepT, h, k, -fm_Al]
  ind A a t d e h ht k l := by rw [loose_iff]; simp [StepT, h, ht, k, l]
  cut C d e h k l := by rw [loose_iff]; simp [StepT, h, k, l]
/-- … and it is the least such class among those of the model. So the control changes the condition on a and nothing else. -/
theorem loose_least {D : 𝔐.N → Prop} (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (h : Ctl.RulesFree D) (d : 𝔐.N) : Loose d → D d := by
  refine strong1 (R := fun d => Loose d → D d) (by gdd [sig_loose.ap1, hD.ap1]) (fun x ih l => ?_) d
  have s := loose_iff.mp l
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := ih _ (q4_lt x0)
  have b := ih _ (q5_lt x0)
  rcases s with s | s | s | s | s | s | s <;> rw [s.1]
  exacts [h.ax _ _ _ _ _ s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2, h.or _ _ _ _ s.2.1 s.2.2.1 (a s.2.2.2), h.and _ _ _ _ s.2.1 (a s.2.2.1) (b s.2.2.2), h.ex _ _ _ s.2.1 s.2.2.1 (a s.2.2.2),
    h.all _ _ _ s.2.1 (a s.2.2.1), h.ind _ _ _ _ _ s.2.1 s.2.2.1 (a s.2.2.2.1) (b s.2.2.2.2.1), h.cut _ _ _ s.2.1 (a s.2.2.1) (b s.2.2.2)]
end AudSen
#print axioms AudSen.eps
#print axioms AudSen.nd
#print axioms AudSen.meaning
#print axioms AudSen.formula
#print axioms AudSen.loose_least
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.looseSent_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.val_form
#check @LogicUnity.CrossRepo.WeakBase.Gtz.tru_patSent
