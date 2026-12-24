import LogicUnity.CrossRepo.RoadWeakBaseGtsDv
import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTr

/-!
# WEAK BASE: PAT is a part of S

The codes of the terms, formulas and derivations of PAT are codes of S, with the same labels.

* `insT_emb`, `ins_emb`, `ng_emb`, `oc_emb`, `fm_emb`: on formulas of PAT the operations of S are those of PAT, and these are formulas of S.
* **`der_emb`**: a derivation of PAT is, as the same number, a derivation of S with the same end sequent. **`dv_emb`**: so S derives what PAT derives.

In every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {K j k t a A : 𝔐.N}
theorem insT_emb (h : Tm K t) (c k : 𝔐.N) : ins false c k t = Gtz.ins c k t := by
  refine Gtz.Hil.tm_ind (R := fun t => ins false c k t = Gtz.ins c k t) (by gdd [(fn_ins _).app3, Gtz.fn_ins.app3]) ?_ ?_ ?_ ?_ ?_ ?_ h
  · simp
  · simp
  · intro i _
    by_cases e : i = k
    · subst e; rw [ins_bv, if_pos rfl, Gtz.Std.ins_bv_same]
    · rw [ins_bv, if_neg e, Gtz.Std.ins_bv_other _ _ _ e]
  · intro t h; simp [h]
  · intro s t h h'; simp [h, h']
  · intro s t h h'; simp [h, h']
theorem ins_emb (h : Gtz.Fm K A) (c k : 𝔐.N) : ins false c k A = Gtz.ins c k A := by
  refine Gtz.Hil.fm_ind (R := fun A _ k => ins false c k A = Gtz.ins c k A) (by gdd [(fn_ins _).app3, Gtz.fn_ins.app3]) ?_ ?_ ?_ ?_ ?_ ?_ h k
  · intro s t K k h h'; simp [insT_emb h, insT_emb h']
  · intro s t K k h h'; simp [insT_emb h, insT_emb h']
  · intro A B K k _ _ h h'; simp [h, h']
  · intro A B K k _ _ h h'; simp [h, h']
  · intro F K k _ h; simp [h]
  · intro F K k _ h; simp [h]
theorem ng_emb (h : Gtz.Fm K A) : ng A = Gtz.ng A := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => ng A = Gtz.ng A) (by gdd [fn_ng.app1, Gtz.fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k h h'; simp
  · intro s t K k h h'; simp
  · intro A B K k _ _ h h'; simp [h, h']
  · intro A B K k _ _ h h'; simp [h, h']
  · intro F K k _ h; simp [h]
  · intro F K k _ h; simp [h]
theorem fm_emb (h : Gtz.Fm K A) (j : 𝔐.N) : Fm K j A := by
  refine Gtz.Hil.fm_ind (R := fun A K _ => Fm K j A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k h h'; exact w_Eq.mpr ⟨h, h'⟩
  · intro s t K k h h'; exact w_Ne.mpr ⟨h, h'⟩
  · intro A B K k _ _ h h'; exact w_An.mpr ⟨h, h'⟩
  · intro A B K k _ _ h h'; exact w_Or.mpr ⟨h, h'⟩
  · intro F K k _ h; exact w_Al.mpr h
  · intro F K k _ h; exact w_Ex.mpr h
theorem ocT_emb (h : Tm K t) (a : 𝔐.N) : Oc (fv a) t ↔ Gtz.Oc a t := by
  refine Gtz.Hil.tm_ind (R := fun t => Oc (fv a) t ↔ Gtz.Oc a t) (by gdd [sig_oc.ap2, Gtz.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rw [oc_iff]; simp
  · intro b; rw [oc_iff]; simp
  · intro i _; rw [oc_iff]; simp
  · intro t h; rw [oc_nd (by simp), h]; simp [oc_zero]
  · intro s t h h'; rw [oc_nd (by simp), h, h']; simp
  · intro s t h h'; rw [oc_nd (by simp), h, h']; simp
theorem oc_emb (h : Gtz.Fm K A) (a : 𝔐.N) : Oc (fv a) A ↔ Gtz.Oc a A := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => Oc (fv a) A ↔ Gtz.Oc a A) (by gdd [sig_oc.ap2, Gtz.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k h h'; rw [oc_nd (by simp), ocT_emb h, ocT_emb h']; simp
  · intro s t K k h h'; rw [oc_nd (by simp), ocT_emb h, ocT_emb h']; simp
  · intro A B K k _ _ h h'; rw [oc_nd (by simp), h, h']; simp
  · intro A B K k _ _ h h'; rw [oc_nd (by simp), h, h']; simp
  · intro F K k _ h; rw [oc_qd (by simp), h]; simp
  · intro F K k _ h; rw [oc_qd (by simp), h]; simp
end

theorem fm_axl {j s t u v X : 𝔐.N} (hj : Ix j) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hv : Tm 0 v) (m : Mem X (axl j s t u v)) : Gtz.Fm 0 X := by
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axl] at m <;>
    first
    | (subst m; simp [hs, ht, hu, hv])
    | (rcases m with rfl | rfl <;> simp [hs, ht, hu, hv])
    | (rcases m with rfl | rfl | rfl <;> simp [hs, ht, hu, hv])

/-- **A derivation of PAT is a derivation of S with the same end sequent**, and its end sequent has only formulas of PAT. -/
theorem der_emb {d : 𝔐.N} : Gtz.Der d → Der d ∧ need d = Gtz.need d ∧ ∀ X, X < Gtz.need d → Mem X (Gtz.need d) → Gtz.Fm 0 X := by
  refine strong1 (R := fun d => Gtz.Der d → Der d ∧ need d = Gtz.need d ∧ ∀ X, X < Gtz.need d → Mem X (Gtz.need d) → Gtz.Fm 0 X)
    (by gdd [Gtz.sig_der.ap1, sig_der.ap1, fn_need.app1, Gtz.fn_need.app1, sig_mem.ap2, sig_fm.ap2]) (fun d ih h => ?_) d
  have ih {e : 𝔐.N} (l : e < d) (h : Gtz.Der e) : Der e ∧ need e = Gtz.need e ∧ ∀ X, Mem X (Gtz.need e) → Gtz.Fm 0 X :=
    ⟨(ih e l h).1, (ih e l h).2.1, fun X m => (ih e l h).2.2 X (mem_lt m) m⟩
  suffices S : Der d ∧ need d = Gtz.need d ∧ ∀ X, Mem X (Gtz.need d) → Gtz.Fm 0 X from ⟨S.1, S.2.1, fun X _ => S.2.2 X⟩
  have l4 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : e < d := by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : f < d := by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  rcases Gtz.der_cases h with ⟨j, s, t, u, v, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩
  · rw [g] at h ⊢
    have w := Gtz.der_ax.mp h
    refine ⟨der_ax.mpr w, by rw [need_ax, Gtz.need_ax], fun X m => ?_⟩
    rw [Gtz.need_ax] at m
    exact fm_axl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 m
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gtz.der_or.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_or.mpr ⟨w1, fm_emb w2 0, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [a2]
    · rcases Gtz.need_or.mp m with rfl | m
      exacts [w2, a3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gtz.der_and.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    obtain ⟨b1, b2, b3⟩ := ih l' w3
    refine ⟨der_and.mpr ⟨fm_emb w1 0, a1, b1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [a2, b2]
    · rcases Gtz.need_and.mp m with rfl | m | m
      exacts [w1, a3 X m.1, b3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gtz.der_ex.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_ex.mpr ⟨fm_emb w1 0, w2, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [a2, ins_emb (fm_Ex.mp w1)]
    · rcases Gtz.need_exi.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4⟩ := Gtz.der_all.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    refine ⟨der_all.mpr ⟨fm_emb w1 0, a1, fun o => w3 ((oc_emb (fm_Al.mp w1) a).mp o), fun X m n o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [a2] at m; rw [ins_emb (fm_Al.mp w1)] at n
      exact w4 X m n ((oc_emb (a3 X m) a).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [a2, ins_emb (fm_Al.mp w1)]
    · rcases Gtz.need_all.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Gtz.der_ind.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    obtain ⟨b1, b2, b3⟩ := ih l' w4
    have fa : Gtz.Fm 0 (Gtz.ins (fv a) 0 A) := Gtz.Hil.fm_ins0 tm_fv w1
    have ea : ng (ins false (fv a) 0 A) = Gtz.ng (Gtz.ins (fv a) 0 A) := by rw [ins_emb w1, ng_emb fa]
    refine ⟨der_ind.mpr ⟨fm_emb w1 0, w2, a1, b1, fun o => w5 ((oc_emb w1 a).mp o), fun X m n n' o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [b2] at m; rw [ea] at n; rw [ins_emb w1] at n'
      exact w6 X m n n' ((oc_emb (b3 X m) a).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]
      simp only [hd_dn, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, L_inj, a2, b2, ins_emb w1, ng_emb fa]; norm_num
    · rcases Gtz.need_ind.mp m with rfl | m | m
      exacts [Gtz.Hil.fm_ins0 w2 w1, a3 X m.1, b3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gtz.der_cut.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    obtain ⟨b1, b2, b3⟩ := ih l' w3
    refine ⟨der_cut.mpr ⟨fm_emb w1 0, a1, b1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gtz.need_def (dn_ne _ _ _ _ _ _), needT, Gtz.needT]; simp [a2, b2, ng_emb w1]
    · rcases Gtz.need_cut.mp m with m | m
      exacts [a3 X m.1, b3 X m.1]
/-- **S derives what PAT derives.** -/
theorem dv_emb {Γ : Set 𝔐.N} (h : Gtz.Std.Dv Γ) : Dv Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨a, b, -⟩ := der_emb h
  exact ⟨d, a, fun X x => m X (b ▸ x)⟩
end LogicUnity.CrossRepo.WeakBase.Gts
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.dv_emb
