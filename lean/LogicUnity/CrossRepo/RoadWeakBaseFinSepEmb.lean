import LogicUnity.CrossRepo.RoadWeakBaseFinSepDv
import LogicUnity.CrossRepo.RoadWeakBaseGtsDv

/-!
# WEAK BASE, transfinite induction along all canonical codes with heights in M: S is a part

A's calculus S + TI (`RoadWeakBaseTibCEmb`) with the heights of `RoadWeakBaseFinSepSum`, in every model of RCA₀.

The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the canonical code n, the number 0 for a point above all codes. So transfinite induction up to 0 is induction along ALL canonical codes.
Made by a script (`finite-separation/scratch/mk.py`) from the module named, with the same names, in the namespace `Fsp.Tib`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {K J k t a c A X : 𝔐.N} {b : Bool}
theorem up_emb (x : 𝔐.N) : Gts.up x = up x := rfl
theorem ic_emb (b : Bool) (j : ℕ) : (Gts.ic b j : 𝔐.N) = ic b j := rfl
theorem tm_emb (h : Gtz.Tm K t) : Tm K t := by
  refine Gts.tm_ind (R := fun t K => Tm K t) (by gdd [sig_tm.ap2]) ?_ ?_ ?_ ?_ ?_ t K h
  · simp
  · simp
  · intro a k l; exact tm_bv.mpr l
  · intro t k _ h; exact tm_Sc.mpr h
  · intro s t k _ _ h h'; exact ⟨tm_Ad.mpr ⟨h, h'⟩, tm_Mu.mpr ⟨h, h'⟩⟩
theorem insT_emb (b : Bool) (h : Gtz.Tm K t) (c k : 𝔐.N) : ins b c k t = Gts.ins b c k t := by
  refine Gtz.Hil.tm_ind (R := fun t => ins b c k t = Gts.ins b c k t) (by gdd [(fn_ins _).app3, (Gts.fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ ?_ h
  · simp
  · simp
  · intro i _; cases b
    · rw [ins_bv, Gts.ins_bv]
    · simp
  · intro t h; simp [h]
  · intro s t h h'; simp [h, h']
  · intro s t h h'; simp [h, h']
theorem insX_emb (b : Bool) (h : Gts.St K J X) (c k : 𝔐.N) (a : ∀ A, X = Cm A → ins b c (k + ic b 12) A = Gts.ins b c (k + ic b 12) A) : ins b c k X = Gts.ins b c k X := by
  rcases Gts.sw_cases h with ⟨-, a, rfl⟩ | ⟨a, rfl, -⟩ | ⟨A, rfl, -, -⟩
  · simp
  · cases b
    · simp
    · rw [ins_bX, Gts.ins_bX]
  · rw [ins_Cm, Gts.ins_Cm, ic_emb, a A rfl]
/-- **On formulas of S the operations are the same.** -/
theorem ins_emb (b : Bool) (h : Gts.Fm K J A) (c k : 𝔐.N) : ins b c k A = Gts.ins b c k A := by
  refine Gts.w_indP (R := fun A k _ _ => ins b c k A = Gts.ins b c k A) (by gdd [(fn_ins _).app3, (Gts.fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ h k
  · intro k K J s t h h'; simp [insT_emb b h, insT_emb b h']
  · intro k K J t X h h' a
    have := insX_emb b h' c k fun A e => a A e b
    simp [insT_emb b h, this]
  · intro k K J A B _ _ h h'; simp [h, h']
  · intro k K J F _ h; have := h b; simp only [ic_emb] at this; have e : (ic b 11 : 𝔐.N) = ic b 10 := by cases b <;> rfl
    simp [ic_emb, e, this]
  · intro k K J F _ h; have := h b; simp only [ic_emb] at this; have e : (ic b 18 : 𝔐.N) = ic b 17 := by cases b <;> rfl
    simp [ic_emb, e, this]
theorem ng_emb (h : Gts.Fm K J A) : ng A = Gts.ng A := by
  refine Gts.w_ind (e := false) (R := fun A _ _ => ng A = Gts.ng A) (by gdd [fn_ng.app1, Gts.fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro k j s t _ _; simp
  · intro k j t X _ _ _; simp
  · intro k j A B _ _ h h'; simp [h, h']
  · intro k j F _ h; simp [h]
  · intro k j F _ h; simp [h]
theorem sh_emb (h : Gts.Fm K J A) : sh A = Gts.sh A := by
  refine Gts.w_ind (e := false) (R := fun A _ _ => sh A = Gts.sh A) (by gdd [fn_sh.app1, Gts.fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro k j s t _ _; simp
  · intro k j t X _ _ _; simp
  · intro k j A B _ _ h h'; simp [up_emb, h, h']
  · intro k j F _ h; simp [up_emb, h]
  · intro k j F _ h; simp [up_emb, h]
theorem st_emb (h : Gts.St K J X) (a : ∀ A, X = Cm A → Fm (K + 1) J A) : St K J X := by
  rcases Gts.sw_cases h with ⟨-, i, rfl⟩ | ⟨i, rfl, l⟩ | ⟨A, rfl, s, w⟩
  · exact sw_fX.mpr rfl
  · exact sw_bX.mpr l
  · exact sw_Cm.mpr ⟨(sh_emb w).trans s, a A rfl⟩
/-- **A formula of S is a formula of S + TI.** -/
theorem fm_emb (h : Gts.Fm K J A) : Fm K J A := by
  refine Gts.w_ind (e := false) (R := fun A K J => Fm K J A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro k j s t h h'; exact ⟨w_Eq.mpr ⟨tm_emb h, tm_emb h'⟩, w_Ne.mpr ⟨tm_emb h, tm_emb h'⟩⟩
  · intro k j t X h h' a; exact ⟨w_El.mpr ⟨tm_emb h, st_emb h' a⟩, w_Nl.mpr ⟨tm_emb h, st_emb h' a⟩⟩
  · intro k j A B _ _ h h'; exact ⟨w_An.mpr ⟨h, h'⟩, w_Or.mpr ⟨h, h'⟩⟩
  · intro k j F _ h; exact ⟨w_Al.mpr h, w_Ex.mpr h⟩
  · intro k j F _ h; exact ⟨w_As.mpr h, w_Es.mpr h⟩
theorem ocT_emb (h : Gtz.Tm K t) (a : 𝔐.N) : Oc a t ↔ Gts.Oc a t := by
  refine Gtz.Hil.tm_ind (R := fun t => Oc a t ↔ Gts.Oc a t) (by gdd [sig_oc.ap2, Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ h
  · simp
  · intro i; simp
  · intro i _; simp
  · intro t h; simp [h]
  · intro s t h h'; simp [h, h']
  · intro s t h h'; simp [h, h']
theorem ocX_emb (h : Gts.St K J X) (a : 𝔐.N) (g : ∀ A, X = Cm A → (Oc a A ↔ Gts.Oc a A)) : Oc a X ↔ Gts.Oc a X := by
  rcases Gts.sw_cases h with ⟨-, i, rfl⟩ | ⟨i, rfl, -⟩ | ⟨A, rfl, -, -⟩
  · simp
  · simp
  · simpa using g A rfl
theorem oc_emb (h : Gts.Fm K J A) (a : 𝔐.N) : Oc a A ↔ Gts.Oc a A := by
  refine Gts.w_ind (e := false) (R := fun A _ _ => Oc a A ↔ Gts.Oc a A) (by gdd [sig_oc.ap2, Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro k j s t h h'; simp [ocT_emb h, ocT_emb h']
  · intro k j t X h h' g; simp [ocT_emb h, ocX_emb h' a g]
  · intro k j A B _ _ h h'; simp [h, h']
  · intro k j F _ h; simp [h]
  · intro k j F _ h; simp [h]
end

/-- **A derivation of S is, as the same number, a derivation of S + TI with the same end sequent**, for every list V of further axioms; and its end sequent has only formulas of S. -/
theorem der_emb {V d : 𝔐.N} : Gts.Der d → Der V d ∧ need d = Gts.need d ∧ ∀ X, X < Gts.need d → Mem X (Gts.need d) → Gts.Fm 0 0 X := by
  refine strong1 (R := fun d => Gts.Der d → Der V d ∧ need d = Gts.need d ∧ ∀ X, X < Gts.need d → Mem X (Gts.need d) → Gts.Fm 0 0 X)
    (by gdd [Gts.sig_der.ap1, sig_der.ap2, fn_need.app1, Gts.fn_need.app1, sig_mem.ap2, (Gts.sig_w _).ap3]) (fun d ih h => ?_) d
  have ih {e : 𝔐.N} (l : e < d) (h : Gts.Der e) : Der V e ∧ need e = Gts.need e ∧ ∀ X, Mem X (Gts.need e) → Gts.Fm 0 0 X :=
    ⟨(ih e l h).1, (ih e l h).2.1, fun X m => (ih e l h).2.2 X (mem_lt m) m⟩
  suffices S : Der V d ∧ need d = Gts.need d ∧ ∀ X, Mem X (Gts.need d) → Gts.Fm 0 0 X from ⟨S.1, S.2.1, fun X _ => S.2.2 X⟩
  have l4 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : e < d := by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : f < d := by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  have t0 {t : 𝔐.N} (h : Gtz.Tm 0 t) : Tm 0 t := tm_emb h
  rcases Gts.der_cases h with ⟨j, s, t, u, v, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ | ⟨s, t, Y, g⟩ | ⟨A, t, e, g⟩ | ⟨A, t, e, g⟩ | ⟨F, T, e, g⟩ | ⟨F, a, e, g⟩
  · rw [g] at h ⊢
    obtain ⟨w, hs, ht, hu, hv⟩ := Gts.der_ax.mp h
    refine ⟨der_ax.mpr ⟨w, t0 hs, t0 ht, t0 hu, t0 hv⟩, by rw [need_ax, Gts.need_ax], fun X m => ?_⟩
    rw [Gts.need_ax] at m
    rcases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axl] at m <;>
      first
      | (subst m; simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_or.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_or.mpr ⟨w1, fm_emb w2, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2]
    · rcases Gts.need_or.mp m with rfl | m
      exacts [w2, a3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_and.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    obtain ⟨b1, b2, b3⟩ := ih l' w3
    refine ⟨der_and.mpr ⟨fm_emb w1, a1, b1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, b2]
    · rcases Gts.need_and.mp m with rfl | m | m
      exacts [w1, a3 X m.1, b3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_ex.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_ex.mpr ⟨fm_emb w1, t0 w2, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb false (Gts.w_Ex.mp w1)]
    · rcases Gts.need_exi.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4⟩ := Gts.der_all.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w := Gts.w_Al.mp w1
    refine ⟨der_all.mpr ⟨fm_emb w1, a1, fun o => w3 ((oc_emb w _).mp o), fun X m n o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [a2] at m; rw [ins_emb false w] at n
      exact w4 X m n ((oc_emb (a3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb false w]
    · rcases Gts.need_all.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Gts.der_ind.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    obtain ⟨b1, b2, b3⟩ := ih l' w4
    have fa : Gts.Fm 0 0 (Gts.ins false (fv a) 0 A) := Gts.fm_ins0 Gtz.tm_fv w1
    have ea : ng (ins false (fv a) 0 A) = Gts.ng (Gts.ins false (fv a) 0 A) := by rw [ins_emb false w1, ng_emb fa]
    refine ⟨der_ind.mpr ⟨fm_emb w1, t0 w2, a1, b1, fun o => w5 ((oc_emb w1 _).mp o), fun X m n n' o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [b2] at m; rw [ea] at n; rw [ins_emb false w1] at n'
      exact w6 X m n n' ((oc_emb (b3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]
      simp only [hd_dn, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, L_inj, a2, b2, ins_emb false w1, ng_emb fa]; norm_num
    · rcases Gts.need_ind.mp m with rfl | m | m
      exacts [Gts.fm_ins0 w2 w1, a3 X m.1, b3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_cut.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    obtain ⟨b1, b2, b3⟩ := ih l' w3
    refine ⟨der_cut.mpr ⟨fm_emb w1, a1, b1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, b2, ng_emb w1]
    · rcases Gts.need_cut.mp m with m | m
      exacts [a3 X m.1, b3 X m.1]
  · rw [g] at h ⊢
    obtain ⟨hs, ht, hY⟩ := Gts.der_xs.mp h
    refine ⟨der_xs.mpr ⟨t0 hs, t0 ht, st_emb hY fun A e => ?_⟩, ?_, fun X m => ?_⟩
    · subst e; exact fm_emb (Gts.sw_Cm.mp hY).2
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [xsl, Gts.xsl]
    · rcases Gts.need_xs.mp m with rfl | rfl | rfl
      exacts [Gts.w_Ne.mpr ⟨hs, ht⟩, Gts.w_Nl.mpr ⟨hs, hY⟩, Gts.w_El.mpr ⟨ht, hY⟩]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2⟩ := Gts.der_me.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w := (Gts.sw_Cm.mp (Gts.w_El.mp w1).2).2
    refine ⟨der_me.mpr ⟨fm_emb w1, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb false w]
    · rcases Gts.need_me.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2⟩ := Gts.der_nm.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w0 := Gts.w_Nl.mp w1
    have w := (Gts.sw_Cm.mp w0.2).2
    have w' : Gts.Fm 0 0 (Gts.ins false t 0 A) := Gts.fm_ins0 w0.1 (by rwa [_root_.zero_add] at w)
    refine ⟨der_nm.mpr ⟨fm_emb w1, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb false w, ng_emb w']
    · rcases Gts.need_nm.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_es.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_es.mpr ⟨fm_emb w1, st_emb w2 fun A e => ?_, a1⟩, ?_, fun X m => ?_⟩
    · subst e; exact fm_emb (Gts.sw_Cm.mp w2).2
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb true (Gts.w_Es.mp w1)]
    · rcases Gts.need_es.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4⟩ := Gts.der_as.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w := Gts.w_As.mp w1
    refine ⟨der_as.mpr ⟨fm_emb w1, a1, fun o => w3 ((oc_emb w _).mp o), fun X m n o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [a2] at m; rw [ins_emb true w] at n
      exact w4 X m n ((oc_emb (a3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb true w]
    · rcases Gts.need_as.mp m with rfl | m
      exacts [w1, a3 X m.1]
/-- **S + TI derives what S derives.** -/
theorem dv_emb {V : 𝔐.N} {Γ : Set 𝔐.N} (h : Gts.Dv Γ) : DV V Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨a, b, -⟩ := der_emb (V := V) h
  exact ⟨d, a, fun X x => m X (b ▸ x)⟩
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib
