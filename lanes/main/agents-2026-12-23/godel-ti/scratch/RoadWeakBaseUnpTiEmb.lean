import LogicUnity.CrossRepo.RoadWeakBaseRamDv
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb

/-!
# WEAK BASE: S is a part of S + TI

The codes of the terms, formulas and derivations of S are codes of S + TI, with the same labels.

* `insT_emb`, `ins_emb`, `ng_emb`, `sh_emb`, `oc_emb`, `fm_emb`, `st_emb`: on formulas of S the operations of S + TI are those of S, and these are formulas of S + TI.
* **`der_emb`**: a derivation of S is, as the same number, a derivation of S + TI with the same end sequent, for each list V of axioms. **`dv_emb`**: so S + TI derives what S derives.

The same is in `RoadWeakBaseRamEmb`, made at the same time; **that file is the one in use**. This one has its own namespace `Ram.Twice`, and nothing imports it.

In every model of RCA₀. The way is that of `RoadWeakBaseUnpSetEmb` (PAT in S).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram.Twice
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {K J k t a A X : 𝔐.N}
theorem ic_emb (b : Bool) (j : ℕ) : (ic b j : 𝔐.N) = Gts.ic b j := rfl
theorem tm_emb (h : Gtz.Tm K t) : Tm K t := by
  refine Gts.tm_ind (R := fun t K => Tm K t) (by gdd [sig_tm.ap2]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; exact tm_cst
  · intro _ _; exact tm_fv
  · intro _ _ l; exact tm_bv.mpr l
  · intro _ _ _ h; exact tm_Sc.mpr h
  · intro _ _ _ _ _ a b; exact ⟨tm_Ad.mpr ⟨a, b⟩, tm_Mu.mpr ⟨a, b⟩⟩
theorem insT_emb (h : Gtz.Tm K t) (b : Bool) (c k : 𝔐.N) : ins b c k t = Gts.ins b c k t := by
  refine Gts.tm_ind (R := fun t _ => ins b c k t = Gts.ins b c k t) (by gdd [(fn_ins _).app3, (Gts.fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; rw [ins_cst, Gts.ins_cst]
  · intro _ _; rw [ins_fv, Gts.ins_fv]
  · intro i _ _
    cases b
    · rw [ins_bv, Gts.ins_bv]
    · rw [ins_bv', Gts.ins_bv']
  · intro t _ _ h; rw [ins_Sc, Gts.ins_Sc, h]
  · intro s t _ _ _ h h'; rw [ins_Ad, Gts.ins_Ad, ins_Mu, Gts.ins_Mu, h, h']; exact ⟨rfl, rfl⟩
theorem ins_emb (h : Gts.Fm K J A) (b : Bool) (c k : 𝔐.N) : ins b c k A = Gts.ins b c k A := by
  refine Gts.w_indP (R := fun A k _ _ => ins b c k A = Gts.ins b c k A) (by gdd [(fn_ins _).app3, (Gts.fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ h k
  · intro k K J s t h h'; rw [ins_Eq, Gts.ins_Eq, ins_Ne, Gts.ins_Ne, insT_emb h, insT_emb h']; exact ⟨rfl, rfl⟩
  · intro k K J t X h h' a
    have : ins b c k X = Gts.ins b c k X := by
      rcases Gts.sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · rw [ins_fX, Gts.ins_fX]
      · cases b
        · rw [ins_bX', Gts.ins_bX']
        · rw [ins_bX, Gts.ins_bX]
      · rw [ins_Cm, Gts.ins_Cm, ic_emb, a A rfl b]
    rw [ins_El, Gts.ins_El, ins_Nl, Gts.ins_Nl, insT_emb h, this]; exact ⟨rfl, rfl⟩
  · intro k K J A B _ _ a b; rw [ins_An, Gts.ins_An, ins_Or, Gts.ins_Or, a, b]; exact ⟨rfl, rfl⟩
  · intro k K J F _ a; rw [ins_Al, Gts.ins_Al, ins_Ex, Gts.ins_Ex, ic_emb, ic_emb]; exact ⟨congrArg _ (a b), congrArg _ (a b)⟩
  · intro k K J F _ a; rw [ins_As, Gts.ins_As, ins_Es, Gts.ins_Es, ic_emb, ic_emb]; exact ⟨congrArg _ (a b), congrArg _ (a b)⟩
theorem ng_emb (h : Gts.Fm K J A) : ng A = Gts.ng A := by
  refine Gts.w_ind (R := fun A _ _ => ng A = Gts.ng A) (by gdd [fn_ng.app1, Gts.fn_ng.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _ s t _ _; simp
  · intro _ _ t X _ _ _; simp
  · intro _ _ A B _ _ a b; simp [a, b]
  · intro _ _ F _ a; simp [a]
  · intro _ _ F _ a; simp [a]
theorem sh_emb (h : Gts.Fm K J A) : sh A = Gts.sh A := by
  refine Gts.w_ind (R := fun A _ _ => sh A = Gts.sh A) (by gdd [fn_sh.app1, Gts.fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _ s t _ _; simp
  · intro _ _ t X _ _ _; simp
  · intro _ _ A B _ _ a b; rw [sh_An, Gts.sh_An, sh_Or, Gts.sh_Or, a, b]; exact ⟨rfl, rfl⟩
  · intro _ _ F _ a; rw [sh_Al, Gts.sh_Al, sh_Ex, Gts.sh_Ex, a]; exact ⟨rfl, rfl⟩
  · intro _ _ F _ a; simp [a]
theorem fm_emb (h : Gts.Fm K J A) : Fm K J A := by
  refine Gts.w_ind (R := fun A K J => Fm K J A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _ s t h h'; exact ⟨w_Eq.mpr ⟨tm_emb h, tm_emb h'⟩, w_Ne.mpr ⟨tm_emb h, tm_emb h'⟩⟩
  · intro K J t X h h' a
    have : St K J X := by
      rcases Gts.sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · exact sw_fX.mpr rfl
      · exact sw_bX.mpr l
      · exact sw_Cm.mpr ⟨by rw [sh_emb w]; exact s, a A rfl⟩
    exact ⟨w_El.mpr ⟨tm_emb h, this⟩, w_Nl.mpr ⟨tm_emb h, this⟩⟩
  · intro _ _ A B _ _ a b; exact ⟨w_An.mpr ⟨a, b⟩, w_Or.mpr ⟨a, b⟩⟩
  · intro _ _ F _ a; exact ⟨w_Al.mpr a, w_Ex.mpr a⟩
  · intro _ _ F _ a; exact ⟨w_As.mpr a, w_Es.mpr a⟩
theorem st_emb (h : Gts.St K J X) : St K J X := by
  rcases Gts.sw_cases h with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
  · exact sw_fX.mpr rfl
  · exact sw_bX.mpr l
  · exact sw_Cm.mpr ⟨by rw [sh_emb w]; exact s, fm_emb w⟩
theorem ocT_emb (h : Gtz.Tm K t) (a : 𝔐.N) : Oc a t ↔ Gts.Oc a t := by
  refine Gts.tm_ind (R := fun t _ => Oc a t ↔ Gts.Oc a t) (by gdd [sig_oc.ap2, Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; exact iff_of_false oc_cst Gts.oc_cst
  · intro b _; exact oc_fv.trans Gts.oc_fv.symm
  · intro i _ _; exact iff_of_false oc_bv Gts.oc_bv
  · intro t _ _ h; exact oc_Sc.trans (h.trans Gts.oc_Sc.symm)
  · intro s t _ _ _ h h'; exact ⟨oc_Ad.trans ((or_congr h h').trans Gts.oc_Ad.symm), oc_Mu.trans ((or_congr h h').trans Gts.oc_Mu.symm)⟩
theorem oc_emb (h : Gts.Fm K J A) (a : 𝔐.N) : Oc a A ↔ Gts.Oc a A := by
  refine Gts.w_ind (R := fun A _ _ => Oc a A ↔ Gts.Oc a A) (by gdd [sig_oc.ap2, Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _ s t h h'
    exact ⟨oc_Eq.trans ((or_congr (ocT_emb h a) (ocT_emb h' a)).trans Gts.oc_Eq.symm), oc_Ne.trans ((or_congr (ocT_emb h a) (ocT_emb h' a)).trans Gts.oc_Ne.symm)⟩
  · intro _ _ t X h h' ih
    have : Oc a X ↔ Gts.Oc a X := by
      rcases Gts.sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · exact oc_fX.trans Gts.oc_fX.symm
      · exact iff_of_false oc_bX Gts.oc_bX
      · exact oc_Cm.trans ((ih A rfl).trans Gts.oc_Cm.symm)
    exact ⟨oc_El.trans ((or_congr (ocT_emb h a) this).trans Gts.oc_El.symm), oc_Nl.trans ((or_congr (ocT_emb h a) this).trans Gts.oc_Nl.symm)⟩
  · intro _ _ A B _ _ h h'; exact ⟨oc_An.trans ((or_congr h h').trans Gts.oc_An.symm), oc_Or.trans ((or_congr h h').trans Gts.oc_Or.symm)⟩
  · intro _ _ F _ h; exact ⟨oc_Al.trans (h.trans Gts.oc_Al.symm), oc_Ex.trans (h.trans Gts.oc_Ex.symm)⟩
  · intro _ _ F _ h; exact ⟨oc_As.trans (h.trans Gts.oc_As.symm), oc_Es.trans (h.trans Gts.oc_Es.symm)⟩
end

/-- **A derivation of S is, as the same number, a derivation of S + TI with the same end sequent**, and its end sequent has only formulas of S. -/
theorem der_emb (V : 𝔐.N) {d : 𝔐.N} : Gts.Der d → Der V d ∧ need d = Gts.need d ∧ ∀ X, X < Gts.need d → Mem X (Gts.need d) → Gts.Fm 0 0 X := by
  refine strong1 (R := fun d => Gts.Der d → Der V d ∧ need d = Gts.need d ∧ ∀ X, X < Gts.need d → Mem X (Gts.need d) → Gts.Fm 0 0 X)
    (by gdd [Gts.sig_der.ap1, sig_der.ap2, fn_need.app1, Gts.fn_need.app1, sig_mem.ap2, (Gts.sig_w _).ap3]) (fun d ih h => ?_) d
  have ih {e : 𝔐.N} (l : e < d) (h : Gts.Der e) : Der V e ∧ need e = Gts.need e ∧ ∀ X, Mem X (Gts.need e) → Gts.Fm 0 0 X :=
    ⟨(ih e l h).1, (ih e l h).2.1, fun X m => (ih e l h).2.2 X (mem_lt m) m⟩
  suffices S : Der V d ∧ need d = Gts.need d ∧ ∀ X, Mem X (Gts.need d) → Gts.Fm 0 0 X from ⟨S.1, S.2.1, fun X _ => S.2.2 X⟩
  have l4 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : e < d := by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 {j a b c e f : 𝔐.N} {i : ℕ} (g : d = dn i a b c e f) : f < d := by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  rcases Gts.der_cases h with ⟨j, s, t, u, v, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨A, t, e, g⟩ | ⟨A, a, e, g⟩ | ⟨A, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ | ⟨s, t, X, g⟩ | ⟨A, t, e, g⟩ | ⟨A, t, e, g⟩ | ⟨F, T, e, g⟩ | ⟨F, a, e, g⟩
  · rw [g] at h ⊢
    have w := Gts.der_ax.mp h
    refine ⟨der_ax.mpr ⟨w.1, tm_emb w.2.1, tm_emb w.2.2.1, tm_emb w.2.2.2.1, tm_emb w.2.2.2.2⟩, by rw [need_ax, Gts.need_ax], fun X m => ?_⟩
    rw [Gts.need_ax] at m
    exact Gts.fm_emb (Gts.fm_axl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 m) 0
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
    refine ⟨der_ex.mpr ⟨fm_emb w1, tm_emb w2, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb (Gts.w_Ex.mp w1)]
    · rcases Gts.need_exi.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4⟩ := Gts.der_all.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    refine ⟨der_all.mpr ⟨fm_emb w1, a1, fun o => w3 ((oc_emb (Gts.w_Al.mp w1) _).mp o), fun X m n o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [a2] at m; rw [ins_emb (Gts.w_Al.mp w1)] at n
      exact w4 X m n ((oc_emb (a3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb (Gts.w_Al.mp w1)]
    · rcases Gts.need_all.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    have l' := l5 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Gts.der_ind.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    obtain ⟨b1, b2, b3⟩ := ih l' w4
    have fa : Gts.Fm 0 0 (Gts.ins false (fv a) 0 A) := Gts.fm_ins0 Gtz.tm_fv w1
    have ea : ng (ins false (fv a) 0 A) = Gts.ng (Gts.ins false (fv a) 0 A) := by rw [ins_emb w1, ng_emb fa]
    refine ⟨der_ind.mpr ⟨fm_emb w1, tm_emb w2, a1, b1, fun o => w5 ((oc_emb w1 _).mp o), fun X m n n' o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [b2] at m; rw [ea] at n; rw [ins_emb w1] at n'
      exact w6 X m n n' ((oc_emb (b3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]
      simp only [hd_dn, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, L_inj, a2, b2, ins_emb w1, ng_emb fa]; norm_num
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
    obtain ⟨w1, w2, w3⟩ := Gts.der_xs.mp h
    refine ⟨der_xs.mpr ⟨tm_emb w1, tm_emb w2, st_emb w3⟩, ?_, fun Y m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [xsl, Gts.xsl]
    · rcases Gts.need_xs.mp m with rfl | rfl | rfl
      exacts [Gts.w_Ne.mpr ⟨w1, w2⟩, Gts.w_Nl.mpr ⟨w1, w3⟩, Gts.w_El.mpr ⟨w2, w3⟩]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2⟩ := Gts.der_me.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w := (Gts.sw_Cm.mp (Gts.w_El.mp w1).2).2
    refine ⟨der_me.mpr ⟨fm_emb w1, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb w]
    · rcases Gts.need_me.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2⟩ := Gts.der_nm.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    have w := (Gts.sw_Cm.mp (Gts.w_Nl.mp w1).2).2
    have fa : Gts.Fm 0 0 (Gts.ins false t 0 A) := Gts.fm_ins0 (Gts.w_Nl.mp w1).1 (by rwa [_root_.zero_add] at w)
    refine ⟨der_nm.mpr ⟨fm_emb w1, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb w, ng_emb fa]
    · rcases Gts.need_nm.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3⟩ := Gts.der_es.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w3
    refine ⟨der_es.mpr ⟨fm_emb w1, st_emb w2, a1⟩, ?_, fun X m => ?_⟩
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb (Gts.w_Es.mp w1)]
    · rcases Gts.need_es.mp m with rfl | m
      exacts [w1, a3 X m.1]
  · have l := l4 (j := 0) g
    rw [g] at h ⊢
    obtain ⟨w1, w2, w3, w4⟩ := Gts.der_as.mp h
    obtain ⟨a1, a2, a3⟩ := ih l w2
    refine ⟨der_as.mpr ⟨fm_emb w1, a1, fun o => w3 ((oc_emb (Gts.w_As.mp w1) _).mp o), fun X m n o => ?_⟩, ?_, fun X m => ?_⟩
    · rw [a2] at m; rw [ins_emb (Gts.w_As.mp w1)] at n
      exact w4 X m n ((oc_emb (a3 X m) _).mp o)
    · rw [need_def (dn_ne _ _ _ _ _ _), Gts.need_def (dn_ne _ _ _ _ _ _), needT, Gts.needT]; simp [a2, ins_emb (Gts.w_As.mp w1)]
    · rcases Gts.need_as.mp m with rfl | m
      exacts [w1, a3 X m.1]
/-- **S + TI derives what S derives**, from each list V of axioms. -/
theorem dv_emb (V : 𝔐.N) {Γ : Set 𝔐.N} (h : Gts.Dv Γ) : DV V Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨a, b, -⟩ := der_emb V h
  exact ⟨d, a, fun X x => m X (b ▸ x)⟩
end LogicUnity.CrossRepo.WeakBase.Ram.Twice
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Twice.dv_emb
