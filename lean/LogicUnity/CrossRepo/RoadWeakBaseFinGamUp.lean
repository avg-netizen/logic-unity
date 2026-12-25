import LogicUnity.CrossRepo.RoadWeakBaseFinGamNd
import LogicUnity.CrossRepo.RoadWeakBaseSepKGPi

/-!
# WEAK BASE: by the finite form for descents in M_Γ, S with transfinite induction along the system M_ℓ derives no contradiction

Made by a script (`finite-tapes-strength/scratch/mk.py`) from the module `RoadWeakBaseFinTapUp`, with the same names, in the namespace `Ftg`. The heights are sums of atoms of M_Γ (`RoadWeakBaseFinGamSum`) instead of M_ℓ.
The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the member n of the system M_ℓ, the number 0 for a point above all of M_ℓ. So transfinite induction up to 0 is induction along M_ℓ.
* **`dv_sep`**: what the system `Gts.SepK.Der` derives, this calculus derives with the additional formula ¬U. `nn_cls`: the false parts of ¬U.
* **`sep_con`**: in every model of RCA₀ in which `Smg` holds, no derivation of `Gts.SepK` has the empty end sequent.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftg.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd nm)
open LogicUnity.CrossRepo.WeakBase.Ftg.Tib.Unp
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero one_le_pw pw_le pw_base)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou)
open LogicUnity.CrossRepo.WeakBase.Gts.SepK (lam)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The end sequents consist of formulas -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {V d : 𝔐.N}
/-- **The end sequents of the system `Gts.SepK` consist of formulas of S.** -/
theorem need_fm : Gts.SepK.Der d → ∀ X, Mem X (Gts.SepK.need d) → Gts.Fm 0 0 X := by
  suffices S : Gts.SepK.Der d → ∀ X, X < Gts.SepK.need d → Mem X (Gts.SepK.need d) → Gts.Fm 0 0 X from fun h X m => S h X (mem_lt m) m
  refine strong1 (R := fun d => Gts.SepK.Der d → ∀ X, X < Gts.SepK.need d → Mem X (Gts.SepK.need d) → Gts.Fm 0 0 X)
    (by gdd [Gts.SepK.sig_der.ap1, Gts.SepK.fn_need.app1, sig_mem.ap2, (Gts.sig_w _).ap3]) (fun d ih h X _ m => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.SepK.derT_zero (Gts.SepK.der_iff.mp h)
  have i4 (h : Gts.SepK.Der (q4 d)) (X : 𝔐.N) (m : Mem X (Gts.SepK.need (q4 d))) := ih _ (q4_lt d0) h X (mem_lt m) m
  have i5 (h : Gts.SepK.Der (q5 d)) (X : 𝔐.N) (m : Mem X (Gts.SepK.need (q5 d))) := ih _ (q5_lt d0) h X (mem_lt m) m
  rcases Gts.SepK.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · obtain ⟨w, hs, ht, hu, hv⟩ := Gts.SepK.der_ax.mp h
    rw [Gts.SepK.need_ax] at m
    rcases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axl] at m <;>
      first
      | (subst m; simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_or.mp h
    rcases Gts.SepK.need_or.mp m with rfl | m
    exacts [w2, i4 w3 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_and.mp h
    rcases Gts.SepK.need_and.mp m with rfl | m | m
    exacts [w1, i4 w2 X m.1, i5 w3 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_ex.mp h
    rcases Gts.SepK.need_exi.mp m with rfl | m
    exacts [w1, i4 w3 X m.1]
  · obtain ⟨w1, w2, -⟩ := Gts.SepK.der_all.mp h
    rcases Gts.SepK.need_all.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3, w4, -⟩ := Gts.SepK.der_ind.mp h
    rcases Gts.SepK.need_ind.mp m with rfl | m | m
    exacts [Gts.fm_ins0 w2 w1, i4 w3 X m.1, i5 w4 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_cut.mp h
    rcases Gts.SepK.need_cut.mp m with m | m
    exacts [i4 w2 X m.1, i5 w3 X m.1]
  · obtain ⟨hs, ht, hY⟩ := Gts.SepK.der_xs.mp h
    rcases Gts.SepK.need_xs.mp m with rfl | rfl | rfl
    exacts [Gts.w_Ne.mpr ⟨hs, ht⟩, Gts.w_Nl.mpr ⟨hs, hY⟩, Gts.w_El.mpr ⟨ht, hY⟩]
  · obtain ⟨w1, w2⟩ := Gts.SepK.der_me.mp h
    rcases Gts.SepK.need_me.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2⟩ := Gts.SepK.der_nm.mp h
    rcases Gts.SepK.need_nm.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_es.mp h
    rcases Gts.SepK.need_es.mp m with rfl | m
    exacts [w1, i4 w3 X m.1]
  · obtain ⟨w1, w2, -⟩ := Gts.SepK.der_as.mp h
    rcases Gts.SepK.need_as.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3, -⟩ := Gts.SepK.der_ti.mp h
    rcases Gts.SepK.need_ti.mp m with rfl | m
    exacts [Gts.fm_ins0 w2 w1, i4 w3 X m.1]

/-! ### The embedding -/

/-- What is to be shown for d: a derivation with the end sequent of d and ¬U. -/
def Tr (d : 𝔐.N) : Prop := DV topV {X | X = NN ∨ Mem X (Gts.SepK.need d)}
/-- One step. -/
theorem tr_step (h : Gts.SepK.Der d) (ih : ∀ e, e < d → Gts.SepK.Der e → Tr e) : Tr d := by
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.SepK.derT_zero (Gts.SepK.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have t0 {t : 𝔐.N} (h : Gtz.Tm 0 t) : Tm 0 t := tm_emb h
  have oc {e a X : 𝔐.N} (h : Gts.SepK.Der e) (m : Mem X (Gts.SepK.need e)) : Oc a X ↔ Gts.Oc a X := oc_emb (need_fm h X m) a
  unfold Tr at i4 i5 ⊢
  rcases Gts.SepK.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · obtain ⟨w, hs, ht, hu, hv⟩ := Gts.SepK.der_ax.mp h
    exact ⟨dAx j s t u v, der_ax.mpr ⟨w, t0 hs, t0 ht, t0 hu, t0 hv⟩, fun X m => .inr (by rw [Gts.SepK.need_ax]; rwa [need_ax] at m)⟩
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_or.mp h
    have k := i4 w3
    rcases w1 with rfl | rfl
    · refine (DV.orl (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ A}) (B := B) (k.mono fun X m => ?_) (fm_emb w2)).mono fun X m => ?_
      · by_cases q : X = A
        exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
      · rcases m with e | e | m
        exacts [.inr (Gts.SepK.need_or.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_or.mpr (.inr (by rw [if_pos rfl]; exact m)))]
    · refine (DV.orr (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ B}) (A := A) (k.mono fun X m => ?_) (fm_emb w2)).mono fun X m => ?_
      · by_cases q : X = B
        exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
      · rcases m with e | e | m
        exacts [.inr (Gts.SepK.need_or.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_or.mpr (.inr (by rw [if_neg one_ne]; exact m)))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_and.mp h
    refine (DV.and (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ A ∨ Mem X (Gts.SepK.need f) ∧ X ≠ B}) ((i4 w2).mono fun X m => ?_) ((i5 w3).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · by_cases q : X = A
      exacts [.inl q, .inr (m.imp id fun m => .inl ⟨m, q⟩)]
    · by_cases q : X = B
      exacts [.inl q, .inr (m.imp id fun m => .inr ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_and.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_and.mpr (.inr m))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_ex.mp h
    refine (DV.exi (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ins false t 0 A}) (t := t) ((i4 w3).mono fun X m => ?_) (fm_emb w1) (t0 w2)).mono fun X m => ?_
    · rw [ins_emb false (Gts.w_Ex.mp w1)]
      by_cases q : X = Gts.ins false t 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_exi.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_exi.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4⟩ := Gts.SepK.der_all.mp h
    have w := Gts.w_Al.mp w1
    refine (DV.all (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ins false (fv a) 0 A}) (a := a) ((i4 w2).mono fun X m => ?_) (fm_emb w1) (fun o => w3 ((oc_emb w _).mp o)) ?_).mono fun X m => ?_
    · rw [ins_emb false w]
      by_cases q : X = Gts.ins false (fv a) 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rintro X (rfl | ⟨m, q⟩)
      exacts [oc_NN _, fun o => w4 X m q ((oc w2 m).mp o)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_all.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_all.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Gts.SepK.der_ind.mp h
    obtain ⟨x, hx, mx⟩ := i4 w3
    obtain ⟨y, hy, my⟩ := i5 w4
    have fa : Gts.Fm 0 0 (Gts.ins false (fv a) 0 A) := Gts.fm_ins0 Gtz.tm_fv w1
    have ea : ng (ins false (fv a) 0 A) = Gts.ng (Gts.ins false (fv a) 0 A) := by rw [ins_emb false w1, ng_emb fa]
    refine ⟨dInd A a t x y, der_ind.mpr ⟨fm_emb w1, t0 w2, hx, hy, fun o => w5 ((oc_emb w1 _).mp o), fun X m n n' o => ?_⟩, fun X m => ?_⟩
    · rw [ea] at n; rw [ins_emb false w1] at n'
      rcases my X m with rfl | m
      exacts [oc_NN _ o, w6 X m n n' ((oc w4 m).mp o)]
    · rw [need_ind, ea, ins_emb false w1, ins_emb false w1, ins_emb false w1] at m
      rcases m with e | ⟨m, q⟩ | ⟨m, q⟩
      · exact .inr (Gts.SepK.need_ind.mpr (.inl e))
      · exact (mx X m).imp id fun m => Gts.SepK.need_ind.mpr (.inr (.inl ⟨m, q⟩))
      · exact (my X m).imp id fun m => Gts.SepK.need_ind.mpr (.inr (.inr ⟨m, q⟩))
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_cut.mp h
    refine DV.cut (C := C) ((i4 w2).mono fun X m => ?_) ((i5 w3).mono fun X m => ?_) (fm_emb w1)
    · by_cases q : X = C
      exacts [.inl q, .inr (m.imp id fun m => Gts.SepK.need_cut.mpr (.inl ⟨m, q⟩))]
    · rw [ng_emb w1]
      by_cases q : X = Gts.ng C
      exacts [.inl q, .inr (m.imp id fun m => Gts.SepK.need_cut.mpr (.inr ⟨m, q⟩))]
  · obtain ⟨hs, ht, hY⟩ := Gts.SepK.der_xs.mp h
    exact (DV.xs (t0 hs) (t0 ht) (st_emb hY fun A e => by subst e; exact fm_emb (Gts.sw_Cm.mp hY).2)).mono fun X m => .inr (Gts.SepK.need_xs.mpr m)
  · obtain ⟨w1, w2⟩ := Gts.SepK.der_me.mp h
    have w := (Gts.sw_Cm.mp (Gts.w_El.mp w1).2).2
    refine (DV.me (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ins false t 0 A}) ((i4 w2).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · rw [ins_emb false w]
      by_cases q : X = Gts.ins false t 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_me.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_me.mpr (.inr m))]
  · obtain ⟨w1, w2⟩ := Gts.SepK.der_nm.mp h
    have w0 := Gts.w_Nl.mp w1
    have w := (Gts.sw_Cm.mp w0.2).2
    have w' : Gts.Fm 0 0 (Gts.ins false t 0 A) := Gts.fm_ins0 w0.1 (by rwa [_root_.zero_add] at w)
    refine (DV.nm (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ng (Gts.ins false t 0 A)}) ((i4 w2).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · rw [ins_emb false w, ng_emb w']
      by_cases q : X = Gts.ng (Gts.ins false t 0 A)
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_nm.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_nm.mpr (.inr m))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepK.der_es.mp h
    refine (DV.exs (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ins true T 0 F}) (T := T) ((i4 w3).mono fun X m => ?_) (fm_emb w1) (st_emb w2 fun A e => by subst e; exact fm_emb (Gts.sw_Cm.mp w2).2)).mono fun X m => ?_
    · rw [ins_emb true (Gts.w_Es.mp w1)]
      by_cases q : X = Gts.ins true T 0 F
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_es.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_es.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4⟩ := Gts.SepK.der_as.mp h
    have w := Gts.w_As.mp w1
    refine (DV.als (Γ := {X | X = NN ∨ Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ins true (fX a) 0 F}) (a := a) ((i4 w2).mono fun X m => ?_) (fm_emb w1) (fun o => w3 ((oc_emb w _).mp o)) ?_).mono fun X m => ?_
    · rw [ins_emb true w]
      by_cases q : X = Gts.ins true (fX a) 0 F
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rintro X (rfl | ⟨m, q⟩)
      exacts [oc_NX _, fun o => w4 X m q ((oc w2 m).mp o)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepK.need_as.mpr (.inl e)), .inl e, .inr (Gts.SepK.need_as.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4, w5⟩ := Gts.SepK.der_ti.mp h
    have eh : ng (Hy A (fv a)) = Gts.ng (Gts.SepK.hyp A (fv a)) := by
      rw [← hyp_Hy Gtz.tm_fv]
      refine ng_emb (K := 0) (J := 0) ?_
      rw [Gts.SepK.hyp_eq]
      exact Gts.w_Al.mpr (Gts.w_Or.mpr (by rw [_root_.zero_add]; exact ⟨(Gts.w_ng _ _ _ (fm_lc Gtz.tm_fv)).1, w1⟩))
    refine (ti_all (Γ := insert NN {X | Mem X (Gts.SepK.need e) ∧ X ≠ Gts.ng (Gts.SepK.hyp A (fv a)) ∧ X ≠ Gts.ins false (fv a) 0 A}) (Bd.ins ⟨Gts.SepK.need e, fun X m => (mem_lt m.1).le⟩ NN) (fm_emb w1) (cd_tm (t0 w2))
      (fun o => w4 ((oc_emb w1 _).mp o)) (fun X m o => by rcases m with rfl | m; exacts [oc_NN _ o, w5 X m.1 m.2.1 m.2.2 ((oc w3 m.1).mp o)]) ?_).mono fun X m => ?_
    · refine (i4 w3).mono fun X m => ?_
      rw [eh, ins_emb false w1]
      by_cases q : X = Gts.ng (Gts.SepK.hyp A (fv a))
      · exact .inl q
      by_cases q' : X = Gts.ins false (fv a) 0 A
      · exact .inr (.inl q')
      · exact .inr (.inr (m.imp id fun m => ⟨m, q, q'⟩))
    · rw [ins_emb false w1] at m
      rcases m with e | e | e | m
      exacts [.inr (Gts.SepK.need_ti.mpr (.inl e)), .inl e, .inl e, .inr (Gts.SepK.need_ti.mpr (.inr m))]
/-- **What the system `Gts.SepK` derives is derivable in the calculus with the point above M, with the additional formula ¬U.** -/
theorem dv_sep (h : Gts.SepK.Der d) : Tr d := by
  have key : ∀ n : 𝔐.N, ∃ s : 𝔐.N, ∀ e, e < n → Gts.SepK.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepK.need e) := by
    refine RCA0.induction (fun n => ∃ s : 𝔐.N, ∀ e, e < n → Gts.SepK.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepK.need e))
      (Sig1.mk (R := fun v s => ∀ e, e < v 0 → Gts.SepK.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepK.need e))
        (by gdd [sig_der.ap2, Gts.SepK.sig_der.ap1, sig_mem.ap2, fn_need.app1, Gts.SepK.fn_need.app1])) ⟨0, fun e l => absurd l _root_.not_lt_zero⟩ ?_
    rintro n ⟨s, hs⟩
    have S : ∃ w : 𝔐.N, Gts.SepK.Der n → Der topV w ∧ ∀ X, Mem X (need w) → X = NN ∨ Mem X (Gts.SepK.need n) := by
      by_cases q : Gts.SepK.Der n
      · obtain ⟨w, hw, m⟩ := tr_step q fun e l he => ⟨ent s e, (hs e l he).1, fun X x => (hs e l he).2 X (mem_lt x) x⟩
        exact ⟨w, fun _ => ⟨hw, m⟩⟩
      · exact ⟨0, fun h => absurd h q⟩
    obtain ⟨w, hw⟩ := S
    classical
    obtain ⟨-, -, val⟩ := mkS_spec (𝔐 := 𝔐) (g := fun i => if i = n then w else ent s i) (by gdd) (n + 1)
    refine ⟨mkS (n + 1) fun i => if i = n then w else ent s i, fun e l he => ?_⟩
    rw [val e l]
    split_ifs with q
    · subst q; exact ⟨(hw he).1, fun X _ x => (hw he).2 X x⟩
    · exact hs e (((lt_succ_le _ _).mp l).lt_of_ne q) he
  obtain ⟨s, hs⟩ := key (d + 1)
  exact ⟨_, (hs d (lt_succ_self d) h).1, fun X x => (hs d (lt_succ_self d) h).2 X (mem_lt x) x⟩
end

/-! ### ¬U is false -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {C : Fin k → 𝔐.N} {V : Fin k → 𝔐.sets}
/-- **The false parts of ∃x θ.** -/
theorem Cls.exf {θ : Fml Syn.Tm (n+1) k} {B : 𝔐.N} {Q : 𝔐.N → (Fin (n+1) → 𝔐.N) → 𝔐.N → Prop} (q : Fam C V θ B Q) (HC : ∀ i, CdX (C i)) {p : 𝔐.N} (p2 : 1 + 1 ≤ p) {v : Fin n → 𝔐.N} (hp : ∀ i, v i ≤ p) :
    Cls p (B + B) fun S X => (X = E C v θ.ex ∧ ¬ Syn.Sat θ.ex v V) ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X := by
  have ee : E C v θ.ex = Ex' (Ftg.ev 0 (gn C (fun i => cst (v i)) θ)) := E_ex C v θ
  refine (Cls.ex (W := fun x S X => Q S (cns x v) X) p2 fun x => q.cls (p + x) (cns x v) (p2.trans le_self_add) fun i => Fin.cases le_add_self (fun i => (hp i).trans le_self_add) i).add p2 ?_ ?_ ?_
  · rintro X ⟨rfl, -⟩; rw [ee]; exact cj_ntru (.inr dj_Ex)
  · rintro P ⟨rfl, -⟩ c; rw [ee] at c; exact absurd dj_Ex (cj_dj c)
  · rintro P ⟨rfl, H⟩ c m
    exact ⟨m, le_rfl, q.own _ _ _ (.inl ⟨by rw [ee, sub_Ex, part _ _ _ _ HC], fun h => H (sat_ex.mpr ⟨m, h⟩)⟩)⟩
/-- A bounded ∃. -/
theorem sig_exle {m : ℕ} {R : (Fin m → 𝔐.N) → 𝔐.N → Prop} {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) (h : Sig0 𝔐 fun w : Fin (m+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun w => ∃ x, x ≤ F w ∧ R w x :=
  (Fn.exF (F := fun w => F w + 1) (.add hF (.const 1)) (R := R) h).of_iff fun w => exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm
/-- A false inequation of a constant with itself. -/
def Lne (X : 𝔐.N) : Prop := X = Ne' (cst (p1 (p1 X))) (cst (p1 (p1 X)))
theorem lne (a : 𝔐.N) : Lne (Ne' (cst a) (cst a) : 𝔐.N) := by simp [Lne]
theorem lne_cls (p B : 𝔐.N) : Cls p B fun _ X => Lne X := lit_cls fun X h => ⟨_, _, .inr ⟨h, rfl⟩⟩
theorem ev_N0 (x y : 𝔐.N) : Sub (Ftg.ev 0 NN) x = Ftg.ev 0 (N1 (cst x)) ∧ Sub (Sub (Ftg.ev 0 NN) x) y = Ftg.ev 0 (N2 (cst y) (cst x)) := by
  have kx : Cd (cst x : 𝔐.N) := cd_tm tm_cst
  have a : Sub (Ftg.ev 0 NN) x = Ftg.ev 0 (N1 (cst x)) := by rw [NN, ev_Ex, sub_Ex, ← Ftg.ev_ins (Ftg.ev_cst _ x), ins_N0 kx]
  refine ⟨a, ?_⟩
  rw [a, N1, ev_Ex, sub_Ex, ← Ftg.ev_ins (Ftg.ev_cst _ y), ins_N1 kx]
theorem ev_N2 (x y : 𝔐.N) : Ftg.ev 0 (N2 (cst y) (cst x)) = An (E nil (cns y (cns x nil)) lam) (Ne' (cst (chi (y + 1) (x + 1))) (cst (0 + 1))) := by
  rw [N2, ev_An, ev_Ne, ev_Ch (ev_Sc (Ftg.ev_cst _ _)) (ev_Sc (Ftg.ev_cst _ _)), ev_Sc (Ftg.ev_cst _ _)]
  congr 1
  exact ev_gC (fun i => by refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i <;> exact Ftg.ev_cst _ _) lam
/-- The bounded formula of Λ. -/
noncomputable def ltT : Fml Syn.Tm 3 0 := Gts.SepK.lam_shape.choose
theorem ltT_bdd : Bdd ltT := Gts.SepK.lam_shape.choose_spec.1
theorem lam_eq : lam = ltT.ex := Gts.SepK.lam_shape.choose_spec.2
theorem sig_lne {m : ℕ} {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) : Sig0 𝔐 fun w => Lne (F w) := by unfold Lne; gdd
/-- **The false parts of ¬U.** -/
theorem nn_cls : ∃ (B : 𝔐.N) (W : 𝔐.N → 𝔐.N → Prop), Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => W (v 0) (v 1)) ∧ (∀ p, 1 + 1 ≤ p → Cls p B W) ∧ W 0 (Ftg.ev 0 NN) := by
  obtain ⟨B, Q, q⟩ := fam ltT_bdd (fun i => i.elim0) (C := (nil : Fin 0 → 𝔐.N)) (V := nil)
  let F (x y S X : 𝔐.N) : Prop := (X = E nil (cns y (cns x nil)) ltT.ex ∧ ¬ Syn.Sat ltT.ex (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets)) ∨ ∃ z, z ≤ S ∧ Q S (cns z (cns y (cns x nil))) X
  let G (x y S X : 𝔐.N) : Prop := X = Sub (Sub (Ftg.ev 0 NN) x) y ∨ (F x y S X ∨ Lne X)
  let H (x S X : 𝔐.N) : Prop := X = Sub (Ftg.ev 0 NN) x ∨ ∃ y, y ≤ S ∧ G x y S X
  refine ⟨B + B + (B + B) + (B + B + (B + B)), fun S X => X = Ftg.ev 0 NN ∨ ∃ x, x ≤ S ∧ H x S X, ?_, fun p p2 => ?_, .inl rfl⟩
  · have sQ : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => Q (v 3) (cns (v 0) (cns (v 2) (cns (v 1) nil))) (v 4) :=
      (q.app (σ := Fin.cons (fun w : Fin 5 → 𝔐.N => w 0) (Fin.cons (fun w => w 2) (Fin.cons (fun w => w 1) nil))) (fun i => Fin.cases (.var 0) (fun i => Fin.cases (.var 2) (fun i => Fin.cases (.var 1) (fun i => i.elim0) i) i) i) (.var 3) (.var 4)).of_iff fun w =>
        iff_of_eq (congrArg (fun u => Q (w 3) u (w 4)) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i))
    have sE : Fn fun v : Fin 4 → 𝔐.N => E nil (cns (v 1) (cns (v 0) nil)) ltT.ex := by
      have := (fn_E (𝔐 := 𝔐) (nil : Fin 0 → 𝔐.N) ltT.ex).comp (σ := Fin.cons (fun w : Fin 4 → 𝔐.N => w 1) (Fin.cons (fun w => w 0) nil)) (fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun i => i.elim0) i) i)
      refine cast (congrArg Fn (funext fun w => congrArg (fun u => E nil u ltT.ex) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i))) this
    have sF : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => F (v 0) (v 1) (v 2) (v 3) := by
      refine Sig0.or (Sig0.and (Fn.eqF (.var 3) sE) ?_) (sig_exle (R := fun w z => Q (w 2) (cns z (cns (w 1) (cns (w 0) nil))) (w 3)) (.var 2) sQ)
      refine (Sig0.not (Gts.SepK.sig_Lam.ap2 (.var 1) (.var 0))).of_iff fun w => not_congr ?_
      rw [← lam_eq, Gts.SepK.sat_lam]; rfl
    have sN : Fn fun v : Fin 3 → 𝔐.N => Sub (Ftg.ev 0 NN) (v 0) := fn_Sub.app2 (.const _) (.var 0)
    have sH : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => H (v 0) (v 1) (v 2) := by
      refine Sig0.or (Fn.eqF (.var 2) sN) (sig_exle (R := fun w y => G (w 0) y (w 1) (w 2)) (.var 1) ?_)
      refine Sig0.or (Fn.eqF (.var 3) (fn_Sub.app2 (fn_Sub.app2 (.const _) (.var 1)) (.var 0))) (Sig0.or ?_ (sig_lne (.var 3)))
      exact sF.fn (σ := ![fun w : Fin 4 → 𝔐.N => w 1, fun w => w 0, fun w => w 2, fun w => w 3]) (by intro i; fin_cases i; exacts [.var 1, .var 0, .var 2, .var 3])
    refine Sig0.or (Fn.eqF (.var 1) (.const _)) (sig_exle (R := fun w x => H x (w 0) (w 1)) (.var 0) ?_)
    exact sH.fn (σ := ![fun w : Fin 3 → 𝔐.N => w 0, fun w => w 1, fun w => w 2]) (by intro i; fin_cases i; exacts [.var 0, .var 1, .var 2])
  · have c1 (x y : 𝔐.N) : Cls (p + x + y) (B + B) (G x y) := by
      have p2' : 1 + 1 ≤ p + x + y := (p2.trans le_self_add).trans le_self_add
      refine ((Cls.exf q x0 p2' (v := cns y (cns x nil)) fun i => ?_).or (lne_cls _ _)).add p2' ?_ ?_ ?_
      · exact Fin.cases le_add_self (fun i => Fin.cases (le_add_self.trans le_self_add) (fun i => i.elim0) i) i
      · rintro X rfl; rw [(ev_N0 x y).2, ev_N2]; exact cj_ntru (.inl cj_An)
      · rintro P rfl -
        rw [(ev_N0 x y).2, ev_N2]
        by_cases s : Syn.Sat lam (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets)
        · refine ⟨1, one_le_pw ((le_trans le_self_add p2' : (1 : 𝔐.N) ≤ _)) _, .inr ?_⟩
          obtain ⟨a, b, l⟩ := (Gts.SepK.sat_lam 𝔐 _ _).mp s
          have e : chi (y + 1) (x + 1) = 1 := chi_one.mpr ⟨kn _, kn _, kLt_cod a b l⟩
          rw [sub_An, if_neg one_ne, e, _root_.zero_add]; exact lne 1
        · refine ⟨0, _root_.zero_le, .inl (.inl ⟨by rw [sub_An, if_pos rfl, lam_eq], by rwa [← lam_eq]⟩)⟩
      · rintro P rfl c; rw [(ev_N0 x y).2, ev_N2] at c; exact absurd c (cj_dj cj_An)
    have c2 (x : 𝔐.N) : Cls (p + x) (B + B + (B + B)) (H x) := by
      have p2' : 1 + 1 ≤ p + x := p2.trans le_self_add
      refine (Cls.ex (W := G x) p2' (c1 x)).add p2' ?_ ?_ ?_
      · rintro X rfl; rw [(ev_N0 x 0).1, N1, ev_Ex]; exact cj_ntru (.inr dj_Ex)
      · rintro P rfl c; rw [(ev_N0 x 0).1, N1, ev_Ex] at c; exact absurd dj_Ex (cj_dj c)
      · rintro P rfl - m; exact ⟨m, le_rfl, .inl rfl⟩
    refine (Cls.ex (W := H) p2 c2).add p2 ?_ ?_ ?_
    · rintro X rfl; rw [NN, ev_Ex]; exact cj_ntru (.inr dj_Ex)
    · rintro P rfl c; rw [NN, ev_Ex] at c; exact absurd dj_Ex (cj_dj c)
    · rintro P rfl - m; exact ⟨m, le_rfl, .inl rfl⟩
end


/-- **By the finite form for descents in M_Γ, S with transfinite induction along M_ℓ derives no contradiction**, in every model of RCA₀. -/
theorem sep_con {𝔐 : Model.{0}} [RCA0 𝔐] (f : Smg 𝔐) : ¬ ∃ d : 𝔐.N, Gts.SepK.Der d ∧ Gts.SepK.need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨B, W, s, c, n⟩ := nn_cls (𝔐 := 𝔐)
  obtain ⟨e, he, m⟩ := dv_sep hd
  refine no_safe f (p := 1 + 1) ⟨c _ le_rfl, s⟩ val_top ⟨e, he, fun Y y => ?_⟩
  rcases m Y y with rfl | y
  · exact n
  · rw [h0] at y; exact absurd y mem_nil
end LogicUnity.CrossRepo.WeakBase.Ftg.Tib
