exec(open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-separation/scratch/mk.py').read().split("if 'Sum' in sys.argv")[0])
r=com(rd('TibCRfn'))
i=r.index('/-- **The false parts of ∃x θ.** -/'); j=r.index('/-! ### The derivation -/')
nn=r[i:j]
def Q(a,b,n=1):
    global nn
    assert nn.count(a)==n,(a,nn.count(a)); nn=nn.replace(a,b)
Q("(Ne' (cst (chi y x)) (cst (0 + 1)))","(Ne' (cst (chi (y + 1) (x + 1))) (cst (0 + 1)))")
Q("ev_Ch (Fsp.ev_cst _ _) (Fsp.ev_cst _ _)","ev_Ch (ev_Sc (Fsp.ev_cst _ _)) (ev_Sc (Fsp.ev_cst _ _))")
Q("theorem ltF_eq : ltF = ltT.ex := by unfold ltF; rfl","/-- The bounded formula of Λ. -/\nnoncomputable def ltT : Fml Syn.Tm 3 0 := Gts.SepF.lam_shape.choose\ntheorem ltT_bdd : Bdd ltT := Gts.SepF.lam_shape.choose_spec.1\ntheorem ltF_eq : lam = ltT.ex := Gts.SepF.lam_shape.choose_spec.2")
Q("obtain ⟨⟨a, b⟩, l⟩ := (sat_ltF 𝔐 _ _).mp s","obtain ⟨a, b, l⟩ := (Gts.SepF.sat_lam 𝔐 _ _).mp s")
Q("have e : chi y x = 1 := chi_one.mpr ⟨a, b, l⟩","have e : chi (y + 1) (x + 1) = 1 := chi_one.mpr ⟨kn _, kn _, kLt_cod a b l⟩")
Q("(Sig0.and (Sig0.and (this.ap1 (.var 1)) (this.ap1 (.var 0))) (sig_clt.ap2 (.var 1) (.var 0)))","(Sig0.and (this.ap1 (.var 1)) (Sig0.and (this.ap1 (.var 0)) (sig_clt.ap2 (.var 1) (.var 0))))")
nn=nn.replace('sat_ltF','Gts.SepF.sat_lam').replace(' ltF',' lam')
head='''import LogicUnity.CrossRepo.RoadWeakBaseFinSepNd
import LogicUnity.CrossRepo.RoadWeakBaseSepFGPi

/-!
# WEAK BASE: by the finite form of Kruskal's theorem for terms over c, g, h, f, S with transfinite induction along ALL canonical codes derives no contradiction

* `need_fm`: the end sequents of F's system (`Gts.SepF.Der`) consist of formulas.
* **`dv_sep`**: what F's system derives, the calculus with the point above all codes derives with the additional formula ¬U, in every model of RCA₀. The witness is found by induction on the number of the derivation, for "there is a sequence of derivations" (Σ₁).
* `nn_cls`: the false parts of ¬U, as in `RoadWeakBaseTibCRfn`.
* **`sep_con`**: in every model of RCA₀ in which F₂ (`Ftm.Fin3 Uni.Fou`) holds, no derivation of F's system has the empty end sequent.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd nm)
open LogicUnity.CrossRepo.WeakBase.Fsp.Tib.Unp
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero one_le_pw pw_le pw_base)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF (lam)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The end sequents consist of formulas -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {V d : 𝔐.N}
/-- **The end sequents of F's system consist of formulas of S.** -/
theorem need_fm : Gts.SepF.Der d → ∀ X, Mem X (Gts.SepF.need d) → Gts.Fm 0 0 X := by
  suffices S : Gts.SepF.Der d → ∀ X, X < Gts.SepF.need d → Mem X (Gts.SepF.need d) → Gts.Fm 0 0 X from fun h X m => S h X (mem_lt m) m
  refine strong1 (R := fun d => Gts.SepF.Der d → ∀ X, X < Gts.SepF.need d → Mem X (Gts.SepF.need d) → Gts.Fm 0 0 X)
    (by gdd [Gts.SepF.sig_der.ap1, Gts.SepF.fn_need.app1, sig_mem.ap2, (Gts.sig_w _).ap3]) (fun d ih h X _ m => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.SepF.derT_zero (Gts.SepF.der_iff.mp h)
  have i4 (h : Gts.SepF.Der (q4 d)) (X : 𝔐.N) (m : Mem X (Gts.SepF.need (q4 d))) := ih _ (q4_lt d0) h X (mem_lt m) m
  have i5 (h : Gts.SepF.Der (q5 d)) (X : 𝔐.N) (m : Mem X (Gts.SepF.need (q5 d))) := ih _ (q5_lt d0) h X (mem_lt m) m
  rcases Gts.SepF.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · obtain ⟨w, hs, ht, hu, hv⟩ := Gts.SepF.der_ax.mp h
    rw [Gts.SepF.need_ax] at m
    rcases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axl] at m <;>
      first
      | (subst m; simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
      | (rcases m with rfl | rfl | rfl <;> simp [Gts.tt_tm, hs, ht, hu, hv])
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_or.mp h
    rcases Gts.SepF.need_or.mp m with rfl | m
    exacts [w2, i4 w3 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_and.mp h
    rcases Gts.SepF.need_and.mp m with rfl | m | m
    exacts [w1, i4 w2 X m.1, i5 w3 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_ex.mp h
    rcases Gts.SepF.need_exi.mp m with rfl | m
    exacts [w1, i4 w3 X m.1]
  · obtain ⟨w1, w2, -⟩ := Gts.SepF.der_all.mp h
    rcases Gts.SepF.need_all.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3, w4, -⟩ := Gts.SepF.der_ind.mp h
    rcases Gts.SepF.need_ind.mp m with rfl | m | m
    exacts [Gts.fm_ins0 w2 w1, i4 w3 X m.1, i5 w4 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_cut.mp h
    rcases Gts.SepF.need_cut.mp m with m | m
    exacts [i4 w2 X m.1, i5 w3 X m.1]
  · obtain ⟨hs, ht, hY⟩ := Gts.SepF.der_xs.mp h
    rcases Gts.SepF.need_xs.mp m with rfl | rfl | rfl
    exacts [Gts.w_Ne.mpr ⟨hs, ht⟩, Gts.w_Nl.mpr ⟨hs, hY⟩, Gts.w_El.mpr ⟨ht, hY⟩]
  · obtain ⟨w1, w2⟩ := Gts.SepF.der_me.mp h
    rcases Gts.SepF.need_me.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2⟩ := Gts.SepF.der_nm.mp h
    rcases Gts.SepF.need_nm.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_es.mp h
    rcases Gts.SepF.need_es.mp m with rfl | m
    exacts [w1, i4 w3 X m.1]
  · obtain ⟨w1, w2, -⟩ := Gts.SepF.der_as.mp h
    rcases Gts.SepF.need_as.mp m with rfl | m
    exacts [w1, i4 w2 X m.1]
  · obtain ⟨w1, w2, w3, -⟩ := Gts.SepF.der_ti.mp h
    rcases Gts.SepF.need_ti.mp m with rfl | m
    exacts [Gts.fm_ins0 w2 w1, i4 w3 X m.1]

/-! ### The embedding -/

/-- What is to be shown for d: a derivation with the end sequent of d and ¬U. -/
def Tr (d : 𝔐.N) : Prop := DV topV {X | X = NN ∨ Mem X (Gts.SepF.need d)}
/-- One step. -/
theorem tr_step (h : Gts.SepF.Der d) (ih : ∀ e, e < d → Gts.SepF.Der e → Tr e) : Tr d := by
  have d0 : d ≠ 0 := by rintro rfl; exact Gts.SepF.derT_zero (Gts.SepF.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have t0 {t : 𝔐.N} (h : Gtz.Tm 0 t) : Tm 0 t := tm_emb h
  have oc {e a X : 𝔐.N} (h : Gts.SepF.Der e) (m : Mem X (Gts.SepF.need e)) : Oc a X ↔ Gts.Oc a X := oc_emb (need_fm h X m) a
  unfold Tr at i4 i5 ⊢
  rcases Gts.SepF.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · obtain ⟨w, hs, ht, hu, hv⟩ := Gts.SepF.der_ax.mp h
    exact ⟨dAx j s t u v, der_ax.mpr ⟨w, t0 hs, t0 ht, t0 hu, t0 hv⟩, fun X m => .inr (by rw [Gts.SepF.need_ax]; rwa [need_ax] at m)⟩
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_or.mp h
    have k := i4 w3
    rcases w1 with rfl | rfl
    · refine (DV.orl (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ A}) (B := B) (k.mono fun X m => ?_) (fm_emb w2)).mono fun X m => ?_
      · by_cases q : X = A
        exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
      · rcases m with e | e | m
        exacts [.inr (Gts.SepF.need_or.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_or.mpr (.inr (by rw [if_pos rfl]; exact m)))]
    · refine (DV.orr (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ B}) (A := A) (k.mono fun X m => ?_) (fm_emb w2)).mono fun X m => ?_
      · by_cases q : X = B
        exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
      · rcases m with e | e | m
        exacts [.inr (Gts.SepF.need_or.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_or.mpr (.inr (by rw [if_neg one_ne]; exact m)))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_and.mp h
    refine (DV.and (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ A ∨ Mem X (Gts.SepF.need f) ∧ X ≠ B}) ((i4 w2).mono fun X m => ?_) ((i5 w3).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · by_cases q : X = A
      exacts [.inl q, .inr (m.imp id fun m => .inl ⟨m, q⟩)]
    · by_cases q : X = B
      exacts [.inl q, .inr (m.imp id fun m => .inr ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_and.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_and.mpr (.inr m))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_ex.mp h
    refine (DV.exi (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ins false t 0 A}) (t := t) ((i4 w3).mono fun X m => ?_) (fm_emb w1) (t0 w2)).mono fun X m => ?_
    · rw [ins_emb false (Gts.w_Ex.mp w1)]
      by_cases q : X = Gts.ins false t 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_exi.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_exi.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4⟩ := Gts.SepF.der_all.mp h
    have w := Gts.w_Al.mp w1
    refine (DV.all (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ins false (fv a) 0 A}) (a := a) ((i4 w2).mono fun X m => ?_) (fm_emb w1) (fun o => w3 ((oc_emb w _).mp o)) ?_).mono fun X m => ?_
    · rw [ins_emb false w]
      by_cases q : X = Gts.ins false (fv a) 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rintro X (rfl | ⟨m, q⟩)
      exacts [oc_NN _, fun o => w4 X m q ((oc w2 m).mp o)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_all.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_all.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Gts.SepF.der_ind.mp h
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
      · exact .inr (Gts.SepF.need_ind.mpr (.inl e))
      · exact (mx X m).imp id fun m => Gts.SepF.need_ind.mpr (.inr (.inl ⟨m, q⟩))
      · exact (my X m).imp id fun m => Gts.SepF.need_ind.mpr (.inr (.inr ⟨m, q⟩))
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_cut.mp h
    refine DV.cut (C := C) ((i4 w2).mono fun X m => ?_) ((i5 w3).mono fun X m => ?_) (fm_emb w1)
    · by_cases q : X = C
      exacts [.inl q, .inr (m.imp id fun m => Gts.SepF.need_cut.mpr (.inl ⟨m, q⟩))]
    · rw [ng_emb w1]
      by_cases q : X = Gts.ng C
      exacts [.inl q, .inr (m.imp id fun m => Gts.SepF.need_cut.mpr (.inr ⟨m, q⟩))]
  · obtain ⟨hs, ht, hY⟩ := Gts.SepF.der_xs.mp h
    exact (DV.xs (t0 hs) (t0 ht) (st_emb hY fun A e => by subst e; exact fm_emb (Gts.sw_Cm.mp hY).2)).mono fun X m => .inr (Gts.SepF.need_xs.mpr m)
  · obtain ⟨w1, w2⟩ := Gts.SepF.der_me.mp h
    have w := (Gts.sw_Cm.mp (Gts.w_El.mp w1).2).2
    refine (DV.me (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ins false t 0 A}) ((i4 w2).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · rw [ins_emb false w]
      by_cases q : X = Gts.ins false t 0 A
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_me.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_me.mpr (.inr m))]
  · obtain ⟨w1, w2⟩ := Gts.SepF.der_nm.mp h
    have w0 := Gts.w_Nl.mp w1
    have w := (Gts.sw_Cm.mp w0.2).2
    have w' : Gts.Fm 0 0 (Gts.ins false t 0 A) := Gts.fm_ins0 w0.1 (by rwa [_root_.zero_add] at w)
    refine (DV.nm (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ng (Gts.ins false t 0 A)}) ((i4 w2).mono fun X m => ?_) (fm_emb w1)).mono fun X m => ?_
    · rw [ins_emb false w, ng_emb w']
      by_cases q : X = Gts.ng (Gts.ins false t 0 A)
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_nm.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_nm.mpr (.inr m))]
  · obtain ⟨w1, w2, w3⟩ := Gts.SepF.der_es.mp h
    refine (DV.exs (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ins true T 0 F}) (T := T) ((i4 w3).mono fun X m => ?_) (fm_emb w1) (st_emb w2 fun A e => by subst e; exact fm_emb (Gts.sw_Cm.mp w2).2)).mono fun X m => ?_
    · rw [ins_emb true (Gts.w_Es.mp w1)]
      by_cases q : X = Gts.ins true T 0 F
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_es.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_es.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4⟩ := Gts.SepF.der_as.mp h
    have w := Gts.w_As.mp w1
    refine (DV.als (Γ := {X | X = NN ∨ Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ins true (fX a) 0 F}) (a := a) ((i4 w2).mono fun X m => ?_) (fm_emb w1) (fun o => w3 ((oc_emb w _).mp o)) ?_).mono fun X m => ?_
    · rw [ins_emb true w]
      by_cases q : X = Gts.ins true (fX a) 0 F
      exacts [.inl q, .inr (m.imp id fun m => ⟨m, q⟩)]
    · rintro X (rfl | ⟨m, q⟩)
      exacts [oc_NX _, fun o => w4 X m q ((oc w2 m).mp o)]
    · rcases m with e | e | m
      exacts [.inr (Gts.SepF.need_as.mpr (.inl e)), .inl e, .inr (Gts.SepF.need_as.mpr (.inr m))]
  · obtain ⟨w1, w2, w3, w4, w5⟩ := Gts.SepF.der_ti.mp h
    have eh : ng (Hy A (fv a)) = Gts.ng (Gts.SepF.hyp A (fv a)) := by
      rw [← hyp_Hy Gtz.tm_fv]
      refine ng_emb (K := 0) (J := 0) ?_
      rw [Gts.SepF.hyp_eq]
      exact Gts.w_Al.mpr (Gts.w_Or.mpr (by rw [_root_.zero_add]; exact ⟨(Gts.w_ng _ _ _ (fm_lc Gtz.tm_fv)).1, w1⟩))
    refine (ti_all (Γ := insert NN {X | Mem X (Gts.SepF.need e) ∧ X ≠ Gts.ng (Gts.SepF.hyp A (fv a)) ∧ X ≠ Gts.ins false (fv a) 0 A}) (Bd.ins ⟨Gts.SepF.need e, fun X m => (mem_lt m.1).le⟩ NN) (fm_emb w1) (cd_tm (t0 w2))
      (fun o => w4 ((oc_emb w1 _).mp o)) (fun X m o => by rcases m with rfl | m; exacts [oc_NN _ o, w5 X m.1 m.2.1 m.2.2 ((oc w3 m.1).mp o)]) ?_).mono fun X m => ?_
    · sorry
    · rw [ins_emb false w1] at m
      rcases m with e | e | e | m
      exacts [.inr (Gts.SepF.need_ti.mpr (.inl e)), .inl e, .inl e, .inr (Gts.SepF.need_ti.mpr (.inr m))]
/-- **What F's system derives is derivable in the calculus with the point above all codes, with the additional formula ¬U.** -/
theorem dv_sep (h : Gts.SepF.Der d) : Tr d := by
  have key : ∀ n : 𝔐.N, ∃ s : 𝔐.N, ∀ e, e < n → Gts.SepF.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepF.need e) := by
    refine RCA0.induction (fun n => ∃ s : 𝔐.N, ∀ e, e < n → Gts.SepF.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepF.need e))
      (Sig1.mk (R := fun v s => ∀ e, e < v 0 → Gts.SepF.Der e → Der topV (ent s e) ∧ ∀ X, X < need (ent s e) → Mem X (need (ent s e)) → X = NN ∨ Mem X (Gts.SepF.need e))
        (by gdd [sig_der.ap2, Gts.SepF.sig_der.ap1, sig_mem.ap2, fn_need.app1, Gts.SepF.fn_need.app1])) ⟨0, fun e l => absurd l _root_.not_lt_zero⟩ ?_
    rintro n ⟨s, hs⟩
    have S : ∃ w : 𝔐.N, Gts.SepF.Der n → Der topV w ∧ ∀ X, Mem X (need w) → X = NN ∨ Mem X (Gts.SepF.need n) := by
      by_cases q : Gts.SepF.Der n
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
'''
tail='''
/-- **By F₂, S with transfinite induction along all canonical codes derives no contradiction**, in every model of RCA₀. -/
theorem sep_con {𝔐 : Model.{0}} [RCA0 𝔐] (f : Fin3 (𝔐 := 𝔐) Fou) : ¬ ∃ d : 𝔐.N, Gts.SepF.Der d ∧ Gts.SepF.need d = 0 := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨B, W, s, c, n⟩ := nn_cls (𝔐 := 𝔐)
  obtain ⟨e, he, m⟩ := dv_sep hd
  refine no_safe f (p := 1 + 1) ⟨c _ le_rfl, s⟩ val_top ⟨e, he, fun Y y => ?_⟩
  rcases m Y y with rfl | y
  · exact n
  · rw [h0] at y; exact absurd y mem_nil
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib
'''
s=head+nn+tail
s=s.replace('''    · sorry
''','''    · refine (i4 w3).mono fun X m => ?_
      rw [eh, ins_emb false w1]
      by_cases q : X = Gts.ng (Gts.SepF.hyp A (fv a))
      · exact .inl q
      by_cases q' : X = Gts.ins false (fv a) 0 A
      · exact .inr (.inl q')
      · exact .inr (.inr (m.imp id fun m => ⟨m, q, q'⟩))
''')
wr('Up',s)
