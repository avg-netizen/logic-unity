import LogicUnity.CrossRepo.RoadWeakBaseTibCVal
import LogicUnity.CrossRepo.RoadWeakBaseExactMain

/-!
# WEAK BASE: "no sequence of codes below c descends" in the system S + TI along canonical codes

* `ltF`: "x and y are canonical codes, and x is smaller than y", as a formula ∃z θ, θ bounded. `NN`: the code of ∃x ∃y (`ltF`(y, x) ∧ ¬ y ≺ x), where y ≺ x is the equation χ(y, x) = 1 of the coded system. It is the negation of **U: ∀x ∀y (`ltF`(y, x) → χ(y, x) = 1)**.
  **Why U**: the coded system has no axioms that connect its function symbol χ with the order that is written as a formula. U is a true sentence ∀x∀y∀z θ' with θ' bounded; its negation stays in the end sequents and is false.
* `psiT`: "transfinite induction for sets along `ltF` below c implies `Nd c`". **`psiT_prv`**: ACA₀ derives it for all c.
* **`ti_at`**: transfinite induction for sets along `ltF` below c, for each canonical code c, from the rule TI of the coded system. **`nd_at`**: so the system derives {`Nd c`, ¬U, ¬(numeral of c = constant c)}, for every canonical code c of every model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Rac.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd nm)
open LogicUnity.CrossRepo.WeakBase.Rac.Tib.Unp
open LogicUnity.CrossRepo.WeakBase.Exact (ndF at1 Nd sat_ndF)
open LogicUnity.CrossRepo.WeakBase.Fnf (Sg)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The formulas -/

noncomputable section
/-- x and y are canonical codes, x smaller than y. -/
def pLc : LogicUnity.CrossRepo.WeakBase.Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => (Cod (v 0 : 𝔐.N) ∧ Cod (v 1)) ∧ cLt (v 0 : 𝔐.N) (v 1) :=
  .and (.and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 0)) (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 1))) Feq.Dec.pcLt
/-- The bounded formula. -/
def ltT : Fml Syn.Tm 3 0 := pLc.pos.θ
theorem ltT_bdd : Bdd ltT := pLc.pos.b
def ltF : Fml Syn.Tm 2 0 := ltT.ex
theorem sat_ltF (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Syn.Sat ltF v V ↔ (Cod (v 0) ∧ Cod (v 1)) ∧ cLt (v 0) (v 1) := sat_ex.trans (pLc.pos.sat 𝔐 v V).symm
attribute [irreducible] ltF
/-- s before t. -/
def lf {n k : ℕ} (s t : Syn.Tm n) : Fml Syn.Tm n k := ltF.sub (cns s (cns t nil)) nil
theorem sat_lf {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} (s t : Syn.Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Syn.Sat (lf s t) v V ↔ (Cod (s.val v) ∧ Cod (t.val v)) ∧ cLt (s.val v) (t.val v) := by
  rw [lf, sat_sub, sat_ltF]; rfl
/-- y ∈ Y for all y before x. -/
def bel {n : ℕ} : Fml Syn.Tm (n+1) 1 := .all (lf (.var 0) (.var 1) ⟹ .mem (.var 0) 0)
def inY {n : ℕ} : Fml Syn.Tm (n+1) 1 := .mem (.var 0) 0
/-- Y is progressive. -/
def prY {n : ℕ} : Fml Syn.Tm n 1 := .all (bel ⟹ inY)
/-- **Transfinite induction for sets below c.** -/
def tiS : Fml Syn.Tm 1 0 := .allS (prY ⟹ bel)
/-- c is a canonical code. -/
def cdF : Fml Syn.Tm 1 0 := Feq.Dec.pCod.pos.θ.ex
theorem sat_cdF (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 1 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Syn.Sat cdF v V ↔ Cod (v 0) := sat_ex.trans (Feq.Dec.pCod.pos.sat 𝔐 v V).symm
def psiT : Fml Syn.Tm 1 0 := cdF ⟹ (tiS ⟹ ndF)

/-- **ACA₀ derives: transfinite induction for sets below c gives that no sequence of codes below c descends.** -/
theorem psiT_prv : Prv ACA psiT.all := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  refine sat_all.mpr fun c => sat_imp.mpr fun cc => sat_imp.mpr fun h => (sat_ndF 𝔐 _ _).mpr fun F f hf => ?_
  by_contra bad
  push Not at bad
  have S0 : {x | ∃ i, f.val i = x} ∈ 𝔐.sets := A (fun x => ∃ i, f.val i = x) (Sig1.mk (R := fun v i => f.val i = v 0) (by gdd [(Kpi.fun_fn f).app1]))
  have S1 : {x | ¬ ∃ i, f.val i = x} ∈ 𝔐.sets := set0 (P := fun x => ¬ x ∈ {x | ∃ i, f.val i = x}) (Sig0.not (Sig0.mem S0 (.var 0)))
  have h := sat_imp.mp (sat_allS.mp h ⟨_, S1⟩) (sat_all.mpr fun x => sat_imp.mpr fun q => by
    rintro ⟨i, e⟩
    change f.val i = x at e
    exact sat_imp.mp (sat_all.mp q (f.val (i + 1))) ((sat_lf _ _ _ _).mpr ⟨⟨(hf _).1, by change Cod x; rw [← e]; exact (hf i).1⟩, by change cLt _ x; rw [← e]; exact bad i⟩) ⟨i + 1, rfl⟩)
  have cc : Cod c := (sat_cdF 𝔐 _ _).mp cc
  exact sat_imp.mp (sat_all.mp h (f.val 0)) ((sat_lf _ _ _ _).mpr ⟨⟨(hf 0).1, cc⟩, (hf 0).2⟩) ⟨0, rfl⟩

/-! ### U and its negation, on codes -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {V c x y s t : 𝔐.N} {Γ : Set 𝔐.N}
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))
theorem e0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
theorem x0 : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
/-- The formula s before t, for closed terms. -/
def LF (s t : 𝔐.N) : 𝔐.N := gC (nil : Fin 0 → 𝔐.N) (Fin.cons s (Fin.cons t nil)) ltF
theorem fm_LF (hs : Cd s) (ht : Cd t) : Fm 0 0 (LF s t) := fm_gC (cd_cons (cd_cons e0 ht) hs) x0 ltF
theorem gC_lf {n k : ℕ} {C : Fin k → 𝔐.N} {c : Fin n → 𝔐.N} (s t : Syn.Tm n) : gC C c (lf s t) = LF (cT c s) (cT c t) := by
  rw [lf, gC_sub, LF]
  congr 1
  · funext i; exact i.elim0
  · funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
/-- The code with both variables open. The variable x is outside. -/
def LT0 : 𝔐.N := cG (Fin.cons (bnd 1) (Fin.cons (bnd 0) fun i _ => (nil : Fin 0 → 𝔐.N) i)) (fun i _ => (nil : Fin 0 → 𝔐.N) i) 2 0 ltF
theorem LT0_all : gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) ltF.all.all = Al (Al LT0) := by simp only [gC, cG, LT0]
theorem LT0_gn : gn (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) ltF.all = Al LT0 := by simp only [gn, cG, LT0]
theorem fm_LT0 : Fm (0 + 1 + 1) 0 (LT0 : 𝔐.N) := by
  have := fm_gC (𝔐 := 𝔐) e0 x0 ltF.all.all
  rw [LT0_all] at this; exact w_Al.mp (w_Al.mp this)
theorem nn_LT0 : ng (ng LT0) = (LT0 : 𝔐.N) := (w_ng _ _ _ fm_LT0).2.1
/-- A closed term for x. -/
theorem ins_LT0 (x : 𝔐.N) : ins false x (0 + 1) LT0 = gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ltF := by
  have h := (ins_gn (𝔐 := 𝔐) e0 x0 ltF.all x).1
  rw [LT0_gn, ins_Al, ic_n1, gC_all] at h
  exact (nd_inj.mp h).2.1
theorem ins_LT1 (hx : Cd x) (y : 𝔐.N) : ins false y 0 (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ltF) = LF y x := (ins_gn (cd_cons e0 hx) x0 ltF y).1
/-- ¬U with a closed term for x. -/
def N1 (x : 𝔐.N) : 𝔐.N := Ex' (An (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ltF) (Nt' (bv 0) x))
def N2 (y x : 𝔐.N) : 𝔐.N := An (LF y x) (Nt' y x)
/-- The inner formula of ¬U. -/
def N0 : 𝔐.N := Ex' (An LT0 (Nt' (bv 0) (bv (0 + 1))))
/-- **¬U: ∃x ∃y (`ltF`(y, x) ∧ ¬ y ≺ x).** -/
def NN : 𝔐.N := Ex' N0
theorem fm_NN : Fm 0 0 (NN : 𝔐.N) := by
  refine w_Ex.mpr (w_Ex.mpr (w_An.mpr ⟨fm_LT0, w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_bv.mpr ?_, tm_bv.mpr (lt_succ_self _)⟩, tm_Sc.mpr tm_cst⟩⟩))
  exact _root_.zero_le.trans_lt (lt_succ_self (0 + 1 : 𝔐.N))
theorem ins_N0 (hx : Cd x) : ins false x 0 N0 = N1 x := by
  rw [N0, ins_Ex, ic_n2, ins_An, ins_LT0, ins_Ne, ins_Ch, ins_bv, ins_bv, if_pos rfl, if_neg (by rw [_root_.zero_add]; exact one_ne.symm), ins_Sc, ins_cst, N1]
theorem fm_N1 (hx : Cd x) : Fm 0 0 (N1 x) := by
  refine w_Ex.mpr (w_An.mpr ⟨by rw [_root_.zero_add]; exact fm_gn (cd_cons e0 hx) x0 ltF, w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_bv.mpr (lt_succ_self _), tm_mono hx.tm0 _root_.zero_le⟩, tm_Sc.mpr tm_cst⟩⟩)
theorem ins_N1 (hx : Cd x) (y : 𝔐.N) : ins false y 0 (An (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ltF) (Nt' (bv 0) x)) = N2 y x := by
  rw [ins_An, ins_LT1 hx, ins_Ne, ins_Ch, ins_bv, if_pos rfl, insb_cd hx, ins_Sc, ins_cst, N2]
theorem fm_lt' (hs : Cd s) (ht : Cd t) : Fm 0 0 (Lt' s t) := w_Eq.mpr ⟨tm_Ch.mpr ⟨hs.tm0, ht.tm0⟩, tm_Sc.mpr tm_cst⟩
theorem fm_N2 (hs : Cd s) (ht : Cd t) : Fm 0 0 (N2 s t) := w_An.mpr ⟨fm_LF hs ht, by have := F0.ng (fm_lt' hs ht); rwa [ng_Eq] at this⟩
/-- **From U: `ltF`(y, x) gives y ≺ x**, for closed terms. -/
theorem use_U (hy : Cd y) (hx : Cd x) : DV V {NN, ng (LF y x), Lt' y x} := by
  have d : DV V (insert (N2 y x) {ng (LF y x), Lt' y x}) :=
    DV.and (DV.idm (.mk' (fm_LF hy hx)) (by simp) (by simp)) (DV.idm (.mk' (fm_lt' hy hx)) (by simp) (by simp)) (fm_N2 hy hx)
  have d : DV V (insert (N1 x) {ng (LF y x), Lt' y x}) := DV.exi (t := y) (by rw [ins_N1 hx]; exact d) (fm_N1 hx) hy.tm0
  exact DV.exi (t := x) (by rw [ins_N0 hx]; exact d) fm_NN hx.tm0

/-! ### Transfinite induction for sets -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Rac.Tib.DV.orE {A B : 𝔐.N} (h : DV V (insert (Or' A B) Γ)) (f : Fm 0 0 (Or' A B)) : DV V (insert A (insert B Γ)) := by
  obtain ⟨a, b⟩ := w_Or.mp f
  refine DV.cut (C := Or' A B) (h.mono (by stt)) ?_ f
  rw [ng_Or]
  exact DV.and (DV.idm (.mk' a) (by simp) (by simp)) (DV.idm (.mk' b) (by simp) (by simp)) (w_An.mpr ⟨F0.ng a, F0.ng b⟩)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Rac.Tib.DV.instA {F : 𝔐.N} (h : DV V (insert (Al F) Γ)) (f : Fm 0 0 (Al F)) (ht : Tm 0 t) : DV V (insert (ins false t 0 F) Γ) := by
  have g := F0.ng f
  refine DV.cut (C := Al F) (h.mono (by stt)) ?_ f
  rw [ng_Al] at g ⊢
  refine DV.exi (t := t) ?_ g ht
  have f1 : Fm (0 + 1) 0 F := w_Al.mp f
  rw [_root_.zero_add] at f1
  rw [ins_ng f1]
  exact DV.idm (.mk' (fm_ins0 ht f1)) (by simp) (by simp)
theorem bd1 (A : 𝔐.N) : Bd ({A} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins A; simpa using this
theorem gC_in {n : ℕ} {C : Fin 1 → 𝔐.N} {c : Fin n → 𝔐.N} : gC C (Fin.cons x c) inY = El x (C 0) := rfl
/-- **Transfinite induction for a set Y below the canonical code c**, for the terms t with `ltF`(t, u), u = c. -/
theorem ti_set {u : 𝔐.N} (hc : Cod c) (hu : Cd u) {Y : 𝔐.N} (hY : CdX Y) (ht : Cd t) :
    DV V {NN, Ne' u (cst c), ng (gC (Fin.cons Y nil) (Fin.cons u nil) prY), ng (LF t u), El t Y} := by
  have H := cdX_cons (𝔐 := 𝔐) x0 hY
  have h1 := cd_cons (𝔐 := 𝔐) e0 hu
  have kc : Cd (cst c : 𝔐.N) := cd_tm tm_cst
  set P := gC (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) prY with hP
  have FP : Fo P := fo_gd h1 H prY
  have b0 : Bd ({ng P, NN} : Set 𝔐.N) := (bd1 NN).ins _
  have Q := fm_gn h1 H (inY (n := 1))
  obtain ⟨a, na⟩ := (b0.ins (gn (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) inY)).new
  have ha := cd_fv (𝔐 := 𝔐) a
  have h2 := cd_cons h1 ha
  have R := DV.ti (V := V) (A := gn (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) inY) (a := a) (t := t) (N := c) (Γ := {ng P, NN}) (by
    rw [(ins_gn h1 H inY _).1]
    have d : DV V (insert P {ng P}) := FP.idn
    have d := DV.inst h1 H _ ha d
    rw [gC_imp] at d
    have FU := fm_gC h2 H (bel (n := 1))
    have d := DV.impE d FU (fm_gC h2 H inY)
    refine DV.cut (C := gC (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons (fv a) (Fin.cons u nil)) bel) ?_ (d.mono (by stt)) FU
    set PB := Pb (gn (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) inY) (fv a) with hPB
    have FB : Fm 0 0 PB := by
      refine w_Al.mpr (w_Or.mpr ⟨w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_bv.mpr (lt_succ_self _), tm_mono ha.tm0 _root_.zero_le⟩, tm_Sc.mpr tm_cst⟩, ?_⟩)
      rwa [_root_.zero_add]
    refine (DV.gen (Γ := {ng PB, NN}) h2 H ((bd1 NN).ins _) _ fun y hy => ?_).mono (by stt)
    have h3 := cd_cons h2 hy
    have F2 := fm_gC h3 H (lf (.var 0) (.var 1) ⟹ inY)
    change DV V (insert (gC _ _ (lf (.var 0) (.var 1) ⟹ inY)) _)
    rw [gC_imp, gC_lf, gC_in] at F2 ⊢
    refine DV.or ?_ F2
    change DV V (insert (ng (LF y (fv a))) (insert (El y Y) _))
    have p : DV V (insert PB {ng PB}) := (Fo.mk' FB).idn
    have p := p.instA FB hy.tm0
    have q : ins false y 0 (Or' (Nt' (bv 0) (fv a)) (gn (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) inY)) = Or' (Nt' y (fv a)) (El y Y) := by
      rw [ins_Or, (ins_gn h1 H inY y).1, ins_Ne, ins_Ch, ins_bv, if_pos rfl, ins_fv, ins_Sc, ins_cst, gC_in]; rfl
    rw [q] at p
    have fn : Fm 0 0 (Nt' y (fv a)) := by have := F0.ng (fm_lt' hy ha); rwa [ng_Eq] at this
    have p := p.orE (w_Or.mpr ⟨fn, (w_Or.mp F2).2⟩)
    refine DV.cut (C := Lt' y (fv a)) ((use_U hy ha).mono (by stt)) ?_ (fm_lt' hy ha)
    rw [ng_Eq]; exact p.mono (by stt)) Q ht.tm0 hc (na _ (.inl rfl)).1 fun X m => (na X (.inr m)).1
  rw [(ins_gn h1 H inY t).1, gC_in] at R
  refine DV.cut (C := Lt' t (cst c)) ?_ (by rw [ng_Eq]; exact R.mono (by stt)) (fm_lt' ht kc)
  refine DV.cut (C := LF t (cst c)) ?_ ((use_U ht kc).mono (by stt)) (fm_LF ht kc)
  refine (leib ltF (Γ := {Ne' u (cst c)}) (c := Fin.cons t (Fin.cons u nil)) (c' := Fin.cons t (Fin.cons (cst c) nil)) x0 (cd_cons (cd_cons e0 hu) ht) (cd_cons (cd_cons e0 kc) ht) (bd1 _) fun i => ?_).mono (by unfold LF; stt)
  refine Fin.cases (DV.refl ht.tm0 (.inl rfl)) (fun i => Fin.cases (DV.hyp hu.tm0 tm_cst (by simp)) (fun i => i.elim0) i) i
/-- **Transfinite induction for sets below c**, for each canonical code c. -/
theorem ti_at {u : 𝔐.N} (hc : Cod c) (hu : Cd u) : DV V {NN, Ne' u (cst c), gC (nil : Fin 0 → 𝔐.N) (Fin.cons u nil) tiS} := by
  have h1 := cd_cons (𝔐 := 𝔐) e0 hu
  have b0 : Bd ({NN, Ne' u (cst c)} : Set 𝔐.N) := (bd1 _).ins _
  refine (DV.genS (Γ := {NN, Ne' u (cst c)}) h1 x0 b0 (prY ⟹ bel) fun Y hY => ?_).mono (by unfold tiS; stt)
  have H := cdX_cons (𝔐 := 𝔐) x0 hY
  have F := fm_gC h1 H (prY ⟹ bel)
  rw [gC_imp] at F ⊢
  refine DV.or ?_ F
  refine (DV.gen (Γ := {ng (gC (Fin.cons Y nil : Fin 1 → 𝔐.N) (Fin.cons u nil : Fin 1 → 𝔐.N) prY), NN, Ne' u (cst c)}) h1 H (b0.ins _) (lf (.var 0) (.var 1) ⟹ inY) fun t ht => ?_).mono (by unfold bel inY; stt)
  have F2 := fm_gC (cd_cons h1 ht) H (lf (.var 0) (.var 1) ⟹ inY)
  rw [gC_imp, gC_lf, gC_in] at F2 ⊢
  exact DV.or ((ti_set hc hu hY ht).mono (by change (_ : Set 𝔐.N) ⊆ insert (ng (LF t u)) (insert (El t Y) _); stt)) F2

/-! ### No sequence of codes below c descends -/

theorem cd_nm (c : 𝔐.N) : Cd (nm c) := cd_tm (tm_emb (Unprov.cd_nm c).tm0)
theorem gC_emb1 (φ : Fml Syn.Tm 1 0) (c : 𝔐.N) : gC (nil : Fin 0 → 𝔐.N) (Fin.cons (nm c) nil) φ = at1 φ c := by
  have e : (Fin.cons (nm c) nil : Fin 1 → 𝔐.N) = fun _ => nm c := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  rw [e]
  exact cG_emb φ (fun i j _ => (Unprov.cd_nm c).tm j) fun i => i.elim0
/-- **The coded system derives {`Nd c`, ¬U, ¬(numeral of c = constant c)}**, for each canonical code c. -/
theorem nd_at (hc : Cod c) : DV V {at1 ndF c, NN, Ne' (nm c) (cst c)} := by
  have hu := cd_nm c
  have h1 := cd_cons (𝔐 := 𝔐) e0 hu
  have f := fun φ : Fml Syn.Tm 1 0 => fm_gC h1 x0 φ
  have a : DV V {(sC psiT.all : 𝔐.N)} := dv_of_sox (Unprov.Prv.mono (fun _ h => .inl h) psiT_prv)
  have b := DV.inst (Γ := ∅) e0 x0 psiT hu (a.mono (by rintro X rfl; exact .inl rfl))
  rw [psiT, gC_imp] at b
  have b := DV.impE b (f _) (f _)
  have k : DV V {gC (nil : Fin 0 → 𝔐.N) (Fin.cons (nm c) nil) cdF} := by
    rw [gC_emb1, at1, Gts.Unp.gC_ar (fun _ => Unprov.cd_nm c) cdF (show Gtz.Ar Feq.Dec.pCod.pos.θ = true from Fnf.Pit.ar_bdd Feq.Dec.pCod.pos.b rfl)]
    have s := (sat_cdF 𝔐 (fun _ => c) nil).mpr hc
    unfold cdF at s ⊢
    exact dv_emb (Gts.dv_emb (Unprov.sig_comp Unprov.gen Feq.Dec.pCod.pos.b (fun _ => c) s))
  have b := DV.cut (k.mono (by stt)) b (f cdF)
  rw [gC_imp] at b
  have b := DV.impE b (f _) (f _)
  have b := DV.cut (Γ := {NN, Ne' (nm c) (cst c), at1 ndF c}) ((ti_at hc hu).mono (by stt)) (b.mono (by rw [gC_emb1 ndF]; stt)) (f tiS)
  exact b.mono (by stt)
end
end
end LogicUnity.CrossRepo.WeakBase.Rac.Tib
