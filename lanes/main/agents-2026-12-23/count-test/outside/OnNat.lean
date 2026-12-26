import ClosedM
import SeedIndependence

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The count is reduced to a statement on ℕ.** Let W and e be functions on ℕ with arithmetical graphs, so that in ℕ the sequence W with the enumeration e is a run for the pattern v of k names.
"W with e is a run" is uniformly definable, so it is a true arithmetical sentence, and holds in each M with `Tru M`. So the order of the sums over the union, given by one arithmetical formula φ, has the
minimum property in some family of sets with any given set (`count_run`). `count_of`: `CountT R`, if the orders R k are orders of the sums over such unions. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory)
open BMSBounds.RealSubmodel (Family model)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

instance tru_full : Tru fullModel := ⟨fun _ h => h⟩
instance th0_full : Th0 fullModel := ⟨fun s v => fullModel_models s (BMSBounds.theory_sub_z2 0 v)⟩

theorem empty_ex (M : Str) [Tru M] [Th0 M] : ∃ Z : Real M, (member · Z) = noSet M := by
  obtain ⟨Z, h⟩ := Dn₁.set (M := M) (R := fun x => ¬ x = x) (by dn)
  exact ⟨Z, funext fun x => propext ((h x).trans ⟨fun k => k rfl, False.elim⟩)⟩

/-- A uniformly definable statement that is true in ℕ, whatever the set is, is true in M. -/
theorem un_tru {R : Pt → Prop} (r : Un₀ R) (hc : ∀ (P : Pt) (Z : Real P.M), R P ↔ R ⟨P.M, P.T, P.H, Z⟩) (h : ∀ Z : Real fullModel, R ⟨fullModel, tru_full, th0_full, Z⟩) (P : Pt) : R P := by
  obtain ⟨p, hp⟩ := r
  obtain ⟨Z₀, h0⟩ := empty_ex fullModel
  obtain ⟨Z₁, h1⟩ := empty_ex P.M
  have a := (hp ⟨fullModel, tru_full, th0_full, Z₀⟩).2 (h Z₀)
  refine (hc P Z₁).2 ((hp ⟨P.M, P.T, P.H, Z₁⟩).1 ?_)
  have a : p.holds (noSet fullModel) (Fin.elim0 : Fin 0 → ℕ) := h0 ▸ a
  have b := P.T.out p a
  show p.holds (member · Z₁) _
  rw [h1]
  exact (Iff.of_eq (by congr 1)).1 b

/-! ### The arithmetic of ℕ as a structure is the arithmetic of ℕ -/
theorem sr_full {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Ari R) (v : Fin n → ℕ) : sr fullModel R v ↔ R v := by
  obtain ⟨p, hp⟩ := h
  exact (sr_iff (M := fullModel) hp v).symm.trans (hp v)
theorem sf₁_full (F : ℕ → ℕ) [r : Arf₁ F] (a : ℕ) : sf₁ fullModel F a = F a := by
  refine ((sf₁_iff (M := fullModel) r a (F a)).1 ?_).symm
  exact (sr_full (R := fun v : Fin 2 → ℕ => v 1 = F (v 0)) r.out.out ![a, F a]).2 rfl

/-! ### The count -/
theorem un_ckm : Un₁ fun P => CkM (M := P.M) := by
  have a := un_nw; have b := un_p1; have c := un_px; have d := un_p2; have q := un_ql; have m := un_mu; have i := un_inj
  exact Un.congr (show Un₁ fun P V₀ => Inj (Ops.cp 1 V₀) ∧ ¬ nw V₀ (Ops.cp 0 V₀) ∧ (∀ x t, p1 V₀ x t ↔ ∃ y, ql V₀ x y ∧ t = Ops.sg y) ∧ (∀ x y, p2 V₀ x y ↔ ql V₀ x y) ∧ (∀ x y, ¬ px V₀ x y) ∧ ∀ x, ¬ mu V₀ x by un) fun d =>
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
theorem ut_nm (k : ℕ) {C : Ux} : Ut C fun d => nm (C.π d).M k := by
  induction k with
  | zero => exact .zero _
  | succ k ih => exact .fn₁ ut_succ ih
theorem u3_em : U3 fun P (_ : Num P.M) => emS P.M := by
  have f : ∀ {C : Ux}, Un C fun _ => False := fun {C} => .const C _
  exact ⟨f, f, f, f, f⟩
instance arf_const (v : ℕ) : Arf₁ fun _ => v := arf₁ (Computable.const v)
/-- The number v in M. -/
noncomputable def cst (M : Str) (v : ℕ) : Num M := sf₁ M (fun _ => v) (zero M)
theorem ut_cst (v : ℕ) {C : Ux} : Ut C fun d => cst (C.π d).M v := .fn₁ (ut_sf₁ _) (.zero _)

/-- The order of the sums (non-increasing lists of points) of K. -/
def SL {M : Str} (K : Sr (Num M)) (x y : Num M) : Prop := PT K x ∧ PT K y ∧ LL K.lt x y
theorem un_PT {S : ∀ P : Pt, Num P.M → Sr (Num P.M)} (h : U3 S) : Un₂ fun P q l => PT (S P q) l := by
  have h1 := h.E; have h2 := h.lt
  unfold PT; un
theorem un_SL {S : ∀ P : Pt, Num P.M → Sr (Num P.M)} (h : U3 S) : Un₃ fun P q x y => SL (S P q) x y := by
  have a := un_PT h; have b := h.lt
  unfold SL LL; un

/-- **P4: the sums over a well-order are well-ordered.** -/
theorem list_wf {M : Str} [Tru M] [Th0 M] {K : Sr (Num M)} (hD : DnS K) (hW : WfM K) (hL : LinS K) {Q : Num M → Prop} (dQ : Dn₁ Q) (h : ∃ x, PT K x ∧ Q x) : ∃ x, PT K x ∧ Q x ∧ ∀ y, SL K y x → ¬ Q y := by
  by_contra c
  obtain ⟨x, hx, qx⟩ := h
  refine list_ind hD hW hL (P := fun x => ¬ Q x) (by dn) (fun l hl ih q => c ⟨l, hl, q, fun y hy => ih y hy.1 hy.2.2⟩) x hx qx

/-- The task v has k new names. -/
def Len (M : Str) [Tru M] [Th0 M] (v : Num M) (k : ℕ) : Prop := Ops.ln (Ops.cp 1 v) = nm M k

/-- **From a run in ℕ to the minimum property in the models of Π¹₂-CA₀.** -/
theorem count_run (W e : ℕ → ℕ) [hW : Arf₁ W] [he : Arf₁ e] (v k : ℕ) (h : Run (M := fullModel) (emS fullModel) v W ∧ EnE (M := fullModel) (emS fullModel) W e) (hv : CkM (M := fullModel) v)
    (hl : Len fullModel v k) : ∃ φ : FormulaR, Arithmetic φ ∧ (∀ x y : ℕ, Rel fullModel φ x y ↔ SL (frS (M := fullModel) (emS fullModel) W) x y) ∧
      ∀ M : Str, Theory.Models M (theory 2) → Tru M → ∀ P : Real M, ∃ C : Family M, C.belongs P ∧ Mins (model C) φ := by
  have uW : Ut₂ fun P (_ : Num P.M) n => sf₁ P.M W n := Ut.fn₁ (ut_sf₁ W) (Ut.last _)
  have uE : Ut₂ fun P (_ : Num P.M) n => sf₁ P.M e n := Ut.fn₁ (ut_sf₁ e) (Ut.last _)
  have e1 : (fun n => sf₁ fullModel W n) = W := funext fun n => sf₁_full W n
  have e2 : (fun n => sf₁ fullModel e n) = e := funext fun n => sf₁_full e n
  have e3 : cst fullModel v = v := sf₁_full (fun _ => v) _
  -- the run, in all models
  have r := u3_run u3_em uW uE (W := fun P _ => cst P.M v) (ut_cst v) fun P q => em_dn
  have t := un_tru (R := fun P => (Run (emS P.M) (cst P.M v) (fun n => sf₁ P.M W n) ∧ EnE (emS P.M) (fun n => sf₁ P.M W n) fun n => sf₁ P.M e n) ∧ CkM (cst P.M v) ∧ Len P.M (cst P.M v) k)
    (.and (.rel₁ r (.zero _)) (.and (.rel₁ un_ckm (ut_cst v)) (.eq (.fn₁ ut_ln (.fn₁ (ut_cp 1) (ut_cst v))) (ut_nm k)))) (fun _ _ => Iff.rfl) fun Z => by
      dsimp only; rw [e1, e2, e3]; exact ⟨h, hv, hl⟩
  -- the order, in all models
  obtain ⟨p, hp⟩ : Un₂ fun P x y => SL (frS (emS P.M) fun n => sf₁ P.M W n) x y := .rel₃ (un_SL (u3_em.fr uW)) (.zero _) (Ut.last _).wk (Ut.last _)
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P w => (p.sub ![.var 1, .var 0]).holds (M := M) P w) ⟨_, fun _ _ _ => Iff.rfl⟩
  have rd : ∀ (M : Str) [T : Tru M] [H : Th0 M] (x y : Num M), Rel M φ x y ↔ SL (frS (emS M) fun n => sf₁ M W n) x y := fun M T H x y => by
    obtain ⟨Z, hZ⟩ := empty_ex M
    refine (h2 M x y).trans ((p.holds_sub _ _ _).trans (Iff.trans ?_ (hp ⟨⟨⟨M, T, H, Z⟩, x⟩, y⟩)))
    dsimp only
    rw [show (fun x => member x Z) = noSet M from hZ]
    refine Iff.of_eq ?_
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨φ, h1, fun x y => (rd fullModel x y).trans (by rw [e1]), fun M hm T P => ?_⟩
  obtain ⟨C, TC, HC, hP, -, wf⟩ := ck_wf hm k P
  refine ⟨C, hP, fun Q ⟨x, hx⟩ => ?_⟩
  obtain ⟨⟨r, -⟩, c, l⟩ := t ⟨model C, TC, HC, Q⟩
  have w := wf _ c l _ r
  by_cases ex : ∃ x, PT (frS (emS (model C)) fun n => sf₁ (model C) W n) x ∧ member x Q
  · have dK : DnS (M := model C) (frS (emS (model C)) fun n => sf₁ (model C) W n) := (u3_em.fr uW).dn ⟨model C, TC, HC, Q⟩ (zero _)
    obtain ⟨y, y1, y2, y3⟩ := list_wf dK w r.invF.lin (mem_dn Q) ex
    exact ⟨y, y2, fun z hz => y3 z ((rd (model C) z y).1 hz)⟩
  · exact ⟨x, hx, fun z hz hq => ex ⟨x, ((rd (model C) z x).1 hz).2.1, hx⟩⟩

/-- **`CountT R` from runs in ℕ.** -/
theorem count_of {R : ℕ → ℕ → ℕ → Prop} (h : ∀ k, ∃ (W e : ℕ → ℕ) (v : ℕ), Arf₁ W ∧ Arf₁ e ∧ (Run (M := fullModel) (emS fullModel) v W ∧ EnE (M := fullModel) (emS fullModel) W e) ∧ CkM (M := fullModel) v ∧
    Len fullModel v k ∧ ∀ x y : ℕ, SL (frS (M := fullModel) (emS fullModel) W) x y ↔ R k x y ∧ x ≠ y) : CountT R := fun k => by
  obtain ⟨W, e, v, hW, he, r, c, l, o⟩ := h k
  obtain ⟨φ, h1, h2, h3⟩ := count_run W e v k r c l
  exact ⟨φ, h1, fun x y => (h2 x y).trans (o x y), h3⟩

#print axioms list_wf
#print axioms count_run
#print axioms count_of
end QiOutside
