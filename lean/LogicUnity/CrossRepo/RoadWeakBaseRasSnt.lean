import LogicUnity.CrossRepo.RoadWeakBaseRasCla
import LogicUnity.CrossRepo.RoadWeakBaseGfSen

/-!
# WEAK BASE: "S + TI along the sums of the comparator of the canonical codes has no derivation of the empty sequent" as a sentence of second-order arithmetic

This S + TI is the system of `RoadWeakBaseRasDrv`, with the list `VK K` of `RoadWeakBaseRasCla` as further axioms: the clauses that define ≺, and that the constant n + 1 is S of the constant n. Transfinite induction goes up to each fixed sum N.
Each canonical code c is such a sum, `cx c`, and each sum has a canonical code, with the same order (`cx_lt`, `cLt_sh` of `RoadWeakBaseRasSum`); these are facts of each model of RCA₀, not derivations inside S + TI. That the clauses determine ≺: `RoadWeakBaseRasUni`.
* **`tcSent`**: for all K, no d is a derivation from `VK K` with the end sequent 0. **`tru_tcSent`**: this is what it says in every model of RCA₀.
* **`nd_tc_prv`**, `gf_tc_prv`: RCA₀ derives **`ndSent ⟹ tcSent`** and `gfSent ⟹ tcSent`.

Made from `RoadWeakBaseRamSnt` by a script. Nothing here says how strong S + TI or RCA₀ is.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ras
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

/-! ### Sums -/

open Classical in
def dBelow : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Below (v 0 : 𝔐.N) (v 1) := by unfold Below ex; dfr [DfO.app2 dcN]
open Classical in
def dNF : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NF (v 0 : 𝔐.N) :=
  .rec1 (fun _ _ R x => x = 0 ∨ x = om (ex x) (co x) (re x) ∧ R (ex x) ∧ R (re x) ∧ Below (ex x) (re x)) (by dfr [DfF.om, DfF.ex', DfF.co, DfF.re, Df.ap2 dBelow]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nf) (fun _ _ x => nf_iff) fun _ _ R R' x h => by
    by_cases e : x = 0
    · simp [e]
    · rw [h _ (ex_lt e), h _ (re_lt e)]
open Classical in
def dGo : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Go (v 0 : 𝔐.N) :=
  .rec1 (fun _ _ R x => x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ R (tl x)) (by unfold tm op xp; dfr [Df.ap1 dNF, DfO.app2 dST]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_go) (fun _ _ x => go_iff) fun _ _ R R' x h => by
    by_cases e : x = 0
    · simp [e]
    · rw [h _ (tl_lt e)]
/-- `HP` and `HS` as one relation: HP i u for the pair of 0 and i, HS i u for the pair of 1 and i. -/
def HH {𝔐 : Model.{0}} [RCA0 𝔐] (q u : 𝔐.N) : Prop := (fst q = 0 ∧ HP (snd q) u) ∨ (fst q ≠ 0 ∧ HS (snd q) u)
theorem hh0 {𝔐 : Model.{0}} [RCA0 𝔐] {i u : 𝔐.N} : HH (pair 0 i) u ↔ HP i u := by simp [HH]
theorem hh1 {𝔐 : Model.{0}} [RCA0 𝔐] {i u : 𝔐.N} : HH (pair 1 i) u ↔ HS i u := by simp [HH, one_ne]
def dHH : Df (n := 2) (k := 0) fun 𝔐 _ v _ => HH (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun _ _ R q u => (fst q = 0 ∧ (u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ snd q ≤ hd u ∧ R (pair 0 (hd u)) (t1 u) ∧ R (pair 0 (hd u)) (t2 u) ∧ R (pair 1 (hd u)) (t3 u) ∧ Go (t3 u))) ∨
      (fst q ≠ 0 ∧ (u = 0 ∨ op u ≠ 0 ∧ R (pair 0 (snd q)) (ato u) ∧ R (pair 1 (snd q)) (tl u)))) (by unfold mv ato op t1 t2 t3; dfr [Df.ap1 dGo])
    (fun _ _ _ u => u) (fun _ _ => .var 1) (fun _ _ => by unfold HH; rdd [(hp_ex.choose_spec.choose_spec.1).ap2, (hp_ex.choose_spec.choose_spec.2.1).ap2]) (fun _ _ q u => by
      simp only [hh0, hh1]; rw [HH, hp_iff (u := u), hs_iff (s := u)]) fun _ _ R R' q u h => by
    by_cases e : u = 0
    · simp [e]
    · rw [h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
/-- **"x is a sum."** -/
def dVn : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Vn (v 0 : 𝔐.N) :=
  (Df.and (dHH.ap2 (P := fun _ _ q u => HH q u) (.pair .one .zero) (.var 0)) (dGo.ap1 (.var 0))).cast fun _ _ _ _ => by rw [hh1, Vn]

/-! ### Labels, nodes, operations on terms and formulas -/

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
/-- The terms: a constant for each number, and χ(s, t). -/
def dTm : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Tm (v 0) (v 1) :=
  .rec2 (fun _ _ R k t => t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by dfr [dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_tm) (fun _ _ _ _ => tm_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e), h _ _ (p2_lt e)]
def dfTm (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Tm X l) dTm h l
def dfVn (h : DfF F) : Df fun 𝔐 _ v V => Vn (F 𝔐 v V) := .ap1 (P := fun _ _ x => Vn x) dVn h
def dfBin (h : DfF F) : Df fun 𝔐 _ v V => Bin (F 𝔐 v V) := by unfold Bin; dfr [dfL]
def dfQu (h : DfF F) : Df fun 𝔐 _ v V => Qu (F 𝔐 v V) := by unfold Qu; dfr [dfL]
def dfQn (h : DfF F) : Df fun 𝔐 _ v V => Qn (F 𝔐 v V) := by unfold Qn; dfr [dfL]
def dfQs (h : DfF F) : Df fun 𝔐 _ v V => Qs (F 𝔐 v V) := by unfold Qs; dfr [dfL]
def dfLf (h : DfF F) : Df fun 𝔐 _ v V => Lf (F 𝔐 v V) := by unfold Lf; dfr [dfL]
open Classical in
def dfdp (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => dp (F 𝔐 v V) (G 𝔐 v V) := by unfold dp; dfr [dfL, dfQn, dfQs]
def dfinsG (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => insG (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by unfold insG; dfr [dfL, dfp1]
def dfvl (b : Bool) : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (vl b : 𝔐.N) := by cases b; exacts [dfL 2, dfL 14]
end

open Classical in
/-- The replacement of a variable; q is the pair of the sort and the term. -/
def dins : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => sbR fn_insG fn_ndN (v 0) (v 1) (v 2) :=
  .rec3 (F := fun _ _ q k x => sbR fn_insG fn_ndN q k x) (fun _ _ R q k x => if x = 0 then 0 else if Lf (hd x) then insG q k x else if Bin (hd x) then ndN (hd x) (R q k (p1 x)) (R q k (p2 x)) else if Qu (hd x) then ndN (hd x) (R q (k + dp q (hd x)) (p1 x)) 0 else 0)
    (by dfr [dfLf, dfBin, dfQu, dfinsG, dfndN, dfp1, dfp2, dfdp]) (fun _ _ _ _ x => x) (fun _ _ => .var 2) (fun _ _ => fn_sbR) (fun _ _ q k x => (sub_ex fn_insG fn_ndN).choose_spec.2 q k x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ _ (p1_lt e), h _ _ _ (p2_lt e)]
open Classical in
def dng : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => ng (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else ngT R x) (by unfold ngT; dfr [dfL, dfnd, dfp1, dfp2]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_ng) (fun _ _ x => ng_ex.choose_spec.2 x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [ngT, h _ (p1_lt e), h _ (p2_lt e)]
open Classical in
def dsh : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => sh (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else shT R x) (by unfold shT up; dfr [dfL, dfp1, dfp2]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_sh) (fun _ _ x => sh_ex.choose_spec.2 x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [shT, h _ (p1_lt e), h _ (p2_lt e)]
def dOc : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 1) :=
  .rec2 (fun _ _ R a x => x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (R a (p1 x) ∨ R a (p2 x))) ∨ (Qu (hd x) ∧ R a (p1 x)))) (by dfr [dfL, dfnd, dfBin, dfQu, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_oc) (fun _ _ _ _ => oc_iff) fun _ _ R R' a x h => and_congr_right fun e => by rw [h _ _ (p1_lt e), h _ _ (p2_lt e)]
/-- The formulas of S; the two counts as one number. -/
def dFm' : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Fm (fst (v 0)) (snd (v 0)) (v 1) :=
  .rec2 (P := fun _ _ p A => Fm (fst p) (snd p) A) (fun _ _ R p A => WT false (fun k j x => R (pair k j) x) (fst p) (snd p) A) (by unfold WT SwT TT; simp only [Bool.false_eq_true, if_false]; dfr [dfTm, dfnd, dfp1, dfp2, DfF.app1 (F := fun _ _ x => sh x) dsh])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => (sig_w false).ap3 (by rdd) (by rdd) (.var 1)) (fun _ _ p A => w_iff.trans (by simp only [fst_pair, snd_pair])) fun _ _ R R' p A h => by
      by_cases e : A = 0
      · subst e; simp [WT, eq_comm (a := (0 : Model.N _))]
      · have l : p1 (p2 A) < A := by
          by_cases c : p2 A = 0
          · rw [c]; exact ((hd_le _).trans (tl_le _)).trans_lt (pos_iff_ne_zero.mpr e)
          · exact (p1_lt c).trans (p2_lt e)
        simp only [WT, SwT]; rw [h _ _ l, h _ _ (p1_lt e), h _ _ (p2_lt e), h _ _ (p1_lt e), h _ _ (p1_lt e)]
def dFm : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Fm (v 0) (v 1) (v 2) :=
  (Df.ap2 (P := fun _ _ p A => Fm (fst p) (snd p) A) dFm' (.pair (.var 0) (.var 1)) (.var 2)).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dfins (b : Bool) (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => ins b (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ q k x => sbR fn_insG fn_ndN q k x) dins (.pair (dfvl b) h) l m
def dfng (h : DfF F) : DfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app1 (F := fun _ _ x => ng x) dng h
def dfOc (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Oc X l) dOc h l
def dfFm (h : DfF F) (l : DfF G) (m : DfF H) : Df fun 𝔐 _ v V => Fm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .ap3 (P := fun _ _ k j A => Fm k j A) dFm h l m
def dfSt (h : DfF F) (l : DfF G) (m : DfF H) : Df fun 𝔐 _ v V => St (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by
  unfold St Sw SwT; simp only [Bool.false_eq_true, if_false]; dfr [dfnd, dfp1, dfFm, DfF.app1 (F := fun _ _ x => sh x) dsh]
end

/-! ### The end sequent -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open Classical in
theorem nee_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else needT (fun y => ent s y) x) (by unfold needT xsl; ddd [Fn.axl, Gtz.fn_rem.app2, fn_app.app2, (fn_ins _).app3, fn_ng.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [if_neg x0, if_neg x0]; unfold needT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- The end sequent with a fixed value at the number 0. -/
def nee (d : 𝔐.N) : 𝔐.N := nee_ex.choose d
theorem fn_nee : Fn fun v : Fin 1 → 𝔐.N => nee (v 0) := nee_ex.choose_spec.1
open Classical in
theorem nee_def (x : 𝔐.N) : nee x = if x = 0 then 0 else needT nee x := nee_ex.choose_spec.2 x

/-- One step of a derivation from V, with N for the end sequents of the premises. -/
def StepT (V : 𝔐.N) (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Al (q1 x)) ∧ D (q4 x) ∧ Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (ins false (fv (q2 x)) 0 (q1 x))) (Gtz.rem (ins false (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dXs (q1 x) (q2 x) (q3 x) ∧ Tm 0 (q1 x) ∧ Tm 0 (q2 x) ∧ St 0 0 (q3 x)) ∨
  (x = dMe (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (El (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dNm (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Nl (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dEs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Es (q1 x)) ∧ St 0 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (As (q1 x)) ∧ D (q4 x) ∧ Fresh (fX (q2 x)) (q1 x) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (N (q4 x)))) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q5 x) (q4 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ Vn (q5 x) ∧ D (q4 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (Pb (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x))))) ∨
  (x = dVx (q1 x) ∧ Mem (q1 x) V)
theorem stepT_need (V : 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT V need D x ↔ DerT V D x := Iff.rfl
section
variable {V : 𝔐.N} {N N' : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop}
theorem stepT_zero : ¬ StepT V N D 0 := by simp [StepT]
theorem stepT_mono {x : 𝔐.N} (hN : ∀ x, D x → N x = N' x) (h : ∀ y, y < x → D y → D' y) (s : StepT V N D x) : StepT V N' D' x := by
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := h _ (q4_lt x0)
  have b := h _ (q5_lt x0)
  unfold StepT at s ⊢
  rcases s with s | ⟨s, t, u, d⟩ | ⟨s, t, d, e⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, d, e, f⟩ | ⟨s, t, d, e⟩ | s | ⟨s, t, d⟩ | ⟨s, t, d⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, w, d, f⟩ | s
  · exact .inl s
  · exact .inr (.inl ⟨s, t, u, a d⟩)
  · exact .inr (.inr (.inl ⟨s, t, a d, b e⟩))
  · exact .inr (.inr (.inr (.inl ⟨s, t, u, a d⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hN _ d ▸ f⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d, b e, hN _ e ▸ f⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, b e⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hN _ d ▸ f⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, w, a d, hN _ d ▸ f⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))
theorem stepT_congr (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT V N D x ↔ StepT V N' D x :=
  ⟨stepT_mono h fun _ _ => id, stepT_mono (fun x d => (h x d).symm) fun _ _ => id⟩
theorem stepT_loc {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT V N D x ↔ StepT V N D' x :=
  ⟨stepT_mono (fun _ _ => rfl) fun y l => (h y l).mp, stepT_mono (fun _ _ => rfl) fun y l => (h y l).mpr⟩

/-- **On derivations the two end sequents agree**; V is any number. -/
theorem need_nee (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (h : ∀ x, D x → StepT V N D x) (x : 𝔐.N) : D x → need x = nee x := by
  refine strong1 (R := fun x => D x → need x = nee x) (by gdd [hD.ap1, fn_need.app1, fn_nee.app1]) (fun x ih d => ?_) x
  have s := h x d
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := ih _ (q4_lt x0)
  have b := ih _ (q5_lt x0)
  rw [need_def x0, nee_def, if_neg x0]
  have E {j : ℕ} {a b c d e : 𝔐.N} (h : x = dn j a b c d e) : hd x = L j := by rw [h]; simp
  rcases s with s | s | s | s | s | s | s | s | s | s | s | s | s | s <;> have e := E s.1
  · simp [needT, e]
  · simp [needT, e, a s.2.2.2]
  · simp [needT, e, a s.2.2.1, b s.2.2.2]
  · simp [needT, e, a s.2.2.2]
  · simp [needT, e, a s.2.2.1]
  · simp [needT, e, a s.2.2.2.1, b s.2.2.2.2.1]
  · simp [needT, e, a s.2.2.1, b s.2.2.2]
  · simp [needT, e]
  · simp [needT, e, a s.2.2]
  · simp [needT, e, a s.2.2]
  · simp [needT, e, a s.2.2.2]
  · simp [needT, e, a s.2.2.1]
  · simp [needT, e, a s.2.2.2.2.1]
  · simp [needT, e]
end
theorem der_nee {V d : 𝔐.N} (h : Der V d) : need d = nee d := need_nee (V := V) (N := need) (sig_der.ap2 (.const V) (.var 0)) (fun _ => der_iff.mp) d h
end

open Classical in
def dnee : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT xsl Pb q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfaxl, dfrem, dfapp, dfins, dfng]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]

/-! ### Derivations -/

def dFresh : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Fresh (v 0 : 𝔐.N) (v 1) (v 2) := by unfold Fresh; dfr [dfOc, dfMem]
/-- **"d is a derivation of S + TI from V."** -/
def dDer : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun _ _ R V x => StepT V nee (R V) x) (by unfold StepT Ix Pb dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dTi dVx dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfrem, dfins, dfng, dfTm, dfVn, dfFm, dfSt, dfMem, dnee.app1, Df.ap3 dFresh])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_der) (fun 𝔐 _ V x => der_iff.trans (stepT_congr (V := V) (N := need) (N' := nee) (D := Der V) (fun _ h => der_nee h) x)) fun _ _ _ _ _ _ h => stepT_loc fun y l => h _ y l
/-- The code of a term, of a clause, of a list of clauses is a fixed number, given by a formula. -/
def dtc {n k : ℕ} : ∀ t : Tt, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (tc t : 𝔐.N)
  | .v i => dfnd 1 (dfL i) .zero | .z => dfnd 0 .zero .zero | .s x => dfnd 3 (dtc x) .zero | .ad x y => dfnd 4 (dtc x) (dtc y) | .mu x y => dfnd 5 (dtc x) (dtc y) | .xc x y => dfnd 19 (dtc x) (dtc y)
def dlc {n k : ℕ} : ∀ l : Tt.Li, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (lc l : 𝔐.N)
  | (true, s, t) => dfnd 6 (dtc s) (dtc t) | (false, s, t) => dfnd 7 (dtc s) (dtc t)
def dcc {n k : ℕ} : ∀ c : List Tt.Li, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (cc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (dlc l) (dcc c)
def dkc {n k : ℕ} : ∀ c : List (List Tt.Li), DfF (n := n) (k := k) fun 𝔐 _ _ _ => (kc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (dcc l) (dkc c)
open Classical in
def dVK : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => VK (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then kc cla else cons (nsq (pd x)) (R (pd x))) (by unfold nsq; dfr [dkc cla, dfnd]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_VK) (fun _ _ x => VK_def x) fun _ _ G G' x h => by
    by_cases e : x = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]
def dTI : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 :=
  (Df.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ K _ => ∃ d : 𝔐.N, Der (VK K) d ∧ nee d = 0)
    (Df.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => Der (VK (v 0)) d ∧ nee d = 0) (.and (.ap2 (P := fun _ _ V d => Der V d) dDer (dVK.app1 (.var 1)) (.var 0)) (.eqF (dnee.app1 (.var 0)) .zero)))).not.cast fun 𝔐 _ _ _ =>
    not_congr (exists_congr fun K => exists_congr fun d => and_congr_right fun h => by rw [der_nee h])
/-- **For all K, no derivation of S + TI from `VK K` has the empty end sequent**, as a sentence. -/
def tcSent : Sentence := dTI.φ
/-- **What `tcSent` says in a model of RCA₀.** -/
theorem tru_tcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 tcSent ↔ ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := dTI.tru_iff 𝔐

/-- **RCA₀ derives: if no sequence of canonical codes descends, then this S + TI has no derivation of the empty sequent.** -/
theorem nd_tc_prv : Prv RCA (ndSent ⟹ tcSent) := prv_imp dNd dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc w) (val_VK K) ⟨d, h⟩
/-- The same from the theorem of Kruskal for the terms over c, g, f, `gfSent` of `RoadWeakBaseGfSen` (no gap condition). -/
theorem gf_tc_prv : Prv RCA (gfSent ⟹ tcSent) := prv_imp dGgf dTI fun _ _ w ⟨K, d, h⟩ => s_of_ht (no_desc (nd_of_gf w)) (val_VK K) ⟨d, h⟩
end
end LogicUnity.CrossRepo.WeakBase.Ras
