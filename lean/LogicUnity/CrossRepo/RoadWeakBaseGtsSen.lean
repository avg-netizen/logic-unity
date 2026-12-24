import LogicUnity.CrossRepo.RoadWeakBaseGtsRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzSen

/-!
# WEAK BASE: "S has no derivation of the empty sequent" as a sentence of second-order arithmetic

S is the system of `RoadWeakBaseGtsDrv`: PAT with set variables, set terms {x : A} **for A without quantifiers over sets**, the rules for ∈, ∉, ∀X, ∃X, and **induction for all formulas, also with quantifiers over sets**.
* **`sSent`**: no d is a derivation of S with the end sequent 0. **`tru_sSent`**: this is what it says in every model of RCA₀, with `Der` and `need` of `RoadWeakBaseGtsDrv`. The formula quantifies over sets, because functions given by recursion are defined by "there is a set that satisfies the clauses".
* `nee`: the end sequent with a fixed value at the number 0; `der_nee`: on derivations it is `need`.
* **`gam_s_prv`, `nd_s_prv`**: RCA₀ derives `gamSent ⟹ sSent` (from "no notations of `RoadWeakBaseLopSen` with first arguments 0 descend") and **`ndSent ⟹ sSent`** (from "no sequence of canonical codes descends"). `sSent_nat`: the sentence is true on ℕ.
* Control: `LooseS` is S without the condition on the variable **in the rule for ∀X only**. By the same construction it gives `looseSSent`, and RCA₀ refutes it (`looseSSent_not`), with the derivation `badS`; it is false on ℕ (`looseSSent_nat`). `badS_not`: `badS` is no derivation of S.

S is a system with set terms. That the usual form (comprehension as axioms, no set terms) goes into S is not in this file. Nothing here says how strong S or RCA₀ is.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

/-! ### Labels, nodes, operations on terms and formulas -/

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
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

/-- One step of a derivation, with the condition S on the variable a in ∀x and in induction, with S' in ∀X, and with N for the end sequents of the premises. -/
def StepT (S S' : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Al (q1 x)) ∧ D (q4 x) ∧ S (fv (q2 x)) (q1 x) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    S (fv (q2 x)) (q1 x) (Gtz.rem (ng (ins false (fv (q2 x)) 0 (q1 x))) (Gtz.rem (ins false (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dXs (q1 x) (q2 x) (q3 x) ∧ Tm 0 (q1 x) ∧ Tm 0 (q2 x) ∧ St 0 0 (q3 x)) ∨
  (x = dMe (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (El (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dNm (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Nl (q2 x) (Cm (q1 x))) ∧ D (q4 x)) ∨
  (x = dEs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (Es (q1 x)) ∧ St 0 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAs (q1 x) (q2 x) (q4 x) ∧ Fm 0 0 (As (q1 x)) ∧ D (q4 x) ∧ S' (fX (q2 x)) (q1 x) (Gtz.rem (ins true (fX (q2 x)) 0 (q1 x)) (N (q4 x))))
/-- **With the condition `Fresh` twice this is the step of `Der`.** -/
theorem stepT_fresh (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT Fresh Fresh need D x ↔ DerT D x := Iff.rfl
section
variable {S S' S₁ S₁' : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N N' : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop}
theorem stepT_zero : ¬ StepT S S' N D 0 := by simp [StepT]
theorem stepT_mono {x : 𝔐.N} (hS : ∀ a A l, S a A l → S₁ a A l) (hS' : ∀ a A l, S' a A l → S₁' a A l) (hN : ∀ x, D x → N x = N' x) (h : ∀ y, y < x → D y → D' y) (s : StepT S S' N D x) : StepT S₁ S₁' N' D' x := by
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := h _ (q4_lt x0)
  have b := h _ (q5_lt x0)
  unfold StepT at s ⊢
  rcases s with s | ⟨s, t, u, d⟩ | ⟨s, t, d, e⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, d, e, f⟩ | ⟨s, t, d, e⟩ | s | ⟨s, t, d⟩ | ⟨s, t, d⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩
  · exact .inl s
  · exact .inr (.inl ⟨s, t, u, a d⟩)
  · exact .inr (.inr (.inl ⟨s, t, a d, b e⟩))
  · exact .inr (.inr (.inr (.inl ⟨s, t, u, a d⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hN _ d ▸ hS _ _ _ f⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d, b e, hN _ e ▸ hS _ _ _ f⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, b e⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, t, a d, hN _ d ▸ hS' _ _ _ f⟩))))))))))
theorem stepT_congr (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT S S' N D x ↔ StepT S S' N' D x :=
  ⟨stepT_mono (fun _ _ _ => id) (fun _ _ _ => id) h fun _ _ => id, stepT_mono (fun _ _ _ => id) (fun _ _ _ => id) (fun x d => (h x d).symm) fun _ _ => id⟩
theorem stepT_loc {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT S S' N D x ↔ StepT S S' N D' x :=
  ⟨stepT_mono (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ => rfl) fun y l => (h y l).mp, stepT_mono (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ => rfl) fun y l => (h y l).mpr⟩

/-- **On derivations the two end sequents agree**, whatever the conditions on the variables are. -/
theorem need_nee (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (h : ∀ x, D x → StepT S S' N D x) (x : 𝔐.N) : D x → need x = nee x := by
  refine strong1 (R := fun x => D x → need x = nee x) (by gdd [hD.ap1, fn_need.app1, fn_nee.app1]) (fun x ih d => ?_) x
  have s := h x d
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := ih _ (q4_lt x0)
  have b := ih _ (q5_lt x0)
  rw [need_def x0, nee_def, if_neg x0]
  have E {j : ℕ} {a b c d e : 𝔐.N} (h : x = dn j a b c d e) : hd x = L j := by rw [h]; simp
  rcases s with s | s | s | s | s | s | s | s | s | s | s | s <;> have e := E s.1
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
end
theorem der_nee {d : 𝔐.N} (h : Der d) : need d = nee d := need_nee (S := Fresh) (S' := Fresh) (N := need) sig_der (fun _ => der_iff.mp) d h
end

open Classical in
def dnee : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT xsl q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfaxl, dfrem, dfapp, dfins, dfng]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]

/-! ### Derivations -/

/-- One formula for a condition on a, A and a list. -/
abbrev DfS (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop) := Df (n := 3) (k := 0) fun 𝔐 _ v _ => S 𝔐 (v 0) (v 1) (v 2)
def dFresh : DfS fun _ _ => Fresh := by unfold DfS Fresh; dfr [dfOc, dfMem]
section
variable {S S' : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} {D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop}
/-- **The formula for the derivations of a system**, given the formulas for its conditions on the variables. -/
def dDerS (dS : DfS S) (dS' : DfS S') (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, D 𝔐 x ↔ StepT (S 𝔐) (S' 𝔐) need (D 𝔐) x) :
    Df (n := 1) (k := 0) fun 𝔐 _ v _ => D 𝔐 (v 0) :=
  .rec1 (fun 𝔐 _ R x => StepT (S 𝔐) (S' 𝔐) nee R x) (by unfold StepT Ix dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfrem, dfins, dfng, dfTm, dfFm, dfSt, dnee.app1, Df.ap3 dS, Df.ap3 dS'])
    (fun _ _ x => x) (fun _ _ => .var 0) sig (fun 𝔐 _ x => (cl 𝔐 x).trans (stepT_congr (fun y hy => need_nee (sig 𝔐) (fun z => (cl 𝔐 z).mp) y hy) x)) fun _ _ _ _ _ h => stepT_loc h
/-- **The sentence for a system**: no derivation has the end sequent 0. -/
def dNo (dS : DfS S) (dS' : DfS S') (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, D 𝔐 x ↔ StepT (S 𝔐) (S' 𝔐) need (D 𝔐) x) :
    Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, D 𝔐 d ∧ need d = 0 :=
  (Df.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => D 𝔐 d ∧ nee d = 0) (.and (dDerS dS dS' sig cl) (.eqF dnee .zero))).not.cast fun 𝔐 _ _ _ =>
    not_congr (exists_congr fun d => and_congr_right fun h => by rw [need_nee (sig 𝔐) (fun z => (cl 𝔐 z).mp) d h])
end

/-- "d is a derivation of S." -/
def dDer : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) := dDerS dFresh dFresh (fun _ _ => sig_der) fun _ _ _ => der_iff
def dSno : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := dNo dFresh dFresh (fun _ _ => sig_der) fun _ _ _ => der_iff
/-- **No derivation of S has the empty end sequent**, as a sentence. -/
def sSent : Sentence := dSno.φ
/-- **What `sSent` says in a model of RCA₀.** -/
theorem tru_sSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 sSent ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := dSno.tru_iff 𝔐

/-- **RCA₀ derives: if no sequence of the notations of `gamSent` descends, then S has no derivation of the empty sequent.** -/
theorem gam_s_prv : Prv RCA (gamSent ⟹ sSent) := prv_imp dGam dSno fun _ _ => s_of_gam
/-- **RCA₀ derives: if no sequence of canonical codes descends, then S has no derivation of the empty sequent.** -/
theorem nd_s_prv : Prv RCA (ndSent ⟹ sSent) := prv_imp dNd dSno fun _ _ w => s_of_gam (gam_of_phi (phi_nd_cod w))
/-- **True on ℕ.** -/
theorem sSent_nat : Syn.Tru standard sSent := (tru_sSent _).mpr (s_of_gam ((tru_gamSent _).mp phiSent_nat.2))

/-! ### Control: the system without the condition in the rule for ∀X -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem looseS_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ StepT Fresh (fun _ _ _ => True) need R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => StepT Fresh (fun _ _ _ => 0 = (0 : 𝔐.N)) need (fun y => ent s (pair 0 (pair 0 y)) = 1) x)
    (by unfold StepT Ix; ddd [sig_tm.ap2, (sig_w _).ap3, (sig_sw _).ap3, sig_fresh.ap3, Gtz.fn_rem.app2, fn_need.app1, (fn_ins _).app3, fn_ng.app1])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false stepT_zero stepT_zero
  unfold StepT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]; simp only [eq_self, and_true]
/-- d is a derivation of the system in which the rule for ∀X has no condition on the variable; all else is as in S. -/
def LooseS (d : 𝔐.N) : Prop := looseS_ex.choose d
theorem sig_looseS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => LooseS (v 0) := looseS_ex.choose_spec.1
theorem looseS_iff {d : 𝔐.N} : LooseS d ↔ StepT Fresh (fun _ _ _ => True) need LooseS d := looseS_ex.choose_spec.2 d
/-- Every derivation of S is one of the changed system. -/
theorem Der.looseS {d : 𝔐.N} : Der d → LooseS d := by
  refine strong1 (R := fun d => Der d → LooseS d) (by gdd [sig_der.ap1, sig_looseS.ap1]) (fun x ih h => ?_) d
  exact looseS_iff.mpr (stepT_mono (fun _ _ _ => id) (fun _ _ _ _ => trivial) (fun _ _ => rfl) ih (der_iff.mp h))

/-- The derivation of the empty sequent in the changed system: from 0 ≠ 0, 0 ∉ Y, 0 ∈ Y to 0 ≠ 0, ∀X 0 ∈ X, ∀X 0 ∉ X, and three cuts, with ∃X 0 ∉ X (witness {x : x ≠ 0}), ∃X 0 ∈ X (witness {x : x = 0}) and 0 = 0. -/
def badS : 𝔐.N :=
  dCut (Eq' (cst 0) (cst 0)) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0))
    (dCut (As (Nl (cst 0) (bX 0)))
      (dCut (As (El (cst 0) (bX 0))) (dAs (Nl (cst 0) (bX 0)) 0 (dAs (El (cst 0) (bX 0)) 0 (dXs (cst 0) (cst 0) (fX 0))))
        (dEs (Nl (cst 0) (bX 0)) (Cm (Ne' (bv 0) (cst 0))) (dNm (Ne' (bv 0) (cst 0)) (cst 0) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0)))))
      (dEs (El (cst 0) (bX 0)) (Cm (Eq' (bv 0) (cst 0))) (dMe (Eq' (bv 0) (cst 0)) (cst 0) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0)))))
theorem lt01 : (0 : 𝔐.N) < 0 + 1 := lt_succ_self 0
theorem looseS_bad : LooseS (badS : 𝔐.N) := by
  have o : (0 : 𝔐.N) < 0 + 1 := lt01
  have ax : LooseS (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0) : 𝔐.N) := by rw [looseS_iff]; simp [StepT, Ix]
  have xs : LooseS (dXs (cst 0) (cst 0) (fX 0) : 𝔐.N) := by rw [looseS_iff]; simp [StepT]
  have al (A d : 𝔐.N) (h : Fm 0 0 (As A)) (k : LooseS d) : LooseS (dAs A 0 d) := by rw [looseS_iff]; simp [StepT, h, k, -w_As]
  have ex (A t d : 𝔐.N) (h : Fm 0 0 (Es A)) (ht : St 0 0 t) (k : LooseS d) : LooseS (dEs A t d) := by rw [looseS_iff]; simp [StepT, h, k, ht, -w_Es]
  have me (A d : 𝔐.N) (h : Fm 0 0 (El (cst 0) (Cm A))) (k : LooseS d) : LooseS (dMe A (cst 0) d) := by rw [looseS_iff]; simp [StepT, h, k, -w_El]
  have nm (A d : 𝔐.N) (h : Fm 0 0 (Nl (cst 0) (Cm A))) (k : LooseS d) : LooseS (dNm A (cst 0) d) := by rw [looseS_iff]; simp [StepT, h, k, -w_Nl]
  have ct (C d e : 𝔐.N) (h : Fm 0 0 C) (k : LooseS d) (k' : LooseS e) : LooseS (dCut C d e) := by rw [looseS_iff]; simp [StepT, h, k, k']
  have z : TT false (0 : 𝔐.N) (cst 0) := tm_zero
  have z' : TT false (0 + 1 : 𝔐.N) (cst 0) := tm_zero
  have b' : TT false (0 + 1 : 𝔐.N) (bv 0) := tm_bv.mpr o
  have f1 : Fm 0 0 (As (Nl (cst 0) (bX 0)) : 𝔐.N) := w_As.mpr (w_Nl.mpr ⟨z, sw_bX.mpr o⟩)
  have f2 : Fm 0 0 (As (El (cst 0) (bX 0)) : 𝔐.N) := w_As.mpr (w_El.mpr ⟨z, sw_bX.mpr o⟩)
  have f3 : Fm 0 0 (Es (Nl (cst 0) (bX 0)) : 𝔐.N) := w_Es.mpr (w_Nl.mpr ⟨z, sw_bX.mpr o⟩)
  have f4 : Fm 0 0 (Es (El (cst 0) (bX 0)) : 𝔐.N) := w_Es.mpr (w_El.mpr ⟨z, sw_bX.mpr o⟩)
  have s1 : St 0 0 (Cm (Ne' (bv 0) (cst 0)) : 𝔐.N) := sw_Cm.mpr ⟨sh_Ne _ _, w_Ne.mpr ⟨b', z'⟩⟩
  have s2 : St 0 0 (Cm (Eq' (bv 0) (cst 0)) : 𝔐.N) := sw_Cm.mpr ⟨sh_Eq _ _, w_Eq.mpr ⟨b', z'⟩⟩
  exact ct _ _ _ (w_Eq.mpr ⟨z, z⟩) ax (ct _ _ _ f1 (ct _ _ _ f2 (al _ _ f1 (al _ _ f2 xs)) (ex _ _ _ f3 s1 (nm _ _ (w_Nl.mpr ⟨z, s1⟩) ax))) (ex _ _ _ f4 s2 (me _ _ (w_El.mpr ⟨z, s2⟩) ax)))
theorem need_badS : need (badS : 𝔐.N) = 0 := by
  have a1 (X : 𝔐.N) : Mem X (axl (L 1) (cst 0) (cst 0) (cst 0) (cst 0)) ↔ X = Eq' (cst 0) (cst 0) := by rw [axl]; simp
  refine nil_iff.mpr fun X => ?_
  simp only [badS, need_cut, need_as, need_es, need_me, need_nm, need_xs, need_ax, a1, ins_El, ins_Nl, ins_Eq, ins_Ne, ins_cst, ins_bX, ins_bv, if_true, ng_As, ng_El, ng_Nl, ng_Eq, ng_Ne]
  tauto
/-- `badS` is not a derivation of S. -/
theorem badS_not : ¬ Der (badS : 𝔐.N) := fun h => by
  have h1 := (der_cut.mp (der_cut.mp (der_cut.mp h).2.2).2.1).2.1
  refine (der_as.mp (der_as.mp h1).2.1).2.2.2 (Nl (cst 0) (fX 0)) (need_xs.mpr (.inr (.inl rfl))) (by rw [ins_El]; simp) ?_
  rw [oc_iff]; simp only [hd_nd, p1_nd, p2_nd]; refine ⟨nd_ne _ _ _, .inr (.inr (.inl ⟨by simp, .inr ?_⟩))⟩; rw [oc_iff]; simp
end

def dLooseSNo : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, LooseS d ∧ need d = 0 := dNo (S' := fun _ _ _ _ _ => True) dFresh .tru (fun _ _ => sig_looseS) fun _ _ _ => looseS_iff
/-- The sentence of the changed system, by the same construction. -/
def looseSSent : Sentence := dLooseSNo.φ
theorem tru_looseSSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 looseSSent ↔ ¬ ∃ d : 𝔐.N, LooseS d ∧ need d = 0 := dLooseSNo.tru_iff 𝔐
/-- **RCA₀ refutes the sentence of the changed system.** -/
theorem looseSSent_not : Prv RCA (∼looseSSent) := dLooseSNo.not.prv fun 𝔐 _ => not_not.mpr ⟨_, looseS_bad, need_badS⟩
/-- **It is false on ℕ.** -/
theorem looseSSent_nat : ¬ Syn.Tru standard looseSSent := fun h => (tru_looseSSent _).mp h ⟨_, looseS_bad, need_badS⟩
end
end LogicUnity.CrossRepo.WeakBase.Gts
