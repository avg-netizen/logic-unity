import LogicUnity.CrossRepo.RoadWeakBaseGtzRed
import LogicUnity.CrossRepo.RoadWeakBaseLoeSen

/-!
# WEAK BASE: "PAT has no derivation of the empty sequent" as a sentence of second-order arithmetic

* **`patSent`**: no d is a derivation of PAT with the end sequent 0. **`tru_patSent`**: this is what it says in every model of RCA₀, with `Der` and `need` of `RoadWeakBaseGtzDrv`. The sentence has no free set variable; its formula quantifies over sets, because functions given by recursion are defined by
  "there is a set that satisfies the clauses" (`Df.rec1`). `RoadWeakBaseGtzAri` has the same statement without set variables, and RCA₀ derives the equivalence.
* `need` has no fixed value at the number 0, so different models may differ on numbers that are not derivations. The formula is therefore given for `nee`, which is 0 there; `der_nee`: on derivations the two agree.
* **`eps_pat_prv_of`, `nd_pat_prv_of`**: IF in every model of RCA₀ "no notations below ε₀ descend" excludes a derivation of the empty sequent, THEN RCA₀ derives `epsSent ⟹ patSent` and `ndSent ⟹ patSent`.
* **`eps_pat_prv`, `nd_pat_prv`**: RCA₀ derives both implications; the hypothesis is `pat_of_eps` of `RoadWeakBaseGtzRed`. `patSent_nat`: the sentence is true on ℕ.
* Control: `StepT S` is the step of `Der` with S in place of the condition on the variable a. With `Fresh` it is that of `Der` (`stepT_fresh`). Without a condition the same construction gives `looseSent`, and RCA₀ refutes it (`looseSent_not`); it is false on ℕ (`looseSent_nat`).
* On ℕ: `val_refl`, `val_succ`: two derivations, as numerals, with their end sequents, as numerals; `val_bad`: the numbers 0 and 1 are no derivations.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

/-! ### Labels, nodes, operations on terms and formulas -/

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dfL : ∀ j : ℕ, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (L j : 𝔐.N)
  | 0 => DfF.zero.cast fun 𝔐 _ _ _ => (Nat.cast_zero (R := 𝔐.N)).symm
  | j+1 => ((dfL j).add .one).cast fun 𝔐 _ _ _ => (Nat.cast_succ (R := 𝔐.N) j).symm
def dfnd (j : ℕ) (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => nd j (F 𝔐 v V) (G 𝔐 v V) := .cons (dfL j) (.cons h l)
def dfp1 (h : DfF F) : DfF fun 𝔐 _ v V => p1 (F 𝔐 v V) := h.tl.hd
def dfp2 (h : DfF F) : DfF fun 𝔐 _ v V => p2 (F 𝔐 v V) := h.tl.tl
def dfBin (h : DfF F) : Df fun 𝔐 _ v V => Bin (F 𝔐 v V) := by unfold Bin; dfr [dfL]
def dfQu (h : DfF F) : Df fun 𝔐 _ v V => Qu (F 𝔐 v V) := by unfold Qu; dfr [dfL]
def dfLf (h : DfF F) : Df fun 𝔐 _ v V => Lf (F 𝔐 v V) := by unfold Lf; dfr [dfL]
def dfndN (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => ndN (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons h (.cons l m)
def dfinsG (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => insG (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by unfold insG; dfr [dfL, dfp1]
end

open Classical in
def dins : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => Gtz.ins (v 0) (v 1) (v 2) :=
  .rec3 (fun _ _ R q k x => if x = 0 then 0 else if Lf (hd x) then insG q k x else if Bin (hd x) then ndN (hd x) (R q k (p1 x)) (R q k (p2 x)) else if Qu (hd x) then ndN (hd x) (R q (k + 1) (p1 x)) 0 else 0)
    (by dfr [dfLf, dfBin, dfQu, dfinsG, dfndN, dfp1, dfp2]) (fun _ _ _ _ x => x) (fun _ _ => .var 2) (fun _ _ => fn_ins) (fun _ _ q k x => (sub_ex fn_insG fn_ndN).choose_spec.2 q k x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ _ (p1_lt e), h _ _ _ (p2_lt e)]
open Classical in
def dng : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => ng (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (R (p1 x)) (R (p2 x)) else if hd x = L 9 then An (R (p1 x)) (R (p2 x)) else if hd x = L 10 then Ex' (R (p1 x)) else if hd x = L 11 then Al (R (p1 x)) else 0)
    (by dfr [dfL, dfnd, dfp1, dfp2]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_ng) (fun _ _ x => ng_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ (p1_lt e), h _ (p2_lt e)]
open Classical in
def drem : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => rem (v 0) (v 1) :=
  .recp (fun _ _ R X l => if l = 0 then 0 else if hd l = X then R X (tl l) else cons (hd l) (R X (tl l))) (by dfr) (fun _ _ => fn_rem) (fun _ _ X l => rem_def X l) fun _ _ G G' X l h => by
      by_cases e : l = 0
      · simp [e]
      · simp only [h _ _ (tl_lt e)]
def daxl : DfF (n := 5) (k := 0) fun 𝔐 _ v _ => axl (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold axl; dfr [dfL, dfnd]

def dMem : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Mem (v 0) (v 1) :=
  .rec2 (fun _ _ R X l => l ≠ 0 ∧ (X = hd l ∨ R X (tl l))) (by dfr) (fun _ _ _ l => l) (fun _ _ => .var 1) (fun _ _ => sig_mem) (fun _ _ _ _ => mem_iff) fun _ _ R R' X l h =>
    and_congr_right fun e => by rw [h _ _ (tl_lt e)]
def dOc : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 1) :=
  .rec2 (fun _ _ R a x => x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (R a (p1 x) ∨ R a (p2 x))) ∨ (Qu (hd x) ∧ R a (p1 x)))) (by dfr [dfL, dfBin, dfQu, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_oc) (fun _ _ _ _ => oc_iff) fun _ _ R R' a x h => and_congr_right fun e => by rw [h _ _ (p1_lt e), h _ _ (p2_lt e)]
def dTm : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Tm (v 0) (v 1) :=
  .rec2 (fun _ _ R k t => t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by dfr [dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_tm) (fun _ _ _ _ => tm_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e), h _ _ (p2_lt e)]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dfins (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => Gtz.ins (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ t k x => Gtz.ins t k x) dins h l m
def dfng (h : DfF F) : DfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app1 (F := fun _ _ x => ng x) dng h
def dfrem (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => rem (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => rem X l) drem h l
def dfapp (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => app (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ l k => app l k) dapp h l
def dfaxl (h : DfF F) (l : DfF G) (m : DfF H) (o : DfF K) (p : DfF M) : DfF fun 𝔐 _ v V => axl (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) (M 𝔐 v V) := .app5 (F := fun _ _ j s t u v => axl j s t u v) daxl h l m o p
def dfMem (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Mem (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Mem X l) dMem h l
def dfOc (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Oc X l) dOc h l
def dfTm (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Tm X l) dTm h l
end
def dFm : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Fm (v 0) (v 1) :=
  .rec2 (fun _ _ R k A => ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ R k (p1 A) ∧ R k (p2 A)) ∨
      ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ R (k + 1) (p1 A))) (by dfr [dfTm, dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_fm) (fun _ _ _ _ => fm_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e), h _ _ (p2_lt e), h _ _ (p1_lt e)]

/-! ### The end sequent -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open Classical in
theorem nee_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else needT (fun y => ent s y) x) (by unfold needT; ddd [Fn.axl, fn_rem.app2, fn_app.app2, fn_ins.app3, fn_ng.app1])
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

/-- One step of a derivation, with the condition S on the variable a in ∀ and in induction, and with N for the end sequents of the premises. -/
def StepT (S : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Al (q1 x)) ∧ D (q4 x) ∧ S (q2 x) (q1 x) (rem (ins (fv (q2 x)) 0 (q1 x)) (N (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    S (q2 x) (q1 x) (rem (ng (ins (fv (q2 x)) 0 (q1 x))) (rem (ins (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x))
/-- **With the condition `Fresh` this is the step of `Der`.** -/
theorem stepT_fresh (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT Fresh need D x ↔ DerT D x := Iff.rfl
theorem stepT_zero {S : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} : ¬ StepT S N D 0 := by simp [StepT]
theorem stepT_congr {S : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N N' : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT S N D x ↔ StepT S N' D x := by
  unfold StepT
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr ?_ (or_congr_left ?_)))))
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d]
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d]
theorem stepT_loc {S : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop} {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT S N D x ↔ StepT S N D' x := by
  by_cases e : x = 0
  · subst e; exact iff_of_false stepT_zero stepT_zero
  · unfold StepT; rw [h _ (q4_lt e), h _ (q5_lt e)]

theorem stepT_mono {S S' : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop} {x : 𝔐.N} (hS : ∀ a A l, S a A l → S' a A l) (h : ∀ y, y < x → D y → D' y) (s : StepT S N D x) : StepT S' N D' x := by
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := h _ (q4_lt x0)
  have b := h _ (q5_lt x0)
  rcases s with s | ⟨s, t, u, d⟩ | ⟨s, t, d, e⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, d, e, f⟩ | ⟨s, t, d, e⟩
  exacts [.inl s, .inr (.inl ⟨s, t, u, a d⟩), .inr (.inr (.inl ⟨s, t, a d, b e⟩)), .inr (.inr (.inr (.inl ⟨s, t, u, a d⟩))), .inr (.inr (.inr (.inr (.inl ⟨s, t, a d, hS _ _ _ f⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d, b e, hS _ _ _ f⟩))))), .inr (.inr (.inr (.inr (.inr (.inr ⟨s, t, a d, b e⟩)))))]

/-- **On derivations the two end sequents agree**, whatever the condition on a is. -/
theorem need_nee {S : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {N : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (h : ∀ x, D x → StepT S N D x) (x : 𝔐.N) : D x → need x = nee x := by
  refine strong1 (R := fun x => D x → need x = nee x) (by gdd [hD.ap1, fn_need.app1, fn_nee.app1]) (fun x ih d => ?_) x
  have s := h x d
  have x0 : x ≠ 0 := by rintro rfl; exact stepT_zero s
  have a := ih _ (q4_lt x0)
  have b := ih _ (q5_lt x0)
  rw [need_def x0, nee_def, if_neg x0]
  rcases s with s | s | s | s | s | s | s
  · have e : hd x = L 0 := by rw [s.1]; simp
    simp [needT, e]
  · have e : hd x = L 1 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.2]
  · have e : hd x = L 2 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.1, b s.2.2.2]
  · have e : hd x = L 3 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.2]
  · have e : hd x = L 4 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.1]
  · have e : hd x = L 5 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.2.1, b s.2.2.2.2.1]
  · have e : hd x = L 6 := by rw [s.1]; simp
    simp [needT, e, a s.2.2.1, b s.2.2.2]
theorem der_nee {d : 𝔐.N} (h : Der d) : need d = nee d := need_nee (S := Fresh) (N := need) sig_der (fun _ => der_iff.mp) d h
end

open Classical in
def dnee : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .rec1 (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfaxl, dfrem, dfapp, dfins, dfng]) (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]

/-! ### Derivations -/

/-- One formula for a condition S on a, A and a list. -/
abbrev DfS (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop) := Df (n := 3) (k := 0) fun 𝔐 _ v _ => S 𝔐 (v 0) (v 1) (v 2)
def dFresh : DfS fun _ _ => Fresh := by unfold DfS Fresh; dfr [dfOc, dfMem]
/-- **The formula for the derivations of a system**, given the formula for its condition on a. -/
def dDerS {S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (dS : DfS S) {D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D 𝔐 (v 0))
    (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, D 𝔐 x ↔ StepT (S 𝔐) need (D 𝔐) x) : Df (n := 1) (k := 0) fun 𝔐 _ v _ => D 𝔐 (v 0) :=
  .rec1 (fun 𝔐 _ R x => StepT (S 𝔐) nee R x) (by unfold StepT Ix dAx dOr dAnd dEx dAl dInd dCut dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfrem, dfins, dfng, dfTm, Df.ap2 (P := fun _ _ k A => Fm k A) dFm, dnee.app1, Df.ap3 dS])
    (fun _ _ x => x) (fun _ _ => .var 0) sig (fun 𝔐 _ x => (cl 𝔐 x).trans (stepT_congr (fun y hy => need_nee (sig 𝔐) (fun z => (cl 𝔐 z).mp) y hy) x)) fun _ _ _ _ _ h => stepT_loc h
/-- **The sentence for a system**: no derivation has the end sequent 0. -/
def dNo {S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (dS : DfS S) {D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D 𝔐 (v 0))
    (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, D 𝔐 x ↔ StepT (S 𝔐) need (D 𝔐) x) : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, D 𝔐 d ∧ need d = 0 :=
  (Df.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => D 𝔐 d ∧ nee d = 0) (.and (dDerS dS sig cl) (.eqF dnee .zero))).not.cast fun 𝔐 _ _ _ =>
    not_congr (exists_congr fun d => and_congr_right fun h => by rw [need_nee (sig 𝔐) (fun z => (cl 𝔐 z).mp) d h])

/-- "d is a derivation of PAT." -/
def dDer : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) := dDerS dFresh (fun _ _ => sig_der) fun _ _ _ => der_iff
def dPat : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := dNo dFresh (fun _ _ => sig_der) fun _ _ _ => der_iff
/-- **No derivation of PAT has the empty end sequent**, as a sentence. -/
def patSent : Sentence := dPat.φ
/-- **What `patSent` says in a model of RCA₀.** -/
theorem tru_patSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 patSent ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := dPat.tru_iff 𝔐

/-! ### The last step, with the reduction as a hypothesis -/

/-- **If in every model of RCA₀ "no notations below ε₀ descend" excludes a derivation of the empty sequent, then RCA₀ derives `epsSent ⟹ patSent`.** -/
theorem eps_pat_prv_of (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) → ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0) :
    Prv RCA (epsSent ⟹ patSent) := prv_imp dEps dPat h
/-- **With the same hypothesis RCA₀ derives `ndSent ⟹ patSent`**: from "no sequence of canonical codes descends". -/
theorem nd_pat_prv_of (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) → ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0) :
    Prv RCA (ndSent ⟹ patSent) := prv_imp dNd dPat fun 𝔐 _ w => h 𝔐 (eps_nd_cod w)

/-- **RCA₀ derives: if no sequence of notations below ε₀ descends, then PAT has no derivation of the empty sequent.** -/
theorem eps_pat_prv : Prv RCA (epsSent ⟹ patSent) := eps_pat_prv_of fun _ _ => pat_of_eps
/-- **RCA₀ derives: if no sequence of canonical codes descends, then PAT has no derivation of the empty sequent.** -/
theorem nd_pat_prv : Prv RCA (ndSent ⟹ patSent) := nd_pat_prv_of fun _ _ => pat_of_eps
/-- **True on ℕ.** -/
theorem patSent_nat : Syn.Tru standard patSent := (tru_patSent _).mpr (pat_of_eps ((tru_epsSent _).mp epsSent_nat))

/-! ### Control: the system without the condition on a -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem loose_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ StepT (fun _ _ _ => True) need R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => StepT (fun _ _ _ => 0 = (0 : 𝔐.N)) need (fun y => ent s (pair 0 (pair 0 y)) = 1) x)
    (by unfold StepT Ix; ddd [sig_tm.ap2, sig_fm.ap2])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false stepT_zero stepT_zero
  unfold StepT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]; simp only [eq_self, and_true]
/-- d is a derivation of the system in which ∀ and induction have no condition on the variable a. -/
def Loose (d : 𝔐.N) : Prop := loose_ex.choose d
theorem sig_loose : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Loose (v 0) := loose_ex.choose_spec.1
theorem loose_iff {d : 𝔐.N} : Loose d ↔ StepT (fun _ _ _ => True) need Loose d := loose_ex.choose_spec.2 d
/-- Every derivation of PAT is one of the changed system. -/
theorem Der.loose {d : 𝔐.N} : Der d → Loose d := by
  refine strong1 (R := fun d => Der d → Loose d) (by gdd [sig_der.ap1, sig_loose.ap1]) (fun x ih h => ?_) d
  exact loose_iff.mpr (stepT_mono (fun _ _ _ _ => trivial) ih (der_iff.mp h))

theorem ins_eq (t k x y : 𝔐.N) : Gtz.ins t k (Eq' x y) = Eq' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_neq (t k x y : 𝔐.N) : Gtz.ins t k (Ne' x y) = Ne' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_b (t : 𝔐.N) : Gtz.ins t 0 (bv 0) = t := by classical rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem ins_c (t k : 𝔐.N) : Gtz.ins t k (cst 0) = cst 0 := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp

/-- The derivation of the empty sequent in the changed system: from a = 0, a ≠ 0 to ∀x x = 0, ∀x x ≠ 0, and two cuts with ∃x x ≠ 0 (from S0 ≠ 0) and ∃x x = 0 (from 0 = 0). -/
def bad : 𝔐.N := dCut (Al (Ne' (bv 0) (cst 0)))
  (dCut (Al (Eq' (bv 0) (cst 0))) (dAl (Ne' (bv 0) (cst 0)) 0 (dAl (Eq' (bv 0) (cst 0)) 0 (dAx (L 0) (fv 0) (cst 0) (cst 0) (cst 0)))) (dEx (Ne' (bv 0) (cst 0)) (Sc (cst 0)) (dAx (L 6) (cst 0) (cst 0) (cst 0) (cst 0))))
  (dEx (Eq' (bv 0) (cst 0)) (cst 0) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0)))
theorem loose_bad : Loose (bad : 𝔐.N) := by
  have o : (0 : 𝔐.N) < 0 + 1 := lt_succ_self 0
  have l (j : ℕ) (h : Ix (L j : 𝔐.N)) (s t : 𝔐.N) (hs : Tm 0 s) : Loose (dAx (L j) s (cst 0) (cst 0) (cst 0)) := by rw [loose_iff]; simp [StepT, h, hs]
  have al (A d : 𝔐.N) (h : Fm 0 (Al A)) (k : Loose d) : Loose (dAl A 0 d) := by rw [loose_iff]; simp [StepT, h, k, -fm_Al]
  have ex (A t d : 𝔐.N) (h : Fm 0 (Ex' A)) (ht : Tm 0 t) (k : Loose d) : Loose (dEx A t d) := by rw [loose_iff]; simp [StepT, h, k, ht, -fm_Ex]
  have ct (C d e : 𝔐.N) (h : Fm 0 C) (k : Loose d) (k' : Loose e) : Loose (dCut C d e) := by rw [loose_iff]; simp [StepT, h, k, k']
  exact ct _ _ _ (by simpa using o) (ct _ _ _ (by simpa using o) (al _ _ (by simpa using o) (al _ _ (by simpa using o) (l 0 (by simp [Ix]) _ 0 (by simp))))
    (ex _ _ _ (by simpa using o) (by simp) (l 6 (by simp [Ix]) _ 0 (by simp)))) (ex _ _ _ (by simpa using o) (by simp) (l 1 (by simp [Ix]) _ 0 (by simp)))
theorem need_bad : need (bad : 𝔐.N) = 0 := by
  refine nil_iff.mpr fun X => ?_
  simp only [bad, need_cut, need_all, need_exi, need_ax, ins_eq, ins_neq, ins_b, ins_c, ng_Al, ng_Eq, ng_Ne]
  simp [axl]; tauto
/-- `bad` is not a derivation of PAT. -/
theorem bad_not : ¬ Der (bad : 𝔐.N) := fun h => by
  have h1 := (der_cut.mp (der_cut.mp h).2.1).2.1
  refine (der_all.mp (der_all.mp h1).2.1).2.2.2 (Ne' (fv 0) (cst 0)) (by rw [need_ax, axl]; simp) (by rw [ins_eq]; simp) ?_
  rw [oc_iff]; simp only [hd_nd, p1_nd, p2_nd]; refine ⟨nd_ne _ _ _, .inr (.inl ⟨by simp [Bin], .inl ?_⟩)⟩; rw [oc_iff]; simp
end

def dLooseNo : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, Loose d ∧ need d = 0 := dNo (S := fun _ _ _ _ _ => True) .tru (fun _ _ => sig_loose) fun _ _ _ => loose_iff
/-- The sentence of the changed system, by the same construction. -/
def looseSent : Sentence := dLooseNo.φ
theorem tru_looseSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 looseSent ↔ ¬ ∃ d : 𝔐.N, Loose d ∧ need d = 0 := dLooseNo.tru_iff 𝔐
/-- **RCA₀ refutes the sentence of the changed system.** -/
theorem looseSent_not : Prv RCA (∼looseSent) := dLooseNo.not.prv fun 𝔐 _ => not_not.mpr ⟨_, loose_bad, need_bad⟩
/-- **It is false on ℕ.** -/
theorem looseSent_nat : ¬ Syn.Tru standard looseSent := fun h => (tru_looseSent _).mp h ⟨_, loose_bad, need_bad⟩

/-! ### Values on ℕ -/

/-- The derivation of 0 = 0 by the axiom s = s, as a numeral; its end sequent, as a numeral: the list of the one formula 0 = 0. (The formula is the number 632, the list is 400057.) -/
theorem val_refl : Der (𝔐 := standard) (1565718929749165625605 : ℕ) ∧ need (𝔐 := standard) (1565718929749165625605 : ℕ) = (400057 : ℕ) := by
  have e : ((1565718929749165625605 : ℕ) : standard.N) = dAx (𝔐 := standard) (L 1) (cst 0) (cst 0) (cst 0) (cst 0) := rfl
  rw [e]; refine ⟨der_ax.mpr ⟨by simp [Ix], by simp⟩, ?_⟩
  rw [need_ax, axl]; simp only [L_inj]; norm_num; rfl
/-- The derivation of S0 ≠ 0 by an axiom, as a numeral, with its end sequent. -/
theorem val_succ : Der (𝔐 := standard) (1565876358051965319425 : ℕ) ∧ need (𝔐 := standard) (1565876358051965319425 : ℕ) = (16583544703837657 : ℕ) := by
  have e : ((1565876358051965319425 : ℕ) : standard.N) = dAx (𝔐 := standard) (L 6) (cst 0) (cst 0) (cst 0) (cst 0) := rfl
  rw [e]; refine ⟨der_ax.mpr ⟨by simp [Ix], by simp⟩, ?_⟩
  rw [need_ax, axl]; simp only [L_inj]; norm_num; rfl
/-- The numbers 0 and 1 are no derivations. -/
theorem val_bad : ¬ Der (𝔐 := standard) (0 : ℕ) ∧ ¬ Der (𝔐 := standard) (1 : ℕ) := by
  refine ⟨fun h => derT_zero (der_iff.mp h), fun h => ?_⟩
  have e : ((1 : ℕ) : standard.N) = cons (𝔐 := standard) 0 0 := rfl
  have k (j : ℕ) (a b c d f : standard.N) : cons (𝔐 := standard) 0 0 ≠ dn j a b c d f := fun h => cons_ne _ _ ((cons_inj (𝔐 := standard)).mp h).2.symm
  rw [e] at h
  rcases der_cases h with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact k _ _ _ _ _ _ h
/-- **The formula for `Der` has these values on ℕ**: true at the first numeral, false at 1. -/
theorem val_form : Syn.Sat (𝔐 := standard) dDer.φ (fun _ => (1565718929749165625605 : ℕ)) Fin.elim0 ∧ ¬ Syn.Sat (𝔐 := standard) dDer.φ (fun _ => (1 : ℕ)) Fin.elim0 :=
  ⟨(dDer.sat standard _ _).mpr val_refl.1, fun h => val_bad.2 ((dDer.sat standard _ _).mp h)⟩
end
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.tru_patSent
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.eps_pat_prv_of
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.nd_pat_prv_of
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.looseSent_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.looseSent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.bad_not
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Der.loose
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.val_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.val_succ
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.val_bad
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.val_form
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.der_nee
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.eps_pat_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.nd_pat_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.patSent_nat
