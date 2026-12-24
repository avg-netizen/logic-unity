import LogicUnity.CrossRepo.RoadWeakBaseGtsHilDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtsSen

/-!
# WEAK BASE: "the usual second-order arithmetic with comprehension axioms does not derive ⊥" as a sentence of second-order arithmetic

The system is that of `RoadWeakBaseGtsHilDrv`: number and set variables, no set terms; the arithmetical axioms; **induction for every formula, also with quantifiers over sets; comprehension ¬∀X¬∀x(x ∈ X ↔ A(x)) for every formula A in which no quantifier over sets occurs**, with parameters of both sorts.
* **`u2Sent`**: there is no d with `HDer d` and `fml d` = ⊥. **`tru_u2Sent`**: this is what it says in every model of RCA₀.
* **`s_u2_prv`, `gam_u2_prv`, `nd_u2_prv`**: RCA₀ derives `sSent ⟹ u2Sent`, `gamSent ⟹ u2Sent` and `ndSent ⟹ u2Sent`. `u2Sent_nat`: the sentence is true on ℕ.
* Control: `dHDer2` is the formula for `HDer`; `comp_prv`: RCA₀ derives that the comprehension axiom for x = 0 has a derivation; `comp_not`: with ∀X 0 ∈ X in the place of A the same node is no derivation.

Nothing here says how strong this system or RCA₀ is. That the derived formulas are true for all sets of numbers is not in this file.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open Classical in
theorem nxt_def {𝔐 : Model.{0}} [RCA0 𝔐] (k x : 𝔐.N) : nxt k x = if x = 0 then 0 else if Lf (hd x) then Gtz.Hil.nxtG 0 k x else if Bin (hd x) then ndN (hd x) (nxt k (p1 x)) (nxt k (p2 x)) else if Qu (hd x) then ndN (hd x) (nxt (k + dp (pair (L 2) 0) (hd x)) (p1 x)) 0 else 0 :=
  (sub_ex Gtz.Hil.fn_nxtG fn_ndN).choose_spec.2 (pair (vl false) 0) k x
open Classical in
def dnxt : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => nxt (v 0) (v 1) :=
  .recp (fun 𝔐 _ R k x => if x = 0 then 0 else if Lf (hd x) then Gtz.Hil.nxtG 0 k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + dp (pair (L 2) 0) (hd x)) (p1 x)) 0 else 0)
    (by unfold Gtz.Hil.nxtG; dfr [dfL, dfnd, dfLf, dfBin, dfQu, dfndN, dfp1, dfp2, dfdp]) (fun _ _ => fn_nxt) (fun _ _ k x => nxt_def k x) fun _ _ G G' k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e), h _ _ (p2_lt e)]
/-- The usual formulas; the two counts as one number. -/
def dHf' : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (fst (v 0)) (snd (v 0)) (v 1) :=
  .rec2 (P := fun _ _ p A => Hf (fst p) (snd p) A) (fun _ _ R p A => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm (fst p) (p1 A) ∧ Tm (fst p) (p2 A)) ∨ (A = El (p1 A) (p2 A) ∧ Tm (fst p) (p1 A) ∧ Vb (snd p) (p2 A)) ∨
      (A = Im (p1 A) (p2 A) ∧ R p (p1 A) ∧ R p (p2 A)) ∨ (A = Al (p1 A) ∧ R (pair (fst p + 1) (snd p)) (p1 A)) ∨ (A = As (p1 A) ∧ R (pair (fst p) (snd p + 1)) (p1 A))) (by unfold Vb; dfr [dfTm, dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_hf.ap3 (by rdd) (by rdd) (.var 1)) (fun _ _ p A => hf_iff.trans (by simp only [fst_pair, snd_pair])) fun _ _ R R' p A h => by
      by_cases e : A = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · simp only [h _ _ (p1_lt e), h _ _ (p2_lt e)]
def dHf : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Hf (v 0) (v 1) (v 2) :=
  (Df.ap2 (P := fun _ _ p A => Hf (fst p) (snd p) A) dHf' (.pair (.var 0) (.var 1)) (.var 2)).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dfnxt (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => nxt (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => nxt X l) dnxt h l
def dfHf (h : DfF F) (l : DfF G) (m : DfF H) : Df fun 𝔐 _ v V => Hf (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .ap3 (P := fun _ _ k j A => Hf k j A) dHf h l m
def dfVb (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Vb (F 𝔐 v V) (G 𝔐 v V) := by unfold Vb; dfr [dfnd, dfp1]
def dfsh (h : DfF F) : DfF fun 𝔐 _ v V => sh (F 𝔐 v V) := .app1 (F := fun _ _ x => sh x) dsh h
end
def dfml : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => fml (v 0) := by
  unfold fml axf q1 q2 q3 q4; dfr [dfL, dfnd, dfins, dfnxt]
def dffml {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => fml (F 𝔐 v V) := .app1 (F := fun _ _ x => fml x) dfml h
/-- **"d is a derivation of the usual system."** -/
def dHDer2 : Df (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => HDerT R x) (by unfold HDerT axc hAx hMp hGen hGnX dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfins, dfTm, dfHf, dfVb, dfsh, dfOc, dffml])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_hder) (fun _ _ _ => hder_iff) fun _ _ _ _ _ h => hderT_loc h

def dBad2 : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = Fa :=
  .ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = Fa) (.and dHDer2 (.eqF dfml (dfnd 7 (dfnd 0 .zero .zero) (dfnd 0 .zero .zero))))
def dU2 : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dBad2.not
/-- **The usual system does not derive ⊥**, as a sentence. -/
def u2Sent : Sentence := dU2.φ
/-- **What `u2Sent` says in a model of RCA₀.** -/
theorem tru_u2Sent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 u2Sent ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dU2.tru_iff 𝔐

/-- **RCA₀ derives: if S has no derivation of the empty sequent, the usual system does not derive ⊥.** -/
theorem s_u2_prv : Prv RCA (sSent ⟹ u2Sent) := prv_imp dSno dU2 fun _ _ h ⟨_, hd, b⟩ => h (hder_bot hd b)
/-- **RCA₀ derives: if no sequence of the notations of `gamSent` descends, the usual system does not derive ⊥.** -/
theorem gam_u2_prv : Prv RCA (gamSent ⟹ u2Sent) := prv_imp dGam dU2 fun _ _ w ⟨_, hd, b⟩ => s_of_gam w (hder_bot hd b)
/-- **RCA₀ derives: if no sequence of canonical codes descends, the usual system does not derive ⊥.** -/
theorem nd_u2_prv : Prv RCA (ndSent ⟹ u2Sent) := prv_imp dNd dU2 fun _ _ w ⟨_, hd, b⟩ => s_of_gam (gam_of_phi (phi_nd_cod w)) (hder_bot hd b)
/-- **True on ℕ.** -/
theorem u2Sent_nat : Syn.Tru standard u2Sent := (tru_u2Sent _).mpr fun ⟨_, hd, b⟩ => (tru_sSent _).mp sSent_nat (hder_bot hd b)

/-! ### Control -/

/-- "The comprehension axiom for x = 0 has a derivation", by the same formula for `HDer`. -/
def dComp : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = cax (Eq' (bv 0) (cst 0)) :=
  .ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = cax (Eq' (bv 0) (cst 0))) (.and dHDer2 (.eqF dfml (by dfr [dfnd])))
theorem hf_ex0 {𝔐 : Model.{0}} [RCA0 𝔐] : Hf 1 0 (Eq' (bv 0) (cst 0) : 𝔐.N) := hf_eq.mpr ⟨tm_bv.mpr (by simpa using lt_succ_self (0 : 𝔐.N)), tm_zero⟩
/-- RCA₀ derives that this axiom has a derivation: the formula for `HDer` is not empty. -/
theorem comp_prv : Prv RCA dComp.φ := dComp.prv fun _ _ => ⟨hAx (L 15) _ 0 0, hder_comp.1.mpr ⟨hf_ex0, sh_Eq _ _⟩, hder_comp.2⟩
/-- With ∀X 0 ∈ X for A the node of comprehension is no derivation. -/
theorem comp_not {𝔐 : Model.{0}} [RCA0 𝔐] : ¬ HDer (hAx (L 15) (As (El (cst 0) (bX 0))) 0 0 : 𝔐.N) := fun h => sh_has (hder_comp.1.mp h).2
end
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
