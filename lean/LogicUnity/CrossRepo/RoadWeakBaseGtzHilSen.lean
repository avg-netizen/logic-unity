import LogicUnity.CrossRepo.RoadWeakBaseGtzHilDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtzSen

/-!
# WEAK BASE: "the usual Peano arithmetic does not derive ⊥" as a sentence of second-order arithmetic

* **`paSent`**: there is no d with `HDer d` and `fml d` = ⊥. **`tru_paSent`**: this is what it says in every model of RCA₀.
* **`pat_pa_prv`, `eps_pa_prv`, `nd_pa_prv`**: RCA₀ derives `patSent ⟹ paSent`, `epsSent ⟹ paSent` and `ndSent ⟹ paSent`.
* Control: `dHDer` is the formula for `HDer`; `k18_prv`: RCA₀ derives that the formula 0 + 0 = 0 has a derivation.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open Classical in
theorem nxt_def {𝔐 : Model.{0}} [RCA0 𝔐] (k x : 𝔐.N) : nxt k x = if x = 0 then 0 else if Lf (hd x) then nxtG 0 k x else if Bin (hd x) then ndN (hd x) (nxt k (p1 x)) (nxt k (p2 x)) else if Qu (hd x) then ndN (hd x) (nxt (k + 1) (p1 x)) 0 else 0 :=
  (sub_ex fn_nxtG fn_ndN).choose_spec.2 0 k x
open Classical in
def dnxt : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => nxt (v 0) (v 1) :=
  .recp (fun 𝔐 _ R k x => if x = 0 then 0 else if Lf (hd x) then nxtG 0 k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + 1) (p1 x)) 0 else 0)
    (by unfold nxtG; dfr [dfL, dfnd, dfLf, dfBin, dfQu, dfndN, dfp1, dfp2]) (fun _ _ => fn_nxt) (fun _ _ k x => nxt_def k x) fun _ _ G G' k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e), h _ _ (p2_lt e)]
def dHf : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (v 0) (v 1) :=
  .rec2 (fun _ _ R k A => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ R k (p1 A) ∧ R k (p2 A)) ∨ (A = Al (p1 A) ∧ R (k + 1) (p1 A))) (by dfr [dfTm, dfnd, dfp1, dfp2])
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_hf) (fun _ _ _ _ => hf_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e), h _ _ (p2_lt e), h _ _ (p1_lt e)]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dfnxt (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => nxt (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => nxt X l) dnxt h l
def dfHf (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Hf (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Hf X l) dHf h l
end
def dfml : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => fml (v 0) := by
  unfold fml axf q1 q2 q3 q4; dfr [dfL, dfnd, dfins, dfnxt]
def dffml {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF F) : DfF fun 𝔐 _ v V => fml (F 𝔐 v V) := .app1 (F := fun _ _ x => fml x) dfml h
/-- **"d is a derivation of the usual system."** -/
def dHDer : Df (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => HDerT R x) (by unfold HDerT axc hAx hMp hGen dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, dfins, dfTm, dfHf, dfOc, dffml])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_hder) (fun _ _ _ => hder_iff) fun _ _ _ _ _ h => hderT_loc h

def dBad : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = Fa :=
  .ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = Fa) (.and dHDer (.eqF dfml (dfnd 7 (dfnd 0 .zero .zero) (dfnd 0 .zero .zero))))
def dPa : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dBad.not
/-- **The usual Peano arithmetic does not derive ⊥**, as a sentence. -/
def paSent : Sentence := dPa.φ
/-- **What `paSent` says in a model of RCA₀.** -/
theorem tru_paSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 paSent ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := dPa.tru_iff 𝔐

/-- **RCA₀ derives: if PAT has no derivation of the empty sequent, the usual system does not derive ⊥.** -/
theorem pat_pa_prv : Prv RCA (patSent ⟹ paSent) := prv_imp dPat dPa fun _ _ h ⟨_, hd, b⟩ => h (hder_bot hd b)
/-- **RCA₀ derives: if no sequence of notations below ε₀ descends, the usual Peano arithmetic does not derive ⊥.** -/
theorem eps_pa_prv : Prv RCA (epsSent ⟹ paSent) := prv_imp dEps dPa fun _ _ w ⟨_, hd, b⟩ => pat_of_eps w (hder_bot hd b)
/-- **RCA₀ derives: if no sequence of canonical codes descends, the usual Peano arithmetic does not derive ⊥.** -/
theorem nd_pa_prv : Prv RCA (ndSent ⟹ paSent) := prv_imp dNd dPa fun 𝔐 _ w ⟨_, hd, b⟩ => pat_of_eps (eps_nd_cod w) (hder_bot hd b)
/-- **True on ℕ.** -/
theorem paSent_nat : Syn.Tru standard paSent := (tru_paSent _).mpr fun ⟨_, hd, b⟩ => (tru_patSent _).mp patSent_nat (hder_bot hd b)

/-! ### Control -/

/-- "The formula 0 + 0 = 0 has a derivation", by the same formula for `HDer`. -/
def dGood : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = Eq' (Ad (cst 0) (cst 0)) (cst 0) :=
  .ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = Eq' (Ad (cst 0) (cst 0)) (cst 0))
    (.and dHDer (.eqF dfml (dfnd 6 (dfnd 4 (dfnd 0 .zero .zero) (dfnd 0 .zero .zero)) (dfnd 0 .zero .zero))))
/-- RCA₀ derives that 0 + 0 = 0 has a derivation: the formula for `HDer` is not empty. -/
theorem k18_prv : Prv RCA dGood.φ := dGood.prv fun _ _ => ⟨_, hder_k18.1.mpr ⟨tm_zero, tm_zero, tm_zero⟩, hder_k18.2⟩
end
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
