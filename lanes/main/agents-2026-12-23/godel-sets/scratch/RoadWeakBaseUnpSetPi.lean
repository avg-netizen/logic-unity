import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFiniteTerms
import LogicUnity.CrossRepo.RoadWeakBaseGtsStd

/-!
# WEAK BASE: the derivations of the systems with set variables as ∃x θ, and their consistency without quantifiers over sets

* **`sDer`**, `sfnee`: "d is a derivation of S" (`Gts.Der`) and its end sequent in the class `Pf` of `RoadWeakBasePitArr`: in all models of RCA₀ one formula ∃x θ with θ bounded, and one for the negation. **`uHDer`**, `ufml`: the same for the usual system with set variables (`Gts.Hil.HDer`). The clauses are those of `RoadWeakBaseGtsSen` and `RoadWeakBaseGtsHilSen`.
* **`sPi1`**, **`u2Pi1`**: "no derivation of a contradiction" for the two systems as sentences ∀x θ, θ bounded; so they have no set variable, free or bound (`ar_spi`). **`s_pi1_prv`**, **`u2_pi1_prv`**: RCA₀ derives that they are equivalent to `sSent` and `u2Sent`, which are written with quantifiers over sets.
* `ftm_spi1_prv`, `ftm_u2pi1_prv`: RCA₀ derives them from the finite form for terms. `spi_nat`: they are true on ℕ.

Here x bounds the derivation and a witness for "d is a derivation", as in `RoadWeakBasePitSen`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (recA relA hL hnd hp1 hp2 hndN PfS)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def sfBin (h : PfF F) : Pf fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; pfr [hL]
def sfQu (h : PfF F) : Pf fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; pfr [hL]
def sfQn (h : PfF F) : Pf fun 𝔐 _ v V => Qn (F 𝔐 v V) := by delta Qn; pfr [hL]
def sfQs (h : PfF F) : Pf fun 𝔐 _ v V => Qs (F 𝔐 v V) := by delta Qs; pfr [hL]
def sfLf (h : PfF F) : Pf fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; pfr [hL]
def sfdp (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => dp (F 𝔐 v V) (G 𝔐 v V) := by delta dp; pfr [hL, sfQn, sfQs]
def sfinsG (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => insG (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by delta insG; pfr [hL, hp1]
def sfvl (b : Bool) : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (vl b : 𝔐.N) := by cases b; exacts [hL 2, hL 14]
end
section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐] {k x y q l p j : 𝔐.N}
theorem le_dp (x0 : x ≠ 0) (h : y < x) : k + dp q l + y ≤ k + x :=
  (add_le_add_left (add_le_add_right (dp_le q l) k) y).trans (le_k1 x0 h)
/-- A bound for the pairs (k, j), (k+1, j), (k, j+1), where p is for (k, j). -/
def pbd (p : 𝔐.N) : 𝔐.N := (fst p + snd p + 1) * (fst p + snd p + 1) + (fst p + 1) + p
theorem pair_le {a b c d : 𝔐.N} (h : a + b ≤ c) (k : a ≤ d) : pair a b ≤ c * c + d := add_le_add (mul_le_mul' h h) k
theorem pb0 : pair (fst p) (snd p) ≤ pbd p := (pair_le le_self_add le_self_add).trans le_self_add
theorem pb1 : pair (fst p + 1) (snd p) ≤ pbd p := (pair_le (le_of_eq (by ring)) le_rfl).trans le_self_add
theorem pb2 : pair (fst p) (snd p + 1) ≤ pbd p := (pair_le (le_of_eq (by ring)) le_self_add).trans le_self_add
theorem pb3 : p ≤ pbd p := le_add_self
end

open Classical in
def sins : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => sbR fn_insG fn_ndN (v 0) (v 1) (v 2) :=
  recA (F := fun _ _ q k x => sbR fn_insG fn_ndN q k x) (fun _ _ R q k x => if x = 0 then 0 else if Lf (hd x) then insG q k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + dp q (hd x)) (p1 x)) 0 else 0)
    (by pfr [sfLf, sfBin, sfQu, sfinsG, hndN, hp1, hp2, sfdp]) (fun _ _ => fn_sbR) (fun _ _ q k x => (sub_ex fn_insG fn_ndN).choose_spec.2 q k x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e)), h _ _ (p1_lt e) (le_dp e (p1_lt e))]
open Classical in
def sng : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => ng (v 0) :=
  .reco (fun _ _ R x => if x = 0 then 0 else ngT R x) (by unfold ngT; pfr [hL, hnd, hp1, hp2]) (fun _ _ => fn_ng) (fun _ _ x => ng_ex.choose_spec.2 x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [ngT, h _ (p1_lt e), h _ (p2_lt e)]
open Classical in
def ssh : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => sh (v 0) :=
  .reco (fun _ _ R x => if x = 0 then 0 else shT R x) (by unfold shT up; pfr [hL, hp1, hp2]) (fun _ _ => fn_sh) (fun _ _ x => sh_ex.choose_spec.2 x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [shT, h _ (p1_lt e), h _ (p2_lt e)]
def sOc : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Oc q x) (fun _ _ R a k x => x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (R k (p1 x) ∨ R k (p2 x))) ∨ (Qu (hd x) ∧ R k (p1 x)))) (by pfr [hL, hnd, sfBin, sfQu, hp1, hp2])
    (fun _ _ => sig_oc.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => oc_iff) fun _ _ R R' a k x h => and_congr_right fun e => by rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def sfins (b : Bool) (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => ins b (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ q k x => sbR fn_insG fn_ndN q k x) sins (.pair (sfvl b) h) l m
def sfng (h : PfF F) : PfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app1 (F := fun _ _ x => ng x) sng h
def sfsh (h : PfF F) : PfF fun 𝔐 _ v V => sh (F 𝔐 v V) := .app1 (F := fun _ _ x => sh x) ssh h
def sfOc (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Oc q x) sOc h .zero l
def sfpb (h : PfF F) : PfF fun 𝔐 _ v V => pbd (F 𝔐 v V) := by unfold pbd; pfr
end
/-- The formulas of S; the two counts as one number. -/
def sFm' : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Fm (fst (v 0)) (snd (v 0)) (v 1) :=
  .rec2 (P := fun _ _ p A => Fm (fst p) (snd p) A) (fun _ _ R p A => WT false (fun k j x => R (pair k j) x) (fst p) (snd p) A)
    (by unfold WT SwT TT; simp only [Bool.false_eq_true, if_false]; pfr [Fnf.Pit.afTm, hnd, hp1, hp2, sfsh])
    (fun _ _ _ x => x) (fun _ _ p x => pbd p + x) (.var 1) (.add (sfpb (.var 0)) (.var 1)) (fun _ _ => (sig_w false).ap3 (by rdd) (by rdd) (.var 1)) (fun _ _ p A => w_iff.trans (by simp only [fst_pair, snd_pair])) fun _ _ R R' p A h => by
      by_cases e : A = 0
      · subst e; simp [WT, eq_comm (a := (0 : Model.N _))]
      · have l : p1 (p2 A) < A := by
          by_cases c : p2 A = 0
          · rw [c]; exact ((hd_le _).trans (tl_le _)).trans_lt (pos_iff_ne_zero.mpr e)
          · exact (p1_lt c).trans (p2_lt e)
        have a {q y : Model.N _} (i : y < A) (c : q ≤ pbd p) : R q y ↔ R' q y := h q y i (c.trans le_self_add) (i.le.trans le_add_self)
        simp only [WT, SwT]; rw [a l pb1, a (p1_lt e) pb0, a (p2_lt e) pb0, a (p1_lt e) pb1, a (p1_lt e) pb2]
section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def sfFm (h : PfF F) (l : PfF G) (m : PfF H) : Pf fun 𝔐 _ v V => Fm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (Pf.ap2 (P := fun _ _ p A => Fm (fst p) (snd p) A) sFm' (.pair h l) m).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
def sfSt (h : PfF F) (l : PfF G) (m : PfF H) : Pf fun 𝔐 _ v V => St (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by
  unfold St Sw SwT; simp only [Bool.false_eq_true, if_false]; pfr [hnd, hp1, sfFm, sfsh]
end
open Classical in
def snee : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .reco (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT xsl q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afaxl, Fnf.Pit.afrem, Fnf.Pit.afapp, sfins, sfng]) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]
def sfnee {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app1 (F := fun _ _ x => nee x) snee h
def sFresh : PfS fun _ _ => Fresh :=
  .and (.not (sfOc (.var 0) (.var 1))) (.ball (n := 3) (k := 0) (B := fun _ _ v _ => v 2) (R := fun _ _ v X _ => Mem X (v 2) → ¬ Oc (v 0) X) (.var 2) (.imp (Fnf.Pit.afMem (.var 0) (.var 3)) (.not (sfOc (.var 1) (.var 0)))))
/-- **"d is a derivation of S."** -/
def sDer : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => StepT Fresh Fresh nee R x)
    (by unfold StepT Ix dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dn q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afrem, sfins, sfng, Fnf.Pit.afTm, sfFm, sfSt, sfnee, Pf.ap3 sFresh])
    (fun _ _ => sig_der) (fun 𝔐 _ x => der_iff.trans (stepT_congr (S := Fresh) (S' := Fresh) (N := need) (N' := nee) (D := Der) (fun y hy => der_nee hy) x)) fun _ _ R R' x h => stepT_loc h

/-- "d is a derivation of the empty sequent in S." -/
def sDec : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0) ∧ need (v 0) = 0 :=
  (Pf.and sDer (.eqF (sfnee (.var 0)) .zero)).cast fun 𝔐 _ v _ => and_congr_right fun h => by rw [der_nee h]
def sSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, Der d ∧ need d = 0 := .ex (R := fun _ _ _ d _ => Der d ∧ need d = 0) sDec.pos
/-- **S has no derivation of the empty sequent**, as a sentence ∀x θ. -/
def sPi1 : Sentence := (∼sSg.θ).all
end
end LogicUnity.CrossRepo.WeakBase.Gts.Pit

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts.Pit RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (recA relA hL hnd hp1 hp2 hndN PfS)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
open Classical in
def unxt : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => nxt (v 0) (v 1) :=
  .recp (fun 𝔐 _ R k x => if x = 0 then 0 else if Lf (hd x) then Gtz.Hil.nxtG 0 k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + dp (pair (L 2) 0) (hd x)) (p1 x)) 0 else 0)
    (by unfold Gtz.Hil.nxtG; pfr [hL, hnd, sfLf, sfBin, sfQu, hndN, hp1, hp2, sfdp]) (fun _ _ k _ => k + 1) (.add (.var 0) (.one)) (fun _ _ => fn_nxt) (fun _ _ k x => nxt_def k x) fun _ _ G G' k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (add_le_add_right (dp_le _ _) k), h k _ (p1_lt e) le_self_add, h k _ (p2_lt e) le_self_add]
/-- The usual formulas; the two counts as one number. -/
def uHf' : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (fst (v 0)) (snd (v 0)) (v 1) :=
  .rec2 (P := fun _ _ p A => Hf (fst p) (snd p) A) (fun _ _ R p A => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm (fst p) (p1 A) ∧ Tm (fst p) (p2 A)) ∨ (A = El (p1 A) (p2 A) ∧ Tm (fst p) (p1 A) ∧ Vb (snd p) (p2 A)) ∨
      (A = Im (p1 A) (p2 A) ∧ R p (p1 A) ∧ R p (p2 A)) ∨ (A = Al (p1 A) ∧ R (pair (fst p + 1) (snd p)) (p1 A)) ∨ (A = As (p1 A) ∧ R (pair (fst p) (snd p + 1)) (p1 A))) (by unfold Vb; pfr [Fnf.Pit.afTm, hnd, hp1, hp2])
    (fun _ _ _ x => x) (fun _ _ p x => pbd p + x) (.var 1) (.add (sfpb (.var 0)) (.var 1)) (fun _ _ => sig_hf.ap3 (by rdd) (by rdd) (.var 1)) (fun _ _ p A => hf_iff.trans (by simp only [fst_pair, snd_pair])) fun _ _ R R' p A h => by
      by_cases e : A = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · have a {q y : Model.N _} (i : y < A) (c : q ≤ pbd p) : R q y ↔ R' q y := h q y i (c.trans le_self_add) (i.le.trans le_add_self)
        rw [a (p1_lt e) pb3, a (p2_lt e) pb3, a (p1_lt e) pb1, a (p1_lt e) pb2]
section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def ufnxt (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => nxt (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => nxt X l) unxt h l
def ufHf (h : PfF F) (l : PfF G) (m : PfF H) : Pf fun 𝔐 _ v V => Hf (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (Pf.ap2 (P := fun _ _ p A => Hf (fst p) (snd p) A) uHf' (.pair h l) m).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
def ufVb (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Vb (F 𝔐 v V) (G 𝔐 v V) := by unfold Vb; pfr [hnd, hp1]
end
def ufml : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => fml (v 0) := by
  unfold fml axf q1 q2 q3 q4; pfr [hL, hnd, sfins, ufnxt]
def uffml {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => fml (F 𝔐 v V) := .app1 (F := fun _ _ x => fml x) ufml h
/-- **"d is a derivation of the usual system with set variables."** -/
def uHDer : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => HDerT R x) (by unfold HDerT axc hAx hMp hGen hGnX dn q1 q2 q3 q4 q5; pfr [hL, hnd, sfins, Fnf.Pit.afTm, ufHf, ufVb, sfsh, sfOc, uffml])
    (fun _ _ => sig_hder) (fun _ _ _ => hder_iff) fun _ _ _ _ _ h => hderT_loc h
def u2Dec : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0) ∧ fml (v 0) = Fa := .and uHDer (.eqF ufml (hnd 7 (hnd 0 .zero .zero) (hnd 0 .zero .zero)))
def u2Sg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := .ex (R := fun _ _ _ d _ => HDer d ∧ fml d = Fa) u2Dec.pos
/-- **The usual system with set variables does not derive ⊥**, as a sentence ∀x θ. -/
def u2Pi1 : Sentence := (∼u2Sg.θ).all
end
end LogicUnity.CrossRepo.WeakBase.Gts.Hil.Pit

namespace LogicUnity.CrossRepo.WeakBase.Gts.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gts.Hil (u2Sent tru_u2Sent HDer fml Fa)
open LogicUnity.CrossRepo.WeakBase.Gts.Hil.Pit (u2Pi1 u2Sg)
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (tru_pi1 ar_bdd)
set_option autoImplicit false

/-- **The shape**: ∀x θ with a bounded formula θ without set variables. -/
theorem sPi1_shape : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ sPi1 = θ.all := ⟨_, .not sSg.b, rfl⟩
theorem u2Pi1_shape : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ u2Pi1 = θ.all := ⟨_, .not u2Sg.b, rfl⟩
/-- **What the sentences say in a model of RCA₀.** -/
theorem tru_sPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 sPi1 ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := tru_pi1 sSg 𝔐
theorem tru_u2Pi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 u2Pi1 ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := tru_pi1 u2Sg 𝔐
/-- **RCA₀ derives: `sSent` is equivalent to the sentence `sPi1` of the form ∀x θ**; the same for `u2Sent`. -/
theorem s_pi1_prv : Prv RCA (sSent ⟺ sPi1) := Fnf.Pit.prv_eqv fun 𝔐 _ => (tru_sSent 𝔐).trans (tru_sPi1 𝔐).symm
theorem u2_pi1_prv : Prv RCA (u2Sent ⟺ u2Pi1) := Fnf.Pit.prv_eqv fun 𝔐 _ => (tru_u2Sent 𝔐).trans (tru_u2Pi1 𝔐).symm
/-- **No set variable, free or bound.** -/
theorem ar_spi : Ar sPi1 = true ∧ Ar u2Pi1 = true := ⟨(ar_bdd sSg.b rfl :), (ar_bdd u2Sg.b rfl :)⟩
/-- **RCA₀ derives both from the finite form for terms.** -/
theorem ftm_spi1_prv : Prv RCA (Ftm.ftmSent ⟹ sPi1) := Fnf.Pit.prv_impl fun 𝔐 M h => (tru_sPi1 𝔐).mpr ((tru_sSent 𝔐).mp (sat_imp.mp (Ftm.ftm_s_prv.sound 𝔐 (rca_iff.mpr M)) h))
theorem ftm_u2pi1_prv : Prv RCA (Ftm.ftmSent ⟹ u2Pi1) := Fnf.Pit.prv_impl fun 𝔐 M h => (tru_u2Pi1 𝔐).mpr ((tru_u2Sent 𝔐).mp (sat_imp.mp (Ftm.ftm_u2_prv.sound 𝔐 (rca_iff.mpr M)) h))
/-- **They are true on ℕ.** -/
theorem spi_nat : Syn.Tru standard sPi1 ∧ Syn.Tru standard u2Pi1 := ⟨(tru_sPi1 _).mpr ((tru_sSent _).mp Std.sSent_nat), (tru_u2Pi1 _).mpr ((tru_u2Sent _).mp Std.u2Sent_nat)⟩
end LogicUnity.CrossRepo.WeakBase.Gts.Pit
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Pit.s_pi1_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Pit.u2_pi1_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Pit.spi_nat
