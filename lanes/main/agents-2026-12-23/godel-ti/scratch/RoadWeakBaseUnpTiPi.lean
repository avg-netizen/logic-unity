import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseRamSnt

/-!
# WEAK BASE, the system S + TI: its derivations as ∃x θ, and its consistency without quantifiers over sets

* `pcV`, `pvLt`, `pNFV`, **`pLt`**: the comparison of the notations below φ(1,0,0,0), "x is a notation", "x ≺ y", in the class `Pf` of `RoadWeakBasePitArr`: in all models of RCA₀ one formula ∃x θ with θ bounded, and one for the negation.
* **`sDer`**, `pVK`: the same for "d is a derivation of S + TI from the axioms V" (`Ram.Der V d`), and for the list `VK K` of its axioms.
* **`tiPi1`**: "no derivation of the empty sequent", as a sentence ∀x θ, θ bounded, without set variables. **`ti_pi1_prv`**: RCA₀ derives that it is equivalent to `tiSent`.

Made from `RoadWeakBaseUnpSetPi` by a script.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (recA relA hL hnd hp1 hp2 hndN PfS)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def pa1 (h : PfF F) : PfF fun 𝔐 _ v V => a1 (F 𝔐 v V) := h.hd.hd
def pa2 (h : PfF F) : PfF fun 𝔐 _ v V => a2 (F 𝔐 v V) := h.hd.tl.hd
def pa3 (h : PfF F) : PfF fun 𝔐 _ v V => a3 (F 𝔐 v V) := h.hd.tl.tl
def ppt (h : PfF F) : PfF fun 𝔐 _ v V => pt (F 𝔐 v V) := .cons h.hd .zero
end
open Classical in
/-- **The comparison of notations**, by its clauses. -/
def pcV : PfO (n := 2) (k := 0) fun _ _ v _ => cV (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cV a b)) (fun _ _ G a b => onum (CV (fun a b => ofnum (G a b)) a b))
    (by simp only [CV, TV, U2]; pfr [pa1, pa2, pa3, ppt]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cV.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cV_def])
    (fun _ _ G G' a b h => congrArg onum (CV_congr fun x y l => by rw [h _ _ l (le_self_add.trans l.le) (le_add_self.trans l.le)])))
/-- "x is before y." -/
def pvLt : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => vLt (v 0 : 𝔐.N) (v 1) := by unfold vLt; pfr [PfO.app2 pcV]
/-- **"x is a notation in normal form."** -/
def pNFV : Fnf.Pf (n := 1) (k := 0) fun 𝔐 _ v _ => NFV (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (R (a1 x) ∧ R (a2 x) ∧ R (a3 x) ∧ R (tl x)) ∧
      (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ ¬ cV (pt (tl x)) (pt x) = .gt))
    (by simp only [tv]; pfr [pa1, pa2, pa3, ppt, PfO.app2 pcV])
    (fun _ _ => sig_nfv) (fun _ _ _ => nfv_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (a1_lt e), h _ (a2_lt e), h _ (a3_lt e), h _ (tl_lt e)]
/-- **"x and y are notations and x is before y."** -/
def pLt : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => chi (v 0 : 𝔐.N) (v 1) = 1 :=
  (Fnf.Pf.and (pNFV.ap1 (P := fun _ _ x => NFV x) (.var 0)) (.and (pNFV.ap1 (P := fun _ _ x => NFV x) (.var 1)) pvLt)).cast fun _ _ _ _ => chi_one.symm
/-- The terms: a constant for each number, and χ(s, t). -/
def pTm : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Tm (v 0) (v 1) :=
  .rec2 (fun _ _ R k t => t = cst (p1 t) ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t) ∨ t = Ch (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by pfr [hnd, hp1, hp2])
    (fun _ _ _ x => x) (fun _ _ k x => k + x) (.var 1) (.add (.var 0) (.var 1)) (fun _ _ => sig_tm) (fun _ _ _ _ => tm_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e) le_self_add ((p1_lt e).le.trans le_add_self), h _ _ (p2_lt e) le_self_add ((p2_lt e).le.trans le_add_self)]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def pfTm (h : PfF F) (l : PfF G) : Fnf.Pf fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Tm X l) pTm h l
def pfVn (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Vn (F 𝔐 v V) := pNFV.ap1 (P := fun _ _ x => NFV x) h
end

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def sfBin (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; pfr [hL]
def sfQu (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; pfr [hL]
def sfQn (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Qn (F 𝔐 v V) := by delta Qn; pfr [hL]
def sfQs (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Qs (F 𝔐 v V) := by delta Qs; pfr [hL]
def sfLf (h : PfF F) : Fnf.Pf fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; pfr [hL]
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
def sOc : Fnf.Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Oc q x) (fun _ _ R a k x => x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (R k (p1 x) ∨ R k (p2 x))) ∨ (Qu (hd x) ∧ R k (p1 x)))) (by pfr [hL, hnd, sfBin, sfQu, hp1, hp2])
    (fun _ _ => sig_oc.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => oc_iff) fun _ _ R R' a k x h => and_congr_right fun e => by rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def sfins (b : Bool) (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => ins b (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ q k x => sbR fn_insG fn_ndN q k x) sins (.pair (sfvl b) h) l m
def sfng (h : PfF F) : PfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app1 (F := fun _ _ x => ng x) sng h
def sfsh (h : PfF F) : PfF fun 𝔐 _ v V => sh (F 𝔐 v V) := .app1 (F := fun _ _ x => sh x) ssh h
def sfOc (h : PfF F) (l : PfF G) : Fnf.Pf fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Oc q x) sOc h .zero l
def sfpb (h : PfF F) : PfF fun 𝔐 _ v V => pbd (F 𝔐 v V) := by unfold pbd; pfr
end
/-- The formulas of S; the two counts as one number. -/
def sFm' : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Fm (fst (v 0)) (snd (v 0)) (v 1) :=
  .rec2 (P := fun _ _ p A => Fm (fst p) (snd p) A) (fun _ _ R p A => WT false (fun k j x => R (pair k j) x) (fst p) (snd p) A)
    (by unfold WT SwT TT; simp only [Bool.false_eq_true, if_false]; pfr [pfTm, hnd, hp1, hp2, sfsh])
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
def sfFm (h : PfF F) (l : PfF G) (m : PfF H) : Fnf.Pf fun 𝔐 _ v V => Fm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (Fnf.Pf.ap2 (P := fun _ _ p A => Fm (fst p) (snd p) A) sFm' (.pair h l) m).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
def sfSt (h : PfF F) (l : PfF G) (m : PfF H) : Fnf.Pf fun 𝔐 _ v V => St (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by
  unfold St Sw SwT; simp only [Bool.false_eq_true, if_false]; pfr [hnd, hp1, sfFm, sfsh]
end
open Classical in
def snee : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .reco (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT xsl Pb q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afaxl, Fnf.Pit.afrem, Fnf.Pit.afapp, sfins, sfng]) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]
def sfnee {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app1 (F := fun _ _ x => nee x) snee h
def sFresh : PfS fun _ _ => Fresh :=
  .and (.not (sfOc (.var 0) (.var 1))) (.ball (n := 3) (k := 0) (B := fun _ _ v _ => v 2) (R := fun _ _ v X _ => Mem X (v 2) → ¬ Oc (v 0) X) (.var 2) (.imp (Fnf.Pit.afMem (.var 0) (.var 3)) (.not (sfOc (.var 1) (.var 0)))))
/-- **"d is a derivation of S + TI from the axioms V."** -/
def sDer : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R V x => StepT V nee (R V) x)
    (by unfold StepT Ix Pb dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dTi dVx dn q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afrem, Fnf.Pit.afMem, sfins, sfng, pfTm, pfVn, sfFm, sfSt, sfnee, Fnf.Pf.ap3 sFresh])
    (fun _ _ _ x => x) (fun _ _ V x => V + x) (.var 1) (.add (.var 0) (.var 1))
    (fun _ _ => sig_der) (fun 𝔐 _ V x => der_iff.trans (stepT_congr (V := V) (N := need) (N' := nee) (D := Der V) (fun _ h => der_nee h) x)) fun _ _ _ _ _ _ h => stepT_loc fun y l => h _ y l le_self_add (l.le.trans le_add_self)
/-- The code of a term, of a clause, of a list of clauses is a fixed number. -/
def ptc {n k : ℕ} : ∀ t : Tt, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (tc t : 𝔐.N)
  | .v i => hnd 1 (hL i) .zero | .z => hnd 0 .zero .zero | .s x => hnd 3 (ptc x) .zero | .ad x y => hnd 4 (ptc x) (ptc y) | .mu x y => hnd 5 (ptc x) (ptc y) | .xc x y => hnd 19 (ptc x) (ptc y)
def plc {n k : ℕ} : ∀ l : Tt.Li, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (lc l : 𝔐.N)
  | (true, s, t) => hnd 6 (ptc s) (ptc t) | (false, s, t) => hnd 7 (ptc s) (ptc t)
def pcc {n k : ℕ} : ∀ c : List Tt.Li, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (cc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (plc l) (pcc c)
def pkc {n k : ℕ} : ∀ c : List (List Tt.Li), PfF (n := n) (k := k) fun 𝔐 _ _ _ => (kc c : 𝔐.N)
  | [] => .zero | l :: c => .cons (pcc l) (pkc c)
open Classical in
/-- The axioms `VK K`. -/
def pVK : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => VK (v 0) :=
  .reco (fun _ _ R x => if x = 0 then kc cla else cons (nsq (pd x)) (R (pd x))) (by unfold nsq; pfr [pkc cla, hnd]) (fun _ _ => fn_VK) (fun _ _ x => VK_def x) fun _ _ G G' x h => by
    by_cases e : x = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]
/-- "d is a derivation of the empty sequent from `VK K`." -/
def tDec : Fnf.Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Der (VK (v 1)) (v 0) ∧ need (v 0) = 0 :=
  (Fnf.Pf.and (.ap2 (P := fun _ _ V d => Der V d) sDer (pVK.app1 (.var 1)) (.var 0)) (.eqF (sfnee (.var 0)) .zero)).cast fun 𝔐 _ v _ => and_congr_right fun h => by rw [der_nee h]
def tSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 :=
  .ex (R := fun 𝔐 _ _ K _ => ∃ d : 𝔐.N, Der (VK K) d ∧ need d = 0) (.ex (n := 1) (R := fun 𝔐 _ v d _ => Der (VK (v 0)) d ∧ need d = 0) tDec.pos)
/-- **S + TI has no derivation of the empty sequent**, as a sentence ∀x θ. -/
def tiPi1 : Sentence := (∼tSg.θ).all
/-- **The shape**: ∀x θ with a bounded formula θ without set variables. -/
theorem tiPi1_shape : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ tiPi1 = θ.all := ⟨_, .not tSg.b, rfl⟩
/-- **What it says in a model of RCA₀.** -/
theorem tru_tiPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 tiPi1 ↔ ¬ ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := Fnf.Pit.tru_pi1 tSg 𝔐
/-- **RCA₀ derives: `tiSent` is equivalent to the sentence `tiPi1` of the form ∀x θ.** -/
theorem ti_pi1_prv : Prv RCA (tiSent ⟺ tiPi1) := Fnf.Pit.prv_eqv fun 𝔐 _ => (tru_tiSent 𝔐).trans (tru_tiPi1 𝔐).symm
/-- No set variable. -/
theorem ar_tiPi1 : Gtz.Ar tiPi1 = true := (Fnf.Pit.ar_bdd tSg.b rfl :)
end
end LogicUnity.CrossRepo.WeakBase.Ram.Pit
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Pit.ti_pi1_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Pit.pLt
