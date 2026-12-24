import LogicUnity.CrossRepo.RoadWeakBaseFnfAri

/-!
# WEAK BASE: "the usual Peano arithmetic does not derive ⊥" without a set variable

`paSent` of `RoadWeakBaseGtzHilSen` has quantifiers over sets. Here is the same statement in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses for `nxt`, `Hf`, `fml`, `HDer`, with tables that are numbers.

* **`paArSent`**, **`ar_pa`**: the sentence, and that it has no set variable. **`tru_paArSent`**: what it says in every model of RCA₀. `pa_ar_prv`: RCA₀ derives that it is equivalent to `paSent`.
* **`ffmAr_paAr_prv`**: RCA₀ derives that the finite form of covering implies it; no set variable occurs in the implication (`ar_impPa`). `nd_paAr_prv`: the same from `ndSent`.
* `paArSent_nat`: true on ℕ.

Not claimed: a bound on the quantifiers.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Hil

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

section
variable {n k : ℕ}
/-- A formula of the class `Df` that is known to have no set variable. -/
def Af.of {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} (h : Uni.Df P) (a : A1 h) : Af P := ⟨h.φ, h.sat, a⟩
def AfF.of {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : Uni.DfF F) (a : A2 h) : AfF F := ⟨⟨h.d.φ, h.d.sat, a⟩⟩
end

open Classical in
/-- **A relation with one argument given by its clauses.** -/
def Af.reco {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → Prop) → 𝔐.N → Prop)
    (h : Af (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun x => Fnf.tv (v 1) x = 1) (v 0))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, P 𝔐 x ↔ T 𝔐 (P 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' x, (∀ y, y < x → (R y ↔ R' y)) → (T 𝔐 R x ↔ T 𝔐 R' x)) :
    Af (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) :=
  (Af.eqF (AfF.reco (F := fun 𝔐 _ x => if P 𝔐 x then 1 else 0) (fun 𝔐 _ G x => if T 𝔐 (fun y => G y = 1) x then 1 else 0) (.ite h .one .zero) (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ x => by
      have e (x : 𝔐.N) : ((if P 𝔐 x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 x := by by_cases c : P 𝔐 x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' x l => by simp only [loc 𝔐 (fun x => G x = 1) (fun x => G' x = 1) x fun y a => by rw [l y a]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) <;> simp [c, one_ne.symm]

namespace Num
section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : AfF F) (l : AfF G) (m : AfF H)
def gL (j : ℕ) : AfF (n := n) (k := k) fun 𝔐 _ _ _ => (L j : 𝔐.N) := .of (dfL j) (ar_L j)
def gnd (j : ℕ) : AfF fun 𝔐 _ v V => nd j (F 𝔐 v V) (G 𝔐 v V) := .cons (gL j) (.cons h l)
def gndN : AfF fun 𝔐 _ v V => ndN (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons h (.cons l m)
def gp1 : AfF fun 𝔐 _ v V => p1 (F 𝔐 v V) := h.tl.hd
def gp2 : AfF fun 𝔐 _ v V => p2 (F 𝔐 v V) := h.tl.tl
def gBin : Af fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; afr [gL]
def gQu : Af fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; afr [gL]
def gLf : Af fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; afr [gL]
def gins : AfF fun 𝔐 _ v V => Gtz.ins (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ t k x => Gtz.ins t k x) (.of (afins (.var 0) (.var 1) (.var 2)) (ar_ins (.var _) (.var _) (.var _))) h l m
def gTm : Af fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ k x => Tm k x) (.of (afTm (.var 0) (.var 1)) (ar_Tm (.var _) (.var _))) h l
def gOc : Af fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ k x => Oc k x) (.of (afOc (.var 0) (.var 1)) (ar_Oc (.var _) (.var _))) h l
end

open Classical in
def dnxt : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => nxt (v 0) (v 1) :=
  .recp (fun 𝔐 _ R k x => if x = 0 then 0 else if Lf (hd x) then nxtG 0 k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + 1) (p1 x)) 0 else 0)
    (by unfold nxtG; afr [gL, gnd, gLf, gBin, gQu, gndN, gp1, gp2]) (fun _ _ k _ => k + 1) (fun _ _ => .add (.var 0) (.const _)) (fun _ _ => fn_nxt) (fun _ _ k x => nxt_def k x) fun _ _ G G' k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) le_rfl, h k _ (p1_lt e) le_self_add, h k _ (p2_lt e) le_self_add]
def dHf : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (v 0) (v 1) :=
  .rec2 (P := fun _ _ k A => Hf k A) (fun _ _ R k A => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ R k (p1 A) ∧ R k (p2 A)) ∨ (A = Al (p1 A) ∧ R (k + 1) (p1 A))) (by afr [gTm, gnd, gp1, gp2])
    (fun _ _ _ x => x) (fun _ _ k x => k + 1 + x) (fun _ _ => .var 1) (fun _ _ => .add (.add (.var 0) (.const _)) (.var 1)) (fun _ _ => sig_hf) (fun _ _ _ _ => hf_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h k _ (p1_lt e) (le_self_add.trans le_self_add) ((p1_lt e).le.trans le_add_self), h k _ (p2_lt e) (le_self_add.trans le_self_add) ((p2_lt e).le.trans le_add_self),
          h (k + 1) _ (p1_lt e) le_self_add ((p1_lt e).le.trans le_add_self)]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def gnxt (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => nxt (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => nxt X l) dnxt h l
def gHf (h : AfF F) (l : AfF G) : Af fun 𝔐 _ v V => Hf (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Hf X l) dHf h l
end
def dfml : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => fml (v 0) := by
  unfold fml axf q1 q2 q3 q4; afr [gL, gnd, gins, gnxt]
def gfml {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : AfF F) : AfF fun 𝔐 _ v V => fml (F 𝔐 v V) := .app1 (F := fun _ _ x => fml x) dfml h
/-- **"d is a derivation of the usual system."** -/
def dHDer : Af (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => HDerT R x) (by unfold HDerT axc hAx hMp hGen dn q1 q2 q3 q4 q5; afr [gL, gnd, gins, gTm, gHf, gOc, gfml])
    (fun _ _ => sig_hder) (fun _ _ _ => hder_iff) fun _ _ _ _ _ h => hderT_loc h
end Num

def aPa : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa :=
  (Af.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => HDer d ∧ fml d = Fa) (.and Num.dHDer (.eqF Num.dfml (Num.gnd (Num.gnd .zero .zero 0) (Num.gnd .zero .zero 0) 7)))).not
/-- **The usual Peano arithmetic does not derive ⊥**, as a sentence without a set variable. -/
def paArSent : Sentence := aPa.φ
/-- **`paArSent` has no set variable, free or bound.** -/
theorem ar_pa : Ar paArSent = true := aPa.ar
/-- **What `paArSent` says in a model of RCA₀.** -/
theorem tru_paArSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 paArSent ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := aPa.df.tru_iff 𝔐
/-- RCA₀ derives that it is equivalent to `paSent`. -/
theorem pa_ar_prv : Prv RCA (paSent ⟺ paArSent) := (dPa.iff aPa.df).prv fun _ _ => Iff.rfl
/-- **RCA₀ derives: the finite form of covering implies that the usual Peano arithmetic does not derive ⊥.** Both sentences have no set variable. -/
theorem ffmAr_paAr_prv : Prv RCA (ffmArSent ⟹ paArSent) := Uni.prv_imp aFfm.df aPa.df fun _ _ h ⟨_, hd, b⟩ => pat_of_ffm h (hder_bot hd b)
theorem ar_impPa : Ar (ffmArSent ⟹ paArSent) = true := Af.ar2 ar_ffm ar_pa
/-- The same from "no sequence of canonical codes descends". -/
theorem nd_paAr_prv : Prv RCA (Uni.ndSent ⟹ paArSent) := Uni.prv_imp Uni.dNd aPa.df fun _ _ w ⟨_, hd, b⟩ => pat_of_eps (eps_nd_cod w) (hder_bot hd b)
/-- True on ℕ. -/
theorem paArSent_nat : Syn.Tru standard paArSent := (tru_paArSent _).mpr ((tru_paSent _).mp paSent_nat)
end
end LogicUnity.CrossRepo.WeakBase.Fnf
