import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen

/-!
# WEAK BASE: the well-order of the canonical codes, said for expressions

An expression is the seed or ⟨n;p,q;s⟩; the comparator is `cE`. `HP 0 u`: from outside to inside the stages of u do not fall, each term of each sum in u has an atom, and each sum is sorted and has exponents in normal form.
* `neSent`: no sequence of such expressions descends.
* **`nd_ne_iff_prv`: RCA₀ derives `ndSent ⟺ neSent`**. A source p goes to its value `cp 0 p`, an expression u to the source `rea 0 u`; printing and reading are in `src_code`. **`gf_ne_iff_prv`: RCA₀ derives `gfSent ⟺ neSent`.**
What `neSent` says in ℕ: `RoadWeakBaseExprCodStd`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The formulas -/

/-- x is hereditarily sorted, with exponents in normal form. -/
def dGo : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Go (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R (tl x)) (by dfr [DfF.tm, DfF.op, DfF.xp, DfO.app2 dST, dNF.ap1])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_go) (fun _ _ _ => go_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (tl_lt e)]

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- `HP` and `HS` as one class; m is a pair of a mark (0 for expressions, 1 for sums) and a stage. -/
def Hx (m x : 𝔐.N) : Prop := (fst m = 0 ∧ HP (snd m) x) ∨ (fst m = 1 ∧ HS (snd m) x)
theorem sig_hx : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Hx (v 0) (v 1) := by unfold Hx; rdd [sig_hp.ap2, sig_hs.ap2]
def HStep (R : 𝔐.N → 𝔐.N → Prop) (m x : 𝔐.N) : Prop :=
  (fst m = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ snd m ≤ hd x ∧ R (RCA0.pair 0 (hd x)) (t1 x) ∧ R (RCA0.pair 0 (hd x)) (t2 x) ∧ R (RCA0.pair 1 (hd x)) (t3 x) ∧ Go (t3 x))) ∨
  (fst m = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ R (RCA0.pair 0 (snd m)) (ato x) ∧ R (RCA0.pair 1 (snd m)) (tl x)))
theorem hx_iff {m x : 𝔐.N} : Hx m x ↔ HStep Hx m x := by
  have a (i y : 𝔐.N) : Hx (RCA0.pair 0 i) y ↔ HP i y := by simp [Hx, one_ne.symm]
  have b (i y : 𝔐.N) : Hx (RCA0.pair 1 i) y ↔ HS i y := by simp [Hx, one_ne]
  simp only [HStep, a, b]
  exact or_congr (and_congr_right fun _ => hp_iff) (and_congr_right fun _ => hs_iff)
end

def dHx : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Hx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R m x => HStep R m x) (by unfold HStep; dfr [DfF.mv, DfF.op, DfF.ato, dGo.ap1]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_hx) (fun _ _ _ _ => hx_iff) fun 𝔐 _ R R' m x h => by
    by_cases e : x = 0
    · simp [HStep, e]
    · rw [HStep, HStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
/-- u is an expression in which the stages do not fall from outside to inside and all sums are sorted. -/
def dHP : Df (n := 1) (k := 0) fun 𝔐 _ v _ => HP 0 (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ m x => Hx m x) dHx (.pair .zero .zero) (.var 0)).cast fun 𝔐 _ v _ => by simp [Hx, one_ne.symm]

/-- No sequence of such expressions descends. -/
def dNe : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, HP 0 (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => HP 0 u) (E := fun _ _ u v => cE u v = .lt) dHP dMoLt
/-- **No sequence of expressions descends in which the stages do not fall from outside to inside and all sums are sorted**, as a sentence. -/
def neSent : Sentence := dNe.φ
/-- **What `neSent` says in a model of RCA₀.** -/
theorem tru_neSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 neSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, HP 0 (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dNe.tru_iff 𝔐

/-! ### Expressions, sources, codes -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **A descending sequence of legal sources has descending values, and expressions are the values of legal sources**, in every model of RCA₀. -/
theorem src_expr : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n)) ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, HP 0 (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  refine not_congr ⟨fun ⟨F, f, l, d⟩ => ?_, fun ⟨F, f, c, d⟩ => ?_⟩
  · obtain ⟨G, h, e⟩ := comp_fun f (g := fun p => cp 0 p) (by rdd [fn_cp.app2])
    exact ⟨G, h, fun n => by rw [e]; exact hp_cp (l n) 0, fun n => by rw [e, e]; exact d n⟩
  · obtain ⟨G, h, e⟩ := comp_fun f (g := fun u => rea 0 u) (by rdd [fn_rea.app2])
    exact ⟨G, h, fun n => by rw [e]; exact (Urd.leg_rea_real _ _).1 (c n), fun n => by rw [e, e, sLt, rea_eq (c _), rea_eq (c _)]; exact d n⟩
/-- **In every model of RCA₀**: no sequence of canonical codes descends iff no sequence of expressions does. -/
theorem nd_ne_model : (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, HP 0 (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := src_code.symm.trans src_expr
end

/-- **RCA₀ derives: no sequence of canonical codes descends iff no sequence of expressions descends.** -/
theorem nd_ne_iff_prv : Prv RCA (ndSent ⟺ neSent) := (dNd.iff dNe).prv fun _ _ => nd_ne_model
/-- **RCA₀ derives: Kruskal's theorem for the terms over one constant, one symbol with one place and one with three places holds iff no sequence of expressions descends.** -/
theorem gf_ne_iff_prv : Prv RCA (gfSent ⟺ neSent) := (dGgf.iff dNe).prv fun 𝔐 _ => (gf_nd_model 𝔐).trans nd_ne_model
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nd_ne_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.gf_ne_iff_prv
