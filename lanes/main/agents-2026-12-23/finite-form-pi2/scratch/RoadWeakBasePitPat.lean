import LogicUnity.CrossRepo.RoadWeakBasePitArr
import LogicUnity.CrossRepo.RoadWeakBaseFnfPa

/-!
# WEAK BASE: "d is a derivation of PAT" and "d is a derivation of the usual Peano arithmetic" are decidable

* **`aDer`**, `afnee`: "d is a derivation of PAT" (`Der`) and its number `nee d` in the class `Pf` of `RoadWeakBasePitArr`; **`dHDer`**, `dfml`: the same for the usual system on codes (`HDer`, `fml`). The clauses are those of `RoadWeakBaseGtzAri` and `RoadWeakBaseFnfPa`, carried over by a change of names; the names are the same, in the namespace `Fnf.Pit`.
* `recA`: a function given by its clauses; the quantifiers of the condition on the table are bounded.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding aapp ains ang arem aMem aOc aTm aFm anee aFresh aDer aPat recA relA afBin afQu afLf afinsG afaxl afapp afins afng afrem afMem afOc afTm afFm afnee
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil hiding dnxt dHf dfml dHDer

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

/-- **A function given by its clauses, with a bounded condition on the table.** T computes F q k x from values F q k' x' with x' < x and k' + x' ≤ k + x. The formula says: some number s codes a table that satisfies the clauses for all k' + x' ≤ k + x, and y is its entry at (k, x). -/
def recA {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x)) (v 0) (v 1) (v 2))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => F 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] q k x, F 𝔐 q k x = T 𝔐 (F 𝔐 q) q k x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' q k x, (∀ k' y, y < x → k' + y ≤ k + x → G k' y = G' k' y) → T 𝔐 G q k x = T 𝔐 G' q k x) :
    PfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) :=
  .ofSg ((Sg.ex (n := 4) (k := 0) (R := fun 𝔐 _ v s _ => (∀ k, k < v 2 + v 3 + 1 → ∀ x, x < v 2 + v 3 + 1 → k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3)))
    (Pf.and (.ball (B := fun 𝔐 _ v _ => v 3 + v 4 + 1) (R := fun 𝔐 _ v k _ => ∀ x, x < v 3 + v 4 + 1 → k + x ≤ v 3 + v 4 → ent (v 0) (pair k x) = T 𝔐 (fun k x => ent (v 0) (pair k x)) (v 2) k x) (.add (.add (.var 3) (.var 4)) .one)
      (.ball (B := fun 𝔐 _ v _ => v 4 + v 5 + 1) (R := fun 𝔐 _ v x _ => v 0 + x ≤ v 4 + v 5 → ent (v 1) (pair (v 0) x) = T 𝔐 (fun k x => ent (v 1) (pair k x)) (v 3) (v 0) x) (.add (.add (.var 4) (.var 5)) .one)
        (.imp (.leF (.add (.var 1) (.var 0)) (.add (.var 5) (.var 6))) (.eqF (.ent (.var 2) (.pair (.var 1) (.var 0))) ⟨h.d.ren (m := 8) (l := 0) ![0, 5, 2, 1, 3] id⟩))))
      (.eqF (.var 1) (.ent (.var 0) (.pair (.var 3) (.var 4))))).pos).cast fun 𝔐 _ v _ => by
    change (∃ s : 𝔐.N, (∀ k, k < v 2 + v 3 + 1 → ∀ x, x < v 2 + v 3 + 1 → k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3))) ↔ v 0 = F 𝔐 (v 1) (v 2) (v 3)
    have f := fn 𝔐
    constructor
    · rintro ⟨s, a', b⟩
      have a : ∀ k x, k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x := fun k x l => a' k ((lt_succ_le _ _).mpr (le_self_add.trans l)) x ((lt_succ_le _ _).mpr (le_add_self.trans l)) l
      have key : ∀ x k, k + x ≤ v 2 + v 3 → ent s (pair k x) = F 𝔐 (v 1) k x := by
        refine strong2 (R := fun x k => k + x ≤ v 2 + v 3 → ent s (pair k x) = F 𝔐 (v 1) k x) (by rdd [f.app3]) fun x ih k l => ?_
        rw [a k x l, cl]; exact loc 𝔐 _ _ _ _ _ fun k' y hy l' => ih y hy k' (l'.trans l)
      exact b.trans (key _ _ le_rfl)
    · intro e
      have g : Fn fun w : Fin 1 → 𝔐.N => F 𝔐 (v 1) (fst (w 0)) (snd (w 0)) := by rdd [f.app3]
      have E (k x : 𝔐.N) (l : k + x ≤ v 2 + v 3) : ent (mkS (pair 0 (v 2 + v 3 + 1)) fun c => F 𝔐 (v 1) (fst c) (snd c)) (pair k x) = F 𝔐 (v 1) k x := by
        rw [(mkS_spec g _).2.2 _ (pair_lt (by rw [_root_.zero_add]; exact (lt_succ_le _ _).mpr l)), fst_pair, snd_pair]
      refine ⟨mkS (pair 0 (v 2 + v 3 + 1)) fun c => F 𝔐 (v 1) (fst c) (snd c), fun k _ x _ l => ?_, by rw [E _ _ le_rfl]; exact e⟩
      rw [E k x l, cl]; exact loc 𝔐 _ _ _ _ _ fun k' y _ l' => (E k' y (l'.trans l)).symm)

open Classical in
/-- The same for a relation. -/
def relA {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → 𝔐.N → Prop)
    (h : Pf (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x) = 1) (v 0) (v 1) (v 2))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] q k x, P 𝔐 q k x ↔ T 𝔐 (P 𝔐 q) q k x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' q k x, (∀ k' y, y < x → k' + y ≤ k + x → (R k' y ↔ R' k' y)) → (T 𝔐 R q k x ↔ T 𝔐 R' q k x)) :
    Pf (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) :=
  (Pf.eqF (recA (F := fun 𝔐 _ q k x => if P 𝔐 q k x then 1 else 0) (fun 𝔐 _ G q k x => if T 𝔐 (fun k x => G k x = 1) q k x then 1 else 0) (.ite h .one .zero) (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ q k x => by
      have e (k x : 𝔐.N) : ((if P 𝔐 q k x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 q k x := by by_cases c : P 𝔐 q k x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' q k x l => by simp only [loc 𝔐 (fun k x => G k x = 1) (fun k x => G' k x = 1) q k x fun k' y a b => by rw [l k' y a b]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) (v 1) (v 2) <;> simp [c, one_ne.symm]

section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def hL : ∀ j : ℕ, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (L j : 𝔐.N)
  | 0 => .zero
  | j+1 => (hL j).add .one
def hnd (j : ℕ) (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => nd j (F 𝔐 v V) (G 𝔐 v V) := .cons (hL j) (.cons h l)
def hp1 (h : PfF F) : PfF fun 𝔐 _ v V => p1 (F 𝔐 v V) := h.tl.hd
def hp2 (h : PfF F) : PfF fun 𝔐 _ v V => p2 (F 𝔐 v V) := h.tl.tl
def hndN (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => ndN (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons h (.cons l m)
abbrev PfS (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop) := Pf (n := 3) (k := 0) fun 𝔐 _ v _ => S 𝔐 (v 0) (v 1) (v 2)
end

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afBin (h : PfF F) : Pf fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; pfr [hL]
def afQu (h : PfF F) : Pf fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; pfr [hL]
def afLf (h : PfF F) : Pf fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; pfr [hL]
def afinsG (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => insG (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by delta insG; pfr [hL, hp1]
def afaxl (h : PfF F) (l : PfF G) (m : PfF H) (o : PfF K) (p : PfF M) : PfF fun 𝔐 _ v V => axl (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) (M 𝔐 v V) := by delta axl; pfr [hL, hnd]
end

open Classical in
def aapp : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => app (v 2) (v 0) :=
  recA (F := fun _ _ q _ x => app x q) (fun _ _ G q k x => if x = 0 then q else cons (hd x) (G k (tl x))) (by pfr) (fun _ _ => fn_app.app2 (.var 2) (.var 0)) (fun _ _ q k x => app_ex.choose_spec.2 x q) fun _ _ G G' q k x h => by
    by_cases e : x = 0
    · simp [e]
    · simp only [h _ _ (tl_lt e) (le_k (tl_lt e))]
open Classical in
def ains : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => Gtz.ins (v 0) (v 1) (v 2) :=
  recA (F := fun _ _ q k x => Gtz.ins q k x) (fun _ _ R q k x => if x = 0 then 0 else if Lf (hd x) then insG q k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + 1) (p1 x)) 0 else 0)
    (by pfr [afLf, afBin, afQu, afinsG, hndN, hp1, hp2]) (fun _ _ => Gtz.fn_ins) (fun _ _ q k x => (sub_ex fn_insG fn_ndN).choose_spec.2 q k x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e)), h _ _ (p1_lt e) (le_k1 e (p1_lt e))]
open Classical in
def ang : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => ng (v 2) :=
  recA (F := fun _ _ _ _ x => ng x) (fun _ _ R _ k x => if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (R k (p1 x)) (R k (p2 x)) else if hd x = L 9 then An (R k (p1 x)) (R k (p2 x)) else if hd x = L 10 then Ex' (R k (p1 x)) else if hd x = L 11 then Al (R k (p1 x)) else 0)
    (by pfr [hL, hnd, hp1, hp2]) (fun _ _ => fn_ng.app1 (.var 2)) (fun _ _ _ _ x => ng_def x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
open Classical in
def arem : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => Gtz.rem (v 0) (v 2) :=
  recA (F := fun _ _ q _ x => Gtz.rem q x) (fun _ _ R q k l => if l = 0 then 0 else if hd l = q then R k (tl l) else cons (hd l) (R k (tl l))) (by pfr) (fun _ _ => fn_rem.app2 (.var 0) (.var 2)) (fun _ _ X _ l => rem_def X l) fun _ _ G G' q k l h => by
    by_cases e : l = 0
    · simp [e]
    · simp only [h _ _ (tl_lt e) (le_k (tl_lt e))]
def aMem : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Mem (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Mem q x) (fun _ _ R q k l => l ≠ 0 ∧ (q = hd l ∨ R k (tl l))) (by pfr) (fun _ _ => sig_mem.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => mem_iff) fun _ _ R R' q k l h =>
    and_congr_right fun e => by rw [h _ _ (tl_lt e) (le_k (tl_lt e))]
def aOc : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Oc q x) (fun _ _ R a k x => x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (R k (p1 x) ∨ R k (p2 x))) ∨ (Qu (hd x) ∧ R k (p1 x)))) (by pfr [hL, afBin, afQu, hp1, hp2])
    (fun _ _ => sig_oc.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => oc_iff) fun _ _ R R' a k x h => and_congr_right fun e => by rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
def aTm : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Tm (v 1) (v 2) :=
  relA (P := fun _ _ _ k x => Tm k x) (fun _ _ R _ k t => t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by pfr [hnd, hp1, hp2])
    (fun _ _ => sig_tm.ap2 (.var 1) (.var 2)) (fun _ _ _ _ _ => tm_iff) fun _ _ R R' q k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afapp (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => app (F 𝔐 v V) (G 𝔐 v V) := .app3 (F := fun _ _ q _ x => app x q) aapp l .zero h
def afins (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => Gtz.ins (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ t k x => Gtz.ins t k x) ains h l m
def afng (h : PfF F) : PfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app3 (F := fun _ _ _ _ x => ng x) ang .zero .zero h
def afrem (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => Gtz.rem (F 𝔐 v V) (G 𝔐 v V) := .app3 (F := fun _ _ q _ x => Gtz.rem q x) arem h .zero l
def afMem (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Mem (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Mem q x) aMem h .zero l
def afOc (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Oc q x) aOc h .zero l
def afTm (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ _ k x => Tm k x) aTm .zero h l
end
def aFm : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Fm (v 1) (v 2) :=
  relA (P := fun _ _ _ k x => Fm k x) (fun _ _ R _ k A => ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ R k (p1 A) ∧ R k (p2 A)) ∨
      ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ R (k + 1) (p1 A))) (by pfr [afTm, hnd, hp1, hp2])
    (fun _ _ => sig_fm.ap2 (.var 1) (.var 2)) (fun _ _ _ _ _ => fm_iff) fun _ _ R R' q k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e)), h _ _ (p1_lt e) (le_k1 e (p1_lt e))]
open Classical in
def anee : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => nee (v 2) :=
  recA (F := fun _ _ _ _ x => nee x) (fun _ _ R _ k x => if x = 0 then 0 else needT (R k) x) (by delta needT q1 q2 q3 q4 q5; pfr [hL, hnd, afaxl, afrem, afapp, afins, afng]) (fun _ _ => fn_nee.app1 (.var 2)) (fun _ _ _ _ x => nee_def x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ _ (q4_lt e) (le_k (q4_lt e)), h _ _ (q5_lt e) (le_k (q5_lt e))]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afFm (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Fm (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ _ k x => Fm k x) aFm .zero h l
def afnee (h : PfF F) : PfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app3 (F := fun _ _ _ _ x => nee x) anee .zero .zero h
end
def aFresh : PfS fun _ _ => Fresh := 
  .and (.not (afOc (.var 0) (.var 1))) (.ball (n := 3) (k := 0) (B := fun _ _ v _ => v 2) (R := fun _ _ v X _ => Mem X (v 2) → ¬ Oc (v 0) X) (.var 2) (.imp (afMem (.var 0) (.var 3)) (.not (afOc (.var 1) (.var 0)))))
/-- "d is a derivation of PAT." -/
def aDer : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Der (v 2 : 𝔐.N) :=
  relA (P := fun _ _ _ _ x => Der x) (fun 𝔐 _ R _ k x => StepT Fresh nee (R k) x) (by delta StepT Ix dAx dOr dAnd dEx dAl dInd dCut dn q1 q2 q3 q4 q5; pfr [hL, hnd, afrem, afins, afng, afTm, afFm, afnee, Pf.ap3 aFresh])
    (fun _ _ => sig_der.ap1 (.var 2)) (fun 𝔐 _ _ _ x => der_iff.trans (stepT_congr (S := Fresh) (N := need) (N' := nee) (D := Der) (fun y hy => der_nee hy) x)) fun _ _ R R' q k x h => stepT_loc fun y hy => h _ _ hy (le_k hy)
/-! ### The usual system -/

open Classical in
/-- **A relation with one argument given by its clauses.** -/
def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.Pf.reco {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → Prop) → 𝔐.N → Prop)
    (h : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun x => Fnf.tv (v 1) x = 1) (v 0))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, P 𝔐 x ↔ T 𝔐 (P 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' x, (∀ y, y < x → (R y ↔ R' y)) → (T 𝔐 R x ↔ T 𝔐 R' x)) :
    Pf (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) :=
  (Pf.eqF (PfF.reco (F := fun 𝔐 _ x => if P 𝔐 x then 1 else 0) (fun 𝔐 _ G x => if T 𝔐 (fun y => G y = 1) x then 1 else 0) (.ite h .one .zero) (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ x => by
      have e (x : 𝔐.N) : ((if P 𝔐 x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 x := by by_cases c : P 𝔐 x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' x l => by simp only [loc 𝔐 (fun x => G x = 1) (fun x => G' x = 1) x fun y a => by rw [l y a]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) <;> simp [c, one_ne.symm]

section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) (l : PfF G) (m : PfF H)
def gL (j : ℕ) : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (L j : 𝔐.N) := hL j
def gnd (j : ℕ) : PfF fun 𝔐 _ v V => nd j (F 𝔐 v V) (G 𝔐 v V) := .cons (gL j) (.cons h l)
def gndN : PfF fun 𝔐 _ v V => ndN (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons h (.cons l m)
def gp1 : PfF fun 𝔐 _ v V => p1 (F 𝔐 v V) := h.tl.hd
def gp2 : PfF fun 𝔐 _ v V => p2 (F 𝔐 v V) := h.tl.tl
def gBin : Pf fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; pfr [gL]
def gQu : Pf fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; pfr [gL]
def gLf : Pf fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; pfr [gL]
def gins : PfF fun 𝔐 _ v V => Gtz.ins (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ t k x => Gtz.ins t k x) (afins (.var 0) (.var 1) (.var 2)) h l m
def gTm : Pf fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ k x => Tm k x) (afTm (.var 0) (.var 1)) h l
def gOc : Pf fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ k x => Oc k x) (afOc (.var 0) (.var 1)) h l
end

open Classical in
def dnxt : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => nxt (v 0) (v 1) :=
  .recp (fun 𝔐 _ R k x => if x = 0 then 0 else if Lf (hd x) then nxtG 0 k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + 1) (p1 x)) 0 else 0)
    (by unfold nxtG; pfr [gL, gnd, gLf, gBin, gQu, gndN, gp1, gp2]) (fun _ _ k _ => k + 1) (.add (.var 0) (.one)) (fun _ _ => fn_nxt) (fun _ _ k x => nxt_def k x) fun _ _ G G' k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) le_rfl, h k _ (p1_lt e) le_self_add, h k _ (p2_lt e) le_self_add]
def dHf : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (v 0) (v 1) :=
  .rec2 (P := fun _ _ k A => Hf k A) (fun _ _ R k A => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ R k (p1 A) ∧ R k (p2 A)) ∨ (A = Al (p1 A) ∧ R (k + 1) (p1 A))) (by pfr [gTm, gnd, gp1, gp2])
    (fun _ _ _ x => x) (fun _ _ k x => k + 1 + x) (.var 1) (.add (.add (.var 0) (.one)) (.var 1)) (fun _ _ => sig_hf) (fun _ _ _ _ => hf_iff) fun _ _ R R' k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h k _ (p1_lt e) (le_self_add.trans le_self_add) ((p1_lt e).le.trans le_add_self), h k _ (p2_lt e) (le_self_add.trans le_self_add) ((p2_lt e).le.trans le_add_self),
          h (k + 1) _ (p1_lt e) le_self_add ((p1_lt e).le.trans le_add_self)]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def gnxt (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => nxt (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ X l => nxt X l) dnxt h l
def gHf (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => Hf (F 𝔐 v V) (G 𝔐 v V) := .ap2 (P := fun _ _ X l => Hf X l) dHf h l
end
def dfml : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => fml (v 0) := by
  unfold fml axf q1 q2 q3 q4; pfr [gL, gnd, gins, gnxt]
def gfml {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => fml (F 𝔐 v V) := .app1 (F := fun _ _ x => fml x) dfml h
/-- **"d is a derivation of the usual system."** -/
def dHDer : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => HDerT R x) (by unfold HDerT axc hAx hMp hGen dn q1 q2 q3 q4 q5; pfr [gL, gnd, gins, gTm, gHf, gOc, gfml])
    (fun _ _ => sig_hder) (fun _ _ _ => hder_iff) fun _ _ _ _ _ h => hderT_loc h
end
end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
