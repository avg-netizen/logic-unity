import LogicUnity.CrossRepo.RoadMixedFastEval
import LogicUnity.CrossRepo.RoadMixedFastParse

/-!
# MIXED, FAST 5: from a source to its expression

`exprF p n` is the library's `toExpr` with a counter (`exprF_eq`): the children of a move are evaluated once and kept in an array, the word is read by `FS.read`, and the sum is computed from the script by `sumF`. The cost model is that of `RoadMixedFastEval`.

`exprF_cost`: for a source that comes from the parser (`Pk`, `Tr`) and has at most `M` rows, the counter is at most `1400 * M ^ 6`.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RoadMixedCost
open Script

/-! ## Sums -/

/-- The charge for one comparison of expressions. -/
def chE (u v : Expr) : ℕ := (2 * u.wt * v.wt + u.wt + v.wt + 1) * (2 * (esz u + esz v) + 3)

/-- The charge for the comparison of two terms of a sum. -/
def chH : Option Expr → NONote → Option Expr → ℕ
  | some u, e, some v => chE u v + 2 * nop e + 1
  | _, e, _ => 2 * nop e + 1

/-- `cnfAddOnto` with counter. -/
def ontoF (o₂ : Option Expr) (e₂ : NONote) (ys : Cnf) : Cnf → Cnf × ℕ
  | [] => (ys, 1)
  | (o₁, e₁) :: t =>
    match cmpOptExp o₁ e₁ o₂ e₂ with
    | .lt => (ys, chH o₁ e₁ o₂ + 1)
    | _ => let r := ontoF o₂ e₂ ys t; ((o₁, e₁) :: r.1, chH o₁ e₁ o₂ + 1 + r.2)

def addF (xs ys : Cnf) : Cnf × ℕ :=
  match ys with
  | [] => (xs, 1)
  | (o₂, e₂) :: _ => ontoF o₂ e₂ ys xs

def chP : Cnf → ℕ
  | [] => 1
  | (_, e) :: _ => nop e + 2

/-- `scriptToCnf` on scripts with stored exponents, with counter; `ks` gives the children. -/
def sumF (d : ℕ) (ks : ℕ → Expr) : FS → Cnf × ℕ
  | .nil => ([], 1)
  | .say p => (if p < d then [(some (ks p), 0)] else [(none, 0)], 1)
  | .seq s t => let a := sumF d ks s; let b := sumF d ks t; let r := addF a.1 b.1; (r.1, a.2 + b.2 + r.2)
  | .loop s e => let a := sumF d ks s; (cnfMulPow a.1 e, a.2 + chP a.1)

theorem ontoF_eq (o₂ : Option Expr) (e₂ : NONote) (ys : Cnf) : ∀ xs, (ontoF o₂ e₂ ys xs).1 = cnfAddOnto o₂ e₂ ys xs
  | [] => rfl
  | (o₁, e₁) :: t => by
    rw [ontoF, cnfAddOnto]
    cases cmpOptExp o₁ e₁ o₂ e₂ with
    | lt => rfl
    | eq => dsimp only; rw [ontoF_eq o₂ e₂ ys t]
    | gt => dsimp only; rw [ontoF_eq o₂ e₂ ys t]

theorem addF_eq (xs ys : Cnf) : (addF xs ys).1 = cnfAdd xs ys := by
  cases ys with
  | nil => rfl
  | cons y ys => exact ontoF_eq _ _ _ _

theorem sumF_eq (d : ℕ) (kids : Fin d → Expr) (ks : ℕ → Expr) (h : ∀ i : Fin d, ks i = kids i) (s : Script) :
    (sumF d ks (ab s)).1 = scriptToCnf d kids s := by
  induction s with
  | nil => rfl
  | say p =>
    rw [ab, sumF, scriptToCnf]; dsimp only
    split
    · next l => rw [h ⟨p, l⟩]
    · rfl
  | seq s t a b => rw [ab, sumF, scriptToCnf]; dsimp only; rw [addF_eq, a, b]
  | loop s e a _ => rw [ab, sumF, scriptToCnf]; dsimp only; rw [a]

/-- Bounds for the terms of a sum: the expressions have at most `K` rows (measured with `c`), the exponents at most `E` terms. -/
def Tm (c K E : ℕ) (s : Cnf) : Prop := ∀ x ∈ s, (∀ u, x.1 = some u → el c u ≤ K) ∧ nsz x.2.1 ≤ E

/-- The charge for one comparison of terms within these bounds. -/
def HH (K E : ℕ) : ℕ := (2 * K * K + K + K + 1) * (2 * (K + K) + 3) + 2 * (3 * E + 4) + 1

variable {c K E : ℕ}

theorem Tm.mono {F : ℕ} {s : Cnf} (h : Tm c K E s) (l : E ≤ F) : Tm c K F s := fun x m => ⟨(h x m).1, (h x m).2.trans l⟩

theorem chE_le {u v : Expr} (hu : el c u ≤ K) (hv : el c v ≤ K) : chE u v ≤ (2 * K * K + K + K + 1) * (2 * (K + K) + 3) := by
  have a := (wt_le c u).trans hu
  have b := (wt_le c v).trans hv
  have a' := (esz_le c u).trans hu
  have b' := (esz_le c v).trans hv
  unfold chE; gcongr

theorem chH_le {o₁ o₂ : Option Expr} {e₁ : NONote} (h1 : ∀ u, o₁ = some u → el c u ≤ K) (he : nsz e₁.1 ≤ E) (h2 : ∀ u, o₂ = some u → el c u ≤ K) :
    chH o₁ e₁ o₂ ≤ HH K E := by
  unfold HH
  rcases o₁ with _ | u <;> rcases o₂ with _ | v <;> simp only [chH, nop]
  · omega
  · omega
  · omega
  · have := chE_le (h1 u rfl) (h2 v rfl); omega

theorem onto_facts {o₂ : Option Expr} {e₂ : NONote} {ys : Cnf} (h2 : ∀ u, o₂ = some u → el c u ≤ K) (hy : Tm c K E ys) : ∀ xs, Tm c K E xs →
    Tm c K E (cnfAddOnto o₂ e₂ ys xs) ∧ (cnfAddOnto o₂ e₂ ys xs).length ≤ xs.length + ys.length ∧ (ontoF o₂ e₂ ys xs).2 ≤ xs.length * (HH K E + 1) + 1
  | [], _ => ⟨hy, by rw [cnfAddOnto]; simp, by rw [ontoF]; simp⟩
  | (o₁, e₁) :: t, h => by
    obtain ⟨a, b, d⟩ := onto_facts h2 hy t fun x m => h x (List.mem_cons_of_mem _ m)
    have z := h _ List.mem_cons_self
    have cc : chH o₁ e₁ o₂ ≤ HH K E := chH_le z.1 z.2 h2
    have long : Tm c K E ((o₁, e₁) :: cnfAddOnto o₂ e₂ ys t) := by
      intro x m
      rcases List.mem_cons.mp m with m | m
      · rw [m]; exact z
      · exact a x m
    rw [cnfAddOnto, ontoF, List.length_cons, Nat.add_mul]
    cases cmpOptExp o₁ e₁ o₂ e₂ with
    | lt => exact ⟨hy, by dsimp only; omega, by dsimp only; omega⟩
    | eq => exact ⟨long, by dsimp only; rw [List.length_cons]; omega, by dsimp only; omega⟩
    | gt => exact ⟨long, by dsimp only; rw [List.length_cons]; omega, by dsimp only; omega⟩

theorem add_facts {xs ys : Cnf} (hx : Tm c K E xs) (hy : Tm c K E ys) :
    Tm c K E (cnfAdd xs ys) ∧ (cnfAdd xs ys).length ≤ xs.length + ys.length ∧ (addF xs ys).2 ≤ xs.length * (HH K E + 1) + 1 := by
  cases ys with
  | nil => exact ⟨hx, by rw [cnfAdd]; simp, by rw [addF]; omega⟩
  | cons y ys => exact onto_facts (hy _ List.mem_cons_self).1 hy xs hx

/-- The terms of the value of a script, and the cost to compute it. -/
theorem sum_facts {N A d : ℕ} {kids : Fin d → Expr} {ks : ℕ → Expr} (h : ∀ i : Fin d, ks i = kids i) (hk : ∀ i, el c (kids i) ≤ K) {t : Script} (v : Vb N t) (hA : ac t ≤ A) :
    Tm c K (ac t * N) (scriptToCnf d kids t) ∧ (scriptToCnf d kids t).length ≤ ac t ∧ (sumF d ks (ab t)).2 ≤ ac t * (A * (HH K (A * N) + 1) + 3 * (A * N) + 10) := by
  induction t with
  | nil => exact ⟨fun x m => absurd m List.not_mem_nil, Nat.zero_le _, by rw [ab, sumF, ac]; omega⟩
  | say p =>
    rw [ab, sumF, ac, scriptToCnf]
    refine ⟨?_, ?_, by omega⟩
    · split
      · intro x m; rw [List.mem_singleton] at m; subst m
        exact ⟨fun u e => by cases e; exact hk _, Nat.zero_le _⟩
      · intro x m; rw [List.mem_singleton] at m; subst m
        exact ⟨fun u e => (by cases e), Nat.zero_le _⟩
    · split <;> exact le_rfl
  | seq s t a b =>
    rw [ac] at hA
    obtain ⟨a1, a2, a3⟩ := a (fun z m => v z (by rw [subs]; simp [m])) (by omega)
    obtain ⟨b1, b2, b3⟩ := b (fun z m => v z (by rw [subs]; simp [m])) (by omega)
    have l1 : ac s * N ≤ (1 + ac s + ac t) * N := Nat.mul_le_mul_right _ (by omega)
    have l2 : ac t * N ≤ (1 + ac s + ac t) * N := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨r1, r2, _⟩ := add_facts (a1.mono l1) (b1.mono l2)
    have l3 : ac s * N ≤ A * N := Nat.mul_le_mul_right _ (by omega)
    have l4 : ac t * N ≤ A * N := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨_, _, r3⟩ := add_facts (a1.mono l3) (b1.mono l4)
    have l5 := Nat.mul_le_mul_right (HH K (A * N) + 1) (a2.trans (show ac s ≤ A by omega))
    refine ⟨r1, by rw [scriptToCnf, ac]; omega, ?_⟩
    rw [ab, sumF, ac]; dsimp only
    rw [sumF_eq d kids ks h, sumF_eq d kids ks h, Nat.add_mul, Nat.add_mul]; omega
  | loop s e a _ =>
    rw [ac] at hA
    obtain ⟨a1, a2, a3⟩ := a (fun z m => v z (by rw [subs]; simp [m])) (by omega)
    have ve : nsz (cnf e).1 ≤ N := (nsz_le _).trans (v e (by rw [subs]; simp [self_subs e]))
    have l3 : ac s * N ≤ A * N := Nat.mul_le_mul_right _ (by omega)
    have pc : chP (scriptToCnf d kids s) ≤ 3 * (A * N) + 6 := by
      cases r : scriptToCnf d kids s with
      | nil => rw [chP]; omega
      | cons x xs =>
        have := (a1 x (r ▸ List.mem_cons_self)).2
        obtain ⟨o, f⟩ := x
        rw [chP, nop]; dsimp only at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [scriptToCnf, ac]
      have l1 : ac s * N ≤ (1 + ac s) * N := Nat.mul_le_mul_right _ (by omega)
      cases r : scriptToCnf d kids s with
      | nil => exact fun x m => absurd m List.not_mem_nil
      | cons x xs =>
        rw [r] at a1
        obtain ⟨o, f⟩ := x
        rw [cnfMulPow]
        split
        · intro x m; rw [List.mem_singleton] at m; subst m
          have z := a1 _ List.mem_cons_self
          refine ⟨z.1, ?_⟩
          have q := nsz_add f.1 (cnf e).1
          have z2 := z.2
          change nsz (f.1 + (cnf e).1) ≤ _
          rw [Nat.add_mul]; dsimp only at z2; omega
        · exact a1.mono l1
    · rw [scriptToCnf, ac]
      cases r : scriptToCnf d kids s with
      | nil => exact Nat.zero_le _
      | cons x xs =>
        rw [r] at a2
        obtain ⟨o, f⟩ := x
        rw [cnfMulPow]
        split
        · simp
        · omega
    · rw [ab, sumF, ac]; dsimp only
      rw [sumF_eq d kids ks h, Nat.add_mul]; omega

/-! ## Expressions -/

/-- `Mixed.toExpr` with counter; the arguments are swapped. -/
def exprF : Mixed → ℕ → Expr × ℕ
  | .seed, _ => (.seed, 1)
  | .raise t, n => let a := exprF t (n + 1); (a.1, 1 + a.2)
  | .move p q d kids w, n =>
    let a := exprF p n
    let b := exprF q n
    let ks := Array.ofFn fun i : Fin d => exprF (kids i) n
    let r := FS.read d w
    let s := sumF d (fun i => (ks.getD i (.seed, 0)).1) r.1
    (.move n a.1 b.1 s.1, 1 + a.2 + b.2 + (ks.toList.map Prod.snd).sum + d + r.2 + s.2)

theorem getD_fn {α : Type} {d : ℕ} (f : Fin d → α) (x : α) (i : Fin d) : (Array.ofFn f).getD i x = f i := by
  simp [Array.getD]

theorem exprF_eq (p : Mixed) : ∀ n, (exprF p n).1 = p.toExpr n := by
  induction p with
  | seed => intro n; rfl
  | raise p ih => intro n; exact ih (n + 1)
  | move p q d kids w a b k =>
    intro n
    rw [exprF, Mixed.toExpr]; dsimp only
    rw [a, b, readF_eq, sumF_eq d (fun i => (kids i).toExpr n) _ (fun i => by rw [getD_fn, k])]

/-- Every child has a letter of its own or is the seed. -/
def Pk : Mixed → Prop
  | .seed => True
  | .raise t => Pk t
  | .move p q d kids w => Pk p ∧ Pk q ∧ (∀ i, Pk (kids i)) ∧ d ≤ w.length ∧ ∀ i : Fin d, i.val ∈ w ∨ kids i = .seed

/-- Number of nodes, each child once. -/
def tsz : Mixed → ℕ
  | .seed => 1
  | .raise t => 1 + tsz t
  | .move p q _ kids _ => 1 + tsz p + tsz q + ∑ i, tsz (kids i)

theorem sum_named {d : ℕ} (f : Fin d → ℕ) (w : List ℕ) : (∑ i : Fin d, if i.val ∈ w then f i else 0) ≤ (w.map fun i => if h : i < d then f ⟨i, h⟩ else 0).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    have one : (∑ i : Fin d, if i.val = a then f i else 0) = if h : a < d then f ⟨a, h⟩ else 0 := by
      split
      · next h =>
        rw [Finset.sum_eq_single ⟨a, h⟩]
        · simp
        · intro i _ ne; rw [if_neg]; intro e; exact ne (Fin.ext e)
        · simp
      · next h => exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    rw [← one, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i.val = a <;> by_cases h2 : i.val ∈ w <;> simp [h1, h2]

theorem tsz_le (p : Mixed) : Pk p → tsz p ≤ 2 * ssz p := by
  induction p with
  | seed => intro _; rw [tsz, ssz]; omega
  | raise p ih => intro h; have := ih h; rw [tsz, ssz]; omega
  | move p q d kids w a b k =>
    rintro ⟨hp, hq, hk, hd, hs⟩
    have := a hp; have := b hq
    have s1 : ∑ i, tsz (kids i) ≤ (∑ i : Fin d, if i.val ∈ w then 2 * ssz (kids i) else 0) + d := by
      have e : (∑ i : Fin d, if i.val ∈ w then 2 * ssz (kids i) else 0) + d = ∑ i : Fin d, ((if i.val ∈ w then 2 * ssz (kids i) else 0) + 1) := by
        rw [Finset.sum_add_distrib]; simp
      rw [e]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hs i with h | h
      · rw [if_pos h]; have := k i (hk i); omega
      · rw [h, tsz]; omega
    have s2 := sum_named (fun i => 2 * ssz (kids i)) w
    have s3 : (w.map fun i => if h : i < d then 2 * ssz (kids ⟨i, h⟩) else 0).sum + w.length ≤ 2 * (w.map fun i => if h : i < d then 1 + ssz (kids ⟨i, h⟩) else 1).sum := by
      generalize w = w
      induction w with
      | nil => simp
      | cons x w ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        split <;> omega
    rw [tsz, ssz]; omega

/-- The cost of one move whose word has at most `M` letters. -/
theorem arith_word {M A Z R d : ℕ} (hM : 1 ≤ M) (hA : A ≤ 3 * M) (hd : d ≤ M) (hR : R ≤ 1 + M * ((2 * M + 1) * (3 * M + 12)))
    (hZ : Z ≤ A * (A * (HH M (A * M) + 1) + 3 * (A * M) + 10)) : 1 + d + R + Z ≤ 700 * M ^ 5 := by
  have p1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have p2 : M ≤ M ^ 2 := by nlinarith
  have p3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by decide)
  have p4 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
  have p5 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by decide)
  have AM : A * M ≤ 3 * M ^ 2 := by nlinarith
  have H : HH M (A * M) + 1 ≤ 63 * M ^ 3 := by
    unfold HH
    have q : (2 * M * M + M + M + 1) * (2 * (M + M) + 3) ≤ (5 * M ^ 2) * (7 * M) := Nat.mul_le_mul (by nlinarith) (by omega)
    have q' : (5 * M ^ 2) * (7 * M) = 35 * M ^ 3 := by ring
    omega
  have S : A * (HH M (A * M) + 1) + 3 * (A * M) + 10 ≤ 208 * M ^ 4 := by
    have q := Nat.mul_le_mul hA H
    have q' : 3 * M * (63 * M ^ 3) = 189 * M ^ 4 := by ring
    omega
  have Z' : Z ≤ 624 * M ^ 5 := by
    refine hZ.trans ((Nat.mul_le_mul hA S).trans (le_of_eq (by ring)))
  have R' : R ≤ 1 + 45 * M ^ 3 := by
    refine hR.trans ?_
    have q : (2 * M + 1) * (3 * M + 12) ≤ (3 * M) * (15 * M) := Nat.mul_le_mul (by omega) (by omega)
    have := Nat.mul_le_mul_left M q
    have q' : M * (3 * M * (15 * M)) = 45 * M ^ 3 := by ring
    omega
  omega

theorem rl_five (c : ℕ) (p : Mixed) : 5 ≤ rl c p := by
  induction p generalizing c with
  | seed => rw [rl]
  | raise p ih => exact ih _
  | move p q d kids w a _ _ => have := a c; rw [rl]; omega

theorem exprF_nodes (c M : ℕ) (hM : 5 ≤ M) (p : Mixed) : p.legal → Pk p → ∀ n, rl (c + 6 * n) p ≤ M → (exprF p n).2 ≤ tsz p * (700 * M ^ 5) := by
  have p5 : 1 ≤ 700 * M ^ 5 := by have := Nat.one_le_pow 5 M (by omega); omega
  induction p with
  | seed => intro _ _ n _; rw [exprF, tsz]; omega
  | raise p ih =>
    intro l h n b
    have := ih l h (n + 1) (by rw [rl] at b; rwa [show c + 6 * (n + 1) = c + 6 * n + 6 by ring])
    rw [exprF, tsz, Nat.add_mul]; dsimp only; omega
  | move p q d kids w a b k =>
    rintro ⟨lp, lq, lk, lw⟩ ⟨hp, hq, hk, hd, hs⟩ n bd
    rw [rl] at bd
    set L := c + 6 * n + 4 + rl (c + 6 * n) p + rl (c + 6 * n) q with hL
    have wl : ∀ u : List ℕ, u.length ≤ (u.map fun i => if h : i < d then L + rl (c + 6 * n) (kids ⟨i, h⟩) else 1).sum := by
      intro u
      induction u with
      | nil => simp
      | cons x u ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega
    have wl := wl w
    have kb : ∀ i : Fin d, rl (c + 6 * n) (kids i) ≤ M := by
      intro i
      rcases hs i with h | h
      · have := List.single_le_sum (l := w.map fun i => if h : i < d then L + rl (c + 6 * n) (kids ⟨i, h⟩) else 1) (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i.val, h, rfl⟩)
        rw [dif_pos i.isLt] at this
        change L + rl (c + 6 * n) (kids i) ≤ _ at this
        omega
      · rw [h, rl]; exact hM
    have := a lp hp n (by omega)
    have := b lq hq n (by omega)
    have sc := scoped_iff.mpr lw
    have sk : ((Array.ofFn fun i : Fin d => exprF (kids i) n).toList.map Prod.snd).sum ≤ (∑ i, tsz (kids i)) * (700 * M ^ 5) := by
      rw [Array.toList_ofFn, List.map_ofFn, List.sum_ofFn, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => k i (lk i) (hk i) n (kb i)
    have wM : w.length ≤ M := by omega
    have v : Vb M (Script.read d w) := Vb.mono (read_val w d sc) wM
    have aA : ac (Script.read d w) ≤ 2 * M + 1 := (read_ac w d).trans (by omega)
    have s3 := (sum_facts (c := c) (K := M) (A := 2 * M + 1) (kids := fun i => (kids i).toExpr n) (ks := fun i => ((Array.ofFn fun i : Fin d => exprF (kids i) n).getD i (.seed, 0)).1)
      (fun i => by rw [getD_fn, exprF_eq]) (fun i => (el_expr c (lk i) n).trans (kb i)) v aA).2.2
    have s3 := s3.trans (Nat.mul_le_mul_right _ aA)
    have rc := (readF_cost w d sc wM).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ wM) 1)
    have all := arith_word (M := M) (by omega) (show 2 * M + 1 ≤ 3 * M by omega) (hd.trans wM) rc s3
    rw [exprF, tsz, Nat.add_mul, Nat.add_mul, Nat.add_mul]; dsimp only
    rw [readF_eq] at *
    omega

/-! ## Sources from the parser -/

theorem word_out {R : Reader} (B : Pat) (o : ℕ) : ∀ (n : ℕ) (xs : List ℕ) (V : Pat) (s : Events), wordD R B o n xs V = some s →
    ∀ e ∈ s, (∃ Q p, R Q = some p ∧ e = .kid p) ∨ ∃ i, e = .link i := by
  intro n
  induction n with
  | zero => intro xs V s h; cases V <;> simp [wordD] at h; subst h; simp
  | succ n ih =>
    intro xs V s h
    cases V with
    | nil => simp [wordD] at h; subst h; simp
    | cons r V =>
      rw [wordD] at h
      cases hl : linkAt o xs r with
      | some i =>
        rw [hl] at h
        obtain ⟨t, a, rfl⟩ := Option.map_eq_some_iff.mp h
        intro e m
        rcases List.mem_cons.mp m with m | m
        · exact .inr ⟨i, m⟩
        · exact ih _ _ _ a e m
      | none =>
        rw [hl] at h
        dsimp only at h
        split at h
        swap; · cases h
        obtain ⟨p, a, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨t, b, rfl⟩ := Option.map_eq_some_iff.mp h
        intro e m
        rcases List.mem_cons.mp m with m | m
        · exact .inl ⟨_, p, a, m⟩
        · exact ih _ _ _ b e m

theorem pack_pk {p q : Mixed} {s : Events} (hp : Pk p) (hq : Pk q) (hs : ∀ e ∈ s, (∃ p, Pk p ∧ e = .kid p) ∨ ∃ i, e = .link i) : Pk (pack p q s) := by
  refine ⟨hp, hq, fun i => ?_, by simp [spell], fun i => ?_⟩
  · rcases hs _ (List.getElem_mem i.isLt) with ⟨p, h, e⟩ | ⟨j, e⟩
    · change Pk (s[i.val].child); rw [e]; exact h
    · change Pk (s[i.val].child); rw [e]; trivial
  · rcases hs _ (List.getElem_mem i.isLt) with ⟨p, h, e⟩ | ⟨j, e⟩
    · left
      refine List.mem_iff_getElem.mpr ⟨i.val, by simp [spell], ?_⟩
      simp [spell, e]
    · right; change s[i.val].child = _; rw [e]; rfl

theorem moveD_pk {B : Pat} {R : Reader} (h : ∀ Q p, R Q = some p → Pk p) {U : Pat} {t : Mixed} (e : moveD B R U = some t) : Pk t := by
  obtain ⟨i, _, e⟩ := found e
  dsimp only at e
  split at e
  swap; · cases e
  obtain ⟨p, a, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨q, b, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨s, d, rfl⟩ := Option.map_eq_some_iff.mp e
  exact pack_pk (h _ _ a) (h _ _ b) fun e m => (word_out _ _ _ _ _ _ d e m).imp_left fun ⟨Q, p, x, y⟩ => ⟨p, h _ _ x, y⟩

theorem descend_pk : ∀ (n : ℕ) {T : ℕ → Pat} (_ : Base T) (Q : Pat) (p : Mixed), descend n T Q = some p → Pk p := by
  intro n
  induction n with
  | zero => intro T _ Q p h; rw [descend] at h; split at h <;> cases h; trivial
  | succ n ih =>
    intro T g Q p h
    rw [descend] at h
    split at h
    · cases h; trivial
    split at h
    swap; · cases h
    rw [Option.orElse_eq_some] at h
    rcases h with h | ⟨_, h⟩
    · rw [move_eq g (descend_sound n T)] at h
      exact moveD_pk (ih g) h
    · obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih g.next Q q a

/-- **The evaluation of a parsed source takes a polynomial number of steps.** -/
theorem exprF_cost {B U : Pat} {p : Mixed} (g : Base (extendBase B)) (h : Mixed.Parse.decode B U = some p) : (exprF p 0).2 ≤ 1400 * U.length ^ 6 := by
  have h' : Mixed.Parse.decode (extendBase B 5) U = some p := by rw [base_self]; exact h
  obtain ⟨l, e⟩ := decoded g.segm h'
  have pk : Pk p := by
    unfold Mixed.Parse.decode at h
    split at h
    · exact descend_pk _ g _ _ h
    · cases h
  have r : rl (B.length + 6 * 0) p ≤ U.length := by
    have := rows_len g.segm p
    rw [base_self] at this
    rw [Nat.mul_zero, Nat.add_zero, ← this, ← e, Mixed.tape, List.length_append]; omega
  have five := rl_five (B.length + 6 * 0) p
  have a := exprF_nodes B.length U.length (by omega) p l pk 0 r
  have b := (tsz_le p pk).trans (Nat.mul_le_mul_left 2 (src_size g.segm h'))
  calc _ ≤ tsz p * (700 * U.length ^ 5) := a
    _ ≤ 2 * U.length * (700 * U.length ^ 5) := Nat.mul_le_mul_right _ b
    _ = 1400 * U.length ^ 6 := by ring

end LogicUnity.CrossRepo.RoadMixedFast
