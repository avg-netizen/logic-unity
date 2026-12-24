import LogicUnity.CrossRepo.RoadMixedCostCompare
import LogicUnity.CrossRepo.RoadMixedCostScript
/-! Counted copies of the library's functions: every function adds 1 to a counter when it is entered. The value is the library's value, and the counter is D's number. -/
namespace Audit8
open LogicUnity.CrossRepo.RoadMixedCost LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover
set_option autoImplicit false
def M (α : Type) := ℕ → α × ℕ
def ret {α : Type} (a : α) : M α := fun n => (a, n)
def tick {α : Type} (x : M α) : M α := fun n => x (n + 1)
def bnd {α β : Type} (x : M α) (f : α → M β) : M β := fun n => f (x n).1 (x n).2
mutual
def cE : ℕ → Expr → Expr → M Ordering
  | 0, _, _ => tick (ret .eq)
  | _ + 1, .seed, .seed => tick (ret .eq)
  | _ + 1, .seed, .move _ _ _ _ => tick (ret .lt)
  | _ + 1, .move _ _ _ _, .seed => tick (ret .gt)
  | k + 1, .move n₁ p₁ q₁ c₁, .move n₂ p₂ q₂ c₂ =>
    let u := Expr.move n₁ p₁ q₁ c₁
    let v := Expr.move n₂ p₂ q₂ c₂
    tick <| if n₁ < n₂ then
      bnd (cE k p₁ v) fun
        | .lt => bnd (cE k q₁ v) fun
          | .gt => ret .gt
          | .eq => ret (cnfIsNilOrd c₁)
          | .lt => cX k c₁ v
        | .eq => ret .gt
        | .gt => ret .gt
      else if n₂ < n₁ then
      bnd (bnd (cE k p₂ u) fun
        | .lt => bnd (cE k q₂ u) fun
          | .gt => ret .gt
          | .eq => ret (cnfIsNilOrd c₂)
          | .lt => cX k c₂ u
        | .eq => ret .gt
        | .gt => ret .gt) fun r => ret r.swap
      else bnd (cE k p₁ p₂) fun
        | .lt => bnd (cE k q₁ v) fun
          | .gt => ret .gt
          | .eq => ret (cnfIsNilOrd c₁)
          | .lt => cX k c₁ v
        | .gt => bnd (bnd (cE k q₂ u) fun
          | .gt => ret .gt
          | .eq => ret (cnfIsNilOrd c₂)
          | .lt => cX k c₂ u) fun r => ret r.swap
        | .eq => bnd (cE k q₁ q₂) fun
          | .lt => cX k c₁ v
          | .gt => bnd (cX k c₂ u) fun r => ret r.swap
          | .eq => cC k c₁ c₂
def cX : ℕ → Cnf → Expr → M Ordering
  | 0, _, _ => tick (ret .eq)
  | _ + 1, [], _ => tick (ret .lt)
  | _ + 1, (none, _) :: _, _ => tick (ret .lt)
  | k + 1, (some a, e) :: rest, v => tick <| bnd (cE k a v) fun
      | .lt => ret .lt
      | .gt => ret .gt
      | .eq => ret (if (0 : NONote) < e then .gt else match rest with
          | [] => .eq
          | _ :: _ => .gt)
def cC : ℕ → Cnf → Cnf → M Ordering
  | 0, _, _ => tick (ret .eq)
  | _ + 1, [], [] => tick (ret .eq)
  | _ + 1, [], _ :: _ => tick (ret .lt)
  | _ + 1, _ :: _, [] => tick (ret .gt)
  | k + 1, (o₁, e₁) :: t₁, (o₂, e₂) :: t₂ => tick <|
      bnd (match o₁, o₂ with
        | none, none => ret (cmpNONote e₁ e₂)
        | none, some _ => ret .lt
        | some _, none => ret .gt
        | some a, some b => bnd (cE k a b) fun
          | .eq => ret (cmpNONote e₁ e₂)
          | r => ret r) fun
        | .eq => cC k t₁ t₂
        | r => ret r
end
theorem count (k : ℕ) : (∀ u v n, cE k u v n = (cmpExprFuel k u v, n + nE k u v)) ∧ (∀ c v n, cX k c v n = (cmpCnfExprFuel k c v, n + nX k c v)) ∧
    ∀ c d n, cC k c d n = (cmpCnfFuel k c d, n + nC k c d) := by
  induction k with
  | zero => exact ⟨fun u v n => by simp [cE, cmpExprFuel, nE, tick, ret], fun c v n => by simp [cX, cmpCnfExprFuel, nX, tick, ret], fun c d n => by simp [cC, cmpCnfFuel, nC, tick, ret]⟩
  | succ k ih =>
    obtain ⟨e, x, s⟩ := ih
    refine ⟨fun u v n => ?_, fun c v n => ?_, fun c d n => ?_⟩
    · rcases u with _ | ⟨n₁, p₁, q₁, c₁⟩ <;> rcases v with _ | ⟨n₂, p₂, q₂, c₂⟩ <;> try (simp [cE, cmpExprFuel, nE, tick, ret]; done)
      have eU := e
      set u := Expr.move n₁ p₁ q₁ c₁ with hu
      set v := Expr.move n₂ p₂ q₂ c₂ with hv
      by_cases l : n₁ < n₂
      · cases h1 : cmpExprFuel k p₁ v <;> cases h2 : cmpExprFuel k q₁ v <;>
          simp [hu, hv, cE, cmpExprFuel, nE, tick, l] <;> simp [← hu, ← hv, bnd, e, x, ret, h1, h2] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
      by_cases l' : n₂ < n₁
      · cases h1 : cmpExprFuel k p₂ u <;> cases h2 : cmpExprFuel k q₂ u <;>
          simp [hu, hv, cE, cmpExprFuel, nE, tick, l, l'] <;> simp [← hu, ← hv, bnd, e, x, ret, h1, h2] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
      cases h1 : cmpExprFuel k p₁ p₂ <;> cases h2 : cmpExprFuel k q₁ v <;> cases h3 : cmpExprFuel k q₂ u <;> cases h4 : cmpExprFuel k q₁ q₂ <;>
          simp [hu, hv, cE, cmpExprFuel, nE, tick, l, l'] <;> simp [← hu, ← hv, bnd, e, x, s, ret, h1, h2, h3, h4] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
    · rcases c with _ | ⟨⟨_ | a, f⟩, t⟩ <;> try (simp [cX, cmpCnfExprFuel, nX, tick, ret]; done)
      rcases t with _ | ⟨_, _⟩ <;> cases h : cmpExprFuel k a v <;> simp [cX, cmpCnfExprFuel, nX, tick, bnd, e, h, ret] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
    · rcases c with _ | ⟨⟨o₁, e₁⟩, t₁⟩ <;> rcases d with _ | ⟨⟨o₂, e₂⟩, t₂⟩ <;> try (simp [cC, cmpCnfFuel, nC, tick, ret]; done)
      rcases o₁ with _ | a <;> rcases o₂ with _ | b
      · cases h : cmpNONote e₁ e₂ <;> simp [cC, cmpCnfFuel, nC, cmpHead, tick, bnd, ret, s, h] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
      · simp [cC, cmpCnfFuel, nC, cmpHead, tick, bnd, ret]
      · simp [cC, cmpCnfFuel, nC, cmpHead, tick, bnd, ret]
      · cases h : cmpExprFuel k a b <;> cases h' : cmpNONote e₁ e₂ <;> simp [cC, cmpCnfFuel, nC, cmpHead, tick, bnd, ret, e, s, h, h'] <;> first | omega | ring | (simp only [Nat.add_assoc]; done) | (simp only [Nat.add_assoc]; rfl)
/-- `cnf` with a counter. -/
def cc : Script → M NONote
  | .nil => tick (ret 0)
  | .say _ => tick (ret (NONote.ofNat 1))
  | .seq s t => tick (bnd (cc s) fun a => bnd (cc t) fun b => ret (a + b))
  | .loop s a => tick (bnd (cc s) fun x => bnd (cc a) fun y => ret (x * pow y))
theorem cc_eq (s : Script) : ∀ n, cc s n = (cnf s, n + sz s) := by
  induction s with
  | nil => intro n; rfl
  | say p => intro n; rfl
  | seq s t h k => intro n; simp only [cc, tick, bnd, h, k, ret, cnf, sz]; simp; omega
  | loop s a h k => intro n; simp only [cc, tick, bnd, h, k, ret, cnf, sz]; simp; omega
/-- `cmpExpr` with a counter, and `tidy` with one: `collapse` is not counted as a call of its own. -/
def cP (u v : Expr) : M Ordering := cE (u.wt + v.wt + 1) u v
mutual
def cT : Expr → M Expr
  | .seed => tick (ret .seed)
  | .move i a b s => tick <| bnd (cT a) fun a' => bnd (cT b) fun b' => bnd (cS s) fun s' =>
      let w := Expr.move i a' b' s'
      bnd (cP w b') fun r => if r = .eq then ret b' else bnd (cP w (leading s')) fun r' => ret (if r' = .eq then leading s' else w)
def cS : Cnf → M Cnf
  | [] => tick (ret [])
  | (none, f) :: s => tick <| bnd (cS s) fun s' => ret ((none, f) :: s')
  | (some a, f) :: s => tick <| bnd (cT a) fun a' => bnd (cS s) fun s' => ret ((some a', f) :: s')
end
theorem cT_eq (u : Expr) : ∀ n, cT u n = (tidy u, n + nT u) := by
  have p : ∀ u v n, cP u v n = (cmpExpr u v, n + nCmp u v) := fun u v n => (count _).1 u v n
  induction u using tidy.induct (motive_2 := fun s => ∀ n, cS s n = (tidySum s, n + nTs s)) with
  | case1 => intro n; simp [cT, tidy, nT, tick, ret]
  | case2 i a b s ha hb hs =>
    intro n
    by_cases h : cmpExpr (.move i (tidy a) (tidy b) (tidySum s)) (tidy b) = .eq
    · simp [cT, tidy, nT, tick, ret, bnd, ha, hb, hs, p, h, collapse]; omega
    · simp [cT, tidy, nT, tick, ret, bnd, ha, hb, hs, p, h, collapse]; omega
  | case3 => simp [cS, tidySum, nTs, tick, ret]
  | case4 e t h => simp [cS, tidySum, nTs, tick, ret, bnd, h]; omega
  | case5 u e t hu ht => simp [cS, tidySum, nTs, tick, ret, bnd, hu, ht]; omega
#print axioms cT_eq
#print axioms count
#print axioms cc_eq
end Audit8
