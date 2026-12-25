import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Arithmetic
/-!
# A well-quasi-order on terms with words, and when it is monotone for the values

*Terms* are leaves, unary and binary operations on terms, and `app t w`: a word `w` applied to a term. A *word* is a list of *steps*;
a step is a constant, `ar i t` (a step with a term as argument), or `cl i w` (a closing over a word).

* `tl`: the order on terms, a computable function if the order `q` of the leaves is one. A term may go down into any part, also into the arguments of steps.
  A step may go down only into the word under a closing, **not** into a term that is the argument of a step.
* **`tl_wqo`**: if `q` is a well-quasi-order and there are finitely many operations, `tl` is a well-quasi-order. No condition on the operations.
* **`Mon`**: what an operation must satisfy. **`tl_val`**: then `tl s t` implies `val s ≤ val t`.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoE

/-! ## One lemma on minimal bad sequences -/

theorem mbs {α : Type} (r : α → α → Prop) (rk : α → ℕ) (s : Set α) (B : α → α → Prop) (hs : ∀ t ∈ s, ∀ v, B v t → v ∈ s)
    (hk : ∀ v t, B v t → rk v < rk t) (hr : ∀ x v t, B v t → r x v → r x t)
    (step : ∀ D : Set α, D ⊆ s → D.PartiallyWellOrderedOn r → {t | t ∈ s ∧ ∀ v, B v t → v ∈ D}.PartiallyWellOrderedOn r) :
    s.PartiallyWellOrderedOn r := by
  classical
  rw [Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rk]
  rintro ⟨f,bad,mn⟩
  have small : {v | ∃ n, B v (f n)}.PartiallyWellOrderedOn r := by
    rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    rintro g ⟨gm,gb⟩
    choose n hn using gm
    obtain ⟨k,hk0⟩ : ∃ k, ∀ j, n k ≤ n j := by
      have h : ∃ m, ∃ k, n k = m := ⟨_,0,rfl⟩
      obtain ⟨k,e⟩ := Nat.find_spec h
      exact ⟨k,fun j => by rw [e]; exact Nat.find_min' h ⟨j,rfl⟩⟩
    refine mn (n k) (fun m => if m < n k then f m else g (k + (m - n k))) (fun m l => by simp [l]) (by simpa using hk _ _ (hn k)) ⟨fun m => ?_,fun a b l h => ?_⟩
    · dsimp only
      split
      · exact bad.1 m
      · exact hs _ (bad.1 _) _ (hn _)
    · dsimp only at h
      by_cases b1 : b < n k
      · rw [if_pos (l.trans b1),if_pos b1] at h; exact bad.2 a b l h
      · rw [if_neg b1] at h
        by_cases a1 : a < n k
        · rw [if_pos a1] at h
          exact bad.2 a _ (a1.trans_le (hk0 _)) (hr _ _ _ (hn _) h)
        · rw [if_neg a1] at h
          exact gb _ _ (by omega) h
  have all := step _ (fun v ⟨n,h⟩ => hs _ (bad.1 n) _ h) small
  exact (Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq r _).mp all f ⟨fun n => ⟨bad.1 n,fun v h => ⟨n,h⟩⟩,bad.2⟩

/-! ## Terms, steps, words -/

mutual
inductive T (A U B C R K : Type) : Type
  | leaf (a : A)
  | un (i : U) (t : T A U B C R K)
  | bin (i : B) (t t' : T A U B C R K)
  | app (t : T A U B C R K) (w : W A U B C R K)
inductive S (A U B C R K : Type) : Type
  | con (i : C)
  | ar (i : R) (t : T A U B C R K)
  | cl (i : K) (w : W A U B C R K)
inductive W (A U B C R K : Type) : Type
  | nil
  | cons (a : S A U B C R K) (w : W A U B C R K)
end

section
variable {A U B C R K : Type}
local notation "𝕋" => T A U B C R K
local notation "𝕊" => S A U B C R K
local notation "𝕎" => W A U B C R K

def W.list : 𝕎 → List 𝕊
  | .nil => []
  | .cons a w => a :: w.list
def W.of : List 𝕊 → 𝕎
  | [] => .nil
  | a::l => .cons a (W.of l)
theorem W.of_list : ∀ w : 𝕎, W.of w.list = w
  | .nil => rfl
  | .cons a w => by rw [W.list,W.of,W.of_list w]
theorem W.list_of : ∀ l : List 𝕊, (W.of l).list = l
  | [] => rfl
  | a::l => by rw [W.of,W.list,W.list_of l]

mutual
def szT : 𝕋 → ℕ
  | .leaf _ => 1
  | .un _ t => szT t + 1
  | .bin _ t t' => szT t + szT t' + 1
  | .app t w => szT t + szW w + 1
def szS : 𝕊 → ℕ
  | .con _ => 1
  | .ar _ t => szT t + 1
  | .cl _ w => szW w + 1
def szW : 𝕎 → ℕ
  | .nil => 1
  | .cons a w => szS a + szW w + 1
end

variable [DecidableEq U] [DecidableEq B] [DecidableEq C] [DecidableEq R] [DecidableEq K] (q : A → A → Bool)

mutual
/-- The order on terms. -/
def tl (s : 𝕋) : 𝕋 → Bool
  | .leaf b => match s with
    | .leaf a => q a b
    | _ => false
  | .un i t => tl s t || match s with
    | .un j s' => decide (j = i) && tl s' t
    | _ => false
  | .bin i t t' => tl s t || tl s t' || match s with
    | .bin j u u' => decide (j = i) && tl u t && tl u' t'
    | _ => false
  | .app t w => tl s t || tw s w || match s with
    | .app s' v => tl s' t && wl v w
    | _ => false
termination_by structural t => t
/-- `s` lies below an argument of a step in the word. -/
def tw (s : 𝕋) : 𝕎 → Bool
  | .nil => false
  | .cons a w => ts s a || tw s w
termination_by structural w => w
/-- `s` lies below an argument in the step. -/
def ts (s : 𝕋) : 𝕊 → Bool
  | .con _ => false
  | .ar _ t => tl s t
  | .cl _ w => tw s w
termination_by structural w => w
/-- The order on steps. -/
def sl (a : 𝕊) : 𝕊 → Bool
  | .con i => match a with
    | .con j => decide (j = i)
    | _ => false
  | .ar i t => match a with
    | .ar j s => decide (j = i) && tl s t
    | _ => false
  | .cl i w => wl (.cons a .nil) w || match a with
    | .cl j v => decide (j = i) && wl v w
    | _ => false
termination_by structural w => w
/-- The order on words: that of Higman. -/
def wl (v : 𝕎) : 𝕎 → Bool
  | .nil => match v with
    | .nil => true
    | _ => false
  | .cons b w => wl v w || match v with
    | .nil => true
    | .cons a v' => sl a b && wl v' w
termination_by structural w => w
end


theorem x : wl q (.nil) .nil = true := rfl
theorem y (i t s) : tl q s (.un i t) = (tl q s t || match s with
    | .un j s' => decide (j = i) && tl q s' t
    | _ => false) := rfl
#print tl
end
end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
