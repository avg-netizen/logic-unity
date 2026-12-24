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
set_option linter.unusedSectionVars false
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
      exact ⟨k,fun j => by rw [e]; exact Nat.find_min' h (m:=n j) ⟨j,rfl⟩⟩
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
  have all := step {v | ∃ n, B v (f n)} (fun v ⟨n,h⟩ => hs _ (bad.1 n) _ h) small
  obtain ⟨a,b,l,h⟩ := all.exists_lt (f:=f) fun n => ⟨bad.1 n,fun v h => ⟨n,h⟩⟩
  exact bad.2 a b l h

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

/-! ## Reflexive and transitive -/

theorem wl_nil : ∀ w : 𝕎, wl q .nil w = true
  | .nil => rfl
  | .cons _ w => by simp [wl]
theorem wl_skip {v w : 𝕎} {b : 𝕊} (h : wl q v w = true) : wl q v (.cons b w) = true := by simp [wl,h]
theorem wl_cons {v w : 𝕎} {a b : 𝕊} (h : sl q a b = true) (k : wl q v w = true) : wl q (.cons a v) (.cons b w) = true := by simp [wl,h,k]

section refl
variable (rq : ∀ a, q a a = true)
include rq
mutual
theorem tl_refl : ∀ t : 𝕋, tl q t t = true
  | .leaf a => by simp [tl,rq]
  | .un _ t => by simp [tl,tl_refl t]
  | .bin _ t t' => by simp [tl,tl_refl t,tl_refl t']
  | .app t w => by simp [tl,tl_refl t,wl_refl w]
theorem sl_refl : ∀ a : 𝕊, sl q a a = true
  | .con _ => by simp [sl]
  | .ar _ t => by simp [sl,tl_refl t]
  | .cl _ w => by simp [sl,wl_refl w]
theorem wl_refl : ∀ w : 𝕎, wl q w w = true
  | .nil => rfl
  | .cons a w => by simp [wl,sl_refl a,wl_refl w]
end
end refl

section trans
variable {q} (tq : ∀ a b c, q a b = true → q b c = true → q a c = true)
include tq
mutual
theorem tl_trans : ∀ (c a b : 𝕋), tl q a b = true → tl q b c = true → tl q a c = true
  | .leaf z, a, b, h, k => by
    cases b <;> simp only [tl,Bool.false_eq_true] at k
    cases a <;> simp only [tl,Bool.false_eq_true] at h ⊢
    exact tq _ _ _ h k
  | .un i c, a, b, h, k => by
    simp only [tl,Bool.or_eq_true] at k ⊢
    rcases k with k|k
    · exact .inl (tl_trans c a b h k)
    cases b <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    simp only [tl,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .inl (tl_trans c a _ h k.2)
    cases a <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact .inr ⟨h.1.trans k.1,tl_trans c _ _ h.2 k.2⟩
  | .bin i c c', a, b, h, k => by
    simp only [tl,Bool.or_eq_true] at k ⊢
    rcases k with (k|k)|k
    · exact .inl (.inl (tl_trans c a b h k))
    · exact .inl (.inr (tl_trans c' a b h k))
    cases b <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    simp only [tl,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact .inl (.inl (tl_trans c a _ h k.1.2))
    · exact .inl (.inr (tl_trans c' a _ h k.2))
    cases a <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact .inr ⟨⟨h.1.1.trans k.1.1,tl_trans c _ _ h.1.2 k.1.2⟩,tl_trans c' _ _ h.2 k.2⟩
  | .app c w, a, b, h, k => by
    simp only [tl,Bool.or_eq_true] at k ⊢
    rcases k with (k|k)|k
    · exact .inl (.inl (tl_trans c a b h k))
    · exact .inl (.inr (tw_down w a b h k))
    cases b <;> simp only [Bool.false_eq_true,Bool.and_eq_true] at k
    simp only [tl,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact .inl (.inl (tl_trans c a _ h k.1))
    · exact .inl (.inr (tw_up w a _ h k.2))
    cases a <;> simp only [Bool.false_eq_true,Bool.and_eq_true] at h ⊢
    exact .inr ⟨tl_trans c _ _ h.1 k.1,wl_trans w _ _ h.2 k.2⟩
theorem tw_down : ∀ (w : 𝕎) (a b : 𝕋), tl q a b = true → tw q b w = true → tw q a w = true
  | .nil, _, _, _, k => by simp [tw] at k
  | .cons c w, a, b, h, k => by
    simp only [tw,Bool.or_eq_true] at k ⊢
    exact k.imp (ts_down c a b h) (tw_down w a b h)
theorem ts_down : ∀ (c : 𝕊) (a b : 𝕋), tl q a b = true → ts q b c = true → ts q a c = true
  | .con _, _, _, _, k => by simp [ts] at k
  | .ar _ t, a, b, h, k => by
    simp only [ts] at k ⊢
    exact tl_trans t a b h k
  | .cl _ w, a, b, h, k => by
    simp only [ts] at k ⊢
    exact tw_down w a b h k
theorem tw_up : ∀ (w : 𝕎) (a : 𝕋) (v : 𝕎), tw q a v = true → wl q v w = true → tw q a w = true
  | .nil, a, v, h, k => by
    cases v
    · exact h
    · simp [wl] at k
  | .cons c w, a, v, h, k => by
    simp only [wl,Bool.or_eq_true] at k
    simp only [tw,Bool.or_eq_true]
    rcases k with k|k
    · exact .inr (tw_up w a v h k)
    cases v with
    | nil => simp [tw] at h
    | cons b v =>
      simp only [Bool.and_eq_true] at k
      simp only [tw,Bool.or_eq_true] at h
      exact h.imp (fun h => ts_up c a b h k.1) (fun h => tw_up w a v h k.2)
theorem ts_up : ∀ (c : 𝕊) (a : 𝕋) (b : 𝕊), ts q a b = true → sl q b c = true → ts q a c = true
  | .con _, a, b, h, k => by
    cases b <;> simp only [sl,Bool.false_eq_true] at k
    simp [ts] at h
  | .ar _ t, a, b, h, k => by
    cases b <;> simp only [sl,Bool.false_eq_true,Bool.and_eq_true] at k
    simp only [ts] at h ⊢
    exact tl_trans t a _ h k.2
  | .cl _ w, a, b, h, k => by
    simp only [sl,Bool.or_eq_true] at k
    simp only [ts]
    rcases k with k|k
    · exact tw_up w a (.cons b .nil) (by simp [tw,h]) k
    cases b <;> simp only [Bool.false_eq_true,Bool.and_eq_true] at k
    simp only [ts] at h
    exact tw_up w a _ h k.2
theorem sl_trans : ∀ (c a b : 𝕊), sl q a b = true → sl q b c = true → sl q a c = true
  | .con _, a, b, h, k => by
    cases b <;> simp only [sl,Bool.false_eq_true,decide_eq_true_eq] at k
    cases a <;> simp only [sl,Bool.false_eq_true,decide_eq_true_eq] at h ⊢
    exact h.trans k
  | .ar _ t, a, b, h, k => by
    cases b <;> simp only [sl,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    cases a <;> simp only [sl,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.1.trans k.1,tl_trans t _ _ h.2 k.2⟩
  | .cl _ w, a, b, h, k => by
    simp only [sl,Bool.or_eq_true] at k ⊢
    rcases k with k|k
    · exact .inl (wl_trans w _ (.cons b .nil) (by simp [wl,h]) k)
    cases b <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    simp only [sl,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .inl (wl_trans w _ _ h k.2)
    cases a <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact .inr ⟨h.1.trans k.1,wl_trans w _ _ h.2 k.2⟩
theorem wl_trans : ∀ (w u v : 𝕎), wl q u v = true → wl q v w = true → wl q u w = true
  | .nil, u, v, h, k => by
    cases v
    · exact h
    · simp [wl] at k
  | .cons c w, u, v, h, k => by
    simp only [wl,Bool.or_eq_true] at k
    rcases k with k|k
    · exact wl_skip q (wl_trans w u v h k)
    cases v with
    | nil =>
      cases u
      · exact wl_nil q _
      · simp [wl] at h
    | cons b v =>
      simp only [Bool.and_eq_true] at k
      simp only [wl,Bool.or_eq_true] at h
      rcases h with h|h
      · exact wl_skip q (wl_trans w u v h k.2)
      cases u with
      | nil => exact wl_nil q _
      | cons a u =>
        simp only [Bool.and_eq_true] at h
        exact wl_cons q (sl_trans c a b h.1 k.1) (wl_trans w u v h.2 k.2)
end
end trans

/-! ## A well-quasi-order -/

mutual
/-- `v` is a part of the term, one step down. -/
def inT (v : 𝕋) : 𝕋 → Prop
  | .leaf _ => False
  | .un _ t => v = t
  | .bin _ t t' => v = t ∨ v = t'
  | .app t w => v = t ∨ inW v w
/-- `v` is the argument of a step in the word, at any depth of closings. -/
def inW (v : 𝕋) : 𝕎 → Prop
  | .nil => False
  | .cons a w => inS v a ∨ inW v w
def inS (v : 𝕋) : 𝕊 → Prop
  | .con _ => False
  | .ar _ t => v = t
  | .cl _ w => inW v w
end

mutual
theorem inT_sz (v : 𝕋) : ∀ t : 𝕋, inT v t → szT v < szT t
  | .leaf _, h => h.elim
  | .un _ t, h => by simp only [inT] at h; subst h; simp [szT]
  | .bin _ t t', h => by simp only [inT] at h; rcases h with h|h <;> subst h <;> simp only [szT] <;> omega
  | .app t w, h => by
    simp only [inT] at h; simp only [szT]
    rcases h with h|h
    · subst h; omega
    · have := inW_sz v w h; omega
theorem inW_sz (v : 𝕋) : ∀ w : 𝕎, inW v w → szT v < szW w
  | .nil, h => h.elim
  | .cons a w, h => by
    simp only [inW] at h; simp only [szW]
    rcases h with h|h
    · have := inS_sz v a h; omega
    · have := inW_sz v w h; omega
theorem inS_sz (v : 𝕋) : ∀ a : 𝕊, inS v a → szT v < szS a
  | .con _, h => h.elim
  | .ar _ t, h => by simp only [inS] at h; subst h; simp [szS]
  | .cl _ w, h => by simp only [inS] at h; have := inW_sz v w h; simp only [szS]; omega
end

mutual
theorem inW_tw {s v : 𝕋} (l : tl q s v = true) : ∀ w : 𝕎, inW v w → tw q s w = true
  | .nil, h => h.elim
  | .cons a w, h => by
    simp only [inW] at h; simp only [tw,Bool.or_eq_true]
    exact h.imp (inS_ts l a) (inW_tw l w)
theorem inS_ts {s v : 𝕋} (l : tl q s v = true) : ∀ a : 𝕊, inS v a → ts q s a = true
  | .con _, h => h.elim
  | .ar _ t, h => by simp only [inS] at h; subst h; simpa [ts] using l
  | .cl _ w, h => by simp only [inS] at h; simpa [ts] using inW_tw l w h
end
theorem inT_tl {s v t : 𝕋} (h : inT v t) (l : tl q s v = true) : tl q s t = true := by
  cases t with
  | leaf a => exact h.elim
  | un i t => simp only [inT] at h; subst h; simp [tl,l]
  | bin i t t' => simp only [inT] at h; rcases h with h|h <;> subst h <;> simp [tl,l]
  | app t w =>
    simp only [inT] at h
    rcases h with h|h
    · subst h; simp [tl,l]
    · simp [tl,inW_tw q l w h]

/-- `b` is a letter of the word under the closing `a`. -/
def letter (b a : 𝕊) : Prop := ∃ i w, a = .cl i w ∧ b ∈ w.list

theorem mem_sz {b : 𝕊} : ∀ {w : 𝕎}, b ∈ w.list → szS b < szW w
  | .nil, h => by cases h
  | .cons a w, h => by
    simp only [szW]
    rcases List.mem_cons.mp h with h|h
    · subst h; omega
    · have := mem_sz h; omega
theorem mem_wl {a b : 𝕊} (l : sl q a b = true) : ∀ {w : 𝕎}, b ∈ w.list → wl q (.cons a .nil) w = true
  | .nil, h => by cases h
  | .cons c w, h => by
    rcases List.mem_cons.mp h with h|h
    · subst h; exact wl_cons q l (wl_nil q w)
    · exact wl_skip q (mem_wl l h)
theorem mem_inW {b : 𝕊} {v : 𝕋} (l : inS v b) : ∀ {w : 𝕎}, b ∈ w.list → inW v w
  | .nil, h => by cases h
  | .cons c w, h => by
    simp only [inW]
    rcases List.mem_cons.mp h with h|h
    · subst h; exact .inl l
    · exact .inr (mem_inW l h)

theorem wl_of : ∀ {l m : List 𝕊}, List.SublistForall₂ (fun a b => sl q a b = true) l m → wl q (W.of l) (W.of m) = true := by
  intro l m h
  induction h with
  | nil => exact wl_nil q _
  | cons h _ ih => exact wl_cons q h ih
  | cons_right _ ih => exact wl_skip q ih

theorem pwo_union {I α : Type} [Finite I] {r : α → α → Prop} {s : I → Set α} (h : ∀ i, (s i).PartiallyWellOrderedOn r) :
    (⋃ i, s i).PartiallyWellOrderedOn r := by
  classical
  have := Fintype.ofFinite I
  have k := (Finset.partiallyWellOrderedOn_bUnion (r:=r) (Finset.univ : Finset I) (f:=s)).mpr fun i _ => h i
  simpa using k

section wqo
variable [Finite U] [Finite B] [Finite C] [Finite R] [Finite K]
  (rq : ∀ a, q a a = true) (tq : ∀ a b c, q a b = true → q b c = true → q a c = true)
include rq tq

/-- Words over a well-quasi-ordered set of steps (Higman). -/
theorem words {E : Set 𝕊} (h : E.PartiallyWellOrderedOn fun a b => sl q a b = true) :
    {w : 𝕎 | ∀ b ∈ w.list, b ∈ E}.PartiallyWellOrderedOn fun v w => wl q v w = true := by
  have : IsPreorder 𝕊 fun a b => sl q a b = true := { refl := sl_refl q rq, trans := fun a b c => sl_trans tq c a b }
  have k := (Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ _ h).image_of_monotone_on
    (r':=fun v w => wl q v w = true) (f:=W.of) fun _ _ _ _ h => wl_of q h
  exact k.mono fun w hw => ⟨w.list,hw,w.of_list⟩

/-- Steps whose arguments lie in a well-quasi-ordered set of terms. -/
theorem steps {D : Set 𝕋} (h : D.PartiallyWellOrderedOn fun s t => tl q s t = true) :
    {a : 𝕊 | ∀ v, inS v a → v ∈ D}.PartiallyWellOrderedOn fun a b => sl q a b = true := by
  refine mbs _ szS _ letter ?_ ?_ ?_ ?_
  · rintro _ ha b ⟨i,w,rfl,m⟩ v iv
    exact ha v (by simp only [inS]; exact mem_inW iv m)
  · rintro b _ ⟨i,w,rfl,m⟩
    have := mem_sz m; simp only [szS]; omega
  · rintro a b _ ⟨i,w,rfl,m⟩ l
    simp [sl,mem_wl q l m]
  · intro E _ hE
    have : Std.Refl fun a b : 𝕊 => sl q a b = true := ⟨sl_refl q rq⟩
    have c1 : (Set.range (S.con : C → 𝕊)).PartiallyWellOrderedOn fun a b => sl q a b = true := (Set.finite_range _).partiallyWellOrderedOn
    have c2 := pwo_union fun i : R => h.image_of_monotone_on (r':=fun a b => sl q a b = true) (f:=fun t => (S.ar i t : 𝕊)) fun a _ b _ l => by
      simp only [sl,Bool.and_eq_true]; exact ⟨by simp,l⟩
    have c3 := pwo_union fun i : K => (words q rq tq hE).image_of_monotone_on (r':=fun a b => sl q a b = true) (f:=fun t => (S.cl i t : 𝕊))
      fun a _ b _ l => by simp only [sl,Bool.or_eq_true,Bool.and_eq_true]; exact .inr ⟨by simp,l⟩
    refine ((c1.union c2).union c3).mono ?_
    rintro a ⟨ha,hb⟩
    cases a with
    | con i => exact .inl (.inl ⟨i,rfl⟩)
    | ar i t => exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,t,ha t (by simp [inS]),rfl⟩))
    | cl i w => exact .inr (Set.mem_iUnion.mpr ⟨i,w,fun b m => hb b ⟨i,w,rfl,m⟩,rfl⟩)

/-- **The order on terms is a well-quasi-order.** -/
theorem tl_pwo (wq : WellQuasiOrdered fun a b => q a b = true) : (Set.univ : Set 𝕋).PartiallyWellOrderedOn fun s t => tl q s t = true := by
  refine mbs _ szT _ inT (fun _ _ _ _ => trivial) inT_sz (fun x v t h l => inT_tl q h l) ?_
  intro D _ h
  have : IsPreorder 𝕋 fun a b => tl q a b = true := { refl := tl_refl q rq, trans := fun a b c => tl_trans tq c a b }
  have w := words q rq tq (steps q rq tq h)
  have c1 := (Set.partiallyWellOrderedOn_univ_iff.mpr wq).image_of_monotone_on (r':=fun s t => tl q s t = true) (f:=(T.leaf : A → 𝕋))
    fun a _ b _ l => by simpa [tl] using l
  have c2 := pwo_union fun i : U => h.image_of_monotone_on (r':=fun a b => tl q a b = true) (f:=fun t => (T.un i t : 𝕋)) fun a _ b _ l => by
    simp only [tl,Bool.or_eq_true,Bool.and_eq_true]; exact .inr ⟨by simp,l⟩
  have c3 := pwo_union fun i : B => (h.prod h).image_of_monotone_on (r':=fun a b => tl q a b = true) (f:=fun t => (T.bin i t.1 t.2 : 𝕋)) fun a _ b _ l => by
    simp only [tl,Bool.or_eq_true,Bool.and_eq_true]; exact .inr ⟨⟨by simp,l.1⟩,l.2⟩
  have c4 := (h.prod w).image_of_monotone_on (r':=fun a b => tl q a b = true) (f:=fun t => (T.app t.1 t.2 : 𝕋)) fun a _ b _ l => by
    simp only [tl,Bool.or_eq_true,Bool.and_eq_true]; exact .inr l
  refine (((c1.union c2).union c3).union c4).mono ?_
  rintro t ⟨_,ht⟩
  cases t with
  | leaf a => exact .inl (.inl (.inl ⟨a,trivial,rfl⟩))
  | un i t => exact .inl (.inl (.inr (Set.mem_iUnion.mpr ⟨i,t,ht t (by simp [inT]),rfl⟩)))
  | bin i t t' => exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,(t,t'),⟨ht t (by simp [inT]),ht t' (by simp [inT])⟩,rfl⟩))
  | app t w =>
    refine .inr ⟨(t,w),⟨ht t (by simp [inT]),fun b m v iv => ht v ?_⟩,rfl⟩
    simp only [inT]; exact .inr (mem_inW iv m)

theorem tl_wqo (wq : WellQuasiOrdered fun a b => q a b = true) (f : ℕ → 𝕋) : ∃ i j, i < j ∧ tl q (f i) (f j) = true :=
  (tl_pwo q rq tq wq).exists_lt fun _ => trivial
end wqo

/-! ## Values -/
open Ordinal
private abbrev O := Ordinal.{0}

/-- A function on ordinals that does not go down and is monotone, above 1. -/
structure Nice (F : O → O) : Prop where
  infl : ∀ x, 1 < x → x ≤ F x
  mono : ∀ x y, 1 < x → x ≤ y → F x ≤ F y

/-- The values of the operations. -/
structure Sem (A U B C R K : Type) where
  v : A → O
  u : U → O → O
  b : B → O → O → O
  c : C → O → O
  r : R → O → O → O
  k : K → (O → O) → O → O

/-- **The condition on the operations.** -/
structure Mon (q : A → A → Bool) (M : Sem A U B C R K) : Prop where
  leaf : ∀ a b, q a b = true → M.v a ≤ M.v b
  u_mono : ∀ i x y, x ≤ y → M.u i x ≤ M.u i y
  u_infl : ∀ i x, x ≤ M.u i x
  b_mono : ∀ i x y x' y', x ≤ x' → y ≤ y' → M.b i x y ≤ M.b i x' y'
  b_left : ∀ i x y, x ≤ M.b i x y
  b_right : ∀ i x y, y ≤ M.b i x y
  c_nice : ∀ i, Nice (M.c i)
  r_nice : ∀ i y, 1 ≤ y → Nice (M.r i y)
  r_mono : ∀ i y y' x, 1 ≤ y → y ≤ y' → 1 < x → M.r i y x ≤ M.r i y' x
  r_arg : ∀ i y x, 1 ≤ y → 1 < x → y ≤ M.r i y x
  k_nice : ∀ i F, Nice F → Nice (M.k i F)
  k_infl : ∀ i F, Nice F → ∀ x, 1 < x → F x ≤ M.k i F x
  k_mono : ∀ i F G, Nice F → Nice G → (∀ x, 1 < x → F x ≤ G x) → ∀ x, 1 < x → M.k i F x ≤ M.k i G x

variable (M : Sem A U B C R K)
mutual
noncomputable def valT : 𝕋 → O
  | .leaf a => M.v a
  | .un i t => M.u i (valT t)
  | .bin i t t' => M.b i (valT t) (valT t')
  | .app t w => valW w (valT t)
noncomputable def valS : 𝕊 → O → O
  | .con i => M.c i
  | .ar i t => M.r i (valT t)
  | .cl i w => M.k i (valW w)
noncomputable def valW : 𝕎 → O → O
  | .nil => fun x => x
  | .cons a w => fun x => valW w (valS a x)
end
mutual
/-- A word stands only after a term with a value above 1, and an argument of a step has a value of at least 1. -/
def okT : 𝕋 → Prop
  | .leaf _ => True
  | .un _ t => okT t
  | .bin _ t t' => okT t ∧ okT t'
  | .app t w => okT t ∧ 1 < valT M t ∧ okW w
def okS : 𝕊 → Prop
  | .con _ => True
  | .ar _ t => okT t ∧ 1 ≤ valT M t
  | .cl _ w => okW w
def okW : 𝕎 → Prop
  | .nil => True
  | .cons a w => okS a ∧ okW w
end

section mono
variable {M} {q} (m : Mon q M)
include m
mutual
theorem niceS : ∀ a : 𝕊, okS M a → Nice (valS M a)
  | .con i, _ => by simpa only [valS] using m.c_nice i
  | .ar i t, h => by simp only [okS] at h; simpa only [valS] using m.r_nice i _ h.2
  | .cl i w, h => by simp only [okS] at h; simpa only [valS] using m.k_nice i _ (niceW w h)
theorem niceW : ∀ w : 𝕎, okW M w → Nice (valW M w)
  | .nil, _ => by simp only [valW]; exact ⟨fun _ _ => le_rfl,fun _ _ _ h => h⟩
  | .cons a w, h => by
    simp only [okW] at h
    have a := niceS a h.1
    have b := niceW w h.2
    simp only [valW]
    exact ⟨fun x l => (a.infl x l).trans (b.infl _ (l.trans_le (a.infl x l))),fun x y l h => b.mono _ _ (l.trans_le (a.infl x l)) (a.mono x y l h)⟩
end

mutual
/-- **The order is monotone for the values.** -/
theorem tl_val : ∀ (t s : 𝕋), okT M s → okT M t → tl q s t = true → valT M s ≤ valT M t
  | .leaf b, s, _, _, h => by
    cases s <;> simp only [tl,Bool.false_eq_true] at h
    simpa only [valT] using m.leaf _ _ h
  | .un i t, s, hs, ht, h => by
    simp only [okT] at ht
    simp only [tl,Bool.or_eq_true] at h
    simp only [valT]
    rcases h with h|h
    · exact (tl_val t s hs ht h).trans (m.u_infl _ _)
    cases s <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    simp only [okT] at hs
    simp only [valT]
    exact m.u_mono _ _ _ (tl_val t _ hs ht h)
  | .bin i t t', s, hs, ht, h => by
    simp only [okT] at ht
    simp only [tl,Bool.or_eq_true] at h
    simp only [valT]
    rcases h with (h|h)|h
    · exact (tl_val t s hs ht.1 h).trans (m.b_left _ _ _)
    · exact (tl_val t' s hs ht.2 h).trans (m.b_right _ _ _)
    cases s <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,h⟩,h'⟩ := h
    simp only [okT] at hs
    simp only [valT]
    exact m.b_mono _ _ _ _ _ (tl_val t _ hs.1 ht.1 h) (tl_val t' _ hs.2 ht.2 h')
  | .app t w, s, hs, ht, h => by
    simp only [okT] at ht
    simp only [tl,Bool.or_eq_true] at h
    simp only [valT]
    rcases h with (h|h)|h
    · exact (tl_val t s hs ht.1 h).trans ((niceW m w ht.2.2).infl _ ht.2.1)
    · exact tw_val w s hs ht.2.2 h _ ht.2.1
    cases s <;> simp only [Bool.false_eq_true,Bool.and_eq_true] at h
    simp only [okT] at hs
    simp only [valT]
    exact (wl_val w _ hs.2.2 ht.2.2 h.2 _ hs.2.1).trans ((niceW m w ht.2.2).mono _ _ hs.2.1 (tl_val t _ hs.1 ht.1 h.1))
theorem tw_val : ∀ (w : 𝕎) (s : 𝕋), okT M s → okW M w → tw q s w = true → ∀ x, 1 < x → valT M s ≤ valW M w x
  | .nil, _, _, _, h => by simp [tw] at h
  | .cons a w, s, hs, hw, h => by
    simp only [okW] at hw
    simp only [tw,Bool.or_eq_true] at h
    intro x l
    have g := l.trans_le ((niceS m a hw.1).infl x l)
    simp only [valW]
    rcases h with h|h
    · exact (ts_val a s hs hw.1 h x l).trans ((niceW m w hw.2).infl _ g)
    · exact tw_val w s hs hw.2 h _ g
theorem ts_val : ∀ (a : 𝕊) (s : 𝕋), okT M s → okS M a → ts q s a = true → ∀ x, 1 < x → valT M s ≤ valS M a x
  | .con _, _, _, _, h => by simp [ts] at h
  | .ar i t, s, hs, ha, h => by
    simp only [okS] at ha
    simp only [ts] at h
    intro x l
    simp only [valS]
    exact (tl_val t s hs ha.1 h).trans (m.r_arg _ _ _ ha.2 l)
  | .cl i w, s, hs, ha, h => by
    simp only [okS] at ha
    simp only [ts] at h
    intro x l
    simp only [valS]
    exact (tw_val w s hs ha h x l).trans (m.k_infl _ _ (niceW m w ha) x l)
theorem sl_val : ∀ (b a : 𝕊), okS M a → okS M b → sl q a b = true → ∀ x, 1 < x → valS M a x ≤ valS M b x
  | .con i, a, _, _, h => by
    cases a <;> simp only [sl,Bool.false_eq_true,decide_eq_true_eq] at h
    subst h; exact fun _ _ => le_rfl
  | .ar i t, a, ha, hb, h => by
    cases a <;> simp only [sl,Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    simp only [okS] at ha hb
    intro x l
    simp only [valS]
    exact m.r_mono _ _ _ _ ha.2 (tl_val t _ ha.1 hb.1 h) l
  | .cl i w, a, ha, hb, h => by
    simp only [okS] at hb
    simp only [sl,Bool.or_eq_true] at h
    intro x l
    rcases h with h|h
    · have := wl_val w (.cons a .nil) (by simp only [okW]; exact ⟨ha,trivial⟩) hb h x l
      simp only [valW] at this
      simp only [valS]
      exact this.trans (m.k_infl _ _ (niceW m w hb) x l)
    cases a <;> simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    simp only [okS] at ha
    simp only [valS]
    exact m.k_mono _ _ _ (niceW m _ ha) (niceW m w hb) (wl_val w _ ha hb h) x l
theorem wl_val : ∀ (w v : 𝕎), okW M v → okW M w → wl q v w = true → ∀ x, 1 < x → valW M v x ≤ valW M w x
  | .nil, v, _, _, h => by
    cases v
    · exact fun _ _ => le_rfl
    · simp [wl] at h
  | .cons b w, v, hv, hw, h => by
    have nw := niceW m _ hw
    simp only [okW] at hw
    simp only [wl,Bool.or_eq_true] at h
    intro x l
    have g := (niceS m b hw.1).infl x l
    rcases h with h|h
    · refine (wl_val w v hv hw.2 h x l).trans ?_
      simp only [valW]
      exact (niceW m w hw.2).mono _ _ l g
    cases v with
    | nil => simpa only [valW] using nw.infl x l
    | cons a v =>
      simp only [Bool.and_eq_true] at h
      simp only [okW] at hv
      have g' := l.trans_le ((niceS m a hv.1).infl x l)
      simp only [valW]
      exact (wl_val w v hv.2 hw.2 h.2 _ g').trans ((niceW m w hw.2).mono _ _ g' (sl_val b a hv.1 hw.1 h.1 x l))
end
end mono
end
end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.tl_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.tl_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.tl_val
