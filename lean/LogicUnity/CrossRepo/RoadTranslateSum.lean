import LogicUnity.CrossRepo.RoadTranslateLog
import Mathlib.Data.Multiset.Sort
/-!
# Natural sums from the calls

Each element x has a finite multiset of blocks, given by their exponents, which are elements of the same system. `nat M` is the natural sum of the powers ω^e, e in M: the sum in falling order.

* **`nat_rank`**: (1) each call of x takes one block, with exponent c, and puts in its place finitely many blocks whose exponents have a rank below that of c. (2) Each block can be worked on, with arbitrarily many copies: for each call v of c and each n there is a call that leaves n blocks of exponent ≥ v, or one of an exponent > v. Then rank x = natural sum of ω^(rank c) over the blocks c of x.

This is the hydra where any head may be cut; the number of copies may depend on everything.
-/
namespace LogicUnity.CrossRepo.RoadTranslateSum
open Ordinal
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The sum of the ω^e in the given order. -/
noncomputable def sm (l : List O) : O := l.foldr (fun e o => ω^e+o) 0
@[simp] theorem sm_nil : sm [] = 0 := rfl
@[simp] theorem sm_cons (a : O) (l : List O) : sm (a::l) = ω^a+sm l := rfl
theorem sm_append (l m : List O) : sm (l++m) = sm l+sm m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]
theorem sm_lt {l : List O} {e : O} (h : ∀ a ∈ l, a < e) : sm l < ω^e := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (h a (by simp))) (ih fun b m => h b (by simp [m]))
/-- The natural sum: the sum in falling order. -/
noncomputable def nat (M : Multiset O) : O := sm (M.sort (· ≥ ·))

theorem nat_eq {l : List O} (h : l.Pairwise (· ≥ ·)) : nat (l : Multiset O) = sm l := by
  unfold nat; congr 1
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm b a) (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
/-- Large blocks first. -/
theorem nat_split {A B : Multiset O} (h : ∀ a ∈ A, ∀ b ∈ B, b ≤ a) : nat (A+B) = nat A+nat B := by
  have e : A+B = ((A.sort (· ≥ ·)++B.sort (· ≥ ·) : List O) : Multiset O) := by rw [← Multiset.coe_add,Multiset.sort_eq,Multiset.sort_eq]
  rw [e,nat_eq,sm_append]; · rfl
  exact List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _,Multiset.pairwise_sort _ _,fun a ha b hb => h a ((Multiset.mem_sort _).mp ha) b ((Multiset.mem_sort _).mp hb)⟩
theorem nat_one (a : O) : nat {a} = ω^a := by
  have := nat_eq (l := [a]) (by simp); simpa using this
theorem nat_lt {M : Multiset O} {e : O} (h : ∀ a ∈ M, a < e) : nat M < ω^e := sm_lt fun a m => h a ((Multiset.mem_sort _).mp m)

/-- A block put in front counts at most as much as in its place. -/
theorem front (a : O) (M : Multiset O) : ω^a+nat M ≤ nat (a ::ₘ M) := by
  classical
  have sp : M = M.filter (a ≤ ·)+M.filter (¬ a ≤ ·) := (Multiset.filter_add_not _ _).symm
  set A := M.filter (a ≤ ·) with hA
  set B := M.filter (¬ a ≤ ·) with hB
  have mA : ∀ x ∈ A, a ≤ x := fun x h => (Multiset.mem_filter.mp h).2
  have mB : ∀ x ∈ B, x < a := fun x h => not_le.mp (Multiset.mem_filter.mp h).2
  have e1 : nat M = nat A+nat B := by conv_lhs => rw [sp]
                                      exact nat_split fun x hx y hy => ((mB y hy).trans_le (mA x hx)).le
  have e2 : nat (a ::ₘ M) = nat A+(ω^a+nat B) := by
    have : a ::ₘ M = A+({a}+B) := by conv_lhs => rw [sp]
                                     rw [← Multiset.singleton_add]; abel
    rw [this,nat_split,nat_split,nat_one]
    · intro x hx y hy; rw [Multiset.mem_singleton.mp hx]; exact (mB y hy).le
    · intro x hx y hy
      rcases Multiset.mem_add.mp hy with hy | hy
      · rw [Multiset.mem_singleton.mp hy]; exact mA x hx
      · exact ((mB y hy).trans_le (mA x hx)).le
  -- ω^a before the blocks ≥ a
  have com : ∀ l : List O, l.Pairwise (· ≥ ·) → (∀ x ∈ l, a ≤ x) → ω^a+sm l ≤ sm l+ω^a := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
      intro p q
      rcases (q x (by simp)).lt_or_eq with h | h
      · have : ω^a+(ω^x+sm l) = ω^x+sm l := by
          rw [← add_assoc]; congr 1
          exact add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr h) le_rfl
        rw [sm_cons,this]; exact le_self_add
      · subst h
        rw [sm_cons]
        calc ω^a+(ω^a+sm l) ≤ ω^a+(sm l+ω^a) := add_le_add le_rfl (ih (List.pairwise_cons.mp p).2 fun x h => q x (by simp [h]))
          _ = ω^a+sm l+ω^a := (add_assoc _ _ _).symm
  rw [e1,e2,← add_assoc,← add_assoc]
  exact add_le_add (com _ (Multiset.pairwise_sort _ _) fun x h => mA x ((Multiset.mem_sort _).mp h)) le_rfl
theorem nat_add_le (M m : Multiset O) : nat M+nat m ≤ nat (M+m) := by
  have go : ∀ l : List O, sm l+nat m ≤ nat ((l : Multiset O)+m) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [sm_cons,add_assoc,← Multiset.cons_coe,Multiset.cons_add]
      exact (add_le_add le_rfl ih).trans (front a _)
  have := go (M.sort (· ≥ ·))
  rwa [Multiset.sort_eq] at this
/-- One block replaced by smaller ones. -/
theorem nat_replace {M m : Multiset O} {c : O} (h : ∀ d ∈ m, d < c) : nat (M+m) < nat (c ::ₘ M) := by
  classical
  have sp : M = M.filter (c ≤ ·)+M.filter (¬ c ≤ ·) := (Multiset.filter_add_not _ _).symm
  set A := M.filter (c ≤ ·) with hA
  set B := M.filter (¬ c ≤ ·) with hB
  have mA : ∀ x ∈ A, c ≤ x := fun x h => (Multiset.mem_filter.mp h).2
  have mB : ∀ x ∈ B, x < c := fun x h => not_le.mp (Multiset.mem_filter.mp h).2
  have mm : ∀ x ∈ B+m, x < c := fun x hx => (Multiset.mem_add.mp hx).elim (mB x) (h x)
  have e1 : M+m = A+(B+m) := by conv_lhs => rw [sp]
                                abel
  have e2 : c ::ₘ M = A+({c}+B) := by conv_lhs => rw [sp]
                                      rw [← Multiset.singleton_add]; abel
  rw [e1,e2,nat_split fun x hx y hy => ((mm y hy).trans_le (mA x hx)).le,nat_split (A := A) (B := {c}+B),nat_split (A := {c}),nat_one]
  · exact (add_lt_add_iff_left _).mpr ((nat_lt mm).trans_le le_self_add)
  · intro x hx y hy; rw [Multiset.mem_singleton.mp hx]; exact (mB y hy).le
  · intro x hx y hy
    rcases Multiset.mem_add.mp hy with hy | hy
    · rw [Multiset.mem_singleton.mp hy]; exact mA x hx
    · exact ((mB y hy).trans_le (mA x hx)).le
theorem nat_many {m : Multiset O} {v : O} {n : ℕ} (h : n ≤ (m.filter (v ≤ ·)).card) : ω^v*n ≤ nat m := by
  classical
  have go : ∀ l : List O, (∀ x ∈ l, v ≤ x) → ω^v*(l.length : O) ≤ sm l := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro q
      rw [List.length_cons,Nat.cast_succ,← Nat.cast_one,← Nat.cast_add,Nat.add_comm,Nat.cast_add,Nat.cast_one,mul_add,mul_one,sm_cons]
      exact add_le_add (opow_le_opow_right omega0_pos (q a (by simp))) (ih fun x h => q x (by simp [h]))
  have k := go ((m.filter (v ≤ ·)).sort (· ≥ ·)) fun x hx => (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)).2
  rw [Multiset.length_sort] at k
  refine le_trans (mul_le_mul_right (by exact_mod_cast h) _) (k.trans ?_)
  have e : m = m.filter (v ≤ ·)+m.filter (¬ v ≤ ·) := (Multiset.filter_add_not _ _).symm
  conv_rhs => rw [e]
  exact le_trans le_self_add (nat_add_le _ _)

variable {α : Type} {r : α → O} {call : α → α → Prop} {bl : α → Multiset α}

/-- **Natural sums from the calls.** -/
theorem nat_rank (up : ∀ x y, call x y → r y < r x) (least : ∀ x o, (∀ y, call x y → r y < o) → r x ≤ o)
    (h1 : ∀ x y, call x y → ∃ c M m, bl x = c ::ₘ M ∧ bl y = M+m ∧ ∀ d ∈ m, r d < r c)
    (h2 : ∀ x c M, bl x = c ::ₘ M → r c = 0 → ∃ y m, call x y ∧ bl y = M+m)
    (h3 : ∀ x c M, bl x = c ::ₘ M → ∀ v, call c v → ∀ n : ℕ, ∃ y m, call x y ∧ bl y = M+m ∧ (n ≤ ((m.map r).filter (r v ≤ ·)).card ∨ ∃ d ∈ m, r v < r d)) :
    ∀ x, r x = nat ((bl x).map r) := by
  have key : ∀ o : O, ∀ x, r x = o → r x = nat ((bl x).map r) := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      rintro x rfl
      refine le_antisymm (least x _ fun y hy => ?_) ?_
      · obtain ⟨c,M,m,e,f,h⟩ := h1 x y hy
        rw [ih _ (up x y hy) y rfl,e,f,Multiset.map_add,Multiset.map_cons]
        exact nat_replace fun d hd => by obtain ⟨d,k,rfl⟩ := Multiset.mem_map.mp hd; exact h d k
      · by_cases e0 : bl x = 0
        · rw [e0]; have : nat 0 = 0 := nat_eq (l := []) .nil
          rw [Multiset.map_zero,this]; exact zero_le
        -- a block of least exponent
        obtain ⟨c,hc,mc⟩ : ∃ c ∈ bl x, ∀ d ∈ bl x, r c ≤ r d := by
          obtain ⟨c0,h0⟩ := Multiset.exists_mem_of_ne_zero e0
          obtain ⟨c,hc,m⟩ := WellFounded.has_min (InvImage.wf r wellFounded_lt) {d | d ∈ bl x} ⟨c0,h0⟩
          exact ⟨c,hc,fun d hd => not_lt.mp (m d hd)⟩
        obtain ⟨M,hM⟩ := Multiset.exists_cons_of_mem hc
        have e : nat ((bl x).map r) = nat (M.map r)+ω^(r c) := by
          rw [hM,Multiset.map_cons,← Multiset.singleton_add,add_comm,nat_split,nat_one]
          intro a ha b hb
          obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
          rw [Multiset.mem_singleton.mp hb]
          exact mc d (by rw [hM]; exact Multiset.mem_cons_of_mem hd)
        rw [e]
        by_cases z : r c = 0
        · obtain ⟨y,m,hy,f⟩ := h2 x c M hM z
          have l := up x y hy
          rw [z,opow_zero]
          refine Order.add_one_le_of_lt (lt_of_le_of_lt ?_ l)
          rw [ih _ l y rfl,f,Multiset.map_add]
          exact le_self_add.trans (nat_add_le _ _)
        · refine le_of_forall_lt fun a ha => ?_
          obtain ⟨d,hd,la⟩ := (lt_add_iff (opow_pos _ omega0_pos).ne').mp ha
          obtain ⟨p,hp,n,hn⟩ := (lt_omega0_opow z).mp hd
          obtain ⟨v,hv,ev⟩ : ∃ v, call c v ∧ p ≤ r v := by
            by_contra k; push Not at k
            exact absurd (least c p k) (not_le.mpr hp)
          obtain ⟨y,m,hy,f,k⟩ := h3 x c M hM v hv n
          have l := up x y hy
          refine lt_of_le_of_lt ?_ l
          rw [ih _ l y rfl,f,Multiset.map_add]
          refine la.trans (le_trans (add_le_add le_rfl ?_) (nat_add_le _ _))
          refine hn.le.trans (le_trans (mul_le_mul_left (opow_le_opow_right omega0_pos ev) _) ?_)
          rcases k with k | ⟨d,hd,k⟩
          · exact nat_many k
          · have one := nat_many (m := m.map r) (v := r d) (n := 1) (Multiset.card_pos_iff_exists_mem.mpr ⟨r d,Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem r hd,le_rfl⟩⟩)
            rw [Nat.cast_one,mul_one] at one
            exact ((opow_mul_lt_opow (natCast_lt_omega0 n) k).le).trans one
  exact fun x => key _ x rfl

end LogicUnity.CrossRepo.RoadTranslateSum

#print axioms LogicUnity.CrossRepo.RoadTranslateSum.nat_rank
