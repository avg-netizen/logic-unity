import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic
/-!
# Good sequences without transitivity

`Wq r`: every infinite sequence has `i < j` with `r (f i) (f j)`; nothing else is asked of `r`. `WqOn r P`: the same for sequences in `P`.
* `WqOn.hom`: a subsequence in which `r` holds for all `i < j`.
* `WqOn.union`, `WqOn.list`, `WqOn.prod`.
* `min_bad`: a minimal bad sequence for a size in `ℕ`.
* `Bar r P`: the residues `{y ∈ P | ¬ r x y}` lead to the empty set; it holds for `WqOn r P`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {P Q : Set α}

/-- Every infinite sequence in `P` has a good pair. -/
def WqOn (r : α → α → Prop) (P : Set α) : Prop := ∀ f : ℕ → α, (∀ i, f i ∈ P) → ∃ i j, i < j ∧ r (f i) (f j)
/-- Every infinite sequence has a good pair. -/
def Wq (r : α → α → Prop) : Prop := ∀ f : ℕ → α, ∃ i j, i < j ∧ r (f i) (f j)
theorem Wq.on (h : Wq r) : WqOn r P := fun f _ => h f
theorem WqOn.all (h : WqOn r Set.univ) : Wq r := fun f => h f fun _ => trivial
theorem WqOn.mono (h : WqOn r P) (H : ∀ a ∈ Q, a ∈ P) : WqOn r Q := fun f hf => h f fun i => H _ (hf i)
/-- Transport along a map that reflects the relation. -/
theorem WqOn.pull (h : WqOn r P) (g : β → α) (Q : Set β) (hg : ∀ b ∈ Q, g b ∈ P) (H : ∀ a ∈ Q, ∀ b ∈ Q, r (g a) (g b) → s a b) : WqOn s Q := fun f hf => by
  obtain ⟨i,j,ij,q⟩ := h (fun i => g (f i)) fun i => hg _ (hf i)
  exact ⟨i,j,ij,H _ (hf i) _ (hf j) q⟩

/-- **A homogeneous subsequence**; no transitivity. -/
theorem WqOn.hom (h : WqOn r P) (f : ℕ → α) (hf : ∀ i, f i ∈ P) : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → r (f (g i)) (f (g j)) := by
  have key : ∀ A : Set ℕ, A.Infinite → ∃ x ∈ A, {j ∈ A | x < j ∧ r (f x) (f j)}.Infinite := by
    intro A hA
    by_contra! c
    have : ∃ g : ℕ → ℕ, (∀ n, g n ∈ A) ∧ ∀ m n, m < n → g m < g n ∧ ¬ r (f (g m)) (f (g n)) := by
      refine exists_seq_of_forall_finset_exists (fun x => x ∈ A) (fun x y => x < y ∧ ¬ r (f x) (f y)) fun s hs => ?_
      have fin : ((⋃ x ∈ s, {j ∈ A | x < j ∧ r (f x) (f j)}) ∪ ⋃ x ∈ s, Set.Iic x).Finite := by
        refine Set.Finite.union (Set.Finite.biUnion s.finite_toSet fun x hx => ?_) (Set.Finite.biUnion s.finite_toSet fun x _ => Set.finite_Iic x)
        exact c x (hs x hx)
      obtain ⟨y,yA,hy⟩ := (hA.sdiff fin).nonempty
      refine ⟨y,yA,fun x hx => ?_⟩
      have a : ¬ y ≤ x := fun q => hy (.inr (Set.mem_biUnion hx q))
      exact ⟨not_le.mp a,fun q => hy (.inl (Set.mem_biUnion hx ⟨yA,not_le.mp a,q⟩))⟩
    obtain ⟨g,_,hg⟩ := this
    obtain ⟨i,j,ij,q⟩ := h (fun n => f (g n)) fun n => hf _
    exact (hg i j ij).2 q
  choose x hx hi using key
  let step : {A : Set ℕ // A.Infinite} → {A : Set ℕ // A.Infinite} := fun A => ⟨_,hi A.1 A.2⟩
  let st : ℕ → {A : Set ℕ // A.Infinite} := fun n => step^[n] ⟨Set.univ,Set.infinite_univ⟩
  have ss : ∀ n, st (n+1) = step (st n) := fun n => Function.iterate_succ_apply' _ _ _
  have sub : ∀ n k, (st (n+k)).1 ⊆ (st n).1 := by
    intro n k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [← add_assoc,ss]; exact fun _ q => ih q.1
  let g : ℕ → ℕ := fun n => x (st n).1 (st n).2
  have hg : ∀ m n, m < n → g m < g n ∧ r (f (g m)) (f (g n)) := by
    intro m n mn
    obtain ⟨k,rfl⟩ : ∃ k, n = m+1+k := ⟨n-(m+1),by omega⟩
    have : g (m+1+k) ∈ (st (m+1)).1 := sub (m+1) k (hx _ _)
    rw [ss] at this
    exact this.2
  exact ⟨g,fun m n mn => (hg m n mn).1,fun i j ij => (hg i j ij).2⟩

theorem WqOn.union (h : WqOn r P) (h' : WqOn r Q) : WqOn r (P ∪ Q) := by
  intro f hf
  by_cases c : ∃ᶠ n in Filter.atTop, f n ∈ P
  · obtain ⟨g,gm,hg⟩ := Filter.extraction_of_frequently_atTop c
    obtain ⟨i,j,ij,q⟩ := h (fun n => f (g n)) hg
    exact ⟨_,_,gm ij,q⟩
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp c)
    obtain ⟨i,j,ij,q⟩ := h' (fun n => f (N+n)) fun n => (hf _).resolve_left (hN _ (by omega))
    exact ⟨_,_,by omega,q⟩
/-- Finitely many well-quasi-ordered pieces. -/
theorem WqOn.list {ι : Type*} (L : List ι) (S : ι → Set α) (h : ∀ i ∈ L, WqOn r (S i)) (hP : ∀ a ∈ P, ∃ i ∈ L, a ∈ S i) : WqOn r P := by
  induction L generalizing P with
  | nil => intro f hf; obtain ⟨_,q,_⟩ := hP _ (hf 0); cases q
  | cons i L ih =>
    have := (h i List.mem_cons_self).union (ih (P:={a | ∃ i ∈ L, a ∈ S i}) (fun j hj => h j (List.mem_cons_of_mem _ hj)) fun a q => q)
    refine this.mono fun a ha => ?_
    obtain ⟨j,hj,q⟩ := hP a ha
    rcases List.mem_cons.mp hj with rfl|hj
    · exact .inl q
    · exact .inr ⟨j,hj,q⟩
theorem WqOn.prod {Q : Set β} (h : WqOn r P) (h' : WqOn s Q) : WqOn (fun a b : α × β => r a.1 b.1 ∧ s a.2 b.2) {a | a.1 ∈ P ∧ a.2 ∈ Q} := by
  intro f hf
  obtain ⟨g,gm,hg⟩ := h.hom (fun n => (f n).1) fun n => (hf n).1
  obtain ⟨i,j,ij,q⟩ := h' (fun n => (f (g n)).2) fun n => (hf _).2
  exact ⟨_,_,gm ij,hg i j ij,q⟩
theorem wq_nat : Wq (fun a b : ℕ => a ≤ b) := fun f => wellQuasiOrdered_le f

/-- **A minimal bad sequence**: elements that are smaller than a term of it, and into which an earlier term goes only if it goes into that term, are well-quasi-ordered. -/
theorem min_bad (sz : α → ℕ) (h : ¬ WqOn r P) : ∃ f : ℕ → α, (∀ i, f i ∈ P) ∧ (∀ i j, i < j → ¬ r (f i) (f j)) ∧
    WqOn r {a | a ∈ P ∧ ∃ k, sz a < sz (f k) ∧ ∀ i, r (f i) a → r (f i) (f k)} := by
  unfold WqOn at h
  push Not at h
  obtain ⟨f₀,h₀,b₀⟩ := h
  obtain ⟨f,⟨⟨hf,hb⟩,hm⟩⟩ : ∃ f : ℕ → α, ((∀ i, f i ∈ P) ∧ ∀ i j, i < j → ¬ r (f i) (f j)) ∧ ∀ (n : ℕ) (g : ℕ → α), (∀ m, m < n → f m = g m) → sz (g n) < sz (f n) → ¬ ((∀ i, g i ∈ P) ∧ ∀ i j, i < j → ¬ r (g i) (g j)) := by
    obtain ⟨f,hf,hm⟩ := Set.PartiallyWellOrderedOn.exists_min_bad_of_exists_bad r sz P ⟨f₀,h₀,b₀⟩
    exact ⟨f,hf,fun n g a b => hm n g a b⟩
  refine ⟨f,hf,hb,fun h hh => ?_⟩
  choose hP k hk hr using hh
  obtain ⟨t,ht⟩ : ∃ t, ∀ t', k t ≤ k t' := by
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := WellFounded.has_min (wellFounded_lt (α:=ℕ)) (Set.range k) ⟨_,0,rfl⟩
    exact ⟨t,fun t' => not_lt.mp (ht _ ⟨t',rfl⟩)⟩
  let g : ℕ → α := fun m => if m < k t then f m else h (t+(m-k t))
  have gt : g (k t) = h t := by simp [g]
  have := hm (k t) g (fun m q => by simp [g,q]) (by rw [gt]; exact hk t)
  rw [not_and] at this
  have := this fun i => by
    by_cases c : i < k t
    · simpa [g,c] using hf i
    · simpa [g,c] using hP _
  push Not at this
  obtain ⟨i,j,ij,q⟩ := this
  by_cases cj : j < k t
  · have ci : i < k t := ij.trans cj
    simp only [g,ci,cj,if_true] at q
    exact absurd q (hb i j ij)
  by_cases ci : i < k t
  · simp only [g,ci,cj,if_true,if_false] at q
    exact absurd (hr _ i q) (hb i _ (ci.trans_le (ht _)))
  · simp only [g,ci,cj,if_false] at q
    exact ⟨_,_,by omega,q⟩

/-- **The residues end.** -/
inductive Bar (r : α → α → Prop) : Set α → Prop
  | mk (P : Set α) (h : ∀ x ∈ P, Bar r (P ∩ {y | ¬ r x y})) : Bar r P
theorem WqOn.bar (h : WqOn r P) : Bar r P := by
  by_contra c
  have key : ∀ Q : {Q : Set α // ¬ Bar r Q}, ∃ x ∈ Q.1, ¬ Bar r (Q.1 ∩ {y | ¬ r x y}) := fun Q => by
    by_contra! q; exact Q.2 (.mk _ q)
  choose x hx hn using key
  let step : {Q : Set α // ¬ Bar r Q} → {Q : Set α // ¬ Bar r Q} := fun Q => ⟨_,hn Q⟩
  let st : ℕ → {Q : Set α // ¬ Bar r Q} := fun n => step^[n] ⟨P,c⟩
  have ss : ∀ n, st (n+1) = step (st n) := fun n => Function.iterate_succ_apply' _ _ _
  have sub : ∀ n k, (st (n+k)).1 ⊆ (st n).1 := by
    intro n k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => rw [← add_assoc,ss]; exact fun _ q => ih q.1
  obtain ⟨i,j,ij,q⟩ := h (fun n => x (st n)) fun n => by have := sub 0 n (by rw [Nat.zero_add]; exact hx (st n)); exact this
  obtain ⟨k,rfl⟩ : ∃ k, j = i+1+k := ⟨j-(i+1),by omega⟩
  have := sub (i+1) k (hx _)
  rw [ss] at this
  exact this.2 q
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.min_bad
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.WqOn.bar
