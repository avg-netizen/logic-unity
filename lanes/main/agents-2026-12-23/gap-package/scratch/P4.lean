import P3
import Mathlib.SetTheory.Ordinal.Basic
set_option autoImplicit false
universe u v
namespace TreeGap
open Tree
variable {α : Type u} {Λ : Type v}
/-! ## 6. Special cases -/
section Cases
variable {r : α → α → Prop}

/-- **Kruskal's theorem** for finite ordered trees with marks: a single label. -/
theorem kruskal (hr : WellQuasiOrdered r) : WellQuasiOrdered fun t s : Tree α => ∃ f, Embedding r t s f ∧ f [] = [] := fun g => by
  obtain ⟨i, j, hij, f, F, h⟩ := gap_theorem (fun _ => (0 : ℕ)) hr g
  exact ⟨i, j, hij, f, F.toEmbedding, h⟩

/-- **Finitely many labels, which are kept.** This is H. Friedman's theorem on trees with `n` labels (published by S. Simpson, 1985; compared with the statement in A. Freund,
arXiv 2003.02714, only), for ordered trees and with the root sent to the root. -/
theorem gap_finite [LinearOrder Λ] [Finite Λ] : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id Eq t s f ∧ f [] = [] :=
  gap_theorem id (Finite.wellQuasiOrdered Eq)

/-- The same with a further mark at each vertex: the label is kept, the marks are related. -/
theorem gap_finite_marks [LinearOrder Λ] [Finite Λ] (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun t s : Tree (Λ × α) => ∃ f, GapEmbedding Prod.fst (fun a b => a.1 = b.1 ∧ r a.2 b.2) t s f ∧ f [] = [] :=
  gap_theorem Prod.fst ((Finite.wellQuasiOrdered Eq).and_comap hr Prod.fst Prod.snd)

/-- **Labels in a linear well-order, no other marks.** The relation on the marks is `≤`; `GapEmbedding.base` and `gap` contain it already. -/
theorem gap_labels [LinearOrder Λ] [WellFoundedLT Λ] : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] :=
  gap_theorem id wellQuasiOrdered_le
/-- **Labels are natural numbers.** -/
theorem gap_nat : WellQuasiOrdered fun t s : Tree ℕ => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] := gap_labels
/-- **Labels are ordinals.** -/
theorem gap_ordinal : WellQuasiOrdered fun t s : Tree Ordinal.{v} => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] := gap_labels

/-- For a linear order of labels "well-ordered" is also necessary: trees with one vertex show it. -/
theorem wellFounded_of_gap [LinearOrder Λ] (H : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id (fun _ _ => True) t s f) : WellFoundedLT Λ := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  obtain ⟨i, j, hij, f, F⟩ := H fun n => .node (g n) []
  exact absurd (F.base [] _ List.nil_prefix (mark?_nil _)) (not_le.mpr (g.map_rel_iff.mpr hij))

/-- The word `l` as a tree: a root without a letter, and the letters as its children. -/
def ofWord (l : List α) : Tree (Option α) := .node none (l.map fun a => .node (some a) [])
theorem ofWord_letter {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : (ofWord l).mark? [i] = some (some a) := by
  rw [mark?_cons (s := .node (some a) []) (by simp [ofWord, children, h]), mark?_nil]; rfl
theorem ofWord_mark {l : List α} {i : ℕ} {p : List ℕ} {b : Option α} (h : (ofWord l).mark? (i :: p) = some b) : p = [] ∧ ∃ a, l[i]? = some a ∧ b = some a := by
  obtain ⟨s, hs, h⟩ := exists_child h
  simp only [ofWord, children, List.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  rcases p with _ | ⟨j, p⟩
  · rw [mark?_nil] at h; cases h; exact ⟨rfl, a, ha, rfl⟩
  · obtain ⟨s, hs, _⟩ := exists_child h
    simp [children] at hs

/-- **Higman's lemma from Kruskal's theorem.** Words are trees of height one. `higman` above is used in the proof of the theorem, so this is not a new proof; it shows that the
statement about trees contains the one about words: `k` is a strictly increasing map of places, and the letter at `i` is related to the letter at `k i`. -/
theorem higman_of_kruskal (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun l l' : List α => ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i a, l[i]? = some a → ∃ b, l'[k i]? = some b ∧ r a b := fun g => by
  have hr' : WellQuasiOrdered (Option.Rel r) := fun f => by
    -- along a subsequence all terms are `none`, or none of them is
    obtain ⟨s, sm, hs⟩ := exists_good_subseq (Finite.wellQuasiOrdered (Eq : Bool → Bool → Prop)) fun n => (f n).isSome
    rcases e : f (s 0) with _ | a
    · have h1 := hs 0 1 Nat.one_pos
      have h2 : f (s 1) = none := by rw [e] at h1; simpa using h1.symm
      exact ⟨s 0, s 1, sm Nat.one_pos, by rw [e, h2]; exact .none⟩
    · have : ∀ n, ∃ b, f (s (n+1)) = some b := fun n => Option.isSome_iff_exists.mp (by rw [← hs 0 (n+1) (Nat.succ_pos n), e]; rfl)
      choose b hb using this
      obtain ⟨i, j, hij, h⟩ := hr b
      exact ⟨_, _, sm (Nat.succ_lt_succ hij), by rw [hb, hb]; exact .some h⟩
  obtain ⟨i, j, hij, f, F, hf⟩ := kruskal hr' fun n => ofWord (g n)
  obtain ⟨k, hk, h⟩ := F.child []
  refine ⟨i, j, hij, k, hk, fun n a ha => ?_⟩
  have h1 := ofWord_letter ha
  obtain ⟨b, hb, hab⟩ := F.mark [n] _ h1
  obtain ⟨p, hp⟩ := h n (vertex_iff.mpr ⟨_, h1⟩)
  rw [hf, List.nil_append, List.nil_append] at hp
  rw [← hp] at hb
  obtain ⟨-, b, hb', rfl⟩ := ofWord_mark hb
  cases hab with
  | some hab => exact ⟨b, hb', hab⟩

/-! ### The conditions have content -/
/-- The path with the marks of `l`, from the root up. -/
def path (a : α) : List α → Tree α
  | [] => .node a []
  | b :: l => .node a [path b l]
theorem path_vertex {l : List α} : ∀ {a : α} {p : List ℕ}, (path a l).Vertex p → ∀ i ∈ p, i = 0 := by
  induction l with
  | nil =>
    intro a p h
    rcases p with _ | ⟨i, p⟩
    · simp
    · obtain ⟨b, hb⟩ := vertex_iff.mp h
      obtain ⟨s, hs, _⟩ := exists_child hb
      simp [path, children] at hs
  | cons c l ih =>
    intro a p h
    rcases p with _ | ⟨i, p⟩
    · simp
    · obtain ⟨b, hb⟩ := vertex_iff.mp h
      obtain ⟨s, hs, hb⟩ := exists_child hb
      rcases i with _ | i
      · simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rfl
        · exact ih (vertex_iff.mpr ⟨b, hb⟩) i hi
      · simp [path, children] at hs
/-- **Branches stay apart**: a root with two children has no embedding into a path. -/
theorem fork_not_into_path (a b c d : α) (l : List α) (f : List ℕ → List ℕ) : ¬ Embedding r (.node a [.node b [], .node c []]) (path d l) f := fun F => by
  obtain ⟨k, hk, h⟩ := F.child []
  have v : (Tree.node a [.node b [], .node c []]).Vertex [1] := vertex_iff.mpr ⟨c, rfl⟩
  have h0 := path_vertex ((F.vertex v).of_prefix (h 1 v)) (k 1) (by simp)
  have := hk Nat.one_pos
  omega
/-- **The gap condition is a condition**: the path with the labels 0, 1 goes into the path with the labels 0, 0, 1 as a tree, but not with the gap condition. -/
theorem gap_bites (f : List ℕ → List ℕ) : ¬ (GapEmbedding id Eq (path 0 [1]) (path 0 [0, 1]) f ∧ f [] = []) := fun ⟨F, h0⟩ => by
  have v : (path 0 [1]).mark? [0] = some 1 := rfl
  obtain ⟨b, hb, rfl⟩ := F.mark [0] 1 v
  obtain ⟨k, _, h⟩ := F.child []
  have hk := h 0 (vertex_iff.mpr ⟨_, v⟩)
  rw [h0, List.nil_append] at hk
  have k0 := path_vertex ((F.vertex (vertex_iff.mpr ⟨_, v⟩)).of_prefix hk) (k 0) (by simp)
  rw [k0] at hk
  have := F.gap [] 0 1 v [0] 0 (by rw [h0]; exact List.nil_prefix) (by rw [h0]; simp) hk rfl
  simp at this
theorem kruskal_misses_gap : Embedding Eq (path 0 [1]) (path 0 [0, 1]) (fun p => match p with | [] => [] | _ => [0, 0]) where
  mark p a h := by
    rcases p with _ | ⟨i, p⟩
    · exact ⟨a, h, rfl⟩
    · have hi := path_vertex (vertex_iff.mpr ⟨_, h⟩) i (by simp)
      subst hi
      rcases p with _ | ⟨j, p⟩
      · exact ⟨a, h, rfl⟩
      · obtain ⟨s, hs, h⟩ := exists_child h
        simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs
        obtain ⟨s, hs, _⟩ := exists_child h
        simp [children] at hs
  child p := by
    refine ⟨id, strictMono_id, fun i v => ?_⟩
    have hi := path_vertex v
    rcases p with _ | ⟨j, p⟩
    · rw [hi i (by simp)]; exact ⟨[0], rfl⟩
    · obtain ⟨b, hb⟩ := vertex_iff.mp v
      obtain rfl := hi j (by simp)
      obtain ⟨s, hs, h⟩ := exists_child hb
      simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      rcases p with _ | ⟨m, p⟩ <;>
      · obtain ⟨s, hs, _⟩ := exists_child h
        simp [children] at hs
end Cases
end TreeGap
#print axioms TreeGap.gap_finite_marks
