import P1
set_option autoImplicit false
universe u v
namespace TreeGap
/-! ## 3. Lists: Higman's lemma -/
section Lists
variable {α : Type u} {r : α → α → Prop}

theorem sublistForall₂_of_suffix {l s t : List α} (h : List.SublistForall₂ r l s) : s <:+ t → List.SublistForall₂ r l t := by
  rintro ⟨p, rfl⟩
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons_right ih

/-- **Higman's lemma.** `List.SublistForall₂ r l l'` says that `l` is related term by term to a sublist of `l'`. Mathlib has this for reflexive and transitive relations
(`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`); here `r` need not be transitive. The proof uses the minimality principle with a single label. -/
theorem higman (hr : WellQuasiOrdered r) : WellQuasiOrdered (List.SublistForall₂ r) := by
  by_contra H
  have S : Parts (List.SublistForall₂ r) (fun s l => s <:+ l ∧ s.length < l.length) (fun _ => (0 : ℕ)) :=
    ⟨Subrelation.wf (fun {_ _} h => h.2) (InvImage.wf List.length wellFounded_lt), fun h p _ => sublistForall₂_of_suffix h p.1,
      fun h k _ => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩
  obtain ⟨g, bad, -, least⟩ := minimality S H
  have cons : ∀ n, ∃ a l, g n = a :: l := fun n => by
    rcases e : g n with _ | ⟨a, l⟩
    · exact (bad n (n+1) (by omega) (by rw [e]; exact .nil)).elim
    · exact ⟨a, l, rfl⟩
  choose a l e using cons
  obtain ⟨s, sm, hs⟩ := exists_good_subseq hr a
  refine least (fun n => l (s n)) (fun i j hij h => bad _ _ (sm hij) ?_) fun j => ⟨s j, ?_⟩
  · rw [e, e]; exact .cons (hs i j hij) h
  · rw [e]; exact ⟨List.suffix_cons _ _, Nat.lt_succ_self _⟩

/-- The same as a map of places. -/
theorem exists_strictMono_of_sublistForall₂ {l l' : List α} (h : List.SublistForall₂ r l l') :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i a, l[i]? = some a → ∃ b, l'[k i]? = some b ∧ r a b := by
  induction h with
  | nil => exact ⟨id, strictMono_id, fun i a h => by simp at h⟩
  | cons hab _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    refine ⟨fun i => Nat.casesOn i 0 fun i => k i + 1, strictMono_nat_of_lt_succ fun i => ?_, fun i a e => ?_⟩
    · rcases i with _ | i
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (hk (Nat.lt_succ_self i))
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at e ⊢; exact ⟨_, rfl, e ▸ hab⟩
      · simpa using h i a (by simpa using e)
  | cons_right _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨fun i => k i + 1, fun i j l => Nat.succ_lt_succ (hk l), fun i a e => by simpa using h i a e⟩
end Lists

/-! ## 4. Trees and embeddings -/

/-- **Finite ordered trees** with an element of `α` (a *mark*) at each vertex: the mark of the root and the list of the trees above it. -/
inductive Tree (α : Type u) : Type u
  | node (a : α) (children : List (Tree α)) : Tree α

namespace Tree
variable {α : Type u}
def root : Tree α → α
  | node a _ => a
def children : Tree α → List (Tree α)
  | node _ ts => ts

/-- **Vertices are addresses.** The root has the address `[]`, and the child number `i` (from 0) of the vertex `p` has the address `p ++ [i]`.
`t.mark? p` is the mark at the vertex `p`, and `none` if `t` has no such vertex. So `p <+: q` (`p` is a prefix of `q`) says that `p` is `q` or lies on the way from the root to `q`,
and the lexicographic order `p < q` of lists is the order in which the vertices are met in preorder. -/
def mark? : Tree α → List ℕ → Option α
  | t, [] => some t.root
  | t, i :: p => t.children[i]?.bind fun s => mark? s p

/-- `p` is a vertex of `t`. -/
def Vertex (t : Tree α) (p : List ℕ) : Prop := (t.mark? p).isSome

theorem mark?_nil (t : Tree α) : t.mark? [] = some t.root := by cases t; rfl
theorem mark?_cons {t s : Tree α} {i : ℕ} (h : t.children[i]? = some s) (p : List ℕ) : t.mark? (i :: p) = s.mark? p := by
  cases t; simp only [mark?, h, Option.bind_some]
theorem exists_child {t : Tree α} {i : ℕ} {p : List ℕ} {a : α} (h : t.mark? (i :: p) = some a) : ∃ s, t.children[i]? = some s ∧ s.mark? p = some a := by
  cases t; exact Option.bind_eq_some_iff.mp h
theorem vertex_iff {t : Tree α} {p : List ℕ} : t.Vertex p ↔ ∃ a, t.mark? p = some a := Option.isSome_iff_exists
theorem Vertex.nil (t : Tree α) : t.Vertex [] := vertex_iff.mpr ⟨_, t.mark?_nil⟩
/-- What lies on the way to a vertex is a vertex. -/
theorem Vertex.of_prefix {p q : List ℕ} (h : p <+: q) : ∀ {t : Tree α}, t.Vertex q → t.Vertex p := by
  induction p generalizing q with
  | nil => exact fun {t} _ => .nil t
  | cons i p ih =>
    intro t hq
    obtain ⟨q, rfl, h'⟩ := List.cons_prefix_iff.mp h
    obtain ⟨a, ha⟩ := vertex_iff.mp hq
    obtain ⟨s, hs, ha⟩ := exists_child ha
    rw [Vertex, mark?_cons hs]
    exact ih h' (vertex_iff.mpr ⟨a, ha⟩)
theorem sizeOf_child {t s : Tree α} (h : s ∈ t.children) : sizeOf s < sizeOf t := by
  cases t with
  | node a ts => have := List.sizeOf_lt_of_mem (show s ∈ ts from h); simp only [node.sizeOf_spec]; omega
end Tree
open Tree

variable {α : Type u} {Λ : Type v}

/-- **Embeddings of ordered trees.** `f` sends vertices to vertices and respects the marks. For each vertex `p` the children of `p` go above different children of `f p`, and
in the same order: the child number `i` of `p` goes to the child number `k i` of `f p`, or to a vertex above it, where `k` is strictly increasing. -/
structure Embedding (r : α → α → Prop) (t s : Tree α) (f : List ℕ → List ℕ) : Prop where
  mark : ∀ p a, t.mark? p = some a → ∃ b, s.mark? (f p) = some b ∧ r a b
  child : ∀ p, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, t.Vertex (p ++ [i]) → f p ++ [k i] <+: f (p ++ [i])

/-- **The gap condition.** Each mark has a label `ℓ a`; the label of a vertex that is not the root can be read as the label of the edge below it.
* `gap`: for a child `p ++ [i]` of `p`, all vertices `x` after `f p` on the way to `f (p ++ [i])`, with the last one, have at least the label of `p ++ [i]`;
  in other words, all edges on the way from `f p` to `f (p ++ [i])` have at least the label of the edge from `p` to `p ++ [i]`.
* `base`: all vertices on the way from the root to the image of the root, with the last one, have at least the label of the root. If the root goes to the root, this says that its
  label is at most that of its image. -/
structure GapEmbedding [LE Λ] (ℓ : α → Λ) (r : α → α → Prop) (t s : Tree α) (f : List ℕ → List ℕ) : Prop extends Embedding r t s f where
  gap : ∀ p i a, t.mark? (p ++ [i]) = some a → ∀ x b, f p <+: x → x ≠ f p → x <+: f (p ++ [i]) → s.mark? x = some b → ℓ a ≤ ℓ b
  base : ∀ x b, x <+: f [] → s.mark? x = some b → ℓ t.root ≤ ℓ b

/-! ### What the definition gives -/
/-- Two addresses: one is a prefix of the other, or they part at a vertex `c`. -/
theorem address_cases : ∀ p q : List ℕ, p <+: q ∨ q <+: p ∨ ∃ c i j p' q', i ≠ j ∧ p = c ++ i :: p' ∧ q = c ++ j :: q'
  | [], q => .inl (List.nil_prefix)
  | _ :: _, [] => .inr (.inl List.nil_prefix)
  | i :: p, j :: q => by
    by_cases e : i = j
    · subst e
      rcases address_cases p q with h | h | ⟨c, i', j', p', q', ne, rfl, rfl⟩
      · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact .inr (.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · exact .inr (.inr ⟨i :: c, i', j', p', q', ne, rfl, rfl⟩)
    · exact .inr (.inr ⟨[], i, j, p, q, e, rfl, rfl⟩)

/-- Preorder: an ancestor comes first, and otherwise the vertex in the earlier branch. -/
theorem address_lt_iff : ∀ {p q : List ℕ}, p < q ↔ (p <+: q ∧ p ≠ q) ∨ ∃ c i j p' q', i < j ∧ p = c ++ i :: p' ∧ q = c ++ j :: q'
  | p, [] => by simp
  | [], j :: q => by simp
  | i :: p, j :: q => by
    rw [List.cons_lt_cons_iff, address_lt_iff (p := p) (q := q), List.cons_prefix_cons]
    constructor
    · rintro (h | ⟨rfl, ⟨h, ne⟩ | ⟨c, i', j', p', q', l, rfl, rfl⟩⟩)
      · exact .inr ⟨[], i, j, p, q, h, rfl, rfl⟩
      · exact .inl ⟨⟨rfl, h⟩, fun e => ne (List.cons.inj e).2⟩
      · exact .inr ⟨i :: c, i', j', p', q', l, rfl, rfl⟩
    · rintro (⟨⟨rfl, h⟩, ne⟩ | ⟨_ | ⟨c₀, c⟩, i', j', p', q', l, e, e'⟩)
      · exact .inr ⟨rfl, .inl ⟨h, fun e => ne (by rw [e])⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at e e'
        exact .inl (by omega)
      · simp only [List.cons_append, List.cons.injEq] at e e'
        obtain ⟨rfl, rfl⟩ := e; obtain ⟨rfl, rfl⟩ := e'
        exact .inr ⟨rfl, .inr ⟨c, i', j', p', q', l, rfl, rfl⟩⟩

namespace Embedding
variable {r : α → α → Prop} {t s : Tree α} {f : List ℕ → List ℕ}
theorem vertex (M : Embedding r t s f) {p : List ℕ} (h : t.Vertex p) : s.Vertex (f p) := by
  obtain ⟨a, ha⟩ := vertex_iff.mp h
  obtain ⟨b, hb, _⟩ := M.mark p a ha
  exact vertex_iff.mpr ⟨b, hb⟩
/-- Ancestors go to ancestors. -/
theorem mono (M : Embedding r t s f) {p : List ℕ} (q : List ℕ) (h : t.Vertex (p ++ q)) : f p <+: f (p ++ q) := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q i ih =>
    rw [← List.append_assoc] at h ⊢
    obtain ⟨k, _, hk⟩ := M.child (p ++ q)
    exact (ih (h.of_prefix (List.prefix_append _ _))).trans ((List.prefix_append _ _).trans (hk i h))
/-- What stands above different children of `c` goes above different children of `f c`, in the same order. -/
theorem branch (M : Embedding r t s f) (c : List ℕ) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i p, t.Vertex (c ++ i :: p) → f c ++ [k i] <+: f (c ++ i :: p) := by
  obtain ⟨k, hk, h⟩ := M.child c
  refine ⟨k, hk, fun i p v => ?_⟩
  have e : c ++ i :: p = c ++ [i] ++ p := by simp
  rw [e] at v ⊢
  exact (h i (v.of_prefix (List.prefix_append _ _))).trans (M.mono p v)
theorem append_singleton_inj {c q : List ℕ} {i j : ℕ} (h : c ++ [i] <+: q) (h' : c ++ [j] <+: q) : i = j := by
  have := List.prefix_of_prefix_length_le h h' (by simp)
  simpa using this
/-- **Ancestors in both directions.** -/
theorem prefix_iff (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) : f p <+: f q ↔ p <+: q := by
  constructor
  · intro h
    rcases address_cases p q with c | ⟨q', rfl⟩ | ⟨c, i, j, p', q', ne, rfl, rfl⟩
    · exact c
    · rcases q' with _ | ⟨i, q'⟩
      · rw [List.append_nil]
      · obtain ⟨k, _, hk⟩ := M.branch q
        have := ((hk i q' hp).trans h).length_le
        rw [List.length_append, List.length_singleton] at this
        omega
    · obtain ⟨k, hk, h'⟩ := M.branch c
      exact (ne (hk.injective (append_singleton_inj ((h' i p' hp).trans h) (h' j q' hq)))).elim
  · rintro ⟨q', rfl⟩; exact M.mono q' hq
theorem injective (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : f p = f q) : p = q :=
  ((M.prefix_iff hp hq).mp (by rw [h])).eq_of_length_le ((M.prefix_iff hq hp).mp (by rw [h])).length_le
/-- **Preorder is kept.** -/
theorem lt (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : p < q) : f p < f q := by
  rcases address_lt_iff.mp h with ⟨h, ne⟩ | ⟨c, i, j, p', q', l, rfl, rfl⟩
  · exact address_lt_iff.mpr (.inl ⟨(M.prefix_iff hp hq).mpr h, fun e => ne (M.injective hp hq e)⟩)
  · obtain ⟨k, hk, h'⟩ := M.branch c
    obtain ⟨x, hx⟩ := h' i p' hp
    obtain ⟨y, hy⟩ := h' j q' hq
    exact address_lt_iff.mpr (.inr ⟨f c, k i, k j, x, y, hk l, by simp [← hx], by simp [← hy]⟩)
/-- **Greatest common ancestors go to greatest common ancestors**: what lies on the ways to `f p` and to `f q` lies on the way to the image of a common ancestor of `p` and `q`. -/
theorem meet (M : Embedding r t s f) {p q x : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : x <+: f p) (h' : x <+: f q) :
    ∃ c, c <+: p ∧ c <+: q ∧ x <+: f c := by
  rcases address_cases p q with c | c | ⟨c, i, j, p', q', ne, rfl, rfl⟩
  · exact ⟨p, List.prefix_rfl, c, h⟩
  · exact ⟨q, c, List.prefix_rfl, h'⟩
  · refine ⟨c, List.prefix_append _ _, List.prefix_append _ _, ?_⟩
    obtain ⟨k, hk, hh⟩ := M.branch c
    have a := hh i p' hp
    have b := hh j q' hq
    rcases List.prefix_or_prefix_of_prefix h ((List.prefix_append _ _).trans a) with w | ⟨w, rfl⟩
    · exact w
    · rcases w with _ | ⟨m, w⟩
      · rw [List.append_nil]
      · have e : f c ++ [m] <+: f c ++ m :: w := ⟨w, by simp⟩
        exact (ne (hk.injective ((append_singleton_inj a (e.trans h)).trans (append_singleton_inj b (e.trans h')).symm))).elim
end Embedding

/-- The label of a vertex is at most that of its image. -/
theorem GapEmbedding.label_le [LE Λ] {ℓ : α → Λ} {r : α → α → Prop} {t s : Tree α} {f : List ℕ → List ℕ} (F : GapEmbedding ℓ r t s f) {p : List ℕ} {a b : α}
    (ha : t.mark? p = some a) (hb : s.mark? (f p) = some b) : ℓ a ≤ ℓ b := by
  rcases List.eq_nil_or_concat p with rfl | ⟨p, i, rfl⟩
  · rw [mark?_nil] at ha; cases ha; exact F.base _ b List.prefix_rfl hb
  · rw [List.concat_eq_append] at ha hb
    refine F.gap p i a ha _ b (F.mono [i] (vertex_iff.mpr ⟨a, ha⟩)) (fun e => ?_) List.prefix_rfl hb
    have v := vertex_iff.mpr ⟨a, ha⟩
    have := F.injective v (v.of_prefix (List.prefix_append _ _)) e
    simp at this

/-- The identity. -/
theorem GapEmbedding.refl [Preorder Λ] {ℓ : α → Λ} {r : α → α → Prop} (hr : ∀ a, r a a) (t : Tree α) : GapEmbedding ℓ r t t id where
  mark _ a h := ⟨a, h, hr a⟩
  child p := ⟨id, strictMono_id, fun _ _ => List.prefix_rfl⟩
  gap p i a h x b hx ne hx' hb := by
    obtain ⟨_ | ⟨j, y⟩, rfl⟩ := hx
    · simp at ne
    · have e : p ++ j :: y = p ++ [i] := hx'.eq_of_length_le (by simp)
      change t.mark? (p ++ j :: y) = some b at hb
      rw [e, h] at hb; cases hb; exact le_rfl
  base x b hx hb := by
    rw [id, List.prefix_nil] at hx; subst hx
    rw [mark?_nil] at hb; cases hb; exact le_rfl

/-- A vertex `x` after `f c` on the way to `f (c ++ q)` is after `f p` on the way to `f (p ++ [i])`, for a vertex `p ++ [i]` after `c` on the way to `c ++ q`. -/
theorem exists_edge (f : List ℕ → List ℕ) {c x : List ℕ} (q : List ℕ) (h : f c <+: x) (ne : x ≠ f c) (h' : x <+: f (c ++ q))
    (up : ∀ q', q' <+: q → f (c ++ q') <+: f (c ++ q)) :
    ∃ q' i, q' ++ [i] <+: q ∧ f (c ++ q') <+: x ∧ x ≠ f (c ++ q') ∧ x <+: f (c ++ (q' ++ [i])) := by
  -- the shortest beginning of `q` whose image is not before `x`
  have ex : ∃ n, x <+: f (c ++ q.take n) := ⟨q.length, by rwa [List.take_length]⟩
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => ne (by
    have := Nat.find_spec ex
    rw [e, List.take_zero, List.append_nil] at this
    exact this.eq_of_length_le h.length_le)
  have h1 := Nat.find_spec ex
  have h2 := Nat.find_min ex (m := m) (by omega)
  rw [hm] at h1
  have l : m < q.length := by
    by_contra l
    rw [List.take_of_length_le (by omega)] at h2; exact h2 h'
  refine ⟨q.take m, q[m], ?_, (List.prefix_or_prefix_of_prefix h' (up _ (List.take_prefix _ _))).resolve_left h2, fun e => h2 (by rw [← e]), ?_⟩
  · rw [List.take_append_getElem l]; exact List.take_prefix _ _
  · rwa [List.take_append_getElem l]

/-- **Embeddings with the gap condition can be composed.** So for reflexive and transitive `r` the relation of the theorem is reflexive and transitive. -/
theorem GapEmbedding.comp [Preorder Λ] {ℓ : α → Λ} {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c) {t s w : Tree α} {f g : List ℕ → List ℕ}
    (G : GapEmbedding ℓ r s w g) (F : GapEmbedding ℓ r t s f) : GapEmbedding ℓ r t w fun p => g (f p) := by
  -- a vertex on the way from `g c` to `g d` has at least the label of a vertex on the way from `c` to `d`
  have key : ∀ {c d x b}, c <+: d → s.Vertex d → g c <+: x → x ≠ g c → x <+: g d → w.mark? x = some b →
      ∃ y e, c <+: y ∧ y ≠ c ∧ y <+: d ∧ s.mark? y = some e ∧ ℓ e ≤ ℓ b := by
    rintro c _ x b ⟨q, rfl⟩ v h ne h' hb
    obtain ⟨q', i, hq, h1, h2, h3⟩ := exists_edge g q h ne h' fun q' ⟨q'', e⟩ => by
      subst e; rw [← List.append_assoc] at v ⊢; exact G.mono q'' v
    have hq : c ++ (q' ++ [i]) <+: c ++ q := (List.prefix_append_right_inj c).mpr hq
    obtain ⟨e, he⟩ := vertex_iff.mp (v.of_prefix hq)
    refine ⟨_, e, List.prefix_append _ _, by simp, hq, he, ?_⟩
    rw [← List.append_assoc] at he h3
    exact G.gap _ i e he x b h1 h2 h3 hb
  refine ⟨⟨fun p a h => ?_, fun p => ?_⟩, fun p i a ha x b h ne h' hb => ?_, fun x b h hb => ?_⟩
  · obtain ⟨b, hb, hab⟩ := F.mark p a h
    obtain ⟨c, hc, hbc⟩ := G.mark _ b hb
    exact ⟨c, hc, hr _ _ _ hab hbc⟩
  · obtain ⟨k, hk, h⟩ := F.child p
    obtain ⟨k', hk', h'⟩ := G.branch (f p)
    refine ⟨fun i => k' (k i), hk'.comp hk, fun i v => ?_⟩
    obtain ⟨q, hq⟩ := h i v
    have v' := F.vertex v
    have e : f (p ++ [i]) = f p ++ k i :: q := by rw [← hq]; simp
    beta_reduce
    rw [e] at v' ⊢
    exact h' _ _ v'
  · have v := vertex_iff.mpr ⟨a, ha⟩
    obtain ⟨y, e, h1, h2, h3, he, l⟩ := key (F.mono [i] v) (F.vertex v) h ne h' hb
    exact (F.gap p i a ha y e h1 h2 h3 he).trans l
  · have hr := F.base [] _ List.nil_prefix (mark?_nil s)
    by_cases c : x <+: g []
    · exact hr.trans (G.base x b c hb)
    · have h0 : g [] <+: x := (List.prefix_or_prefix_of_prefix h (G.mono (p := []) (f []) (F.vertex (.nil t)))).resolve_left c
      obtain ⟨y, e, -, -, h3, he, l⟩ := key List.nil_prefix (F.vertex (.nil t)) h0 (fun e => c (by rw [e])) h hb
      exact (F.base y e h3 he).trans l
end TreeGap
