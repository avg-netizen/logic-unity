import LogicUnity.CrossRepo.RoadCrossRootTreeGap
import LogicUnity.CrossRepo.RoadCrossRootWqoGordRow
/-!
# `WqoGord.gap_rows` from the theorem over mathlib

`RoadCrossRootWqoGordRow.gap_rows` is the gap theorem for trees that are given by the depths of their rows, as this project uses it. Here the same statement is derived from
`TreeGap.gap_theorem`; the older proof is not used, only the definitions `Gr`, `Par`, `Up`, `UMap`, `UpE`, `BMap`.
* `exists_tree`: such a tree is a `Tree`; the mark of the vertex for row `r` of the tree number `i` is `(i, r)`. (`exists_forest` follows `WqoGord.row_forest`.)
* **`gap_rows`**: the statement; the last `example` says that it is the same as that of `WqoGord.gap_rows`.
-/
set_option autoImplicit false
namespace TreeGap.Rows
open Tree
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest (Gr Par Up UMap)
open LogicUnity.CrossRepo.RoadCrossRoot.WqoGord (UpE BMap)
open LogicUnity.CrossRepo.RoadCrossRoot (WqoGap.Wq)

/-- The mark at an address of a list of trees: the number of the tree, then the address in it. -/
def mark (F : List (Tree (ℕ × ℕ))) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | i :: p => F[i]?.bind fun t => t.mark? p

/-- The rows `s, …, t-1` are the vertices of `F`; the mark of the row `r` is `(i, r)`; order and ancestors agree. -/
structure Is (e : ℕ → ℕ) (i s t : ℕ) (F : List (Tree (ℕ × ℕ))) : Prop where
  rng : ∀ p v, mark F p = some v → v.1 = i ∧ s ≤ v.2 ∧ v.2 < t
  sur : ∀ r, s ≤ r → r < t → ∃ p, mark F p = some (i, r)
  lt : ∀ p q v w, mark F p = some v → mark F q = some w → p < q → v.2 < w.2
  an : ∀ p q v w, mark F p = some v → mark F q = some w → (p <+: q ↔ UpE e v.2 w.2)

theorem mark_node (a : ℕ × ℕ) (T : List (Tree (ℕ × ℕ))) (R : List (Tree (ℕ × ℕ))) (i : ℕ) (p : List ℕ) :
    mark (.node a T :: R) (0 :: i :: p) = mark T (i :: p) := rfl
theorem mark_succ (t : Tree (ℕ × ℕ)) (R : List (Tree (ℕ × ℕ))) (i : ℕ) (p : List ℕ) : mark (t :: R) ((i+1) :: p) = mark R (i :: p) := rfl

/-- A row `s`, the rows up to `m` above it, and the rows from `m` on beside it. -/
theorem Is.cons {e : ℕ → ℕ} {i s m t : ℕ} {T R : List (Tree (ℕ × ℕ))} (sm : s < m) (mt : m ≤ t) (hT : Is e i (s+1) m T) (hR : Is e i m t R)
    (h1 : ∀ r, s < r → r < m → e s < e r) (h2 : m < t → e m ≤ e s) : Is e i s t (.node (i, s) T :: R) := by
  -- a vertex is the root, a vertex of `T` or a vertex of `R`
  have cs : ∀ {p v}, mark (.node (i, s) T :: R) p = some v → (p = [0] ∧ v = (i, s)) ∨ (∃ q, p = 0 :: q ∧ q ≠ [] ∧ mark T q = some v) ∨
      ∃ j q, p = (j+1) :: q ∧ mark R (j :: q) = some v := fun {p v} h => by
    rcases p with _ | ⟨_ | j, _ | ⟨k, q⟩⟩
    · cases h
    · left; exact ⟨rfl, (Option.some.inj h).symm⟩
    · right; left; exact ⟨_, rfl, by simp, h⟩
    · right; right; exact ⟨_, _, rfl, h⟩
    · right; right; exact ⟨_, _, rfl, h⟩
  refine ⟨fun p v h => ?_, fun r a b => ?_, fun p q v w h k l => ?_, fun p q v w h k => ?_⟩
  · rcases cs h with ⟨rfl, rfl⟩ | ⟨q, rfl, _, h'⟩ | ⟨j, q, rfl, h'⟩
    · exact ⟨rfl, le_rfl, by simp only; omega⟩
    · have := hT.rng _ _ h'; exact ⟨this.1, by omega, by omega⟩
    · have := hR.rng _ _ h'; exact ⟨this.1, by omega, by omega⟩
  · rcases a.eq_or_lt with rfl | a
    · exact ⟨[0], rfl⟩
    · rcases lt_or_ge r m with c | c
      · obtain ⟨_ | ⟨j, p⟩, h⟩ := hT.sur r a c
        · cases h
        · exact ⟨0 :: j :: p, h⟩
      · obtain ⟨_ | ⟨j, p⟩, h⟩ := hR.sur r c b
        · cases h
        · exact ⟨(j+1) :: p, h⟩
  · rcases cs h with ⟨rfl, rfl⟩ | ⟨p, rfl, np, h'⟩ | ⟨j, p, rfl, h'⟩ <;> rcases cs k with ⟨rfl, rfl⟩ | ⟨q, rfl, nq, k'⟩ | ⟨j', q, rfl, k'⟩
    · exact absurd l (List.lt_irrefl _)
    · have := hT.rng _ _ k'; simp only; omega
    · have := hR.rng _ _ k'; simp only; omega
    · rw [List.cons_lt_cons_iff] at l; simp at l
    · exact hT.lt _ _ _ _ h' k' (by simpa using l)
    · have := hT.rng _ _ h'; have := hR.rng _ _ k'; omega
    · rw [List.cons_lt_cons_iff] at l; simp at l
    · rw [List.cons_lt_cons_iff] at l; simp at l
    · refine hR.lt _ _ _ _ h' k' ?_
      rw [List.cons_lt_cons_iff] at l ⊢; exact l.imp (fun x => by omega) fun x => ⟨by omega, x.2⟩
  · rcases cs h with ⟨rfl, rfl⟩ | ⟨p, rfl, np, h'⟩ | ⟨j, p, rfl, h'⟩ <;> rcases cs k with ⟨rfl, rfl⟩ | ⟨q, rfl, nq, k'⟩ | ⟨j', q, rfl, k'⟩
    · exact iff_of_true List.prefix_rfl (.inl rfl)
    · have := hT.rng _ _ k'
      exact iff_of_true (by simp) (.inr ⟨by simp only; omega, fun r a b => h1 r a (by omega)⟩)
    · have := hR.rng _ _ k'
      refine iff_of_false (by simp) fun u => ?_
      rcases u with u | u
      · simp only at u; omega
      · have := u.2 m sm this.2.1; have := h2 (by omega); simp only at *; omega
    · have := hT.rng _ _ h'
      exact iff_of_false (by simpa using np) fun u => by have := u.le; simp only at this; omega
    · rw [List.cons_prefix_cons, eq_self_iff_true, true_and]; exact hT.an _ _ _ _ h' k'
    · have a := hT.rng _ _ h'; have b := hR.rng _ _ k'
      refine iff_of_false (by simp) fun u => ?_
      rcases u with u | u
      · omega
      · have := u.2 m a.2.2 b.2.1; have := h1 _ a.2.1 a.2.2; have := h2 (by omega); omega
    · have := hR.rng _ _ h'
      exact iff_of_false (by simp) fun u => by have := u.le; simp only at this; omega
    · have := hR.rng _ _ h'; have := hT.rng _ _ k'
      exact iff_of_false (by simp) fun u => by have := u.le; omega
    · rw [List.cons_prefix_cons, Nat.add_right_cancel_iff, ← List.cons_prefix_cons]; exact hR.an _ _ _ _ h' k'

theorem Is.nil (e : ℕ → ℕ) (i s : ℕ) : Is e i s s [] :=
  have no : ∀ {p v}, mark [] p ≠ some v := fun {p v} => by cases p <;> simp [mark]
  ⟨fun _ _ h => (no h).elim, fun r a b => by omega, fun _ _ _ _ h => (no h).elim, fun _ _ _ _ h => (no h).elim⟩

/-- **The rows are a list of trees.** -/
theorem exists_forest (e : ℕ → ℕ) (i : ℕ) : ∀ k d s t, t ≤ s+k → s ≤ t → (s < t → e s = d) → (∀ r, s ≤ r → r < t → d ≤ e r) →
    (∀ r, s ≤ r → r+1 < t → e (r+1) ≤ e r+1) → ∃ F, Is e i s t F := by
  intro k
  induction k with
  | zero => intro d s t a b _ _ _; obtain rfl : s = t := by omega
            exact ⟨[], .nil e i s⟩
  | succ k ih =>
    intro d s t a b c H H'
    rcases b.eq_or_lt with rfl | b
    · exact ⟨[], .nil e i s⟩
    have ex : ∃ m, s < m ∧ (m = t ∨ e m = d) := ⟨t, b, .inl rfl⟩
    classical
    let m := Nat.find ex
    obtain ⟨sm, hm⟩ : s < m ∧ (m = t ∨ e m = d) := Nat.find_spec ex
    have mt : m ≤ t := Nat.find_min' ex ⟨b, .inl rfl⟩
    have mn : ∀ r, s < r → r < m → d+1 ≤ e r := fun r p q => by
      have h1 := Nat.find_min ex q
      have h2 := H r p.le (by omega)
      have : e r ≠ d := fun h => h1 ⟨p, .inr h⟩
      omega
    obtain ⟨T, hT⟩ := ih (d+1) (s+1) m (by omega) sm (fun p => le_antisymm (by have := H' s le_rfl (by omega); rw [c b] at this; exact this) (mn _ (by omega) p))
      (fun r p q => mn r p q) fun r p q => H' r (by omega) (by omega)
    obtain ⟨R, hR⟩ := ih d m t (by omega) mt (fun p => hm.resolve_left (by omega)) (fun r p q => H r (by omega) q) fun r p q => H' r (by omega) q
    exact ⟨_, hT.cons sm mt hR (fun r p q => by have := mn r p q; have := c b; omega) fun p => by have := hm.resolve_left (by omega); have := c b; omega⟩

/-- **A tree given by the depths of its rows `2, …, n` is a tree** with the row `2` at the root. -/
theorem exists_tree {e : ℕ → ℕ} {n : ℕ} (i : ℕ) (G : Gr e n) (h : 2 ≤ n) : ∃ T : Tree (ℕ × ℕ), T.root = (i, 2) ∧
    (∀ p v, T.mark? p = some v → v.1 = i ∧ 2 ≤ v.2 ∧ v.2 ≤ n) ∧ (∀ r, 2 ≤ r → r ≤ n → ∃ p, T.mark? p = some (i, r)) ∧
    (∀ p q v w, T.mark? p = some v → T.mark? q = some w → p < q → v.2 < w.2) ∧
    ∀ p q v w, T.mark? p = some v → T.mark? q = some w → (p <+: q ↔ UpE e v.2 w.2) := by
  obtain ⟨F, hF⟩ := exists_forest e i n (e 2+1) 3 (n+1) (by omega) (by omega) (fun h => le_antisymm (G.one 2 le_rfl (by omega)) (G.root 3 le_rfl (by omega)))
    (fun r a b => G.root r a (by omega)) fun r a b => G.one r (by omega) (by omega)
  have I := hF.cons (s := 2) (by omega) le_rfl (.nil e i (n+1)) (fun r a b => G.root r a (by omega)) (fun h => by omega)
  refine ⟨.node (i, 2) F, rfl, fun p v h => ?_, fun r a b => ?_, fun p q v w h k l => ?_, fun p q v w h k => ?_⟩
  · have := I.rng (0 :: p) v h; omega
  · obtain ⟨_ | ⟨_ | j, p⟩, h⟩ := I.sur r a (by omega)
    · cases h
    · exact ⟨p, h⟩
    · cases h
  · exact I.lt (0 :: p) (0 :: q) v w h k (by simpa using l)
  · exact (by simp : p <+: q ↔ 0 :: p <+: 0 :: q).trans (I.an (0 :: p) (0 :: q) v w h k)

/-- **`WqoGord.gap_rows`, derived from `TreeGap.gap_theorem`**, word for word the same statement. -/
theorem gap_rows {Λ β : Type*} [LinearOrder Λ] [WellFoundedLT Λ] {D : β → β → Prop} (hD : LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.Wq D) (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Λ)
    (d : ℕ → ℕ → β) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) : ∃ i j f, i < j ∧ BMap D (e i) (l i) (d i) (n i) (e j) (l j) (d j) (n j) f := by
  by_cases c : ∃ i, n i < 2
  · obtain ⟨i, c⟩ := c
    exact ⟨i, i+1, id, by omega, ⟨⟨rfl, fun i j a b c => b, fun i a b => by omega, fun i a b => by omega, fun z i a b P => by have := P.1; omega, fun z i a b P => by have := P.1; omega⟩,
      fun i a b => by omega, fun i j x a b => by omega⟩⟩
  push Not at c
  choose T T0 rng sur lt an using fun i => exists_tree i (G i) (c i)
  have hD' : WellQuasiOrdered fun v w : ℕ × ℕ => D (d v.1 v.2) (d w.1 w.2) := fun f => hD fun k => d (f k).1 (f k).2
  obtain ⟨i, j, ij, φ, F, φ0⟩ := gap_theorem (fun v => l v.1 v.2) hD' T
  -- the address of a row, and the row at the image
  have ex : ∀ r, ∃ p, 2 ≤ r → r ≤ n i → (T i).mark? p = some (i, r) := fun r => by
    by_cases h : 2 ≤ r ∧ r ≤ n i
    · obtain ⟨p, hp⟩ := sur i r h.1 h.2; exact ⟨p, fun _ _ => hp⟩
    · exact ⟨[], fun a b => (h ⟨a, b⟩).elim⟩
  choose a ha using ex
  have ex : ∀ r, ∃ r', 2 ≤ r → r ≤ n i → (T j).mark? (φ (a r)) = some (j, r') ∧ D (d i r) (d j r') := fun r => by
    by_cases h : 2 ≤ r ∧ r ≤ n i
    · obtain ⟨⟨j', r'⟩, hb, hd⟩ := F.mark _ _ (ha r h.1 h.2)
      obtain rfl : j' = j := (rng j _ _ hb).1
      exact ⟨r', fun _ _ => ⟨hb, hd⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose f hf using ex
  have va : ∀ {r}, 2 ≤ r → r ≤ n i → (T i).Vertex (a r) := fun h1 h2 => vertex_iff.mpr ⟨_, ha _ h1 h2⟩
  -- order and ancestors of rows and of addresses
  have uniq : ∀ {k p q v}, (T k).mark? p = some v → (T k).mark? q = some v → p = q := fun {k p q v} h h' =>
    ((an k _ _ _ _ h h').mpr (.inl rfl)).eq_of_length_le ((an k _ _ _ _ h' h).mpr (.inl rfl)).length_le
  have alt : ∀ {r r'}, 2 ≤ r → r < r' → r' ≤ n i → a r < a r' := fun {r r'} h1 h2 h3 => by
    have A := ha r h1 (by omega); have B := ha r' (by omega) h3
    rcases lt_trichotomy (a r) (a r') with h | h | h
    · exact h
    · rw [h, B] at A; cases A; omega
    · have := lt i _ _ _ _ B A h; simp only at this; omega
  have mono : ∀ r r', 2 ≤ r → r < r' → r' ≤ n i → f r < f r' := fun r r' h1 h2 h3 =>
    lt j _ _ _ _ (hf r h1 (by omega)).1 (hf r' (by omega) h3).1 (F.lt (va h1 (by omega)) (va (by omega) h3) (alt h1 h2 h3))
  have a2 : a 2 = [] := uniq (ha 2 le_rfl (c i)) (by rw [mark?_nil, T0])
  have f2 : f 2 = 2 := by
    have := (hf 2 le_rfl (c i)).1
    rw [a2, φ0, mark?_nil, T0] at this
    exact (congrArg Prod.snd (Option.some.inj this)).symm
  -- the parent of a row
  have par : ∀ {z r}, 2 ≤ z → r ≤ n i → Par (e i) z r → ∃ m, a r = a z ++ [m] := fun {z r} h1 h2 P => by
    have zr := P.1
    have hr := ha r (by omega) h2
    obtain ⟨q, hq⟩ := (an i _ _ _ _ (ha z h1 (by omega)) hr).mpr (.inr ⟨P.1, P.2.2⟩)
    rcases q with _ | ⟨m, q⟩
    · rw [List.append_nil] at hq
      have := ha z h1 (by omega); rw [hq, hr] at this; cases this; omega
    · refine ⟨m, ?_⟩
      have pq : a z ++ [m] <+: a r := ⟨q, by rw [← hq]; simp⟩
      obtain ⟨y, hy⟩ := vertex_iff.mp ((va (by omega) h2).of_prefix pq)
      have h3 := (an i _ _ _ _ (ha z h1 (by omega)) hy).mp (List.prefix_append _ _)
      have h4 := (an i _ _ _ _ hy hr).mp pq
      rcases h3 with h3 | h3
      · have : y = (i, z) := Prod.ext (rng i _ _ hy).1 h3.symm
        have := uniq (this ▸ hy) (ha z h1 (by omega)); simp at this
      · rcases h4 with h4 | h4
        · exact uniq hr ((Prod.ext (rng i _ _ hy).1 h4 : y = (i, r)) ▸ hy)
        · have := h4.2 r h4.1 le_rfl; have := P.2.2 y.2 h3.1 h4.1.le; have := P.2.1; omega
  refine ⟨i, j, f, ij, ⟨⟨f2, mono, fun r h1 h2 => (rng j _ _ (hf r h1 h2).1).2.2, fun r h1 h2 => ?_, fun z r h1 h2 P => ?_, fun z r h1 h2 P x h3 h4 => ?_⟩,
    fun r h1 h2 => (hf r h1 h2).2, fun r r' x h1 h2 h3 h4 h5 h6 h7 => ?_⟩⟩
  · exact F.label_le (ha r (by omega) h2) (hf r (by omega) h2).1
  · have zr := P.1
    obtain ⟨m, hm⟩ := par h1 h2 P
    have hr := (hf r (by omega) h2).1
    have := (an j _ _ _ _ (hf z h1 (by omega)).1 hr).mp (by
      have v := va (by omega) h2; rw [hm] at v ⊢; exact F.mono _ v)
    rcases this with h | h
    · have := mono z r h1 zr h2; simp only at h; omega
    · exact h
  · have zr := P.1
    obtain ⟨m, hm⟩ := par h1 h2 P
    have hr := (hf r (by omega) h2).1
    have hz := (hf z h1 (by omega)).1
    have R := rng j _ _ hr; have Z := rng j _ _ hz
    obtain ⟨p, hp⟩ := sur j x (by simp only at Z; omega) (by have := h4.1; simp only at R; omega)
    have pr : p <+: φ (a r) := (an j _ _ _ _ hp hr).mpr (.inr h4)
    have zr' : φ (a z) <+: φ (a r) := by have v := va (by omega) h2; rw [hm] at v ⊢; exact F.mono _ v
    have up : φ (a z) <+: p := (List.prefix_or_prefix_of_prefix zr' pr).resolve_right fun h => by
      have := ((an j _ _ _ _ hp hz).mp h).le; simp only at this; omega
    have hr' := ha r (by omega) h2
    rw [hm] at hr' pr
    exact F.gap _ _ _ hr' p _ up (fun h => by rw [h, hz] at hp; cases hp; omega) pr hp
  · have hr := (hf r h1 h2).1; have hr' := (hf r' h3 h4).1
    obtain ⟨p, hp⟩ := sur j x h5 (by have := h6.le; have := rng j _ _ hr; simp only at this; omega)
    obtain ⟨q, q1, q2, q3⟩ := F.meet (va h1 h2) (va h3 h4) ((an j _ _ _ _ hp hr).mpr h6) ((an j _ _ _ _ hp hr').mpr h7)
    obtain ⟨⟨i', y⟩, hy⟩ := vertex_iff.mp ((va h1 h2).of_prefix q1)
    have Y := rng i _ _ hy
    obtain rfl : i' = i := Y.1
    simp only at Y
    obtain rfl : q = a y := uniq hy (ha y Y.2.1 Y.2.2)
    exact ⟨y, Y.2.1, (an _ _ _ _ _ hy (ha r h1 h2)).mp q1, (an _ _ _ _ _ hy (ha r' h3 h4)).mp q2, (an j _ _ _ _ hp (hf y Y.2.1 Y.2.2).1).mp q3⟩
/-- The two theorems have the same statement. -/
example : @gap_rows = @LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gap_rows := rfl
end TreeGap.Rows
#print axioms TreeGap.Rows.gap_rows
