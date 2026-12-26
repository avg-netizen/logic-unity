import LogicUnity.CrossRepo.RoadFootReachTwo

/-!
# Unlimited reach ends, for all kinds

A general system, one row of letters, changed at the end only, as in `RoadFootReachMono`. There the termination of the greater system
is a hypothesis. Here it is proved for the greatest one, where every leaf goes down to the first point of smaller kind, and so for
every rule in which a leaf passes only over points of at least its own kind.

The proof is Buchholz's, with iterated inductive definitions, written for forests. `W n X`: all runs from the contents `X` end, if
`X` stands in a point of kind `n`. A last leaf of kind `j + 1 ≤ n` that nothing in `X` stops may there be replaced by a point of kind
`j` with any contents from `W j`; one of kind `> n` copies `X`.

* `ends`: every word ends without bounds.
* `ends_free`, `ends_bd`: so it does for free choice and for every bound.
* `less_reach_all`, `less_reach2_all`: `less_reach` and `less_reach2` without the hypothesis.
-/

namespace LogicUnity.CrossRepo.RoadFootReachEnds
open RoadFootReachMono RoadFootReachMono.F Relation

/-- Calls that do not reach the bottom, and taking away the last leaf. -/
inductive In : F → F → Prop
  | rm (C S i) : In (plug C (pt S i nil)) (plug C S)
  | zero (P j B S k) : In (plug ((P, j) :: B) (pt S 0 nil)) (plug B (rep P j S k))
  | go (A f B S i k) (h : ∀ g ∈ A, i + 1 ≤ g.2) (h' : f.2 < i + 1) :
      In (plug (A ++ f :: B) (pt S (i + 1) nil)) (plug (A ++ f :: B) (it S i A k))

inductive G (n : ℕ∞) (U : ℕ → F → Prop) : F → Prop
  | mk (X) (h1 : ∀ X', In X X' → G n U X')
      (h2 : ∀ C S j, X = plug C (pt S (j + 1) nil) → (∀ g ∈ C, j + 1 ≤ g.2) → ((j + 1 : ℕ) : ℕ∞) ≤ n → ∀ Z, U j Z →
        G n U (plug C (pt S j Z)))
      (h3 : ∀ C S j, X = plug C (pt S (j + 1) nil) → (∀ g ∈ C, j + 1 ≤ g.2) → n < ((j + 1 : ℕ) : ℕ∞) → ∀ k,
        G n U (plug C (it S j C k))) : G n U X

def W (n : ℕ) : F → Prop := G n fun j Z => ∃ _ : j < n, W j Z
termination_by n
/-- All leaves that nothing stops may be replaced. -/
def Wo : F → Prop := G ⊤ W

/-- Collapse: `Wo` lies in every `W n`. -/
theorem Wo.to {X} (h : Wo X) : ∀ n, W n X := by
  induction h with
  | mk X h1 h2 h3 i1 i2 i3 =>
    intro n; rw [W]
    refine .mk X (fun X' s => ?_) (fun C S j e hC hj Z hZ => ?_) (fun C S j e hC hj k => ?_)
    · have := i1 X' s n; rwa [W] at this
    · have := i2 C S j e hC le_top Z hZ.2 n; rwa [W] at this
    · have key : ∀ k n, W n (plug C (it S j C k)) := fun k => by
        induction k with
        | zero => exact i1 _ (e ▸ .rm C S (j + 1))
        | succ k ih => exact i2 C S j e hC le_top _ (ih j)
      have := key k n; rwa [W] at this

theorem plug_split {C Y S j Z} (e : pt S j Z = plug C Y) : (C = [] ∧ Y = pt S j Z) ∨ ∃ C', C = C' ++ [(S, j)] ∧ Z = plug C' Y := by
  rcases List.eq_nil_or_concat C with rfl | ⟨C', ⟨P, k⟩, rfl⟩
  · exact .inl ⟨rfl, e.symm⟩
  · rw [List.concat_eq_append, plug_app] at e; simp only [plug, pt.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; exact .inr ⟨C', List.concat_eq_append, rfl⟩

/-- A point of kind `j` with contents from `W j`. -/
theorem point (j : ℕ) : ∀ Z, W j Z → ∀ S, Wo S → Wo (pt S j Z) := by
  induction j using Nat.strong_induction_on with
  | _ j ij =>
    intro Z hZ
    rw [W] at hZ
    induction hZ with
    | mk Z h1 h2 h3 i1 i2 i3 =>
      intro S hS
      refine .mk _ (fun X' s => ?_) (fun C S' i e hC _ Z' hZ' => ?_) (fun _ _ _ _ _ h => absurd h (by simp))
      · generalize e : pt S j Z = X at s
        cases s with
        | rm C S' i =>
          rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', rfl, rfl⟩
          · cases e'; exact hS
          · rw [plug_app]; exact i1 _ (.rm C' S' i) S hS
        | zero P j' B S' k =>
          rcases plug_split e with ⟨h, _⟩ | ⟨C', h, rfl⟩
          · cases h
          · cases C' with
            | nil =>
              cases h
              have a : ∀ T, Wo T → Wo (pt T j S') := i1 _ (.rm [] S' 0)
              show Wo (rep S j S' k)
              induction k with
              | zero => exact a S hS
              | succ k ih => exact a _ ih
            | cons f C' =>
              cases h; show Wo (plug (C' ++ [(S, j)]) _); rw [plug_app]; exact i1 _ (.zero P j' C' S' k) S hS
        | go A f B S' i k h h' =>
          rcases plug_split e with ⟨h, _⟩ | ⟨C', q, rfl⟩
          · simp at h
          · rcases List.eq_nil_or_concat B with rfl | ⟨B', g, rfl⟩
            · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
              cases q'
              rw [plug_app]
              exact i3 A S' i rfl h (by exact_mod_cast h') k S hS
            · have q2 : (A ++ f :: B') ++ [g] = C' ++ [(S, j)] := by simpa using q
              obtain ⟨rfl, q'⟩ := List.append_inj' q2 rfl
              cases q'
              have := i1 _ (.go A f B' S' i k h h') S hS
              show Wo _
              simpa [plug_app, plug] using this
      · rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', rfl, rfl⟩
        · cases e'; exact ij i (by omega) Z' hZ' S hS
        · have l : i + 1 ≤ j := hC (S, j) (by simp)
          rw [plug_app]
          exact i2 C' S' i rfl (fun g hg => hC g (by simp [hg])) (by exact_mod_cast l) Z' ⟨by omega, hZ'⟩ S hS

theorem nil_ne {C S i} : F.nil ≠ plug C (pt S i nil) := by
  intro e
  rcases List.eq_nil_or_concat C with rfl | ⟨C', ⟨P, k⟩, rfl⟩
  · cases e
  · rw [List.concat_eq_append, plug_app] at e; cases e
theorem all (X : F) : Wo X := by
  induction X with
  | nil =>
    refine .mk _ (fun X' s => ?_) (fun _ _ _ e => absurd e nil_ne) (fun _ _ _ e => absurd e nil_ne)
    generalize e : F.nil = X at s
    cases s <;> exact absurd e nil_ne
  | pt S k X iS iX => exact point k X (iX.to k) S iS

/-- **Without any bound every word ends**, for all kinds. -/
theorem ends (w : F) : Acc (Dn (Max Set.univ)) w := by
  have h := (all w).to 0
  rw [W] at h
  induction h with
  | mk X h1 h2 h3 i1 i2 i3 =>
    refine ⟨_, fun v s => ?_⟩
    change Step _ X v at s
    generalize e : X = Y at s
    cases s with
    | top => exact i1 _ (e ▸ .rm [] _ 0)
    | zero P j B S k => exact i1 _ (e ▸ .zero P j B S k)
    | go A B S i k h =>
      obtain ⟨a, b⟩ := h.2 trivial
      cases B with
      | nil =>
        have := i3 A S i (by simpa using e) a (by exact_mod_cast Nat.succ_pos i) k
        simpa using this
      | cons f B => exact i1 _ (e ▸ .go A f B S i k a (b f B rfl))

/-- Free choice of the stopping place, over points of at least the own kind. -/
theorem ends_free {Ok} (hO : ∀ i A B, Ok i A B → Free Set.univ i A B) (w : F) : Acc (Dn Ok) w := (rank_reach hO (ends w)).1
/-- **Every bound.** -/
theorem ends_bd (m : ℕ → ℕ∞) (w : F) : Acc (Dn (Bd m)) w :=
  ends_free (bd_free fun _ h => absurd trivial h) w
theorem less_reach_all {m m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) (h' : ∀ i, m' i = 0 ∨ m' i = ⊤) (w) :
    (ends_bd m w).rank ≤ (ends_bd m' w).rank := (less_reach h h' (ends_bd m' w)).2
/-- For jumps at most 2 and any two bounds; with `m' = ⊤`: no bound gives more than no bound at all. -/
theorem less_reach2_all {m m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) (w) (hw : RoadFootReachCount.Kd 1 w) :
    (ends_bd m w).rank ≤ (ends_bd m' w).rank := (RoadFootReachTwo.less_reach2 h hw (ends_bd m' w)).2
end LogicUnity.CrossRepo.RoadFootReachEnds
