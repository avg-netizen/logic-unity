import LogicUnity.CrossRepo.RnKruskalCover

/-!
# A node-level encoder of unit forests into original order-two codes

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-ENCODER-draft.md`
(I-1 component 5; continues A-R1058).

A-R1058 proved `Emb x y → CodeCovers c d` only on the serial and shared-root encoder
images, and named a node-level encoder as the blocking lemma. This file gives one, on
**all** of `UnitForest.U`.

Every node of a term gets its own points, laid out left to right (`lay`):

* a child node is one point `p`, followed by the points of its kids;
  row one: `p` reaches every point of its kids;
* a unit node is a row-two pair `s <₂ t`, followed by the points of its **init**
  (the items before it, which it binds) and then of its limit forest;
  row one: `s` reaches `t`, the whole init and the whole limit forest; `t` is isolated.

So the row-one relation is `i ≤ j ≤ i + span i` for a laminar span function, and the only
proper row-two edges are the unit pairs `s → s+1`. The unit is placed *before* its init:
this is what makes a unit a binder over the items before it, as in
`U.t (unit i l) = J (U.t l) (U.t i)`. The B(j) retained-forest shape
(`RnLimitIterationSource.repeated`) becomes a nest of pairs, each source reaching the
units it retains.

Main results.

* `nodeCode_pattern` — `pattern 2 (nodeCode x)` for every `x ≠ nil`.
* `emb_lcov` — every `Emb` derivation induces a point map `lay x → lay y` that is strictly
  increasing, carries row one forward, preserves the node kind of every point (child
  node / unit source / unit target) and sends each unit pair to a unit pair.
* `emb_nodeCovers` — `Emb x y → CodeCovers (nodeCode x) (nodeCode y)` on all of `U`.
* `emb_nodeValue_le` — the original unmarked values are then ordered, in every pure-R₂
  presentation.
* `lay_app_unit_not_append` — the `split` side condition is visible at code level: with a
  top-level unit the layout is not a concatenation.
-/

namespace LogicUnity.CrossRepo.RnNodeEncoder

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover

/-! ### Node layouts -/

/-- The kind of a point: a child node, the source of a unit pair, or its target. -/
inductive K
  | node
  | src
  | tgt
  deriving DecidableEq

/-- A layout: for each point, the number of later points it reaches in row one, and its
kind. -/
abbrev Lay := List (ℕ × K)

/-- Span of point `i` (0 outside the layout). -/
def sp (L : Lay) (i : ℕ) : ℕ := (L.getD i (0, .node)).1

/-- Kind of point `i` (`node` outside the layout). -/
def kd (L : Lay) (i : ℕ) : K := (L.getD i (0, .node)).2

/-- The node layout of a unit forest. -/
def lay : U → Lay
  | .nil => []
  | .child i c => lay i ++ ((lay c).length, .node) :: lay c
  | .unit i l => ((lay i ++ lay l).length + 1, .src) :: (0, .tgt) :: (lay i ++ lay l)

/-- Row one of a layout. -/
def R1 (L : Lay) (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i + sp L i

/-- Row two of a layout. -/
def R2 (L : Lay) (i j : ℕ) : Prop := i = j ∨ (kd L i = .src ∧ j = i + 1)

instance (L : Lay) (i j : ℕ) : Decidable (R1 L i j) :=
  inferInstanceAs (Decidable (i ≤ j ∧ j ≤ i + sp L i))

instance (L : Lay) (i j : ℕ) : Decidable (R2 L i j) :=
  inferInstanceAs (Decidable (i = j ∨ (kd L i = .src ∧ j = i + 1)))

/-! ### getD bookkeeping -/

section getD
variable {A B : Lay} {x : ℕ × K} {i : ℕ}

theorem sp_append_left (h : i < A.length) : sp (A ++ B) i = sp A i := by
  simp [sp, List.getElem?_append_left h]

theorem kd_append_left (h : i < A.length) : kd (A ++ B) i = kd A i := by
  simp [kd, List.getElem?_append_left h]

theorem sp_append_right (h : A.length ≤ i) : sp (A ++ B) i = sp B (i - A.length) := by
  simp [sp, List.getElem?_append_right h]

theorem kd_append_right (h : A.length ≤ i) : kd (A ++ B) i = kd B (i - A.length) := by
  simp [kd, List.getElem?_append_right h]

@[simp] theorem sp_cons_zero : sp (x :: A) 0 = x.1 := rfl
@[simp] theorem kd_cons_zero : kd (x :: A) 0 = x.2 := rfl
@[simp] theorem sp_cons_succ : sp (x :: A) (i + 1) = sp A i := rfl
@[simp] theorem kd_cons_succ : kd (x :: A) (i + 1) = kd A i := rfl

end getD

/-! ### Well-formed layouts: laminar spans, pairs followed by targets -/

/-- Well-formed layout. -/
structure WF (L : Lay) : Prop where
  bound : ∀ i < L.length, i + sp L i < L.length
  lam : ∀ i j, i ≤ j → j ≤ i + sp L i → j < L.length → j + sp L j ≤ i + sp L i
  pr : ∀ i < L.length, kd L i = .src →
    1 ≤ sp L i ∧ i + 1 < L.length ∧ kd L (i + 1) = .tgt ∧ sp L (i + 1) = 0

theorem WF.nil : WF [] := ⟨by simp, by simp, by simp⟩

theorem WF.append {A B : Lay} (hA : WF A) (hB : WF B) : WF (A ++ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi ⊢
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [sp_append_left h]; have := hA.bound i h; omega
    · rw [sp_append_right h]; have := hB.bound (i - A.length) (by omega); omega
  · intro i j hij hj hjl
    rw [List.length_append] at hjl
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [sp_append_left h] at hj ⊢
      have := hA.bound i h
      have hjA : j < A.length := by omega
      rw [sp_append_left hjA]
      exact hA.lam i j hij hj hjA
    · rw [sp_append_right h] at hj ⊢
      rw [sp_append_right (by omega : A.length ≤ j)]
      have := hB.lam (i - A.length) (j - A.length) (by omega) (by omega) (by omega)
      omega
  · intro i hi hs
    rw [List.length_append] at hi ⊢
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [kd_append_left h] at hs
      obtain ⟨h1, h2, h3, h4⟩ := hA.pr i h hs
      rw [sp_append_left h, kd_append_left h2, sp_append_left h2]
      exact ⟨h1, by omega, h3, h4⟩
    · rw [kd_append_right h] at hs
      obtain ⟨h1, h2, h3, h4⟩ := hB.pr (i - A.length) (by omega) hs
      rw [sp_append_right h, kd_append_right (by omega : A.length ≤ i + 1),
        sp_append_right (by omega : A.length ≤ i + 1),
        show i + 1 - A.length = i - A.length + 1 by omega]
      exact ⟨h1, by omega, h3, h4⟩

theorem WF.node {A : Lay} (hA : WF A) : WF ((A.length, .node) :: A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons, sp_cons_succ] at hi ⊢
      have := hA.bound i (by omega); omega
  · rintro (_ | i) (_ | j) hij hj hjl
    · simp
    · simp only [List.length_cons, sp_cons_succ, sp_cons_zero] at hj hjl ⊢
      have := hA.bound j (by omega); omega
    · omega
    · simp only [List.length_cons, sp_cons_succ] at hj hjl ⊢
      have := hA.lam i j (by omega) (by omega) (by omega); omega
  · rintro (_ | i) hi hs
    · simp at hs
    · simp only [List.length_cons, kd_cons_succ, sp_cons_succ] at hi hs ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hA.pr i (by omega) hs
      exact ⟨h1, by omega, h3, h4⟩

theorem WF.pairs {A : Lay} (hA : WF A) : WF ((A.length + 1, .src) :: (0, .tgt) :: A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _ | i) hi
    · simp
    · simp
    · simp only [List.length_cons, sp_cons_succ] at hi ⊢
      have := hA.bound i (by omega); omega
  · rintro (_ | _ | i) (_ | _ | j) hij hj hjl
    all_goals simp only [List.length_cons, sp_cons_succ, sp_cons_zero] at hj hjl ⊢
    all_goals try omega
    · have := hA.bound j (by omega); omega
    · have := hA.lam i j (by omega) (by omega) (by omega); omega
  · rintro (_ | _ | i) hi hs
    · simp
    · simp at hs
    · simp only [List.length_cons, kd_cons_succ, sp_cons_succ] at hi hs ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hA.pr i (by omega) hs
      exact ⟨h1, by omega, h3, h4⟩

theorem lay_wf : ∀ x : U, WF (lay x)
  | .nil => WF.nil
  | .child i c => (lay_wf i).append (lay_wf c).node
  | .unit i l => ((lay_wf i).append (lay_wf l)).pairs

/-! ### Node-preserving coverings of layouts -/

/-- A point map `g : L → M` that is strictly increasing, carries row one forward,
preserves the kind of every point and sends unit pairs to unit pairs. -/
structure LCov (L M : Lay) (g : ℕ → ℕ) : Prop where
  lt : ∀ i < L.length, g i < M.length
  mono : ∀ i j, i < j → j < L.length → g i < g j
  r1 : ∀ i j, j < L.length → i ≤ j → j ≤ i + sp L i → g j ≤ g i + sp M (g i)
  kind : ∀ i < L.length, kd M (g i) = kd L i
  succ : ∀ i < L.length, kd L i = .src → g (i + 1) = g i + 1

theorem LCov.nil (M : Lay) (g : ℕ → ℕ) : LCov [] M g :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem LCov.refl (L : Lay) : LCov L L id :=
  ⟨fun _ h => h, fun _ _ h _ => h, fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem LCov.append {A A' B B' : Lay} {g h : ℕ → ℕ} (hA : WF A)
    (cA : LCov A A' g) (cB : LCov B B' h) :
    LCov (A ++ B) (A' ++ B')
      (fun i => if i < A.length then g i else A'.length + h (i - A.length)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi ⊢
    split_ifs with h1
    · have := cA.lt i h1; omega
    · have := cB.lt (i - A.length) (by omega); omega
  · intro i j hij hj
    rw [List.length_append] at hj
    split_ifs with h1 h2 h2
    · exact cA.mono i j hij h2
    · have := cA.lt i h1; omega
    · omega
    · have := cB.mono (i - A.length) (j - A.length) (by omega) (by omega); omega
  · intro i j hj hij hji
    rw [List.length_append] at hj
    rcases Nat.lt_or_ge i A.length with h1 | h1
    · rw [sp_append_left h1] at hji
      have := hA.bound i h1
      have h2 : j < A.length := by omega
      simp only [if_pos h1, if_pos h2]
      rw [sp_append_left (cA.lt i h1)]
      exact cA.r1 i j h2 hij hji
    · rw [sp_append_right h1] at hji
      have h2 : ¬ j < A.length := by omega
      simp only [if_neg (not_lt.2 h1), if_neg h2]
      rw [sp_append_right (by omega), Nat.add_sub_cancel_left]
      have := cB.r1 (i - A.length) (j - A.length) (by omega) (by omega) (by omega)
      omega
  · intro i hi
    rw [List.length_append] at hi
    rcases Nat.lt_or_ge i A.length with h1 | h1
    · simp only [if_pos h1]
      rw [kd_append_left (cA.lt i h1), kd_append_left h1]
      exact cA.kind i h1
    · simp only [if_neg (not_lt.2 h1)]
      rw [kd_append_right (by omega), Nat.add_sub_cancel_left, kd_append_right h1]
      exact cB.kind _ (by omega)
  · intro i hi hs
    rw [List.length_append] at hi
    rcases Nat.lt_or_ge i A.length with h1 | h1
    · rw [kd_append_left h1] at hs
      have h2 := (hA.pr i h1 hs).2.1
      simp only [if_pos h1, if_pos h2]
      exact cA.succ i h1 hs
    · rw [kd_append_right h1] at hs
      have h2 : ¬ i + 1 < A.length := by omega
      simp only [if_neg (not_lt.2 h1), if_neg h2]
      rw [show i + 1 - A.length = i - A.length + 1 by omega,
        cB.succ (i - A.length) (by omega) hs]
      omega

theorem LCov.shift {A B : Lay} (C : Lay) {h : ℕ → ℕ} (cB : LCov A B h) :
    LCov A (C ++ B) (fun i => C.length + h i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [List.length_append]; have := cB.lt i hi; omega
  · intro i j hij hj; have := cB.mono i j hij hj; omega
  · intro i j hj hij hji
    rw [sp_append_right (by omega), Nat.add_sub_cancel_left]
    have := cB.r1 i j hj hij hji; omega
  · intro i hi
    rw [kd_append_right (by omega), Nat.add_sub_cancel_left]
    exact cB.kind i hi
  · intro i hi hs; rw [cB.succ i hi hs]; omega

theorem LCov.incl {A B : Lay} (C : Lay) {g : ℕ → ℕ} (c : LCov A B g) :
    LCov A (B ++ C) g := by
  refine ⟨?_, c.mono, ?_, ?_, c.succ⟩
  · intro i hi; rw [List.length_append]; have := c.lt i hi; omega
  · intro i j hj hij hji
    have hi : i < A.length := by omega
    rw [sp_append_left (c.lt i hi)]
    exact c.r1 i j hj hij hji
  · intro i hi
    rw [kd_append_left (c.lt i hi)]
    exact c.kind i hi

theorem LCov.node {A A' : Lay} {g : ℕ → ℕ} (c : LCov A A' g) :
    LCov ((A.length, .node) :: A) ((A'.length, .node) :: A')
      (fun i => if i = 0 then 0 else g (i - 1) + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons] at hi
      have := c.lt i (by omega); simp; omega
  · rintro (_ | i) (_ | j) hij hj
    · omega
    · simp
    · omega
    · simp only [List.length_cons] at hj
      have := c.mono i j (by omega) (by omega); simp; omega
  · rintro (_ | i) (_ | j) hj hij hji
    · simp
    · simp only [List.length_cons, sp_cons_zero] at hj hji
      have := c.lt j (by omega); simp; omega
    · omega
    · simp only [List.length_cons, sp_cons_succ] at hj hji
      have := c.r1 i j (by omega) (by omega) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sp_cons_succ]
      omega
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons] at hi
      simpa using c.kind i (by omega)
  · rintro (_ | i) hi hs
    · simp at hs
    · simp only [List.length_cons, kd_cons_succ] at hi hs
      simpa using c.succ i (by omega) hs

/-- The map on a unit pair followed by a body. -/
def pairMap (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => g i + 2

theorem sp_cons_cons {x y : ℕ × K} {A : Lay} (i : ℕ) : sp (x :: y :: A) (i + 2) = sp A i := rfl
theorem kd_cons_cons {x y : ℕ × K} {A : Lay} (i : ℕ) : kd (x :: y :: A) (i + 2) = kd A i := rfl

theorem LCov.pair {A A' : Lay} {g : ℕ → ℕ} (c : LCov A A' g) :
    LCov ((A.length + 1, .src) :: (0, .tgt) :: A) ((A'.length + 1, .src) :: (0, .tgt) :: A')
      (pairMap g) := by
  have e : ∀ i, pairMap g (i + 1 + 1) = g i + 2 := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | i) hi
    · simp [pairMap]
    · simp [pairMap]
    · simp only [List.length_cons] at hi
      have := c.lt i (by omega); rw [e]; simp only [List.length_cons]; omega
  · rintro (_ | _ | i) (_ | _ | j) hij hj
    all_goals simp only [List.length_cons] at hj
    all_goals try omega
    · show 0 < 1; omega
    · rw [e]; show 0 < g j + 2; omega
    · rw [e]; show 1 < g j + 2; omega
    · rw [e, e]; have := c.mono i j (by omega) (by omega); omega
  · rintro (_ | _ | i) (_ | _ | j) hj hij hji
    all_goals simp only [List.length_cons, sp_cons_zero, sp_cons_succ] at hj hji
    all_goals simp only [pairMap, zero_add, sp_cons_cons, sp_cons_zero]
    all_goals first
      | omega
      | (have := c.lt j (by omega); omega)
      | (have := c.r1 i j (by omega) (by omega) (by omega); omega)
  · rintro (_ | _ | i) hi
    · rfl
    · rfl
    · simp only [List.length_cons] at hi
      rw [e, kd_cons_cons]; exact c.kind i (by omega)
  · rintro (_ | _ | i) hi hs
    · rfl
    · simp at hs
    · simp only [List.length_cons, kd_cons_succ] at hi hs
      show g (i + 1) + 2 = pairMap g (i + 1 + 1) + 1
      rw [e, c.succ i (by omega) hs]

/-! ### Concatenation and the `split` side condition -/

theorem lay_app (x : U) : ∀ y : U, TopChild y → lay (app x y) = lay x ++ lay y
  | .nil, _ => by simp [app, lay]
  | .child i c, h => by
    simp only [app, lay, lay_app x i h, List.append_assoc]
  | .unit _ _, h => h.elim

/-- With a top-level unit, the unit's source precedes the whole of `x`, so the layout of
`app x y` is not `lay x ++ lay y`: the `split` restriction of A-R1058 is exactly the
condition for concatenation. -/
theorem lay_app_unit_not_append :
    lay (app (.child .nil .nil) (.unit .nil .nil)) ≠
      lay (.child .nil .nil) ++ lay (.unit .nil .nil) := by
  decide

/-! ### The induced point map -/

/-- **Node-level functoriality.** Every `Emb` derivation induces a node-preserving
covering of layouts. -/
theorem emb_lcov {x y : U} (h : Emb x y) : ∃ g, LCov (lay x) (lay y) g := by
  induction h with
  | nil y => exact ⟨id, LCov.nil _ _⟩
  | @split x₁ x₂ j d hx _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    rw [lay_app _ _ hx]
    exact ⟨_, LCov.append (lay_wf x₁) hg (hh.shift [((lay d).length, .node)])⟩
  | @child i c j d _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    exact ⟨_, LCov.append (lay_wf i) hg hh.node⟩
  | @unit i l j m _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    exact ⟨_, (LCov.append (lay_wf i) hg hh).pair⟩
  | @dive x j d _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, (hh.shift [((lay d).length, .node)]).shift (lay j)⟩
  | @skipUnit x j m _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, (hh.incl (lay m)).shift [((lay j ++ lay m).length + 1, .src), (0, .tgt)]⟩

/-! ### The original codes -/

/-- The original order-two code of a layout. -/
def layCode (L : Lay) : ℕ :=
  Proofs.N61.encodeMatrix 2 L.length (fun r i j =>
    if r = 1 then decide (R1 L i j) else decide (R2 L i j))

/-- The node-level original order-two code of a unit forest. -/
def nodeCode (x : U) : ℕ := layCode (lay x)

theorem layCode_size (L : Lay) : size (layCode L) = L.length :=
  Proofs.N61.size_encodeMatrix _ _ _

theorem layCode_one {L : Lay} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rel (layCode L) 1 i j ↔ R1 L i j := by
  rw [layCode, Proofs.N61.rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem layCode_two {L : Lay} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rel (layCode L) 2 i j ↔ R2 L i j := by
  rw [layCode, Proofs.N61.rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- Every nonempty well-formed layout gives a valid original order-two code. -/
theorem layCode_pattern {L : Lay} (hL : WF L) (hne : 0 < L.length) :
    pattern 2 (layCode L) := by
  refine ⟨by rw [layCode_size]; exact hne, ?_⟩
  intro r hr x hx y hy z hz
  rw [layCode_size] at hx hy hz
  have h0 (a b : ℕ) : rel (layCode L) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, layCode_one hx hx, layCode_one hx hy, layCode_one hy hz,
      layCode_one hx hz, h0]
    refine ⟨⟨le_rfl, by omega⟩, fun h => h.1, fun h1 h2 => ?_, fun hxy _ h => ⟨hxy, by
      unfold R1 at h; omega⟩⟩
    have := hL.lam x y h1.1 h1.2 hy
    exact ⟨h1.1.trans h2.1, h2.2.trans this⟩
  · simp only [show 1 + 1 = 2 from rfl, layCode_two hx hx, layCode_two hx hy,
      layCode_two hy hz, layCode_two hx hz, layCode_one hx hy, layCode_one hy hz]
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨hs, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · have := (hL.pr x hx hs).1; exact ⟨by omega, by omega⟩
    · rintro (rfl | ⟨hs, rfl⟩) (rfl | ⟨hs', rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hs', rfl⟩
      · exact Or.inr ⟨hs, rfl⟩
      · have := (hL.pr x hx hs).2.2.1; rw [this] at hs'; cases hs'
    · rintro ⟨h1, -⟩ ⟨h2, -⟩ (rfl | ⟨hs, rfl⟩)
      · exact Or.inl (by omega)
      · rcases (show y = x ∨ y = x + 1 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hs, rfl⟩

theorem lay_length_pos : ∀ {x : U}, x ≠ .nil → 0 < (lay x).length
  | .nil, h => (h rfl).elim
  | .child _ _, _ => by simp [lay]
  | .unit _ _, _ => by simp [lay]

/-- **`nodeCode` is a valid original order-two code** for every nonempty unit forest. -/
theorem nodeCode_pattern {x : U} (hx : x ≠ .nil) : pattern 2 (nodeCode x) :=
  layCode_pattern (lay_wf x) (lay_length_pos hx)

theorem codeCovers_of_lcov {L M : Lay} {g : ℕ → ℕ} (c : LCov L M g) :
    CodeCovers (layCode L) (layCode M) := by
  refine codeCovers_of g ?_ ?_ ?_
  · intro i hi; rw [layCode_size] at hi ⊢; exact c.lt i hi
  · intro i j hij hj; rw [layCode_size] at hj; exact c.mono i j hij hj
  · intro r hr i hi j hj h
    rw [layCode_size] at hi hj
    have gi := c.lt i hi
    have gj := c.lt j hj
    rcases hr with rfl | rfl
    · rw [layCode_one hi hj] at h
      rw [layCode_one gi gj]
      refine ⟨?_, c.r1 i j hj h.1 h.2⟩
      rcases h.1.lt_or_eq with h' | rfl
      · exact (c.mono i j h' hj).le
      · exact le_rfl
    · rw [layCode_two hi hj] at h
      rw [layCode_two gi gj]
      rcases h with rfl | ⟨hs, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(c.kind i hi).trans hs, c.succ i hi hs⟩

/-- **Kruskal embedding implies covering, on all of `UnitForest.U`.** The covering is the
point map induced by the embedding on nodes (`emb_lcov`). -/
theorem emb_nodeCovers {x y : U} (h : Emb x y) : CodeCovers (nodeCode x) (nodeCode y) := by
  obtain ⟨g, hg⟩ := emb_lcov h
  exact codeCovers_of_lcov hg

theorem emb_ne_nil {x y : U} (h : Emb x y) (hx : x ≠ .nil) : y ≠ .nil := by
  rintro rfl
  cases h with
  | nil => exact hx rfl

/-- **Embedding orders the original unmarked values of node codes**, in every pure-R₂
presentation, on all of `UnitForest.U`. -/
theorem emb_nodeValue_le {rows : Rows} (hR : presents (· ≤ 2) false rows) {x y : U}
    (h : Emb x y) (hx : x ≠ .nil) :
    Proofs.N61.canonicalValue 2 (nodeCode x) ≤ Proofs.N61.canonicalValue 2 (nodeCode y) := by
  have vs : ∀ {z}, z ≠ U.nil → valueIs rows 2 (nodeCode z)
      (Proofs.N61.canonicalValue 2 (nodeCode z)) := by
    intro z hz
    rw [← RnCodedMinima.codeValue_eq_canonical hR (nodeCode_pattern hz)]
    exact RnCodedMinima.codeValue_valueIs hR (nodeCode_pattern hz)
  exact value_le_of_codeCovers (nodeCode_pattern hx).1 (emb_nodeCovers h) (vs hx)
    (vs (emb_ne_nil h hx))

end LogicUnity.CrossRepo.RnNodeEncoder

#print axioms LogicUnity.CrossRepo.RnNodeEncoder.emb_lcov
#print axioms LogicUnity.CrossRepo.RnNodeEncoder.nodeCode_pattern
#print axioms LogicUnity.CrossRepo.RnNodeEncoder.emb_nodeCovers
#print axioms LogicUnity.CrossRepo.RnNodeEncoder.emb_nodeValue_le
#print axioms LogicUnity.CrossRepo.RnNodeEncoder.lay_app_unit_not_append
