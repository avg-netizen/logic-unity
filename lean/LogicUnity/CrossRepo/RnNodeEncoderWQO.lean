import LogicUnity.CrossRepo.RnNodeEncoder
import Mathlib.Order.WellFoundedSet

/-!
# Limit descent, an antichain for A-R1058's `Emb`, and a WQO of node-code coverings

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-ENCODER-draft.md`.

* `emb_V_antichain` — A-R1058's `Emb` has no rule descending into a unit's limit forest,
  and is **not** a WQO on `U`: the limit towers `V n` (`n` units, each the limit forest of
  the next, a leaf at the bottom) are pairwise incomparable.
* `EmbL` — `Emb` plus the one missing rule `diveLimit` (`x` below the limit forest of a
  unit). `embL_t_mono` (rank-monotone), `embL_nodeCovers` (node-level covering).
* `H` — Higman's homeomorphic embedding of the terms of the signature
  `{nil, child/2, unit/2}`; `H ⊆ EmbL`; `H` is transitive; **`H_pwo`**: `H` is a
  well-quasi-order on `U` (Nash-Williams minimal bad sequence, via Mathlib).
* **`nodeCode_wqo`** — for every sequence of unit forests there are `m < n` with
  `CodeCovers (nodeCode (x m)) (nodeCode (x n))`: the node-code image is well
  quasi-ordered by Carlson's covering.
-/

namespace LogicUnity.CrossRepo.RnNodeEncoderWQO

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder

/-! ### The antichain for `Emb` -/

/-- The limit tower: `n` units, each in the limit forest of the next, over one leaf. -/
def V : ℕ → U
  | 0 => .child .nil .nil
  | n + 1 => .unit .nil (V n)

theorem nu_V : ∀ n, nu (V n) = n
  | 0 => rfl
  | n + 1 => by simp only [V, nu, nu_V n]; omega

theorem emb_nil_inv {x : U} (h : Emb x .nil) : x = .nil := by
  cases h; rfl

/-- Inversion at a unit target: only `nil`, the `unit` rule and `skipUnit` reach a unit. -/
theorem emb_unit_inv {x j m : U} (h : Emb x (.unit j m)) :
    x = .nil ∨ (∃ i l, x = .unit i l ∧ Emb i j ∧ Emb l m) ∨ Emb x j := by
  generalize hy : U.unit j m = y at h
  cases h with
  | nil => exact Or.inl rfl
  | split => cases hy
  | child => cases hy
  | unit h1 h2 => cases hy; exact Or.inr (Or.inl ⟨_, _, rfl, h1, h2⟩)
  | dive => cases hy
  | skipUnit h1 => cases hy; exact Or.inr (Or.inr h1)

theorem not_emb_V_lt : ∀ n m, n < m → ¬ Emb (V n) (V m)
  | 0, m + 1, _, h => by
    rcases emb_unit_inv h with h' | ⟨i, l, h', -⟩ | h'
    · simp [V] at h'
    · simp [V] at h'
    · exact absurd (emb_nil_inv h') (by simp [V])
  | n + 1, m + 1, hnm, h => by
    rcases emb_unit_inv h with h' | ⟨i, l, h', -, h2⟩ | h'
    · simp [V] at h'
    · simp only [V, U.unit.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      exact not_emb_V_lt n m (by omega) h2
    · exact absurd (emb_nil_inv h') (by simp [V])

/-- **A-R1058's `Emb` is not a WQO on `U`.** -/
theorem emb_V_antichain {n m : ℕ} (h : n ≠ m) : ¬ Emb (V n) (V m) := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact not_emb_V_lt n m h
  · intro he
    have := nu_mono he
    rw [nu_V, nu_V] at this
    omega

/-! ### `Emb` with limit descent -/

/-- `Emb` plus `diveLimit`: everything strictly below the limit forest of the target's
last unit. -/
inductive EmbL : U → U → Prop
  | nil (y : U) : EmbL .nil y
  | split {x₁ x₂ j d : U} : TopChild x₂ → EmbL x₁ j → EmbL x₂ d → EmbL (app x₁ x₂) (.child j d)
  | child {i c j d : U} : EmbL i j → EmbL c d → EmbL (.child i c) (.child j d)
  | unit {i l j m : U} : EmbL i j → EmbL l m → EmbL (.unit i l) (.unit j m)
  | dive {x j d : U} : EmbL x d → EmbL x (.child j d)
  | skipUnit {x j m : U} : EmbL x j → EmbL x (.unit j m)
  | diveLimit {x j m : U} : EmbL x m → EmbL x (.unit j m)

theorem EmbL.of_emb {x y : U} (h : Emb x y) : EmbL x y := by
  induction h with
  | nil y => exact .nil y
  | split hx _ _ ih1 ih2 => exact .split hx ih1 ih2
  | child _ _ ih1 ih2 => exact .child ih1 ih2
  | unit _ _ ih1 ih2 => exact .unit ih1 ih2
  | dive _ ih => exact .dive ih
  | skipUnit _ ih => exact .skipUnit ih

theorem le_J_left (l a : Ordinal.{0}) : l ≤ J l a :=
  StrictMono.le_apply (f := fun μ => J μ a) (fun _ _ h => J_strict a h)

/-- `EmbL` is rank-monotone on all of `U`. -/
theorem embL_t_mono {x y : U} (h : EmbL x y) : U.t x ≤ U.t y := by
  induction h with
  | nil y => simp [U.t]
  | @split x₁ x₂ j d hx _ _ ih1 ih2 =>
    rw [t_app _ _ hx]
    show U.t x₁ + U.t x₂ ≤ U.t j + ω ^ U.t d
    exact add_le_add ih1 (ih2.trans (right_le_opow _ one_lt_omega0))
  | @child i c j d _ _ ih1 ih2 =>
    show U.t i + ω ^ U.t c ≤ U.t j + ω ^ U.t d
    exact add_le_add ih1 (opow_le_opow_right omega0_pos ih2)
  | @unit i l j m _ _ ih1 ih2 =>
    show J (U.t l) (U.t i) ≤ J (U.t m) (U.t j)
    exact (J_mono_right _ ih1).trans (J_mono _ ih2)
  | @dive x j d _ ih =>
    show U.t x ≤ U.t j + ω ^ U.t d
    exact ih.trans ((right_le_opow _ one_lt_omega0).trans le_add_self)
  | @skipUnit x j m _ ih =>
    show U.t x ≤ J (U.t m) (U.t j)
    exact ih.trans (lt_J _ _).le
  | @diveLimit x j m _ ih =>
    show U.t x ≤ J (U.t m) (U.t j)
    exact ih.trans (le_J_left _ _)

/-- `EmbL` induces node-level coverings. -/
theorem embL_lcov {x y : U} (h : EmbL x y) : ∃ g, LCov (lay x) (lay y) g := by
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
  | @diveLimit x j m _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, (hh.shift (lay j)).shift [((lay j ++ lay m).length + 1, .src), (0, .tgt)]⟩

theorem embL_nodeCovers {x y : U} (h : EmbL x y) : CodeCovers (nodeCode x) (nodeCode y) := by
  obtain ⟨g, hg⟩ := embL_lcov h
  exact codeCovers_of_lcov hg

theorem embL_V (n : ℕ) : ∀ m, n ≤ m → EmbL (V n) (V m)
  | m, hnm => by
    induction m generalizing n with
    | zero =>
      obtain rfl : n = 0 := by omega
      exact .child (.nil _) (.nil _)
    | succ m ih =>
      rcases n with _ | n
      · exact .diveLimit (ih 0 (by omega))
      · exact .unit (.nil _) (ih n (by omega))

/-! ### Higman's embedding and its well-quasi-ordering -/

/-- Homeomorphic embedding of terms over `{nil, child/2, unit/2}`. -/
inductive H : U → U → Prop
  | nil (y : U) : H .nil y
  | child {i c j d : U} : H i j → H c d → H (.child i c) (.child j d)
  | unit {i l j m : U} : H i j → H l m → H (.unit i l) (.unit j m)
  | cL {x j d : U} : H x j → H x (.child j d)
  | cR {x j d : U} : H x d → H x (.child j d)
  | uL {x j m : U} : H x j → H x (.unit j m)
  | uR {x j m : U} : H x m → H x (.unit j m)

theorem H.toEmbL {x y : U} (h : H x y) : EmbL x y := by
  induction h with
  | nil y => exact .nil y
  | child _ _ ih1 ih2 => exact .child ih1 ih2
  | unit _ _ ih1 ih2 => exact .unit ih1 ih2
  | cL _ ih => exact .split (x₂ := .nil) trivial ih (.nil _)
  | cR _ ih => exact .dive ih
  | uL _ ih => exact .skipUnit ih
  | uR _ ih => exact .diveLimit ih

theorem H.refl : ∀ x : U, H x x
  | .nil => .nil _
  | .child i c => .child (H.refl i) (H.refl c)
  | .unit i l => .unit (H.refl i) (H.refl l)

theorem H.nil_inv {x : U} (h : H x .nil) : x = .nil := by
  cases h; rfl

theorem H.trans {x y z : U} (h1 : H x y) (h2 : H y z) : H x z := by
  induction h2 generalizing x with
  | nil z => rw [H.nil_inv h1]; exact .nil _
  | child _ _ ih1 ih2 =>
    cases h1 with
    | nil => exact .nil _
    | child a b => exact .child (ih1 a) (ih2 b)
    | cL a => exact .cL (ih1 a)
    | cR a => exact .cR (ih2 a)
  | unit _ _ ih1 ih2 =>
    cases h1 with
    | nil => exact .nil _
    | unit a b => exact .unit (ih1 a) (ih2 b)
    | uL a => exact .uL (ih1 a)
    | uR a => exact .uR (ih2 a)
  | cL _ ih => exact .cL (ih h1)
  | cR _ ih => exact .cR (ih h1)
  | uL _ ih => exact .uL (ih h1)
  | uR _ ih => exact .uR (ih h1)

instance : IsPreorder U H where
  refl := H.refl
  trans _ _ _ := H.trans

/-- Number of nodes. -/
def sz : U → ℕ
  | .nil => 0
  | .child i c => sz i + sz c + 1
  | .unit i l => sz i + sz l + 1

/-- Left part (the earlier items). -/
def lt' : U → U
  | .nil => .nil
  | .child i _ => i
  | .unit i _ => i

/-- Right part (kids or limit forest). -/
def rt : U → U
  | .nil => .nil
  | .child _ c => c
  | .unit _ l => l

/-- Constructor kind. -/
def isChild : U → Bool
  | .nil => true
  | .child _ _ => true
  | .unit _ _ => false

theorem side_facts {S : U → U} (hS : S = lt' ∨ S = rt) {z : U} (hz : z ≠ .nil) :
    H (S z) z ∧ sz (S z) < sz z := by
  rcases hS with rfl | rfl <;> cases z with
  | nil => exact (hz rfl).elim
  | child i c => first
    | exact ⟨.cL (H.refl _), by simp only [lt', sz]; omega⟩
    | exact ⟨.cR (H.refl _), by simp only [rt, sz]; omega⟩
  | unit i l => first
    | exact ⟨.uL (H.refl _), by simp only [lt', sz]; omega⟩
    | exact ⟨.uR (H.refl _), by simp only [rt, sz]; omega⟩

theorem rebuild {z w : U} (hz : z ≠ .nil) (hw : w ≠ .nil) (hk : isChild z = isChild w)
    (hl : H (lt' z) (lt' w)) (hr : H (rt z) (rt w)) : H z w := by
  cases z with
  | nil => exact (hz rfl).elim
  | child i c =>
    cases w with
    | nil => exact (hw rfl).elim
    | child j d => exact .child hl hr
    | unit j m => simp [isChild] at hk
  | unit i l =>
    cases w with
    | nil => exact (hw rfl).elim
    | child j d => simp [isChild] at hk
    | unit j m => exact .unit hl hr

open Set in
/-- **Higman's theorem for unit forests**: `H` is a well-quasi-order on `U`. -/
theorem H_pwo : (Set.univ : Set U).PartiallyWellOrderedOn H := by
  rw [Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq sz]
  rintro ⟨f, hf1, hf2⟩
  have hnil : ∀ n, f n ≠ .nil := fun n h =>
    hf1.2 n (n + 1) (Nat.lt_succ_self n) (h ▸ H.nil _)
  -- Every strictly increasing subsequence of a side sequence has a good pair.
  have key : ∀ S : U → U, (S = lt' ∨ S = rt) → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ a b, a < b ∧ H (S (f (ψ a))) (S (f (ψ b))) := by
    intro S hS ψ hψ
    have hmin := hf2 (ψ 0) (fun n => if n < ψ 0 then f n else S (f (ψ (n - ψ 0))))
      (fun m hm => (if_pos hm).symm) (by
        simp only [lt_irrefl, if_false, Nat.sub_self]
        exact (side_facts hS (hnil _)).2)
    simp only [Set.PartiallyWellOrderedOn.IsBadSeq, Set.mem_univ, implies_true, true_and,
      not_forall, not_not, exists_prop] at hmin
    obtain ⟨m, n, hmn, hH⟩ := hmin
    by_cases hn : n < ψ 0
    · rw [if_pos (hmn.trans hn), if_pos hn] at hH
      exact absurd hH (hf1.2 m n hmn)
    · rw [if_neg hn] at hH
      by_cases hm : m < ψ 0
      · rw [if_pos hm] at hH
        have h2 := H.trans hH (side_facts hS (hnil _)).1
        have : m < ψ (n - ψ 0) := lt_of_lt_of_le hm (hψ.monotone (Nat.zero_le _))
        exact absurd h2 (hf1.2 _ _ this)
      · rw [if_neg hm] at hH
        exact ⟨m - ψ 0, n - ψ 0, by omega, hH⟩
  -- Hence the range of each side sequence is well quasi-ordered.
  have side : ∀ S : U → U, (S = lt' ∨ S = rt) →
      (Set.range (fun n => S (f n))).PartiallyWellOrderedOn H := by
    intro S hS
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro h hh
    choose φ hφ using hh
    obtain ⟨g, hg⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).exists_monotone_subseq
      (f := φ) (fun _ => Set.mem_univ _)
    by_cases hrep : ∃ k, φ (g k) = φ (g (k + 1))
    · obtain ⟨k, hk⟩ := hrep
      refine ⟨g k, g (k + 1), g.strictMono (Nat.lt_succ_self k), ?_⟩
      rw [← hφ (g k), ← hφ (g (k + 1)), hk]
      exact H.refl _
    · push Not at hrep
      have hsm : StrictMono (fun k => φ (g k)) :=
        strictMono_nat_of_lt_succ fun k =>
          lt_of_le_of_ne (hg (Nat.le_succ k)) (hrep k)
      obtain ⟨a, b, hab, hH⟩ := key S hS _ hsm
      refine ⟨g a, g b, g.strictMono hab, ?_⟩
      rw [← hφ (g a), ← hφ (g b)]
      exact hH
  have hK : (Set.univ : Set Bool).PartiallyWellOrderedOn (· = ·) :=
    Set.finite_univ.partiallyWellOrderedOn
  have hP := hK.prod ((side lt' (Or.inl rfl)).prod (side rt (Or.inr rfl)))
  obtain ⟨m, n, hmn, ⟨hk, hl, hr⟩⟩ := hP.exists_lt
    (f := fun n => (isChild (f n), lt' (f n), rt (f n)))
    (fun n => ⟨Set.mem_univ _, ⟨n, rfl⟩, ⟨n, rfl⟩⟩)
  exact hf1.2 m n hmn (rebuild (hnil m) (hnil n) hk hl hr)

/-- **`EmbL` is a well-quasi-order on `U`.** -/
theorem embL_wqo (x : ℕ → U) : ∃ m n, m < n ∧ EmbL (x m) (x n) := by
  obtain ⟨m, n, hmn, h⟩ := H_pwo.exists_lt (f := x) (fun _ => Set.mem_univ _)
  exact ⟨m, n, hmn, h.toEmbL⟩

/-- **The node-code image is well quasi-ordered by Carlson's covering**: every sequence of
unit forests has `m < n` whose node codes cover, with rank and original value ordered. -/
theorem nodeCode_wqo (x : ℕ → U) :
    ∃ m n, m < n ∧ CodeCovers (nodeCode (x m)) (nodeCode (x n)) ∧
      U.t (x m) ≤ U.t (x n) := by
  obtain ⟨m, n, hmn, h⟩ := embL_wqo x
  exact ⟨m, n, hmn, embL_nodeCovers h, embL_t_mono h⟩

end LogicUnity.CrossRepo.RnNodeEncoderWQO

#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.emb_V_antichain
#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.embL_t_mono
#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.embL_nodeCovers
#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.embL_V
#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.H_pwo
#print axioms LogicUnity.CrossRepo.RnNodeEncoderWQO.nodeCode_wqo
