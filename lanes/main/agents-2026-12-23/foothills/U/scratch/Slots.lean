import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat

/-!
# Copying with a bounded number of places: a bound from the well-quasi-order of the pictures

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

Setting. `M` are the points, `R` is resemblance of order 1 with copies for few points only, `Q` the pictures with few points
and with parameters, `par π` a bound for the parameters of `π`, and `Occ π ξ β`: the picture `π` occurs with all its points
strictly between `ξ` and `β`. A point has `Seen` a picture if it occurs below the point beyond every smaller point.

`C D`, for a set `D` of pictures, are classes of points such that a point of `C D` is a limit of points of `C D'` for every
smaller `D'` that is given by parameters below the point.

`full`: if `Q` is well-quasi-ordered, each point of `C univ` has seen all pictures. So it resembles everything. The ordinal of
the first such point is bounded by the type of `Q`, by iterating limits so often.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSlots

/-- In a well-quasi-order there is no infinite descending sequence of lower sets. -/
theorem lower_wf {Q : Type*} [Preorder Q] [WellQuasiOrderedLE Q] :
    WellFounded fun D E : {D : Set Q // IsLowerSet D} => D.1 ⊂ E.1 := by
  haveI : IsStrictOrder {D : Set Q // IsLowerSet D} fun D E => D.1 ⊂ E.1 :=
    { irrefl := fun D h => h.2 subset_rfl, trans := fun _ _ _ h k => h.trans k }
  refine RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩
  have h : ∀ n, ∃ x, x ∈ (f n).1 ∧ x ∉ (f (n + 1)).1 := fun n =>
    Set.not_subset.1 (f.map_rel_iff.2 (Nat.lt_succ_self n)).2
  choose x h1 h2 using h
  obtain ⟨i, j, hij, l⟩ := wellQuasiOrdered_le x
  have anti : ∀ {a b : ℕ}, a ≤ b → (f b).1 ⊆ (f a).1 := fun {a b} hab => by
    rcases hab.eq_or_lt with rfl | hab
    · exact subset_rfl
    · exact (f.map_rel_iff.2 hab).1
  exact h2 i ((f (i + 1)).2 l (anti (Nat.succ_le_of_lt hij) (h1 j)))

section
variable {M Q : Type*} [LinearOrder M] [Preorder Q] (par : Q → M) (Occ : Q → M → M → Prop)

/-- The picture occurs below `α` beyond every smaller point. -/
def Seen (α : M) (π : Q) : Prop := ∀ ξ < α, Occ π ξ α

/-- The pictures that lie above no picture that `α` has parameters for but has not seen. -/
def Low (α : M) : Set Q := {σ | ∀ π ≤ σ, par π < α → Seen Occ α π}

/-- `D` is given by forbidden pictures with parameters up to `ξ`. -/
def Given (ξ : M) (D : Set Q) : Prop := ∃ U : Set Q, (∀ π ∈ U, par π ≤ ξ) ∧ D = {σ | ∀ π ∈ U, ¬ π ≤ σ}

variable {par Occ}

theorem low_lower (α : M) : IsLowerSet (Low par Occ α) := fun _ _ h k _ l => k _ (l.trans h)

variable (mono : ∀ σ π ξ β, σ ≤ π → par σ ≤ ξ → Occ π ξ β → Occ σ ξ β)
  (wide : ∀ π ξ ξ' β β', ξ' ≤ ξ → β ≤ β' → Occ π ξ β → Occ π ξ' β')

include wide in
/-- One bound for all pictures that `α` has not seen. -/
theorem one_bound [WellQuasiOrderedLE Q] {α : M} (hne : ∃ π, par π < α ∧ ¬ Seen Occ α π) :
    ∃ ξ < α, ∀ σ, par σ < α → ¬ Seen Occ α σ → ∃ π ≤ σ, par π ≤ ξ ∧ ¬ Occ π ξ α := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨π₀, p0, -⟩ := hne
  let P := {ξ // ξ < α}
  have h1 : ∀ ξ : P, ∃ σ, par σ < α ∧ ¬ Seen Occ α σ ∧ ∀ π ≤ σ, par π ≤ ξ.1 → Occ π ξ.1 α := fun ξ => hn ξ.1 ξ.2
  choose u u1 u2 u3 using h1
  have h2 : ∀ ξ : P, ∃ η : P, ¬ Occ (u ξ) η.1 α := fun ξ => by
    have := u2 ξ; simp only [Seen] at this; push Not at this
    obtain ⟨η, a, b⟩ := this; exact ⟨⟨η, a⟩, b⟩
  choose w hw using h2
  let s : ℕ → P := fun n => Nat.rec ⟨par π₀, p0⟩ (fun _ ξ => ⟨max ξ.1 (max (par (u ξ)) (w ξ).1), max_lt ξ.2 (max_lt (u1 ξ) (w ξ).2)⟩) n
  have s1 : ∀ n, (s (n + 1)).1 = max (s n).1 (max (par (u (s n))) (w (s n)).1) := fun n => rfl
  have sm : Monotone fun n => (s n).1 := monotone_nat_of_le_succ fun n => by rw [s1]; exact le_max_left _ _
  obtain ⟨i, j, hij, l⟩ := wellQuasiOrdered_le fun n => u (s n)
  have h3 : (s (i + 1)).1 ≤ (s j).1 := sm hij
  rw [s1] at h3
  have a1 : par (u (s i)) ≤ (s j).1 := ((le_max_left _ _).trans (le_max_right _ _)).trans h3
  have a2 : (w (s i)).1 ≤ (s j).1 := ((le_max_right _ _).trans (le_max_right _ _)).trans h3
  exact hw _ (wide _ _ _ _ _ a2 le_rfl (u3 _ _ l a1))

variable {R : M → M → Prop} (C : Set Q → Set M)
  (lim : ∀ D, ∀ α ∈ C D, ∀ D' ⊂ D, ∀ ξ < α, Given par ξ D' → ∃ α' ∈ C D', ξ < α' ∧ α' < α)
  (mid : ∀ a b c, R a c → a ≤ b → b ≤ c → R a b)
  (lose : ∀ D, ∀ a ∈ C D, ∀ b, a < b → ¬ R a b → ∃ π, par π < a ∧ ¬ Seen Occ a π ∧ ∀ ξ < a, Occ π ξ b)
  (n : ℕ) (chain : ∀ (c : ℕ → M), (∀ i, ∃ D, c i ∈ C D) → StrictMono c → (∀ i j, i < j → R (c i) (c j)) →
    ∀ π ξ, par π ≤ ξ → ξ < c 0 → Occ π ξ (c n))

include mono wide lim mid lose chain in
/-- A point of `C D` has seen everything, or what it has seen is not properly contained in `D`. -/
theorem seen_or [WellQuasiOrderedLE Q] (E : {D : Set Q // IsLowerSet D}) : ∀ (D : Set Q) (α : M), α ∈ C D → Low par Occ α = E.1 →
    E.1 ⊂ D → ∀ π, par π < α → Seen Occ α π := by
  classical
  have wf := lower_wf (Q := Q)
  induction E using wf.induction with
  | _ E ih =>
    intro D α hα e hED
    by_contra hfull
    push Not at hfull
    obtain ⟨ξ, hξ, hb⟩ := one_bound (par := par) wide hfull
    -- what `α` has seen is given by parameters up to `ξ`
    have hG : Given par ξ E.1 := by
      refine ⟨{π | par π ≤ ξ ∧ ¬ Occ π ξ α}, fun _ h => h.1, ?_⟩
      rw [← e]; ext σ
      constructor
      · intro h π hπ hl
        exact hπ.2 (h π hl (hπ.1.trans_lt hξ) ξ hξ)
      · intro h π hl hp
        by_contra hs
        obtain ⟨τ, t1, t2, t3⟩ := hb π hp hs
        exact h τ ⟨t2, t3⟩ (t1.trans hl)
    by_cases hR : ∃ a ∈ C E.1, ξ < a ∧ a < α ∧ ¬ R a α
    · -- a point that loses below `α` has seen less
      obtain ⟨a, ha, h1, h2, h3⟩ := hR
      obtain ⟨π, p1, p2, p3⟩ := lose _ a ha α h2 h3
      refine p2 (ih ⟨Low par Occ a, low_lower a⟩ ?_ E.1 a ha rfl ?_ π p1) <;>
      · refine ⟨fun σ hσ => ?_, fun hsub => ?_⟩
        · rw [← e]; intro τ hl hp
          by_contra hs
          obtain ⟨τ', t1, t2, t3⟩ := hb τ hp hs
          exact t3 (wide _ _ _ _ _ le_rfl h2.le (hσ τ' (t1.trans hl) (t2.trans_lt h1) ξ h1))
        · have : π ∈ E.1 := by
            rw [← e]; intro τ hl hp
            by_contra hs
            obtain ⟨τ', t1, t2, t3⟩ := hb τ hp hs
            exact t3 (mono _ _ _ _ (t1.trans hl) t2 (p3 ξ h1))
          exact p2 (hsub this π le_rfl p1)
    · -- otherwise there is a chain in which each point resembles all later ones
      push Not at hR
      obtain ⟨π, p1, p2⟩ := hfull
      refine p2 fun η hη => ?_
      let P := {x // x < α}
      have next : ∀ x : P, ∃ y : P, x.1 < y.1 ∧ y.1 ∈ C E.1 ∧ ξ < y.1 := fun x => by
        have hG' : Given par (max ξ x.1) E.1 := by
          obtain ⟨U, a, b⟩ := hG; exact ⟨U, fun π h => (a π h).trans (le_max_left _ _), b⟩
        obtain ⟨y, y1, y2, y3⟩ := lim D α hα E.1 hED _ (max_lt hξ x.2) hG'
        exact ⟨⟨y, y3⟩, (le_max_right _ _).trans_lt y2, y1, (le_max_left _ _).trans_lt y2⟩
      choose nx n1 n2 n3 using next
      let c : ℕ → P := fun i => nx^[i + 1] ⟨max η (par π), max_lt hη p1⟩
      have cs : ∀ i, c (i + 1) = nx (c i) := fun i => Function.iterate_succ_apply' _ _ _
      have cp : ∀ i, (c i).1 ∈ C E.1 ∧ ξ < (c i).1 := fun i => by
        cases i with
        | zero => exact ⟨n2 _, n3 _⟩
        | succ i => rw [cs]; exact ⟨n2 _, n3 _⟩
      have cm : StrictMono fun i => (c i).1 := strictMono_nat_of_lt_succ fun i => by rw [cs]; exact n1 _
      have h0 : max η (par π) < (c 0).1 := n1 ⟨max η (par π), max_lt hη p1⟩
      have := chain (fun i => (c i).1) (fun i => ⟨_, (cp i).1⟩) cm
        (fun i j hij => mid _ _ _ (hR _ (cp i).1 (cp i).2 (c i).2) (cm hij).le (c j).2.le) π _ (le_max_right _ _) h0
      exact wide _ _ _ _ _ (le_max_left _ _) (c n).2.le this

include mono wide lim mid lose chain in
/-- **Points in the last class have seen every picture.** -/
theorem full [WellQuasiOrderedLE Q] {α : M} (hα : α ∈ C Set.univ) {π : Q} (hp : par π < α) : Seen Occ α π := by
  by_cases h : Low par Occ α = Set.univ
  · have : π ∈ Low par Occ α := h ▸ Set.mem_univ _
    exact this π le_rfl hp
  · exact seen_or mono wide C lim mid lose n chain ⟨_, low_lower α⟩ _ α hα rfl (Set.ssubset_univ_iff.2 h) π hp

end

#print axioms full
end LogicUnity.CrossRepo.RoadFoothillsSlots
