import LogicUnity.TrackA.MarkerHier

/-!
# LogicUnity.TrackA.MarkerOp

The transfer marker iterated transfinitely over an arbitrary operator (notes A-R30).

`MH g i` is the marker `Delta` iterated `i` times over `g`, with pointwise suprema at
limits; `MH g 1 = Delta g`, and `DD i = MH (DD 0) i` in spirit (`MarkerHier.lean` has the
closed forms over the start operator).  This file has what the rank theorem for marker
forests needs: expansiveness, monotonicity and strict monotonicity in the index,
additivity `MH (MH g a) b = MH g (a + b)`, and continuity along sequences.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- The marker iterated `i` times over `g`. -/
noncomputable def MH (g : Ordinal.{0} → Ordinal.{0}) (i : Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn i g (fun _ F => Delta F) (fun l _ IH t => ⨆ μ : Set.Iio l, IH μ.1 μ.2 t)

section defs

variable (g : Ordinal.{0} → Ordinal.{0})

theorem MH_zero : MH g 0 = g := by
  unfold MH; rw [limitRecOn_zero]

theorem MH_add_one (i : Ordinal.{0}) : MH g (i + 1) = Delta (MH g i) := by
  unfold MH; rw [limitRecOn_add_one]

theorem MH_limit {l : Ordinal.{0}} (h : IsSuccLimit l) (t : Ordinal.{0}) :
    MH g l t = ⨆ μ : Set.Iio l, MH g μ.1 t := by
  unfold MH; rw [limitRecOn_limit _ _ _ _ h]

theorem MH_one : MH g 1 = Delta g := by
  have := MH_add_one g 0
  rwa [zero_add, MH_zero] at this

end defs

section facts

variable {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x)

include hg

theorem lt_MH : ∀ (i t : Ordinal.{0}), t < MH g i t := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro t; rw [MH_zero]; exact hg t
  | add_one i ih =>
    intro t
    rw [MH_add_one]
    exact lt_Hier ih _ t
  | limit l hl ih =>
    intro t
    have h0 : (0 : Ordinal.{0}) < l := pos_iff_ne_zero.2 hl.ne_bot
    rw [MH_limit g hl]
    exact lt_of_lt_of_le (ih 0 h0 t)
      (Ordinal.le_iSup (fun μ : Set.Iio l => MH g μ.1 t) ⟨0, h0⟩)

theorem MH_lt_succ (i t : Ordinal.{0}) : MH g i t < MH g (i + 1) t := by
  rw [MH_add_one]
  show MH g i t < Hier (MH g i) (ω ^ t) t
  have h1 : Hier (MH g i) 1 t ≤ Hier (MH g i) (ω ^ t) t :=
    Hier_idx_mono (lt_MH hg i) t (Order.one_le_iff_pos.2 (opow_pos t omega0_pos))
  have h2 : MH g i t < Hier (MH g i) 1 t := by
    rw [Hier_one]
    have h3 : MH g i t < (MH g i)^[2] t := by
      rw [Function.iterate_succ_apply', Function.iterate_one]; exact lt_MH hg i _
    exact lt_of_lt_of_le h3 (Ordinal.le_iSup (fun n : ℕ => (MH g i)^[n] t) 2)
  exact lt_of_lt_of_le h2 h1

theorem MH_idx_mono (t : Ordinal.{0}) : ∀ {μ ν : Ordinal.{0}}, μ ≤ ν → MH g μ t ≤ MH g ν t := by
  intro μ ν
  induction ν using Ordinal.limitRecOn with
  | zero => intro h; rw [nonpos_iff_eq_zero.1 h]
  | add_one ν ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · exact (ih (Order.lt_add_one_iff.1 h)).trans (MH_lt_succ hg ν t).le
    · rw [h]
  | limit ν hl ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · rw [MH_limit g hl]; exact Ordinal.le_iSup (fun κ : Set.Iio ν => MH g κ.1 t) ⟨μ, h⟩
    · rw [h]

theorem MH_strict (t : Ordinal.{0}) {a b : Ordinal.{0}} (h : a < b) : MH g a t < MH g b t :=
  lt_of_lt_of_le (MH_lt_succ hg a t) (MH_idx_mono hg t (Order.add_one_le_of_lt h))

/-- Additivity in the index. -/
theorem MH_add (a : Ordinal.{0}) : ∀ b : Ordinal.{0}, MH (MH g a) b = MH g (a + b) := by
  intro b
  induction b using Ordinal.limitRecOn with
  | zero => rw [MH_zero, add_zero]
  | add_one b ih => rw [MH_add_one, ih, ← add_assoc, MH_add_one]
  | limit b hb ih =>
    funext x
    have hab : IsSuccLimit (a + b) := isSuccLimit_add a hb
    have h0 : (0 : Ordinal.{0}) < b := pos_iff_ne_zero.2 hb.ne_bot
    rw [MH_limit _ hb, MH_limit g hab]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      rw [ih μ.1 μ.2]
      exact Ordinal.le_iSup (fun ν : Set.Iio (a + b) => MH g ν.1 x)
        ⟨a + μ.1, (add_lt_add_iff_left a).2 μ.2⟩
    · apply Ordinal.iSup_le
      intro ν
      by_cases h : ν.1 < a
      · have e : MH (MH g a) 0 x = MH g a x := by rw [MH_zero]
        calc MH g ν.1 x ≤ MH g a x := MH_idx_mono hg x h.le
          _ = MH (MH g a) 0 x := e.symm
          _ ≤ _ := Ordinal.le_iSup (fun μ : Set.Iio b => MH (MH g a) μ.1 x) ⟨0, h0⟩
      · have hsub : a + (ν.1 - a) = ν.1 := Ordinal.add_sub_cancel_of_le (not_lt.1 h)
        have hμ : ν.1 - a < b := by
          have : a + (ν.1 - a) < a + b := by rw [hsub]; exact ν.2
          exact (add_lt_add_iff_left a).1 this
        have e : MH (MH g a) (ν.1 - a) x = MH g ν.1 x := by rw [ih _ hμ, hsub]
        rw [← e]
        exact Ordinal.le_iSup (fun μ : Set.Iio b => MH (MH g a) μ.1 x) ⟨ν.1 - a, hμ⟩

/-- Continuity in the index along a sequence from below. -/
theorem MH_iSup (a : Ordinal.{0}) {c : Ordinal.{0}} (f : ℕ → Ordinal.{0}) (hf : ∀ m, f m < c)
    (hsup : ⨆ m, f m = c) : ⨆ m, MH g (f m) a = MH g c a := by
  have hlim : IsSuccLimit c := by
    rcases zero_or_succ_or_isSuccLimit c with h | ⟨b, hb⟩ | h
    · exact absurd (hf 0) (by rw [h]; exact not_lt.2 zero_le)
    · exfalso
      have hle : ⨆ m, f m ≤ b := Ordinal.iSup_le fun m => by
        have := hf m
        rw [← hb] at this
        exact Order.lt_succ_iff.1 this
      rw [hsup, ← hb] at hle
      exact absurd hle (not_le.2 (Order.lt_succ b))
    · exact h
  rw [MH_limit g hlim]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun ν : Set.Iio c => MH g ν.1 a) ⟨f m, hf m⟩
  · apply Ordinal.iSup_le
    intro ν
    have hν : ν.1 < ⨆ m, f m := by rw [hsup]; exact ν.2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hν
    exact (MH_idx_mono hg a hm.le).trans (Ordinal.le_iSup (fun m => MH g (f m) a) m)

end facts

end LogicUnity.TrackA
