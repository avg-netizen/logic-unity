import LogicUnity.Lanes.AstraA.Relative
import LogicUnity.TrackA.RawRank5

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5
abbrev O := Ordinal.{0}

/-- Append a bare marker whose only child reads the owner. -/
noncomputable def push (g : O → O) (x : O) := MH g (ω ^ ω ^ x) x

/-- Diagonal of the relative Veblen hierarchy with base f. -/
noncomputable def diagonal (f : O → O) (a : O) := veblenWith f a 0

structure Calibrates (f g : O → O) : Prop where
  normal : IsNormal f
  positive : 0 < f 0
  epsilon : ∀ θ, f θ = θ → ω ^ θ = θ
  expansive : ∀ x, x < g x
  nextFixed : ∀ t, IsLeast {θ | t < θ ∧ f θ = θ} (Hier g 1 t)

variable {f g : O → O}

theorem push_value (h : Calibrates f g) (x : O) :
    IsLeast (Relative.Points f (ω ^ ω ^ x) x) (push g x) := by
  have hi := isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos x omega0_pos).ne'
  have H := (Relative.relative_main h.normal h.expansive h.epsilon h.nextFixed _).2 hi x
  rwa [one_add_of_omega0_le (omega0_le_of_isSuccLimit hi)] at H

theorem push_zero (h : Calibrates f g) : push g 0 = diagonal f ω := by
  have H := push_value h 0
  rw [opow_zero, opow_one] at H
  refine H.unique ⟨⟨veblenWith_pos h.normal h.positive,
    fun j hj => veblenWith_veblenWith_of_lt h.normal hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨a, rfl⟩ := (mem_range_veblenWith h.normal omega0_ne_zero).2 hσ
  exact (veblenWith_le_veblenWith_iff_right h.normal).2 zero_le

theorem push_calibrates (h : Calibrates f g) : Calibrates (diagonal f) (push g) := by
  have hn : IsNormal (diagonal f) := isNormal_veblenWith_zero h.normal h.positive
  have hp : 0 < diagonal f 0 := veblenWith_pos h.normal h.positive
  have fixed : ∀ θ, diagonal f θ = θ → f θ = θ := by
    intro θ e
    have hθ : 0 < θ := lt_of_lt_of_eq (veblenWith_pos h.normal h.positive) e
    have he := veblenWith_veblenWith_of_lt h.normal hθ (0 : O)
    change veblenWith f 0 (diagonal f θ) = diagonal f θ at he
    rwa [veblenWith_zero, e] at he
  refine ⟨hn, hp, fun θ e => h.epsilon _ (fixed θ e), fun x => lt_MH h.expansive _ _, ?_⟩
  intro t
  have base := Relative.lfp_of_bounds (f := diagonal f) hn (o := 0) (D' := push g)
    (fun x => lt_MH h.expansive _ _) (fun x _ => ?_) (fun θ hθ x hx => ?_) t
  · rwa [veblenWith_zero] at base
  · rw [veblenWith_zero]
    let i : O := ω ^ ω ^ x
    have hi : i ≠ 0 := (opow_pos _ omega0_pos).ne'
    obtain ⟨β, hβ⟩ := (mem_range_veblenWith h.normal hi).2 (push_value h x).1.2
    rw [← hβ]
    exact (veblenWith_zero_le_veblenWith_zero h.normal h.positive |>.2
      ((right_le_opow x one_lt_omega0).trans (right_le_opow _ one_lt_omega0))).trans
        ((veblenWith_le_veblenWith_iff_right h.normal).2 zero_le)
  · rw [veblenWith_zero] at hθ
    have e := h.epsilon _ (fixed _ hθ)
    have pw {z : O} (hz : z < θ) : ω ^ z < θ :=
      lt_of_lt_of_eq ((opow_lt_opow_iff_right one_lt_omega0).2 hz) e
    have hθpos : 0 < θ := zero_le.trans_lt hx
    have h1 : 1 < θ := by simpa using pw hθpos
    have hprin : IsPrincipal (· + ·) θ := by rw [← e]; exact isPrincipal_add_omega0_opow _
    let i : O := ω ^ ω ^ x
    have hi : i < θ := pw (pw hx)
    have lower := veblenWith_veblenWith_of_lt h.normal hi (0 : O)
    change veblenWith f i (diagonal f θ) = diagonal f θ at lower
    rw [hθ] at lower
    have upper : veblenWith f i (x + 1) ∈ Relative.Points f i x :=
      ⟨(lt_add_one x).trans_le (right_le_veblenWith h.normal _ _),
        fun j hj => veblenWith_veblenWith_of_lt h.normal hj _⟩
    apply ((push_value h x).2 upper).trans_lt
    exact lt_of_lt_of_eq ((veblenWith_lt_veblenWith_iff_right h.normal).2 (hprin hx h1)) lower

noncomputable def scale : ℕ → O → O
  | 0 => fun x => ω ^ x
  | n + 1 => diagonal (scale n)

noncomputable def action : ℕ → O → O
  | 0 => fun x => x + ω ^ x
  | n + 1 => push (action n)

theorem calibrates : ∀ n, Calibrates (scale n) (action n)
  | 0 => by
    refine ⟨isNormal_opow one_lt_omega0, by simp [scale], fun _ h => h,
      fun x => lt_add_of_pos_right x (opow_pos _ omega0_pos), ?_⟩
    intro t
    have H := (DD_main 0).1 (fun h => h.ne_bot rfl) t
    rw [add_zero, DD_zero] at H
    have H' : ∀ θ : O, θ ∈ FPc 1 t ↔ t < θ ∧ ω ^ θ = θ := fun θ => by
      simpa only [zero_add, veblen_zero_apply] using (fpc_succ (o := 0) (t := t) (θ := θ))
    exact ⟨(H' _).1 H.1, fun θ hθ => H.2 ((H' _).2 hθ)⟩
  | n + 1 => push_calibrates (calibrates n)

/-- The rungs are one, two, ... separate markers, each with one pending K. -/
def markers : ℕ → U5
  | 0 => .nil
  | n + 1 => .trc (markers n) .nil

theorem op_markers : ∀ n, op5 (markers n) = action n
  | 0 => rfl
  | n + 1 => by
    funext x
    show MH (op5 (markers n)) (ω ^ ((0 : O) + ω ^ x)) x = _
    rw [zero_add, op_markers n]
    rfl

def placed (l : U5) : U5 := place5 (.unit .nil l)

theorem top_placed {l : U5} (hl : WfF5 l) : Top5 (placed l) :=
  .child .nil (.child .nil (.unit .nil hl))

theorem wf_markers : ∀ n, WfF5 (markers n)
  | 0 => .nil
  | n + 1 => .trc (wf_markers n) .nil

theorem rung_eps (n : ℕ) : ω ^ scale (n+1) ω = scale (n+1) ω := by
  apply (calibrates n).epsilon
  have H := veblenWith_veblenWith_of_lt (calibrates n).normal omega0_pos (0 : O)
  rwa [veblenWith_zero] at H

theorem raw_rank_rung (n : ℕ) :
    HasRankRaw (pat5 (placed (markers (n+1)))) (scale (n+1) ω) := by
  have H := raw_theorem_J5 (top_placed (wf_markers (n+1)))
  rw [placed, t5_place5] at H
  change HasRankRaw _ (ω ^ ω ^ op5 (markers (n+1)) 0) at H
  rw [op_markers, action, push_zero (calibrates n)] at H
  change HasRankRaw _ (ω ^ ω ^ scale (n+1) ω) at H
  rwa [rung_eps, rung_eps] at H

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.push_calibrates
#print axioms LogicUnity.Lanes.AstraA.raw_rank_rung
