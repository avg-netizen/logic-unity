import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSites
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

namespace Site
noncomputable def Edge (R:Rows) (j:ℕ) : Site→Site→Prop
  | .finite m a,.finite k b =>
    if m=k then if a=0 then j=1 else R j a b else a=0∧j=1
  | .finite _ a,.tail _ | .finite _ a,.cap => a=0∧j=1
  | .tail a,.tail b => if a=0 then j=1 else R j a b
  | .tail a,.cap => a=0∧(j=1∨j=2)
  | _,_ => False

variable {R:Rows} {n:ℕ} {L K:O}

theorem edge_iff (B:Base R n L) {u v:Site} (hu:fits L u) (hv:fits L v) (uv:Before u v)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (atBase L u) (atBase L v) ↔ Edge R j u v := by
  classical
  cases u with
  | finite m a =>
    cases v with
    | finite k b =>
      rcases uv with h|⟨rfl,ab⟩
      · change a<L at hu
        change b<L at hv
        have lo:L*((m+2:ℕ):O)≤atBase L (.finite k b):=
          (B.mul_mono (show m+2≤k+1 by omega)).trans le_self_add
        exact (Base.finite_cross_type B m hu lo (upper B hv) j1 jn).trans
          (by simp [Edge,h.ne])
      · change a<L at hu
        change b<L at hv
        rcases eq_zero_or_pos a with rfl|a0
        · change 0<b at ab
          simp only [atBase,add_zero,Edge,if_true]
          exact Base.finite_block_root_type B m ab (hv.trans B.L_lt_top) j1 jn
        · simp only [atBase,Edge,if_true,if_neg a0.ne']
          exact B.up (m+1) a0 ab.le j1 jn
    | tail b =>
      have lo:L*((m+2:ℕ):O)≤atBase L (.tail b):=
        (B.mul_lt (m+2)).le.trans le_self_add
      exact Base.finite_cross_type B m hu lo (upper B hv) j1 jn
    | cap =>
      have lo:L*((m+2:ℕ):O)≤atBase L .cap:=
        (B.mul_lt (m+2)).le.trans le_self_add
      exact Base.finite_cross_type B m hu lo le_rfl j1 jn
  | tail a =>
    cases v with
    | finite k b => exact False.elim uv
    | tail b =>
      change a<b at uv
      change b<L at hv
      rcases eq_zero_or_pos a with rfl|a0
      · change 0<b at uv
        simp only [atBase,add_zero,Edge,if_true]
        exact (Base.root_top_type B uv hv.le j1 jn).trans (by simp [hv.ne])
      · simp only [atBase,Edge,if_neg a0.ne']
        exact B.shift_top a0 uv.le hv.le j1 jn
    | cap =>
      change a<L at hu
      rcases eq_zero_or_pos a with rfl|a0
      · simp only [atBase,add_zero,Edge,true_and]
        exact (Base.root_top_type B B.pos le_rfl j1 jn).trans (by simp)
      · simp only [atBase,Edge,a0.ne',false_and]
        exact iff_of_false (Base.after_root_cap_type B a0 hu j1 jn) id
  | cap => cases v <;> exact False.elim uv

theorem site_pair_compare (B:Base R n L) (D:Base R n K)
    {u v:Site} (ul:fits L u) (vl:fits L v) (uk:fits K u) (vk:fits K v)
    (lt:atBase L u<atBase L v):
    atBase K u<atBase K v ∧ ∀ j,1≤j→j≤n→
      (R j (atBase K u) (atBase K v) ↔ R j (atBase L u) (atBase L v)) := by
  have before:Before u v:=(before_iff B ul vl).mp lt
  refine ⟨(before_iff D uk vk).mpr before,fun j j1 jn=>?_⟩
  exact (edge_iff D uk vk before j1 jn).trans (edge_iff B ul vl before j1 jn).symm

#print axioms edge_iff
#print axioms site_pair_compare
end Site
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
