import LogicUnity.CrossRepo.JointPinsWellorderDemandTest

/-!
# Removing the iteration of seed predicates from the demand test
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
variable {l r : Set.Iio o} {g : Set.Iio o → Set.Iio o} {v : Self ho}
local notation "J₀" => Horizon.index (Subtype.val z)
local notation "Primary" => Strong.initial (a := z.val) z.prop

theorem test_legal (ho : IsSuccPrelimit o) :
    Form (o:=o) (J:=Unit)
      (fun t : Fin 3 → Space o => fun _ => Test ho (t 0) (t 1) (t 2)) := by
  obtain ⟨φ,s,_⟩ := test_form (M:=Space o) (N:=Space o) ho
  exact (Form.firstOrder φ).congr fun t _ => s t

theorem test_image (d : O) [Nonempty (Set.Iio d)] (p : Set.Iio (J₀ d)) (v s : Space o) :
    Test ho (z.val.val v) (z.val.val s) (V p.val) ↔
      (Primary d).Large {u | Test ho v s (V (u p).val)} := by
  letI : Nonempty (Set.Iio (J₀ d)) := ⟨p⟩
  let c : Frame o (Set.Iio (J₀ d)) :=
    ⟨Fin 3,inferInstance,![.inl v,.inl s,.inr p],
      fun u _ => Test ho (u 0) (u 1) (u 2),test_legal ho⟩
  exact (Primary d).criterion z.prop c

theorem from_image (d p : O) (v : Self ho) :
    Seed z p (FromBelow v d) ↔ FromBelow ((A).app z v) (J₀ d) p := by
  obtain ⟨n,h⟩ := orbit_cofinal z (max p d)
  have t := (le_max_left ..).trans_lt h
  have l := (le_max_right ..).trans_lt h
  letI : Nonempty (Set.Iio (κ n)) := ⟨⟨p,t⟩⟩
  let i : Set.Iio (J₀ (κ n)) := ⟨p,t.trans_le (Horizon.index_strict z.val).le_apply⟩
  have b := codes_graph v (padFour ho (κ n))
  have c := test_iff ((A).app z v) (codes_application b z) (Horizon.index_strict z.val l)
    i.prop (pad_image z (κ n))
  rw [← c, show V (J₀ d) = z.val.val (V d) from point_index z.val d,test_image z _ i]
  constructor
  · intro m
    exact (pair_at z i i (m.self z)).mono (fun u e => (test_iff v b l (u i).prop le_rfl).mpr e)
  intro m
  exact ⟨κ n,inferInstance,i,rfl,m.mono fun u e => (test_iff v b l (u i).prop le_rfl).mp e⟩

theorem depth_origin (p d : O) (n : ℕ) :
    AtDepth z d n p ↔ FromBelow (D n) ((J₀)^[n] d) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : (D (n+1)) = (A).app z (D n) := rfl
    rw [AtDepth,e,Function.iterate_succ_apply',← from_image]
    exact ⟨fun t => t.mono z (fun a u => (ih a).mp u),
      fun t => t.mono z (fun a u => (ih a).mpr u)⟩

#print axioms test_legal
#print axioms test_image
#print axioms from_image
#print axioms depth_origin

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
