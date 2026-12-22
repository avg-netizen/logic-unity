import LogicUnity.CrossRepo.JointPinsWellorderPieceRange

/-!
# The decoded critical order on the natural numbers and all its shifts
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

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
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}

theorem embed_demand (a : O) (i : ℕ) : need z (embedNat z a) i = demand z a i := by
  obtain ⟨m,l⟩ := orbit_cofinal z a
  have u : a < κ (m+i+1) := l.trans_le ((kappa_strictMono A z).monotone (by omega))
  have v : i < m+i+1 := by omega
  rw [embed_at z u,need_inside z _ (Finset.mem_range.mpr v),Faces.range_pos _ _ v]

theorem embed_skip (a : O) (i : ℕ) :
    (heights z).push (skipEmb i) (embedNat z a) = embedNat z ((U) i a) := by
  obtain ⟨m,l⟩ := orbit_cofinal z a
  let n := m+i
  have q : i ≤ n := Nat.le_add_left _ _
  have t : a < κ n := l.trans_le ((kappa_strictMono A z).monotone (Nat.le_add_right _ _))
  have s := (A).act_strictMono (D i) t
  rw [orbit_shift,if_neg q.not_gt] at s
  have r : Limit.Ordered (id : ℕ → ℕ) n := fun _ _ l _ => l
  have h : (Finset.range n).map (skipEmb i).toEmbedding = prior (id ∘ skipAt i) n :=
    Finset.map_eq_image _ _
  have b : prior (id : ℕ → ℕ) (n+1) = Finset.range (n+1) := Finset.image_id
  rw [embed_at z t,embed_at z s,Insertion.push_put,h]
  have u := Stages.jump_put (heights z) (r.omitted q) a
  change (NatOrd).put _ ((A).act (D (pos _ _)) a) = _ at u
  rw [r.where_inserted q,← prior_early q,b] at u
  exact u.symm

noncomputable def decode (a : obj ℕ) : O :=
  ((embed_range z _).mpr (level_low z L a)).choose

theorem decode_ok (a : obj ℕ) : embedNat z (decode z L a) = level z L a :=
  ((embed_range z _).mpr (level_low z L a)).choose_spec

theorem decode_strict : StrictMono (decode z L) := by
  intro a b u
  rw [← (embed_strict z).lt_iff_lt,decode_ok,decode_ok]
  exact level_strict' z L u

theorem decode_weight (a : obj ℕ) (i : ℕ) :
    demand z (decode z L a) i = weight z L a i := by
  rw [← embed_demand,decode_ok,level_weight]

theorem decode_skip (a : obj ℕ) (i : ℕ) :
    decode z L (rename₀ (skipEmb i) a) = (U) i (decode z L a) := by
  apply (embed_strict z).injective
  rw [decode_ok,level_map,← embed_skip,decode_ok]

theorem decode_anchor (i : ℕ) : decode z L (rootName i) = (γ) i := by
  apply (embed_strict z).injective
  rw [decode_ok,Limit.anchor]
  have l : (γ) i < κ (i+1) := by
    rw [← gamma_orbit z L]
    exact RealizeAbstractTables.strict A z (Limit.enough gen₀ i)
  rw [embed_at z l]
  apply (height_push z (pinAt ℕ)).injective
  rw [pin_level,point_direct]
  rfl

#print axioms embed_demand
#print axioms embed_skip
#print axioms decode
#print axioms decode_ok
#print axioms decode_strict
#print axioms decode_weight
#print axioms decode_skip
#print axioms decode_anchor

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
