import LogicUnity.CrossRepo.JointPinsWellorderDemandRead
import LogicUnity.CrossRepo.JointPinsWellorderExtensionNatural
import LogicUnity.CrossRepo.JointPinsWellorderDirectApplication

/-!
# Testing seed generation by a single bounded function graph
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

noncomputable def upOne (ho : IsSuccPrelimit o) (d : O) : O := ⟨succ d.val,ho.succ_lt d.prop⟩

theorem up_le (d : O) : upOne ho d ≤ p ↔ d < p :=
  show succ d.val ≤ p.val ↔ d.val < p.val from succ_le_iff

theorem up_strict (d : O) : d < upOne ho d := Order.lt_succ d.val

theorem up_image (d : O) : upOne ho (J₀ d) ≤ J₀ (upOne ho d) :=
  (up_le _).mpr ((Horizon.index_strict z.val) (up_strict d))

noncomputable def padFour (ho : IsSuccPrelimit o) (d : O) :=
  upOne ho (upOne ho (upOne ho (upOne ho d)))

theorem pad_image (d : O) : padFour ho (J₀ d) ≤ J₀ (padFour ho d) := by
  have m : Monotone (upOne ho) := fun _ _ h => (up_le _).mpr (h.trans_lt (up_strict _))
  unfold padFour
  exact (m ((m ((m (up_image z _)).trans (up_image z _))).trans
    (up_image z _))).trans (up_image z _)

noncomputable def clipped (ho : IsSuccPrelimit o) (d : O) (g : O → O) :=
  sliceAt (levelTable (fun a b => g a = b)) (upOne ho (upOne ho (upOne ho d)))

theorem clipped_low (ho : IsSuccPrelimit o) (d : O) (g : O → O) :
    Mem (clipped ho d g) (V (padFour ho d)) := by
  let c := upOne ho (upOne ho (upOne ho d))
  apply mem_vonNeumann.mpr
  exact (ZFSet.rank_mono (y:=V_ c.val) (fun _ t => (mem_inter.mp t).2)).trans_lt
    ((rank_vonNeumann _).trans_lt (Order.lt_succ _))

theorem clipped_read (ho : IsSuccPrelimit o) (h : a < d) (t : b < d) (e : g a = b) :
    read (clipped ho d g) (V a) = V b := by
  apply read_eq
  · apply slice_eval.mpr
    refine ⟨?_,mem_vonNeumann.mpr ?_⟩
    · exact (show levelRelation (levelTable (fun a b => g a = b)) a b by
        rw [table_relation (ho:=ho)];exact e)
    exact (pair_bound ((rank_vonNeumann _).trans_le h.le)
      ((rank_vonNeumann _).trans_le t.le)).trans_lt (Order.lt_succ _)
  intro y u
  obtain ⟨x,v,l,r,w⟩ := table_pair (slice_eval.mp u).1
  have m := (V).injective r
  subst x
  exact w.trans (congrArg (V) (l.symm.trans e))

theorem read_image (d : O) [Nonempty (Set.Iio d)]
    (p q : Set.Iio (J₀ d)) (s : Space o) :
    read (z.val.val s) (V p.val) = V q.val ↔
      (Primary d).Large {u | read s (V (u p).val) = V (u q).val} := by
  letI : Nonempty (Set.Iio (J₀ d)) := ⟨p⟩
  let c : Frame o (Set.Iio (J₀ d)) :=
    ⟨Fin 3,inferInstance,![.inl s,.inr p,.inr q],
      fun u _ => read (u 0) (u 1) = u 2,Form.value _ _ _⟩
  exact (Primary d).criterion z.prop c

#print axioms up_le
#print axioms up_strict
#print axioms up_image
#print axioms pad_image
#print axioms clipped_low
#print axioms clipped_read
#print axioms read_image

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
