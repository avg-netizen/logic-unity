import LogicUnity.CrossRepo.JointPinsWellorderSeed

/-!
# Absoluteness of a two-seed comparison at higher and lower cuts

Both seeds must lie in the target cut. The ambient predicate is
fixed and may be unbounded.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop

variable [Nonempty (Set.Iio d)] {Q : Set.Iio o → Set.Iio o → Prop}

omit [Nonempty (Set.Iio d)] in
theorem pair_decides (p q : Hi) (u : ¬ (Main d).Large {s | Q (s p).val (s q).val}) :
    (Main d).Large {s | ¬Q (s p).val (s q).val} := by
  classical
  refine ((Main d).decided z.prop (F := {p,q}) ?_).resolve_left u
  intro s t l w
  change Q (t p).val (t q).val
  rw [←l p (by simp),←l q (by simp)]
  exact w

theorem pair_agreement [Nonempty (Set.Iio b)] (l : d ≤ b) (p q : Hi)
    (Q : O → O → Prop) :
    (Main d).Large {s | Q (s p).val (s q).val} ↔
      (Main b).Large {s | Q (s (widen (a:=z.val) l p)).val (s (widen (a:=z.val) l q)).val} := by
  letI : Nonempty (Set.Iio ((j) b)) := ⟨widen (a:=z.val) l p⟩
  let S : Set Hi := {p,q}
  have m : S.Countable := ((Set.countable_singleton q).insert p)
  have e {v : Hi → Lo} {w : Set.Iio ((j) b) → Set.Iio b}
      (r : ∀ t ∈ S, (v t).val = (w (widen (a:=z.val) l t)).val) :
      Q (v p).val (v q).val ↔
        Q (w (widen (a:=z.val) l p)).val (w (widen (a:=z.val) l q)).val := by
    rw [r p (.inl rfl),r q (.inr rfl)]
  constructor
  · intro t
    by_contra u
    obtain ⟨v,g,w,k,r⟩ := Strong.compatible (a:=z.val) z.prop l S m t (pair_decides z _ _ u)
    exact k ((e r).mp g)
  intro t
  by_contra u
  obtain ⟨v,g,w,k,r⟩ := Strong.compatible (a:=z.val) z.prop l S m (pair_decides z _ _ u) t
  exact g ((e r).mpr k)

theorem pair_at (p q : Hi) (t : Pair z p.val q.val Q) :
    (Main d).Large {s | Q (s p).val (s q).val} := by
  obtain ⟨b,h,v,w,r,u,m⟩ := t
  rcases le_total d b with l|l
  · apply (pair_agreement z l p q Q).mpr
    rwa [show widen (a:=z.val) l p = v from Subtype.ext r.symm,
      show widen (a:=z.val) l q = w from Subtype.ext u.symm]
  have f := (pair_agreement z l v w Q).mp m
  rwa [show widen (a:=z.val) l v = p from Subtype.ext r,
    show widen (a:=z.val) l w = q from Subtype.ext u] at f


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.pair_agreement
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.pair_at
