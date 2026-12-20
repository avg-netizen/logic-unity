import LogicUnity.CrossRepo.JointPinsWellorderDomains

/-!
# Only the old points of canonical one-step comparisons are needed

A diagram on names with support earlier than x admits a ranking.
Shift its input actions once. Each old name separately must admit
a fresh ranking that keeps its previous bound.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}

open ShiftIteration

variable (z)
local notation "Pt" => Position z X
local notation "E" => earlier (X := X) z
local notation "K" => exposeOld (X := X) z
local notation "T" => canonical z X
local notation "place" => Diagram.put (levels z X)


def Diagonal (f : ℕ → α → α) (X : Type) [LinearOrder X] :=
  ∀ x : X, ∀ p, Rates (axes z X) f (earlier z x) p → ∀ a ∈ earlier z x,
    ∃ q, Rates (tail (axes z X)) f (earlier z x) q ∧ q (axes z X 0 a) ≤ p a

theorem Diagonal.extend (d : Diagonal z f X) (x : X) (p)
    (w : Rates (axes z X) f (E x) p) (a) (u : a ∈ E x) :
    ∃ q, Rates (axes z X) f (through z x) q ∧ q a ≤ p a := by
  obtain ⟨q,v,b⟩ := d x p w a u
  let k : E x → Pt := fun y => K x y.val
  have e : Function.Injective k :=
    fun c d h => Subtype.ext ((old_strict z x).injOn c.prop d.prop h)
  let r := Function.extend k (q ∘ Subtype.val) q
  have at_k (c : Pt) (s : c ∈ E x) : r (K x c) = q c :=
    e.extend_apply _ _ ⟨c,s⟩
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨c,s,rfl⟩ _ ⟨y,t,rfl⟩ l
    rw [at_k c s,at_k y t]
    exact v.1 s t ((old_strict z x).lt_iff_lt s t |>.mp l)
  · rintro i _ ⟨c,s,rfl⟩
    have e' : axes z X i (K x c) = K x (axes z X (i+1) c) := (T).shift x i s
    rw [e',at_k c s,at_k _ (before_closed z x (i+1) s)]
    exact v.2 i c s
  have t : K x (axes z X 0 a) = a := (T).absorb x u
  exact ((congrArg r t.symm).trans (at_k _ (before_closed z x 0 u))).trans_le b

theorem base_rates (g : ℕ ↪o α) (s : ∀ i n, g (step z i n) ≤ f i (g n)) :
    ∃ p, Rates (axes z X) f (base z X) p := by
  let p := Function.extend (T).seed g (fun _ => g 0)
  have v (n : ℕ) : p ((T).seed n) = g n := (T).seed.injective.extend_apply _ _ n
  refine ⟨p,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ h
    rw [v,v]
    exact g.strictMono ((T).seed.strictMono.lt_iff_lt.mp h)
  rintro i _ ⟨n,rfl⟩
  have e : axes z X i ((T).seed n) = (T).seed (step z i n) := (T).start i n
  rw [e,v,v]
  exact s i n

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Diagonal.extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.base_rates
