import LogicUnity.CrossRepo.JointPinsWellorderCoreCompression

/-!
# Dropping a sampled prefix at a support with earlier parameters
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
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


theorem Scale.relabel (u : Scale L d u₀) (v : Scale L ((j) d) v₀)
    (g : O → O → O) (c : ∀ a ∈ F, Value z p (fun x => g x a) a) (i : ℕ) :
    Value z p (fun x => u₀ (F.image (g x),i)) (v₀ (F,i)) := by
  obtain ⟨w,m⟩ := place_state (F,i)
  have e : Finset.univ.image w = F := congrArg Prod.fst m
  let r := fun x => g x ∘ w
  have t : RealTuple z p r w := fun k =>
    c _ (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have l := t.scale z u v i
  unfold placed r at l
  simp only [←Finset.image_image,e] at l
  exact l

noncomputable def dropFirst (z : (universeAlgebra ho).A) (x a : O) : O :=
  if a < kappa A z 0 then a else if a = kappa A z 0 then x else upper z a

theorem upper_image (a : O) : upper z ((j) a) = a :=
  (upper_le z le_rfl).antisymm ((Horizon.index_strict z.val).le_iff_le.mp (le_upper z _))

theorem Early.lower (t : Early z a) : Value z (c₀) (fun x => dropFirst z x a) a := by
  rcases t with u|⟨_|n,rfl⟩
  · have e := Value.constant z (c₀) a
    rw [show (j) a = a from (A).crit_fix _ _ u] at e
    simpa only [dropFirst,if_pos u] using e
  · simp only [dropFirst,lt_self_iff_false,if_false,if_true]
    exact Value.refl z (c₀)
  have r := kappa_strictMono A z (Nat.zero_lt_succ n)
  simp only [dropFirst,if_neg r.not_gt,if_neg r.ne']
  have w : upper z (κ (n+1)) = κ n := upper_image z (κ n)
  rw [w]
  exact Value.constant z _ _

theorem rebase_prior (x : O) (n : ℕ) :
    (Limit.prior (κ) (n+1)).image (dropFirst z x) = insert x (Limit.prior (κ) n) := by
  have w (i : ℕ) : dropFirst z x (κ (i+1)) = κ i := by
    have r := kappa_strictMono A z (Nat.zero_lt_succ i)
    simp only [dropFirst,if_neg r.not_gt,if_neg r.ne']
    exact upper_image z (κ i)
  have e : dropFirst z x (c₀) = x := by simp [dropFirst]
  ext a
  rw [Finset.mem_image,Finset.mem_insert,Limit.prior_iff]
  constructor
  · rintro ⟨b,u,rfl⟩
    obtain ⟨_|i,l,rfl⟩ := Limit.prior_iff.mp u
    · exact .inl e
    exact .inr ⟨i,Nat.lt_of_succ_lt_succ l,(w i).symm⟩
  rintro (rfl|⟨i,u,rfl⟩)
  · exact ⟨c₀,Limit.prior_iff.mpr ⟨0,Nat.zero_lt_succ _,rfl⟩,e⟩
  exact ⟨_,Limit.prior_iff.mpr ⟨i+1,Nat.succ_lt_succ u,rfl⟩,w i⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.relabel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Early.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rebase_prior
