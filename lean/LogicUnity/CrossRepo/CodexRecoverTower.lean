import LogicUnity.CrossRepo.CodexRecoverChains
import LogicUnity.CrossRepo.CodexRecoverKernel
import LogicUnity.CrossRepo.CodexRecoverTags

/-!
# Exact signed two-point observations with an arbitrary terminal letter

For any two mixed words a,b with crit a ≤ crit b, start with every power
of a optionally followed by b. Repeatedly replace C by the family of all
a^k ∘ (a·u), for u ∈ C and arbitrary k. All two-point patterns for every
subfamily, even the entire infinite family, are invariant, including arbitrary equivalent labels.
-/

namespace LogicUnity.CrossRepo.CodexRecoverTower

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverJoin
open CodexRecoverProjection CodexRecoverProfile CodexRecoverDivision CodexRecoverRoot
open CodexRecoverSample CodexRecoverPower GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

open CodexRecoverTags CodexRecoverKernel CodexRecoverLift CodexRecoverFamily CodexRecoverChains

variable {a b d : Code} {C : Set (Option Code)} {W : Set Code}

/-- Membership may be witnessed by any expression for the same map. -/
def Covers (z : Self ho) (C : Set (Option Code)) (W : Set Code) :=
  ∀ w ∈ W, ∃ v, some v ∈ C ∧ word z w = word z v

theorem covers_other (z : Self ho) (z' : Self ho') (h : Covers z C W) :
    Covers z' C W := by
  intro w hw
  obtain ⟨v,p,q⟩ := h _ hw
  exact ⟨v,p,(word_eq_iff z z' _ _).mp q⟩

theorem pair_act (z : Self ho) (w : Option Code) (x y : O) :
    output z w (join z x y) = join z (output z w x) (output z w y) := by
  cases w with
  | none => rfl
  | some u => exact join_act _ _ _ _

theorem project_act (z : Self ho) (z' : Self ho') (w : Option Code) (x : O) :
    output z' w (proj z z' x) = proj z z' (output z w x) := by
  cases w with
  | none => rfl
  | some u => exact (proj_act _ _ _ _).symm

/-- Add the projection as one coordinate. It supplies all the missing
lower bounds without losing any distinction provided by the copy. -/
theorem exact_copy (z : Self ho) (z' : Self ho') (t : Transfers z z' d C) (x : O) :
    ∃ y : O', (∀ u ∈ C, ∀ v ∈ C, output z u x = output z v x ↔
        output z' u y = output z' v y) ∧
      (∀ w ∈ C, ∀ u v, val z u v ≤ cp z d →
        (output z w x < val z u v ↔ output z' w y < val z' u v)) := by
  obtain ⟨s,eq,test⟩ := t x
  refine ⟨join z' (proj z z' x) s,?_,?_⟩
  · intro u hu v hv
    rw [pair_act,pair_act,join_inj,project_act,project_act,← eq _ hu _ hv]
    exact ⟨fun e => ⟨congrArg _ e,e⟩,And.right⟩
  · intro w hw u v l
    have p : proj z z' (output z w x) < val z' u v ↔ output z w x < val z u v := by
      rw [← not_le,← not_le,proj_test]
    rw [pair_act,join_bound,project_act,p]
    exact ⟨fun e => ⟨e,test w hw u v l e⟩,And.left⟩

def Bounded (z : Self ho) (d : Code) (C : Set (Option Code)) :=
  none ∈ C ∧ ∀ w, some w ∈ C → cp z w ≤ cp z d

theorem point_of_bounded (z : Self ho) (z' : Self ho') (v : Bounded z d C)
    (t : Transfers z z' d C) (h : Covers z C W) (x : O) :
    ∃ y, Point z z' W x y := by
  obtain ⟨y,eq,test⟩ := exact_copy z z' t x
  have act (w) (hw : w ∈ W) :
      ∃ u ∈ C, output z u x = atPoint z w x ∧ output z' u y = atPoint z' w y := by
    obtain ⟨r,hr,e⟩ := h w hw
    exact ⟨some r,hr,congrArg (fun u => (Alg).act u x) e.symm,
      congrArg (fun u => (universeAlgebra ho').act u y) ((word_eq_iff z z' _ _).mp e).symm⟩
  refine ⟨y,?_,?_,?_⟩
  · intro r hr s hs
    obtain ⟨u,hu,l,m⟩ := act r hr
    obtain ⟨w,hw,p,q⟩ := act s hs
    rw [← l,← m,← p,← q]
    exact eq _ hu _ hw
  · intro r hr
    obtain ⟨u,hu,l,m⟩ := act r hr
    rw [← l,← m]
    exact eq _ hu none v.1
  · intro r hr s hs
    obtain ⟨u,hu,l,m⟩ := act r hr
    obtain ⟨w,hw,e⟩ := h s hs
    have cap : cp z s ≤ cp z d := by
      unfold cp
      rw [e]
      exact v.2 _ hw
    have q := test u hu .gen (.app .gen s) ((crit_val z s).le.trans cap)
    rw [crit_val,crit_val,l,m] at q
    rw [RoadRecover.fixed_iff,RoadRecover.fixed_iff]
    exact q

theorem point_of_transfers (z : Self ho) (z' : Self ho') (v : Valid z a d C)
    (t : Transfers z z' d C) (h : Covers z C W) (x : O) :
    ∃ y, Point z z' W x y :=
  point_of_bounded z z' ⟨v.1,fun w hw => (v.2.2 w hw).2⟩ t h x

theorem reflects_of_transfers (z : Self ho) (z' : Self ho') (v : Valid z a d C)
    (t : Transfers z z' d C) (h : Covers z C W) :
    Reflects z z' W :=
  reflects_of_signed z z' fun _ => signed_incl z z' (point_of_transfers z z' v t h)

def series (a b : Code) : ℕ → Set (Option Code)
  | 0 => chains a b
  | n+1 => attach a (series a b n)

def cap (a b : Code) : ℕ → Code
  | 0 => b
  | n+1 => .app a (cap a b n)

theorem valid_series (z : Self ho) (l : cp z a ≤ cp z b) (n : ℕ) :
    Valid z a (cap a b n) (series a b n) := by
  induction n with
  | zero => exact valid_chains z l
  | succ _ ih => exact valid_attach z ih

theorem closed_series (a b : Code) (n : ℕ) : Closed a (series a b n) := by
  cases n with
  | zero => exact closed_extend _ _
  | succ _ => exact closed_attach _ _

theorem transfers_series (z : Self ho) (z' : Self ho') (l : cp z a ≤ cp z b) (n : ℕ) :
    Transfers z z' (cap a b n) (series a b n) := by
  induction n with
  | zero => exact transfers_chains z z' l
  | succ n ih =>
    exact transfers_attach z z' ih (valid_series z l n) (closed_series a b n)

theorem signed (z : Self ho) (z' : Self ho') (l : cp z a ≤ cp z b)
    (n : ℕ) (h : Covers z (series a b n) W) (P : Pattern (Fin 2)) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P := by
  have l' : cp z' a ≤ cp z' b := le_of_not_gt fun p => l.not_gt ((cp_less z z' b a).mpr p)
  exact ⟨signed_incl z z' (point_of_transfers z z' (valid_series z l n)
    (transfers_series z z' l n) h),
    signed_incl z' z (point_of_transfers z' z (valid_series z' l' n)
      (transfers_series z' z l' n) (covers_other z z' h))⟩

theorem signed_subfamily (z : Self ho) (z' : Self ho') (l : cp z a ≤ cp z b)
    (n : ℕ) (h : ∀ w ∈ W, some w ∈ series a b n) (P : Pattern (Fin 2)) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P :=
  signed z z' l n (fun w hw => ⟨w,h _ hw,rfl⟩) P

#print axioms exact_copy
#print axioms point_of_transfers
#print axioms reflects_of_transfers
#print axioms transfers_series
#print axioms signed
#print axioms signed_subfamily

end LogicUnity.CrossRepo.CodexRecoverTower
