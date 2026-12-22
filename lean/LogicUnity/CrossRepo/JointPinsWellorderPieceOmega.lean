import LogicUnity.CrossRepo.JointPinsWellorderPieceChain
import LogicUnity.CrossRepo.JointPinsWellorderOnlyCanonical
import LogicUnity.CrossRepo.JointPinsFullLimitDilator

/-!
# One uncountable test with countable initial segments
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
local notation "Ω₀" => FirstUncountable
local notation "validAt" => @Limit.CountableTest LS gen₀

theorem omega_above (a : Ω₀) : ∃ b : Ω₀, a < b := by
  haveI := first_uncountable
  by_contra! h
  have t : (Set.Iio a).Countable := (Set.countable_coe_iff).mp (small_initial a)
  apply not_countable (α:=Ω₀)
  apply Set.countable_univ_iff.mp
  refine (t.insert a).mono ?_
  intro c _
  rcases (h c).eq_or_lt with v|v
  · exact .inl v
  exact .inr v

theorem omega_after (F : Finset Ω₀) : ∃ a : Ω₀, ∀ x ∈ F, x < a := by
  haveI := first_uncountable
  obtain ⟨a,u⟩ := F.exists_le
  obtain ⟨b,t⟩ := omega_above a
  exact ⟨b,fun _ l => (u _ l).trans_lt t⟩

theorem countable_names [Countable X] : Countable (obj X) := by
  haveI : Countable (Room X) := by
    change Countable (WithTop X × WithTop ℕ)
    infer_instance
  haveI : Countable (raw X) := by
    unfold Limit.RawName State
    infer_instance
  unfold Limit.Obj
  infer_instance

theorem small_names (a : obj Ω₀) : Countable (Set.Iio a) := by
  obtain ⟨x,t⟩ := omega_after (Limit.supp a)
  let e := OrderEmbedding.subtype (· ∈ Set.Iio x)
  have r (c) : c ∈ Set.range e ↔ c < x :=
    ⟨by rintro ⟨p,rfl⟩; exact p.prop,fun p => ⟨⟨c,p⟩,rfl⟩⟩
  letI := small_initial x
  letI := countable_names L (X:=Set.Iio x)
  have c : (Set.Iio a).Countable := (Set.countable_range (rename₀ e)).mono
    (fun b m => (Limit.initial_segment e x r _).mpr
      ((show b < a from m).trans ((Limit.normal _ x).mpr t)))
  exact c.to_subtype

theorem full_omega : validAt ↔ WellFoundedLT (obj Ω₀) := by
  refine ⟨fun h => Limit.preserves h,?_⟩
  intro w X _ _ _
  haveI : WellFoundedLT (X ⊕ₗ ℕ) :=
    ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  haveI : Countable (X ⊕ₗ ℕ) := by change Countable (X ⊕ ℕ); infer_instance
  haveI := first_uncountable
  obtain ⟨e⟩ := countable_inside (X ⊕ₗ ℕ) Ω₀
  have wf := (rename₀ e).strictMono.wellFoundedLT
  exact Subrelation.wf (fun {x y} t => ((Limit.own gen₀).render_lt x y).mpr t)
    (InvImage.wf (Limit.Faces.render (X:=X) (E:=cp) (Limit.anchor gen₀)) wf.wf)

#print axioms omega_above
#print axioms omega_after
#print axioms countable_names
#print axioms small_names
#print axioms full_omega

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
