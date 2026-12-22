import LogicUnity.CrossRepo.RoadCrossRootSmallCone

/-!
# Searching for a certified small block

Test the finite exponent code and a finite path at the same time.
The search is independent of the supported base.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}

def smallTest (f : NONote) (ij : ℕ × ℕ) : Bool :=
  decide ((smallAt ij.1).2=f ∧ walk rawStep (stem++factorRows) (pathOf ij.2)=
    some (stem++initial (smallAt ij.1).1))

def pick (f : NONote) (fuel : ℕ) : Option Pat :=
  (search (smallTest f) fuel).map fun ij => (smallAt ij.1).1

theorem pick_sound (q : pick f fuel = some X) :
    Block X ((ω:O)^f.repr) ∧ InPlace factorRows (initial X) := by
  obtain ⟨ij,h,rfl⟩ := Option.map_eq_some_iff.mp q
  obtain ⟨e,r⟩ := of_decide_eq_true (show decide _ = true from search_some h)
  have v := small_desc ij.1
  unfold Describes at v
  rw [e] at v
  exact ⟨v,inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block
    (.refl _) v.first.linked (walk_reach r)⟩

theorem pick_mono (l : fuel≤fuel') (h : pick f fuel=some X) : pick f fuel'=some X := by
  obtain ⟨ij,q,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [pick,search_mono l q];rfl

theorem pick_total (f : NONote) : ∃ fuel X, pick f fuel=some X := by
  obtain ⟨c,e,d⟩ := small_available f
  obtain ⟨xs,w⟩ := reach_walk (d.reaches factor_block)
  have t : smallTest f (c,number xs)=true := by simp [smallTest,e,path_number,w]
  obtain ⟨n,ij,s⟩ := search_halts t
  exact ⟨n,_,by rw [pick,s];rfl⟩

theorem pick_zero : InPlace factorRows (initial []) :=
  .pre ⟨_,rfl⟩ (.refl _)

theorem pick_unique (h : pick f fuel=some X) (t : pick f fuel'=some Y) : X=Y := by
  obtain ⟨p,d⟩ := pick_sound h
  obtain ⟨q,e⟩ := pick_sound t
  exact initial_unique factor_block p q d e

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pick_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pick_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pick_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pick_zero
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pick_unique
