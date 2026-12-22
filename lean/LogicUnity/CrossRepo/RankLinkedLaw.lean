import LogicUnity.CrossRepo.RankLinkedPlacement

/-!
# Linked rank law without deletion-freedom

At a later pointer use the same literal expansion in all placements.
Continuity is needed only in the exponent. An empty family already
shows that every possible rank has the form ω^α.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

variable {S : Placement → Prop}

theorem Rules.later (rules : Rules S) (k : Tape (D++[nodeRow p i]) b)
    (lo : 4 ≤ p) (fit : p < (stem++D).length+1) (big : 4 ≤ i)
    (u : Prior S (stem++(D++[nodeRow p i]))) :
    Evaluates S (D++[nodeRow p i]) b := by
  obtain ⟨_,h,_⟩ := k.init
  have z := (node_tags (pivot:=0) (U:=[]) (D:=D) (by omega : 3≤p) big).1
  obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
  have step (m) : rawStep (stem++(D++[nodeRow p i])) m = some (q m) := by
    simp only [rawStep,z];exact e m
  have sub (m) : ∃ W, q m = stem++W ∧ Linked W := by
    obtain ⟨W,t,_,s⟩ := limit_same (pivot:=0) empty h lo fit big (m+1) _ (e m)
    exact ⟨_,t,s⟩
  choose Y g eq lt good using fun m => u.step k (r m) (step m) (sub m)
  refine ⟨⨆ m, g m,?_,fun w o => ?_⟩
  · simp_rw [lt]
    exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
  have a := rules.start w o
  have t := (node_tags (pivot:=w.pivot) (U:=w.base) (D:=D) (by omega : 3≤p) big).2
  apply a.assemble k
  rw [rules.continuous w o]
  refine .lim _ (fun m => lay w.pivot w.base (Y m)) t ?_ ?_
  · intro m
    apply same_result (limit_same a h lo fit big (m+1))
    rw [e,eq]
  intro m
  rw [←as_layer]
  exact (good m w o).rank

theorem Rules.build (rules : Rules S) (k : Tape V b) (u : Prior S (stem++V)) :
    Evaluates S V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · refine ⟨0,by rw [opow_zero];exact hasRankRaw_unique k.rank empty.rank,fun e r => ?_⟩
    simpa [layer,relabel] using rules.start e r
  have v := k.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact rules.upper k z u
  rcases lo.eq_or_lt with rfl|lo
  · obtain ⟨a,h,y⟩ := k.init
    obtain ⟨α,rfl,w⟩ := u.short h y (by intro eq; have := congrArg List.length eq; simp at this)
    exact ⟨α+1,(hasRankRaw_unique k.rank h.first.rank).trans (opow_add_one _ _).symm,
      rules.first h w⟩
  exact rules.later k lo fit (by simp) u

theorem Rules.accessible (rules : Rules S) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Tape V b → Reaches P (stem++V) → Evaluates S V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl => exact rules.build k (fun W c t X s j => ih X s t j)
    | tail w e => exact ih _ e k w

theorem Rules.evaluate (rules : Rules S) (k : Tape V b) : Evaluates S V b :=
  rules.accessible (raw_calls_accessible k.rank) k (.refl _)

theorem Rules.run (rules : Rules S) (k : Tape V ((ω:O)^α)) :
    Acts S V α := by
  obtain ⟨β,r,h⟩ := rules.evaluate k
  have eq := (isNormal_opow one_lt_omega0).strictMono.injective r
  exact eq.symm ▸ h

theorem Tape.power (k : Tape V b) : ∃ α : O, b=(ω:O)^α := by
  have r : Rules (fun _ => False) :=
    ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ _ _ h => h.elim⟩
  obtain ⟨α,t,_⟩ := r.evaluate k
  exact ⟨_,t⟩

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Rules.later
#print axioms LogicUnity.CrossRepo.RankLinked.Rules.build
#print axioms LogicUnity.CrossRepo.RankLinked.Rules.accessible
#print axioms LogicUnity.CrossRepo.RankLinked.Rules.evaluate
#print axioms LogicUnity.CrossRepo.RankLinked.Rules.run
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.power
