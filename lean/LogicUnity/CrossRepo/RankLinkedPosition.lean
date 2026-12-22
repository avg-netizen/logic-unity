import LogicUnity.CrossRepo.RankLinkedExtend

/-!
# Positions indexed by linked tapes with deletions

A single movement simultaneously increments every earlier position.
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

open Order (IsNormal)

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open FiniteArityVeblen (Sec)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

def AtPosition (e : Placement) : Prop :=
  ∃ (A : ℕ → ℕ → Pat) (π : O) (T : ℕ → Pat) (F : O → O) (U : Pat) (z : O),
    LevelFrame A π ∧ Kernel T F ∧ Tape U z ∧ (ω:O)^z = z ∧ 0<U.length ∧
    e = ⟨slot (U++Product.attach A T (slot U))-3,
      U++Product.attach (extendBy [] A) T (slot U),fun α=>shifted π F z ((ω:O)^α)⟩

theorem shifts_iff : Acts AtPosition V α ↔ Shifts V ((ω:O)^α) := by
  constructor
  · intro u A π t
    refine ⟨t.toFrames.extend _,?_⟩
    intro T F s
    refine ⟨(t.toFrames.extend _).attach s.toSegment,level_normal s.normal s.eps _ _,
      s.eps.atLevel s.normal _ _,?_⟩
    intro U z h e l
    rw [extend_layer]
    exact u _ ⟨_,_,_,_,_,_,t,s,h,e,l,rfl⟩
  rintro u _ ⟨A,π,T,F,U,z,t,s,h,e,l,rfl⟩
  have r := ((u t).atOne s).step h e l
  rw [extend_layer] at r
  exact r

theorem position_rules : Rules AtPosition := by
  constructor
  · rintro _ ⟨A,π,T,F,U,z,t,s,h,e,l,rfl⟩
    change Tape _ (shifted π F z ((ω:O)^(0:O)))
    rw [opow_zero]
    exact (t.succ.atOne s).step h e l
  · rintro _ ⟨A,π,T,F,U,z,t,s,h,e,l,rfl⟩ f
    change shifted π F z ((ω:O)^(⨆ i,f i)) = ⨆ i,shifted π F z ((ω:O)^(f i))
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    unfold shifted
    rw [Ordinal.add_iSup]
    exact after_sup (by_position s.normal s.eps) _ _
  intro D α k ih
  rw [shifts_iff] at ih ⊢
  rw [opow_add_one]
  exact ih.first k

theorem Tape.increment (k : Tape V b) : Shifts V b := by
  obtain ⟨α,rfl,r⟩ := position_rules.evaluate k
  exact shifts_iff.mp r

theorem Tape.position (k : Tape V b) : LevelFrame (atBlock V) b := by
  have p := k.increment pair_zero
  rw [zero_add] at p
  exact p

theorem Tape.level (k : Tape V a) (w : Tape W b) (s : Kernel T F) :
    Kernel (inscribe (atBlock V) W T) (Product.level a F b) :=
  k.position.coefficient w s

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.shifts_iff
#print axioms LogicUnity.CrossRepo.RankLinked.position_rules
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.increment
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.position
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.level
