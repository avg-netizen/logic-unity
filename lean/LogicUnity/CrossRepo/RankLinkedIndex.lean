import LogicUnity.CrossRepo.RankLinkedEpsilon

/-!
# A ranked tape can index any normal successor step

The family of placements ranges over all starting indices simultaneously.
A link to the stem repeats the entire placed segment, so the increment
becomes its old value multiplied on the right by ω.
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
open RoadmapCone

def Indexes (T : ℕ → Pat) (F : O → O) (b : O) :=
  ∀ ⦃U : Pat⦄ ⦃a : O⦄, Tape U (F a) → 0 < U.length → Tape (U++T (slot U)) (F (a+b))

structure Steps (T : ℕ → Pat) (F : O → O) : Prop extends Segment T where
  normal : Order.IsNormal F
  step : Indexes T F 1

theorem Indexes.repeats (s : Segment T) (r : Indexes T F b) (h : Tape U (F a))
    (l : 0 < U.length) (n : ℕ) :
    Tape (sequence U (T (slot U)) n) (F (a+b*(n : O))) := by
  induction n with
  | zero => simpa [sequence_zero] using h
  | succ n ih =>
    rw [s.repeat_step l,Nat.cast_succ,mul_add_one,←add_assoc]
    exact r ih (by simp only [Product.sequence,List.length_append];omega)

theorem Indexes.close (s : Segment T) (r : Indexes T F b) (v : Order.IsNormal F)
    (h : Tape U (F a)) (l : 0 < U.length) :
    Tape (closeAt U (T (slot U))) (F (a+b*ω)) := by
  have d : (⨆ m : ℕ, F (a+b*((2^(m+1) : ℕ) : O)))=F (a+b*ω) := by
    rw [dyadic_subseq (f:=fun n : ℕ=>F (a+b*(n : O))) (by
      intro i j e
      exact v.monotone ((isNormal_add_right _).monotone
        (mul_le_mul_right (by exact_mod_cast e) _)))]
    rw [←v.map_iSup bddAbove_of_small,←Ordinal.add_iSup,←Ordinal.mul_iSup,iSup_natCast]
  rw [←d]
  exact Tape.close (r h l) (s.pos (slot_gt l)) (fun m=>r.repeats s h l (2^(m+1)))



theorem Kernel.steps (s : Kernel T F) : Steps T F := by
  refine ⟨s.toSegment,s.normal,?_⟩
  intro U a h l
  rw [←next_at s.normal]
  exact s.step h (s.eps _) l

def IndexFamily (T : ℕ → Pat) (F : O → O) (e : Placement) : Prop :=
  ∃ U a, Tape U (F a) ∧ 0 < U.length ∧
    e = ⟨slot U-3,U++T (slot U),fun α => F (a+(ω:O)^α)⟩

theorem index_iff : Acts (IndexFamily T F) V α ↔ Indexes (placed T V) F ((ω:O)^α) := by
  constructor
  · intro h U a u l
    rw [place_at]
    exact h _ ⟨_,_,u,l,rfl⟩
  rintro h _ ⟨U,a,u,l,rfl⟩
  have e := h u l
  rw [place_at] at e
  exact e

theorem Steps.rules (s : Steps T F) : Rules (IndexFamily T F) := by
  constructor
  · rintro _ ⟨U,a,u,l,rfl⟩
    change Tape _ (F (a+(ω:O)^(0:O)))
    rw [opow_zero]
    exact s.step u l
  · rintro _ ⟨U,a,u,l,rfl⟩ f
    change F (a+(ω:O)^(⨆ i,f i)) = ⨆ i,F (a+(ω:O)^(f i))
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
      Ordinal.add_iSup,s.normal.map_iSup bddAbove_of_small]
  intro D α _ ih
  rw [index_iff] at ih ⊢
  intro U a u l
  rw [show (stem++D).length+1 = slot D by rfl,place_first s.toSegment l,opow_add_one]
  exact ih.close (s.toSegment.placed D) s.normal u l

theorem Steps.index (s : Steps T F) (k : Tape V b) : Indexes (placed T V) F b := by
  obtain ⟨α,rfl,r⟩ := s.rules.evaluate k
  exact index_iff.mp r

theorem Tape.epsilon_add (h : Tape U (ε_ a)) (k : Tape V b) :
    Tape (U++placed epsStep V (slot U)) (ε_ (a+b)) := by
  apply eps_kernel.steps.index k h
  by_contra! e
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
  exact (one_lt_omega0.trans (omega0_lt_epsilon _)).ne
    (hasRankRaw_unique empty.rank h.rank)

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Indexes.repeats
#print axioms LogicUnity.CrossRepo.RankLinked.Indexes.close
#print axioms LogicUnity.CrossRepo.RankLinked.Kernel.steps
#print axioms LogicUnity.CrossRepo.RankLinked.index_iff
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.rules
#print axioms LogicUnity.CrossRepo.RankLinked.Steps.index
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.epsilon_add
