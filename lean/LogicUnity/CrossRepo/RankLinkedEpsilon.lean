import LogicUnity.CrossRepo.RankLinkedArithmetic

/-!
# The diagonal and epsilon step for ranked tapes

A nonempty linked tape permits self-copy even if an earlier copy failed.
Arbitrary later steps will use the same interface for normal enumerations.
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

theorem Tape.diagonal_rank (h : Tape U a) (n : 0 < U.length) :
    Tape (diagonal U) (a^a) := by
  have g : 4 < slot U := by rw [slot_eq];omega
  have k := h.opow h n
  have cp := diagonal_copy h.valid n
  have tag : Raw.case (stem++U++[stub (slot U)])=.M := by
    have len : (stem++U++[stub (slot U)]).length≠2 := by simp;omega
    rw [Raw.case,if_neg len,cp,if_neg (by simp)]
    exact kind_concat (q:=stem++U) (s:=[3,4,slot U,slot U+1]) (l:=1) (by simp;omega)
  have step := M_of_triv cp (fun r m z=>by simpa using k.stable [] r m z)
  have r := HasRankRaw.trans tag step k.rank
  rw [List.append_assoc] at r
  unfold Product.diagonal
  refine ⟨Linked.cat.mpr ⟨h.linked,?_⟩,by rw [←List.append_assoc];exact valid_snoc h.valid (stub_at g),
    by rw [←List.append_assoc];exact stable_append_unsuitable h.stable (by simp [suitable,stub]),r⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact .upper (stub_form g)

theorem Tape.stubs (h : Tape U a) (n : 0 < U.length) (k : ℕ) :
    Tape (sequence U [stub (slot U)] k) (diagonalHeight a k) := by
  induction k with
  | zero => rw [sequence_zero];exact h
  | succ k ih =>
    have sz : 0 < (sequence U [stub (slot U)] k).length := by
      simp only [Product.sequence,List.length_append];omega
    have r := ih.diagonal_rank sz
    rw [Product.diagonal,sequence_slot] at r
    rw [sequence_step,diagonal_next]
    simpa only [liftAt,List.map_singleton,copy_stub (by rw [slot_eq];omega : 4 < slot U)] using r

theorem Tape.advance (h : Tape U a) (l : ω ≤ a) : Tape (Product.advance U) (endHeight a) := by
  have n : 0<U.length := by
    by_contra! e
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    exact one_lt_omega0.not_ge (l.trans_eq (hasRankRaw_unique h.rank empty.rank))
  rw [←diagonal_end l,←dyadic_subseq (diagonal_strict (one_lt_omega0.trans_le l)).monotone]
  exact Tape.close (U:=U) (V:=[stub (slot U)]) (h.diagonal_rank n) (by simp)
    (fun m=>Tape.stubs h n (2^(m+1)))

theorem Tape.next (h : Tape U (ε_ a)) : Tape (Product.advance U) (ε_ (a+1)) :=
  (end_epsilon a) ▸ h.advance (omega0_lt_epsilon _).le

def Runs (T : ℕ → Pat) (F : O → O) :=
  ∀ ⦃U z⦄, Tape U z → (ω:O)^z=z → 0<U.length → Tape (U++T (slot U)) (nextOf F z)

structure Kernel (T : ℕ → Pat) (F : O → O) : Prop extends Segment T where
  normal : IsNormal F
  eps : EpsilonRange F
  step : Runs T F

theorem eps_kernel : Kernel epsStep (fun x=>ε_ x) := by
  refine ⟨base_step.toSegment,base_step.normal,eps_range,?_⟩
  intro U z h e l
  obtain ⟨x,w⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr e
  have p : ε_ x=z := (epsilon_eq_deriv _).trans w
  rw [←p] at h ⊢
  rw [next_at base_step.normal]
  simpa only [advance,closeAt,slot_add,List.length_singleton,List.append_assoc,
    List.cons_append,List.nil_append,epsStep] using h.next


end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Tape.diagonal_rank
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.stubs
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.advance
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.next
#print axioms LogicUnity.CrossRepo.RankLinked.eps_kernel
