import LogicUnity.CrossRepo.RoadCrossRootEmbedding

/-!
# Interpreting a list of principal terms as a literal ordinal sum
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
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}

structure Body (U : Pat) (x : O) : Prop where
  valid : Valid (base++U)
  stable : Stable (base++U)
  isolated : Isolated U
  rank : HasRankRaw (base++U) x

theorem Body.empty : Body [] 0 := by
  exact ⟨base_root.valid,base_root.stable,by simp [Isolated],.zero (by decide)⟩

theorem Body.ofBlock (u : Block U x) : Body (Above.leaf++U) x :=
  ⟨u.powered.ok,u.powered.st,u.powered.iso,u.powered.rank⟩

theorem Body.sum (u : Body U x) (v : Body V y) : Body (Above.stack U V) (x+y) := by
  constructor
  · rw [stack_eq];exact inflate_valid u.valid v.valid
  · rw [stack_eq]
    exact RawStableCopy.stable_after_copy v.valid v.stable (List.prefix_append base U) u.stable
  · apply isolated_append u.isolated
    intro r m
    obtain ⟨s,v₀,rfl⟩ := List.mem_map.mp m
    exact BOReactivatedPointer.shell_shift (v.isolated _ v₀) le_rfl
  rw [stack_eq]
  exact add_isolated u.valid u.stable v.valid v.isolated u.rank v.rank

abbrev reps (U : Pat) (k : ℕ) := RawTransientClosure.copies 3 U k

theorem reps_next (U : Pat) (k : ℕ) : reps U (k+1)=Above.stack (reps U k) U := by
  unfold Above.stack reps
  rw [copies_len];rfl

theorem Body.reps (u : Body U x) (k : ℕ) :
    Body (Calc.reps U k) (x*(k:O)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,mul_zero];exact .empty
  | succ k ih =>
    rw [reps_next,Nat.cast_succ,mul_add_one]
    exact ih.sum u

def sumRows : Digits → Pat
  | [] => []
  | (X,k)::ds => Above.stack (reps (Above.leaf++X) k) (sumRows ds)

theorem Fits.body (r : Fits B ds x) : Body (sumRows ds) x := by
  induction r with
  | nil => exact .empty
  | cons v _ _ ih => exact ((Body.ofBlock v).reps _).sum ih

theorem lift_reach (u : Body U x) (r : Reaches P (base++V)) :
    ∀ {D : Pat}, P=base++D → Valid P → Isolated D →
      Reaches (base++Above.stack U D) (base++Above.stack U V) := by
  induction r with
  | refl =>
    intro D e _ _
    obtain rfl := List.append_cancel_left e
    exact .refl _
  | tail _ step ih =>
    intro D e v i
    subst_vars
    obtain ⟨j,q⟩ := step
    obtain ⟨Z,rfl,b,t⟩ := lift_call u.valid u.stable v i q
    refine Reaches.trans (q:=base++Above.stack U Z) ?_ (ih rfl (raw_call_valid v q) t)
    rw [stack_eq,stack_eq];exact .call ⟨j,b⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Body.empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Body.ofBlock
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Body.sum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reps_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Body.reps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.body
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lift_reach
