import LogicUnity.CrossRepo.PointerCoverTypeLimited

/-!
# A principal segment on the parser's literal bounded-depth language
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}
variable {xs ys : List QiCode}
open TransfiniteVeblenCodeSem (sec_normal sec_pos diag_normal range_sec_base)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
variable {X Y Z x' y' z z' : K}
variable {f' : NONote}


def low (B : Pat) (n : ℕ) (a : Code B) : Prop :=
  Parse.within B a.val n = true

instance (B : Pat) (n : ℕ) : DecidablePred (low B n) := by
  intro a
  unfold low
  infer_instance

def toQi (g : Jumps T F) (a : Code (T 5)) : QiCode :=
  ⟨emitTape (epsStep 5) (unpack a),standard_emit epsilon_jump (unpack_data g a).1⟩

def depthSegment (g : Jumps T F) (n : ℕ) :
    PrincipalSeg (Subrel before (low (T 5) n)) (before (B := epsStep 5)) where
  toRelEmbedding := {
    toFun := fun a => toQi g a.val
    inj' := fun _ _ e => Subtype.ext ((changeBase g epsilon_jump).injective e)
    map_rel_iff' := fun {a b} => transport_before g epsilon_jump a.val b.val
  }
  top := fence n
  mem_range_iff_rel' b := by
    rw [fence_before,within_depth epsilon_jump]
    constructor
    · rintro ⟨⟨a,p⟩,rfl⟩
      change (unpack (transport g epsilon_jump a)).depth ≤ n
      rw [unpack_transport]
      exact (within_depth g a n).mp p
    intro h
    have v : low (T 5) n (transport epsilon_jump g b) := by
      rw [low,within_depth g,unpack_transport]
      exact h
    refine ⟨⟨_,v⟩,?_⟩
    exact (transport_comp epsilon_jump g epsilon_jump b).trans (transport_refl epsilon_jump b)

theorem low_wellOrder (g : Jumps T F) (n : ℕ) :
    IsWellOrder {a // low (T 5) n a} (Subrel before (low (T 5) n)) := by
  letI := wellOrder g
  infer_instance

theorem type_low (g : Jumps T F) (n : ℕ) :
    @Ordinal.type _ (Subrel before (low (T 5) n)) (low_wellOrder g n) =
      (FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0])^[n+1] 0 := by
  letI := low_wellOrder g n
  rw [← Ordinal.typein_top (depthSegment g n)]
  change idx (fence n) = _
  rw [idx_fence,depthType,quaternary]
  rfl

#print axioms depthSegment
#print axioms low_wellOrder
#print axioms type_low

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
