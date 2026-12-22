import LogicUnity.CrossRepo.PointerCoverLocal

/-!
# First common fixed point above BO for the finite large diagonals
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)
variable {S : ℕ → Pat}

def stage (F : K → K) (n : ℕ) := largeOn^[n] F
def lifted (T : ℕ → Pat) (n : ℕ) := largeRows^[n] T
def height (F : K → K) := ⨆ n, ceilingAt (stage F n)

theorem stage_succ (F : K → K) (n : ℕ) : stage F (n+1) = largeOn (stage F n) :=
  Function.iterate_succ_apply' _ _ _

theorem support (g : Jumps T F) (n : ℕ) : Jumps (lifted T n) (stage F n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [stage_succ,show lifted T (n+1) = largeRows (lifted T n) from Function.iterate_succ_apply' _ _ _]
    exact ih.large

theorem stage_mono (g : Jumps T F) : Monotone (stage F) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stage_succ]
  exact large_above (support g n)

theorem ceiling_strict (g : Jumps T F) :
    StrictMono (fun n => ceilingAt (stage F n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [stage_succ]
  have j := (support g n).large
  have e := ((large_mem j.normal j.eps).mp (ceiling_spec j).1.2).1
  have t := (ceiling_spec j).1.1
  have l : coreBound+1 < ceilingAt (largeOn (stage F n)) := by
    have p := isPrincipal_add_omega0_opow (ceilingAt (largeOn (stage F n)))
    rw [ceiling_eps j] at p
    exact p t (ceiling_high j)
  have a := (offset_spec j.normal coreBound).2
    (show coreBound < largeOn (stage F n) (coreBound+1) from
      (lt_add_one _).trans_le j.normal.strictMono.le_apply)
  exact (offset_next j.normal coreBound).symm.trans_lt
    ((j.normal.strictMono (a.trans_lt l)).trans_eq e)

theorem under_height (g : Jumps T F) (n : ℕ) : ceilingAt (stage F n) < height F :=
  (ceiling_strict g (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)

theorem height_fixes (g : Jumps T F) (n : ℕ) : stage F n (height F) = height F := by
  have v := (support g n).normal
  refine le_antisymm ?_ v.strictMono.le_apply
  rw [height,v.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro i
  let m := max i n
  have h := support g m
  have q := ((large_mem h.normal h.eps).mp (ceiling_spec h).1.2).1
  exact (v.monotone ((ceiling_strict g).monotone (show i ≤ m from le_max_left ..))).trans
    (((stage_mono g (show n ≤ m from le_max_right ..) _).trans_eq q).trans (Ordinal.le_iSup _ _))

theorem height_least (g : Jumps T F) :
    IsLeast {z | coreBound < z ∧ ∀ n, stage F n z = z} (height F) := by
  refine ⟨⟨(ceiling_spec g).1.1.trans (under_height g 0),height_fixes g⟩,?_⟩
  intro z hz
  apply Ordinal.iSup_le
  intro n
  exact (ceiling_spec (support g n)).2 ⟨hz.1,z,by rw [←stage_succ,hz.2]⟩

theorem height_mem (g : Jumps T F) (n : ℕ) :
    height F ∈ Set.range (largeOn (stage F n)) :=
  ⟨height F,by rw [←stage_succ,height_fixes g]⟩

#print axioms support
#print axioms ceiling_strict
#print axioms height_least
#print axioms height_mem

end
end LogicUnity.CrossRepo.PointerCover.Stack
