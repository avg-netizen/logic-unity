import LogicUnity.CrossRepo.RoadCrossRootSmallPower
import LogicUnity.CrossRepo.RankWidthSeed

/-!
# Every exponent below epsilon zero has an available small code

The prefix ending at the rooted row descends to the epsilon tape.
Its finite sequences of stubs have cofinal ranks and complete codes.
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

def smallTower (k : ℕ) := Product.sequence atomRows [stub (slot atomRows)] k

theorem smallTower_step (k : ℕ) : smallTower (k+1) = ready (smallTower k) := by
  unfold smallTower ready
  rw [sequence_step,sequence_slot]
  simp only [BOPath.Above.liftAt,List.map_singleton,
    copy_stub (show 4<slot atomRows by decide)]

theorem smallTower_code (k : ℕ) : ∃ x, FullCode (smallTower k) x := by
  induction k with
  | zero => rw [smallTower,sequence_zero];exact ⟨_,full_atom⟩
  | succ k ih =>
    obtain ⟨x,p⟩ := ih
    rw [smallTower_step]
    exact ⟨_,p.diag (by simp [smallTower,Product.sequence,atomRows])⟩

theorem atom_block : Block atomRows ω := by
  have b := full_atom.block
  rwa [opow_one] at b

theorem tower_in_factor (k : ℕ) : InPlace factorRows (smallTower k) := by
  have u : Upper (BOGainLimit.rooted 6) :=
    ⟨by simp [RawFrozenSuffixCopy.High,BOGainLimit.rooted],by decide⟩
  have m : M (stem++(ready atomRows++[BOGainLimit.rooted 6])) =
      some (stem++Product.advance atomRows) := by decide
  have p : ready atomRows++[BOGainLimit.rooted 6] <+: factorRows :=
    ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩
  refine .pre p (.upper u m ?_)
  exact inplace_close (atom_block.diagonal_rank (by decide)) (by decide) (by decide) k
    (.pre (sequence_mono ((Nat.le_succ k).trans (Nat.lt_two_pow_self (n:=k+1)).le)) (.refl _))

theorem note_small (f : ONote) : f.repr < ε₀ := by
  have e := omega0_opow_epsilon (0:O)
  have a := isPrincipal_add_omega0_opow (ε₀:O)
  have m := isPrincipal_mul_omega0_opow_opow (ε₀:O)
  rw [e] at a
  rw [e,e] at m
  induction f with
  | zero => exact omega0_pos.trans (omega0_lt_epsilon 0)
  | oadd o n t p q =>
    exact a (m (((isNormal_opow one_lt_omega0).strictMono p).trans_eq e)
      ((natCast_lt_omega0 n.val).trans (omega0_lt_epsilon 0))) q

theorem small_available (f : NONote) :
    ∃ c, (smallAt c).2=f ∧ InPlace factorRows (initial (smallAt c).1) := by
  have v : (ω:O)^f.repr < ε₀ :=
    ((isNormal_opow one_lt_omega0).strictMono (note_small f.val)).trans_eq (omega0_opow_epsilon 0)
  rw [←RankWidth.end_omega,←diagonal_end le_rfl] at v
  obtain ⟨k,l⟩ := Ordinal.lt_iSup_iff.mp v
  obtain ⟨x,q⟩ := smallTower_code k
  have b : Block (smallTower k) (diagonalHeight ω k) := stubs atom_block (by decide) k
  rw [hasRankRaw_unique b.rank q.block.rank] at l
  obtain ⟨X,⟨g,s,e⟩,d⟩ := q.cuts ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp l)
  obtain ⟨c,h⟩ := s.atCode
  have eq : g=f := le_antisymm e.le e.ge
  exact ⟨c,by rw [h,eq],by rw [h];exact (tower_in_factor k).trans d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.smallTower_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.smallTower_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.atom_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tower_in_factor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.note_small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.small_available
