import LogicUnity.CrossRepo.LineagesCache

/-!
# An explicit closed bound for subinterval and suffix codes
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}
variable {N : ℕ} {α : Type} [Primcodable α]
set_option maxHeartbeats 1500000

theorem pair_mono {a b c d : ℕ} (x : a ≤ b) (y : c ≤ d) : Nat.pair a c ≤ Nat.pair b d := by
  have m : Monotone (fun z => Nat.pair z c) := (show StrictMono (fun z => Nat.pair z c)
    from fun _ _ v => Nat.pair_lt_pair_left c v).monotone
  have n : Monotone (Nat.pair b) := (show StrictMono (Nat.pair b)
    from fun _ _ v => Nat.pair_lt_pair_right b v).monotone
  exact (m x).trans (n y)

def radius (N : ℕ) := Nat.pair N (2^(Nat.pair 3 (Nat.pair N N)+1))

theorem radius_pr : Primrec radius := by
  have h : Primrec (fun N : ℕ => Nat.pair 3 (Nat.pair N N)+1) :=
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp Primrec.id Primrec.id))
  exact Primrec₂.natPair.comp Primrec.id (primrec_twoPow.comp h)

def Small (N c : ℕ) := size c ≤ N ∧ c ≤ radius N

theorem small_of_le (l : c ≤ N) : Small N c :=
  ⟨(Nat.unpair_left_le c).trans l,l.trans (Nat.left_le_pair _ _)⟩

theorem small_interval (c s : ℕ) (v : m ≤ N) : Small N (intervalCode 3 c s m) := by
  refine ⟨(intervalCode_size ..).trans_le v,?_⟩
  unfold intervalCode encodeMatrix radius
  apply pair_mono v
  let L := matrixBits 3 m (fun p i j => rawRowBit c p (s+i) (s+j))
  let t := Nat.pair 3 (Nat.pair N N)+1
  have l (i : ℕ) (u : i ∈ L) : i < t := by
    simp only [L,matrixBits,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter] at u
    obtain ⟨k,a,y,b,j,⟨q,_⟩,rfl⟩ := u
    exact Nat.lt_succ_of_le (pair_mono a (pair_mono (b.le.trans v) (q.le.trans v)))
  have e : bitList L = prefixBitPack L t := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [prefixBitPack_bit,bitList_testBit]
    exact ⟨fun h => ⟨l _ h,h⟩,And.right⟩
  exact e.trans_le (prefixBitPack_lt _ _).le

theorem Small.suffix (p : Small N c) (s : ℕ) : Small N (suffixCode 3 c s) :=
  small_interval c s ((Nat.sub_le _ _).trans p.1)

def SmallPair (N y : ℕ) := Small N y.unpair.1 ∧ Small N y.unpair.2

theorem small_pair (x : ℕ) : SmallPair x x :=
  ⟨small_of_le (Nat.unpair_left_le _),small_of_le (Nat.unpair_right_le _)⟩

theorem pair_bound (N x : ℕ) (u : SmallPair N x) :
    x ≤ Nat.pair (radius N) (radius N) :=
  (Nat.pair_unpair x).symm.trans_le (pair_mono u.1.2 u.2.2)

#print axioms radius_pr
#print axioms small_interval
#print axioms Small.suffix
#print axioms pair_bound

end
end LogicUnity.CrossRepo.Lineages
