import LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral
import LogicUnity.CrossRepo.RawStableCopy
import LogicUnity.CrossRepo.RawValidExpansion
import LogicUnity.CrossRepo.BOPathProductRows

namespace LogicUnity.CrossRepo.DotRankWidthCompressionRegisters
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open LogicUnity.Lanes.AstraA2
open BOPath.Above.Product
open DotRankWidthCompressionExternal
open DotRankWidthCompressionExternalGeneral

def wideRow (k : ℕ) : Row×ℕ := (List.range' 3 (2*k+2),k)
def regs (k : ℕ) : Row := List.range' 3 k
def imageRegs (k : ℕ) : Row := List.range' (k+3) k

private theorem getD_range {a n i : ℕ} (H : i<n) :
    (List.range' a n).getD i 0 = a+i := by
  rw [List.getD_eq_getElem _ _ (by simpa using H)]
  simp

theorem wide_at {k : ℕ} (H : 2≤k) : RowAt (2*k+3) (wideRow k) := by
  refine ⟨List.pairwise_lt_range',by simp [wideRow];omega,?_,?_,?_⟩
  · change fromEnd (List.range' 3 (2*k+2)) 2=_
    unfold fromEnd
    rw [List.length_range',getD_range (by omega)]
    omega
  · change fromEnd (List.range' 3 (2*k+2)) 1=_
    unfold fromEnd
    rw [List.length_range',getD_range (by omega)]
    omega
  · simp [wideRow,StepAllowed]
    omega

theorem wide_cuts {k : ℕ} (H : 2≤k) :
    cutLo (wideRow k)=k+3 ∧ cutHi (wideRow k)=k+4 := by
  constructor <;> simp only [cutLo,cutHi,wideRow,fromEnd,List.length_range'] <;> rw [getD_range (by omega)] <;> omega

theorem wide_entry {k x : ℕ} (H : 2≤k) (L : 3≤x) (U : x≤k+4) :
    apEntry (wideRow k).1 k x = some (x+k) := by
  have C := wide_cuts H
  have V := wide_at H
  have LO : fromEnd (wideRow k).1 (k+2)=k+3 := C.1
  have HI : fromEnd (wideRow k).1 (k+1)=k+4 := C.2
  have OW : fromEnd (wideRow k).1 2=2*k+3 := V.own
  have HD : (wideRow k).1.headD 0=3 := by
    unfold wideRow
    rw [head_getD,getD_range (by omega)]
  unfold apEntry
  rw [LO,HI,OW,HD,if_neg (by omega),if_neg (by omega)]
  by_cases B : x<k+3
  · rw [if_pos B]
    have I : x-3 < (wideRow k).1.length := by simp [wideRow];omega
    have X : (wideRow k).1[x-3]=x := by
      change (List.range' 3 (2*k+2))[x-3]=x
      simp
      omega
    have M : x∈(wideRow k).1 := X ▸ List.getElem_mem I
    rw [if_pos M,←X,V.increasing.nodup.idxOf_getElem]
    change some ((List.range' 3 (2*k+2)).getD (x-3+k) 0) = some ((List.range' 3 (2*k+2))[x-3]+k)
    rw [getD_range (by omega)]
    simp [Nat.add_assoc]
  · rw [if_neg B]
    congr 1
    omega

private theorem map_range {f : ℕ → Option ℕ} {a n d : ℕ}
    (H : ∀ x∈List.range' a n, f x=some (x+d)) :
    optMap f (List.range' a n) = some (List.range' (a+d) n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n IH =>
    rw [List.range'_succ,List.range'_succ,optMap,H a (by simp [List.range'_succ])]
    rw [IH (a:=a+1) (fun x X=>H x (by rw [List.range'_succ];exact List.mem_cons_of_mem _ X))]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem move_regs {k : ℕ} (H : 2≤k) :
    optMap (apEntry (wideRow k).1 k) (regs k) = some (imageRegs k) := by
  unfold regs imageRegs
  rw [show k+3=3+k by omega]
  apply map_range
  intro x M
  obtain ⟨i,I,rfl⟩ := List.mem_range'.mp M
  exact wide_entry H (by omega) (by omega)

theorem move_source {k : ℕ} (H : 2≤k) :
    optMap (apEntry (wideRow k).1 k) (List.range' 3 (k+2)) =
      some (List.range' (k+3) (k+2)) := by
  rw [show k+3=3+k by omega]
  apply map_range
  intro x M
  obtain ⟨i,I,rfl⟩ := List.mem_range'.mp M
  exact wide_entry H (by omega) (by omega)

/-- Every fixed width has a larger ordered row whose simultaneous
external map cannot be serialized at that width while all selected
names stay external. This does not cover promotions into the span. -/
theorem no_fixed_external {k n : ℕ} (H : 2≤k) (N : 4≤n) (B : n/2≤k) :
    ¬ ExternalPath n (regs k) (imageRegs k) := by
  intro S
  have Z := DotRankWidthCompressionExternalGeneral.arbitrary_stages S N
    (show Increasing (regs k) from List.pairwise_lt_range') (by simpa [regs] using B)
  unfold regs imageRegs at Z
  rw [head_getD,head_getD,getD_range (by omega),getD_range (by omega)] at Z
  omega

#print axioms wide_entry
#print axioms move_regs
#print axioms move_source
#print axioms no_fixed_external
end LogicUnity.CrossRepo.DotRankWidthCompressionRegisters
