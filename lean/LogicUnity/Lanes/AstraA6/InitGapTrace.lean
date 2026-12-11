import LogicUnity.Lanes.AstraA6.InitChildCompletion
import LogicUnity.Lanes.AstraA6.GapCopy

/-! The literal post-completion chart. Local constraints are decided
on one finite table and then transported uniformly over every stem width. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 BlockAmplification

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def initGapBand (k : ℕ) : Pat := fixedStemRows [64,65,66,67,68,69] 4 70 k

def initGapTail : Pat := ((initChildAfterCompletion 0).drop 69).dropLast

def initGapTerminals : List (Row × ℕ) := [
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134], 66),
  ([124, 125, 126, 127, 128, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 130, 131, 132, 133, 134], 61),
  ([118, 119, 120, 121, 122, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 130, 131, 132, 133, 134], 55),
  ([110, 111, 112, 113, 114, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 130, 131, 132, 133, 134], 47),
  ([100, 101, 102, 103, 104, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 130, 131, 132, 133, 134], 37),
  ([88, 89, 90, 91, 92, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 130, 131, 132, 133, 134], 25),
  ([76, 77, 78, 79, 80, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 68, 69, 70, 71, 72, 73, 74, 75, 130, 131, 132, 133, 134], 13),
  ([71, 72, 73, 74, 75, 130, 131, 132, 133, 134], 5),
  ([0, 1, 2, 3, 5, 6, 7, 8, 68, 69, 70, 130, 131, 132, 133, 134], 8),
  ([130, 131, 132, 133, 134], 2),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134], 65),
  ([124, 125, 126, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 132, 133, 134], 59),
  ([118, 119, 120, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 132, 133, 134], 53),
  ([110, 111, 112, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 132, 133, 134], 45),
  ([100, 101, 102, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 132, 133, 134], 35),
  ([88, 89, 90, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 132, 133, 134], 23),
  ([76, 77, 78, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 68, 69, 70, 71, 72, 73, 74, 75, 132, 133, 134], 11),
  ([71, 72, 73, 132, 133, 134], 3),
  ([0, 1, 2, 3, 5, 6, 68, 69, 70, 132, 133, 134], 6),
  ([68, 69, 70, 132, 133, 134], 3)]

def initGapTerm (n : ℕ) : Row × ℕ := initGapTerminals.getD n ([],0)

def initGapState (k n : ℕ) : Pat :=
  GapCopy.frame firstInitPrefix (initGapBand k) (initGapTail++[initGapTerm n])

private theorem initGapBand_local (k : ℕ) :
    LocallyStable (firstInitPrefix++initGapBand k) := by
  induction k with
  | zero => exact (by decide : ∀ r∈firstInitPrefix, suitable r.1=true → Local firstInitPrefix r)
  | succ k ih =>
    intro r hr hs
    rw [initGapBand,fixedStemRows,←initGapBand,←List.append_assoc (as:=firstInitPrefix)] at hr ⊢
    rcases List.mem_append.mp hr with h|h
    · exact local_append (ih r h hs) _
    · have eq := List.mem_singleton.mp h
      rw [eq] at hs
      simp [suitable] at hs

private def gapCert (i : ℕ) : Prop :=
  let P := firstInitPrefix++initGapTail
  let t := initGapTerm i
  let s := initGapTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧
  fromEnd t.1 (t.2+1)=a+1 ∧ firstInitPrefix.length+1≤fromEnd t.1 2 ∧ a+1≠firstInitPrefix.length+1 ∧
  (a<firstInitPrefix.length+1 → ∀ x∈r.1, x<firstInitPrefix.length+1) ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧
  Raw.kind (P++[t])=.M ∧
  (∀ r∈P++[s], suitable r.1=true → Local (P++[s]) r)

private instance (i : ℕ) : Decidable (gapCert i) := by unfold gapCert; infer_instance

private theorem init_gap_cert : ∀ i : Fin 31, gapCert i.val := by decide

theorem init_gap_step (k i : ℕ) (hi : i<31) :
    Raw.case (initGapState k i)=.M ∧ M (initGapState k i)=some (initGapState k (i+1)) := by
  have C := init_gap_cert ⟨i,hi⟩
  unfold gapCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,high,no,low,app,step,old,stable⟩ := C
  have W := GapCopy.move (U:=firstInitPrefix) (D:=initGapBand k) (B:=initGapTail)
    (t:=(initGapTerm i).1) (s:=(initGapTerm (i+1)).1) (l:=(initGapTerm i).2)
    (by decide) len pos up rfl adj high no low app old (initGapBand_local k)
    (by simpa only [LocallyStable,←step,Prod.eta] using stable)
  simpa only [initGapState,←step,Prod.eta] using W

theorem init_gap_moves (k i n : ℕ) (b : i+n≤31) :
    moves n (initGapState k i)=some (initGapState k (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have step := init_gap_step k i (by omega)
    have next := ih (i+1) (by omega)
    have e : i+1+n=i+(n+1) := by omega
    simp only [moves,step.1,if_true,step.2,Option.bind_some,next,e]

theorem init_gap_body_stable (k : ℕ) :
    Stable (GapCopy.frame firstInitPrefix (initGapBand k) initGapTail) :=
  stable_of_local (BlockAmplification.certify_shift_append rfl (initGapBand_local k)
    (by decide : ∀ r∈firstInitPrefix++initGapTail, suitable r.1=true → Local (firstInitPrefix++initGapTail) r))

theorem init_gap_body_length (k : ℕ) :
    (GapCopy.frame firstInitPrefix (initGapBand k) initGapTail).length=132+k := by
  rw [GapCopy.frame_length]
  have H : (firstInitPrefix++initGapTail).length=132 := by decide
  rw [H]
  exact congrArg (132+·) (fixedStemRows_length ..)

theorem init_gap_last_terminal (k : ℕ) :
    (initGapState k 31).getLast?=some ([68,69,70+k,132+k,133+k,134+k],3) := by
  simp [initGapState,GapCopy.frame_append,initGapTerm,initGapTerminals,firstInitPrefix_length,mapRow,sh,initGapBand,fixedStemRows_length]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_gap_moves
