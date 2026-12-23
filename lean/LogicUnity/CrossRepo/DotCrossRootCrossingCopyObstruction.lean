import LogicUnity.CrossRepo.DotCrossRootCrossingCopyGeneralSplice
import LogicUnity.CrossRepo.DotCrossRootLowBridgeRun
import R1Calculator.Ordinal
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open DotCrossRootCrossingCopy DotCrossRootLowCut DotCrossRootJunkWord DotCrossRootWideSum
open scoped Ordinal
private abbrev O := Ordinal.{0}

def H : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 4 5]
def A : Pat := [([0,2,4,6,7],2)]
def P : Pat := H++[([4,5,6,7],1)]
def Q : Pat := insertAt H A [([4,5,6,7],1)]
def Pnext : Pat := H++[nodeRow 5 6]
def X : Pat := H++A++[nodeRow 5 7]
def S0 : Pat := [([0,2,5,8,9],2)]
def S1 : Pat := [([0,2,4,5,8,9],3),([0,2,4,5,8,9,10],3)]
def Qnext : Pat := X++S1

theorem vP : Valid P := valid_iff_syntax.mpr (by decide)
theorem vQ : Valid Q := valid_iff_syntax.mpr (by decide)
theorem sP : Stable P := stable_of_local (by decide)
theorem sQ : Stable Q := stable_of_local (by decide)
theorem anchoredA : Anchored H A := by
  intro s m x hx lo
  obtain rfl := List.mem_singleton.mp m
  simp [H,A,anchor,base,nodeRow] at hx lo ⊢
  omega
theorem P_move : M P=some Pnext := by decide
theorem Q_copy : copied Q=some (X++S0) := by decide
theorem Q_move : M Q=some Qnext := by decide
theorem S0_anchored : Anchored X S0 := by
  intro s m x hx lo
  obtain rfl := List.mem_singleton.mp m
  simp [X,H,A,anchor,base,nodeRow] at hx lo ⊢
  omega
theorem shadow_anchor_fails : ¬Anchored X S1 := by
  intro h
  have x : 4∈(anchor X).1 := h ([0,2,4,5,8,9],3) (by decide) 4 (by decide) (by decide)
  exact (by decide : 4∉(anchor X).1) x

/-- The obvious repair: allow a pin to be one predecessor below
a genuine anchor pin. This suffices for the newly completed shadow
in this example, but it is not rank monotone. -/
def NearAnchored (H A : Pat) : Prop :=
  ∀ s∈A,∀ x∈s.1,x < H.length+1  → 
    x∈(anchor H).1 ∨ ∃ y∈(anchor H).1,predecessor H y=x

theorem S1_near : NearAnchored X S1 := by
  intro s m x hx lo
  have e : s=([0,2,4,5,8,9],3)∨s=([0,2,4,5,8,9,10],3) := by simpa [S1] using m
  have lx : x < 8 := by change x < 8 at lo;exact lo
  have mm : x=0∨x=2∨x=4∨x=5 := by rcases e with rfl|rfl <;> simp at hx <;> omega
  rcases mm with rfl|rfl|rfl|rfl
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr ⟨5,by decide,by decide⟩
  · exact .inl (by decide)

def L : Pat := Pnext++[nodeRow 0 7,([3,5,6,7,8,9],2)]
def Mid : Pat := insertAt H A ([nodeRow 5 6,nodeRow 0 7,([3,5,6,7,8,9],2)])
def R : Pat := insertAt X S1 [nodeRow 0 8,([3,5,7,8,9,10],2)]
def Lout : Pat := Pnext++[nodeRow 0 7,nodeRow 7 8]
def Rdrop : Pat := Qnext++[nodeRow 0 10]

theorem actual_insertion_chain :
    L=H++[nodeRow 5 6,nodeRow 0 7,([3,5,6,7,8,9],2)] ∧
      Mid=X++[nodeRow 0 8,([3,5,7,8,9,10],2)] ∧
      R=Qnext++[nodeRow 0 10,([3,5,7,10,11,12],2)] := by decide

theorem L_case : Raw.case L=.M := by decide
theorem R_case : Raw.case R=.del := by decide
theorem L_move : M L=some Lout := by decide
theorem R_drop : R.dropLast=Rdrop := by decide
theorem L_stable : Stable L := stable_of_local (by decide)
theorem R_stable : Stable R := stable_of_local (by decide)

def oneNote := NONote.ofNat 1
def omegaNote : NONote := pow oneNote
def omegaOmegaNote : NONote := pow omegaNote
def leftNote := omegaOmegaNote+omegaNote
def rightNote := omegaOmegaNote+oneNote

theorem L_actual_rank : HasRankRaw L leftNote.repr := by
  have v : Valid Lout := valid_iff_syntax.mpr (by decide)
  have c : Clear Lout := (noMOK_iff _ v).mp (by decide)
  have h := rawNote_exact v c
  rw [show rawNote Lout=leftNote by decide] at h
  exact .trans L_case L_move h

theorem R_actual_rank : HasRankRaw R rightNote.repr := by
  have v : Valid Rdrop := valid_iff_syntax.mpr (by decide)
  have c : Clear Rdrop := (noMOK_iff _ v).mp (by decide)
  have h := rawNote_exact v c
  rw [show rawNote Rdrop=rightNote by decide] at h
  exact .del R_case (R_drop.symm ▸ h)

theorem strict_rank_decrease : rightNote.repr < leftNote.repr := by
  have c := NONote.cmp_compares rightNote leftNote
  rw [show NONote.cmp rightNote leftNote=.lt by decide] at c
  exact c

theorem left_repr : leftNote.repr=(ω:Ordinal.{0})^ω+ω := by
  have e : oneNote.repr=(1:Ordinal.{0}) := by change (ONote.ofNat 1).repr=1; simp
  have f : omegaNote.repr=(ω:Ordinal.{0}) := by rw [omegaNote,repr_pow,e,opow_one]
  rw [leftNote,NONote.repr_add,omegaOmegaNote,repr_pow,f]

theorem right_repr : rightNote.repr=(ω:Ordinal.{0})^ω+1 := by
  have e : oneNote.repr=(1:Ordinal.{0}) := by change (ONote.ofNat 1).repr=1; simp
  have f : omegaNote.repr=(ω:Ordinal.{0}) := by rw [omegaNote,repr_pow,e,opow_one]
  rw [rightNote,NONote.repr_add,omegaOmegaNote,repr_pow,f,e]

theorem left_endpoint : R1Calculator.endpoint leftNote.val=(leftNote+oneNote).val := by decide
theorem left_interval : R1Calculator.intervalCheck leftNote (leftNote+oneNote)=true := by decide
theorem left_outside : R1Calculator.intervalCheck leftNote (leftNote+oneNote+oneNote)=false := by decide
theorem right_endpoint : R1Calculator.endpoint rightNote.val=rightNote.val := by decide
theorem right_outside : R1Calculator.intervalCheck rightNote (rightNote+oneNote)=false := by decide

#print axioms anchoredA
#print axioms S0_anchored
#print axioms shadow_anchor_fails
#print axioms S1_near
#print axioms actual_insertion_chain
#print axioms L_actual_rank
#print axioms R_actual_rank
#print axioms strict_rank_decrease
#print axioms left_repr
#print axioms right_repr
#print axioms left_endpoint
#print axioms left_outside
#print axioms right_endpoint
#print axioms right_outside
end LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction
