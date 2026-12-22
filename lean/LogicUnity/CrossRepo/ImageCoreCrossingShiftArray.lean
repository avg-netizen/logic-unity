import LogicUnity.CrossRepo.ImageCoreCrossingShiftRows

/-!
# One uniform row gives arbitrarily long ordered arrays inside the stage
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open Filter
variable {U V : Ultrafilter (Ω → Ω)}

/-- Every diagonal column is a full signed copy. For each pair i < j
the lower part of column i followed by the upper part of column j
is still ordered, but has exactly the opposite sign on the same row. -/
def RowArrays (a b c : Ω) (F : Finset Ω) (xs : List Ω) (l : ℕ) (up : Bool) : Prop :=
  ∀ t < S, ∀ n : ℕ, ∃ W : ℕ → Ω → Ω,
    (∀ i < n, InternalDiagram reg a b c t F (W i)) ∧
    ∀ i j, i < j → j < n →
      LowerShift up b c F (W i) (W j) ∧ OrderedSplice c F (W i) (W j) ∧
        Changed c xs l (W i) (W j)

theorem BlockSplit.row_arrays (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (e : composeCopies U U = U) (s : LastCut a S) (w : DeniedStep reg a b F) :
    ∃ up : Bool, ∃ xs l, (if up then c = stepUp reg b else a < b ∧ ∀ z, ¬z ⋖ b) ∧
      SplitRow F b c xs l ∧ RowArrays reg a b c F xs l up := by
  obtain ⟨up,j,i⟩ := u.direction reg v s (w.2.1 b w.1) F
  obtain ⟨xs,l,m,h⟩ := u.uniform reg v w
  have k : ∀ᶠ f in U.toFilter, OrderedSplice c F id f :=
    (u.event_high reg F).mono fun _ r _ _ p _ y q => p.trans_le (r _ y q)
  refine ⟨_,_,_,j,m,fun t z n => array_of_idempotent e
    (fun f g => LowerShift up b c F f g ∧ OrderedSplice c F f g ∧ Changed c xs l f g)
    (i.and (k.and h)) ?_ n _ (u.internal_diagrams reg v s w z)⟩
  rintro _ _ ⟨p,q,r⟩
  exact (v.keep_lower reg p).and ((v.keep_order reg q).and (v.change_after reg r))

/-- At any failed parameter extension, the same row works at every size and above every external cutoff. -/
theorem LastCut.step_arrays (s : LastCut a S) (ab : a ≤ b) (low : b < S)
    (w : Covers b S) (n : ¬Covers (stepUp reg b) S) :
    ∃ F c, ∃ up : Bool, ∃ xs l, DeniedStep reg a b F ∧ b < c ∧ c < S ∧
      (if up then c = stepUp reg b else a < b ∧ ∀ z, ¬z ⋖ b) ∧
      SplitRow F b c xs l ∧ RowArrays reg a b c F xs l up := by
  obtain ⟨F,h⟩ := (s.denied_iff reg ab).mp n
  obtain ⟨U,v⟩ := minimalSigned_iff.mp w
  obtain ⟨c,k⟩ := v.block reg low n
  obtain ⟨u,xs,l,d,i,j⟩ := k.row_arrays reg v.free.1 v.idem s h
  exact ⟨_,_,_,_,_,h,k.lt,k.internal,d,i,j⟩

theorem LastCut.root_arrays (s : LastCut a S) (n : ¬Covers (stepUp reg a) S) :
    ∃ F xs l, DeniedStep reg a a F ∧ SplitRow F a (stepUp reg a) xs l ∧
      a ∈ xs ∧ RowArrays reg a a (stepUp reg a) F xs l true := by
  obtain ⟨F,c,u,xs,l,h,_,_,e,t,k⟩ := s.step_arrays reg le_rfl s.lt (s.covers reg) n
  cases u
  · exact (lt_irrefl a e.1).elim
  have eq : c = stepUp reg a := e
  subst c
  obtain ⟨z,i,g,r⟩ := t.low
  have y := g.eq_of_not_lt (fun m => (cov_step reg a).2 m r)
  exact ⟨F,xs,l,h,t,y.symm ▸ i,k⟩

theorem SplitRow.ordered (r : SplitRow F b c xs l) (m : OrderedSplice c F f g)
    (k : Copy b F f) (t : Copy b F g) : (xs.map (spliceAt c f g)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact r.strict.imp_of_mem fun {x y} i j h => by
    unfold spliceAt
    split <;> split
    · exact k.1 _ (r.mem _ i) _ (r.mem _ j) h
    · next a d => exact m _ (r.mem _ i) a _ (r.mem _ j) (le_of_not_gt d)
    · next a d => exact (a (h.trans d)).elim
    exact t.1 _ (r.mem _ i) _ (r.mem _ j) h

#print axioms BlockSplit.row_arrays
#print axioms LastCut.step_arrays
#print axioms LastCut.root_arrays
#print axioms SplitRow.ordered

end LogicUnity.CrossRepo.ImageCoreCofinalLift
