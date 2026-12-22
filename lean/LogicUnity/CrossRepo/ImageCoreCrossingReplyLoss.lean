import LogicUnity.CrossRepo.ImageCoreCrossingReplyTail

/-!
# Any intervening cut forces a loss limit at the roof of an escape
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

theorem SingleEscape.transport (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (qy : q ≤ y) (yz : y ≤ z) (k : Local q y z) (h : Reply y xs l [x] [b]) :
    Reply z xs l [x] [b] := by
  have u := s.reply_below c pq h
  have n := s.suitable.2
  have hd : (extendPair xs l x b).head? = some p := expand_head (by omega) s.head
  exact ⟨answer_smaller s.len h.1 (fun _ i => (u _ i).trans_le (qy.trans yz)),
    Local.change (qy.trans yz) qy (Local.of_le yz) k (c.safe pq) hd u h.2⟩

include reg in
theorem SingleEscape.boundary (s : SingleEscape d p xs l x) (c : Cut q) (pq : p < q)
    (qy : q ≤ y) (yd : y < d) : ¬ Local q y d := by
  intro k
  obtain ⟨b,h⟩ := s.each reg c pq qy yd
  obtain ⟨w,u,m⟩ := s.gone b
  obtain ⟨z,j,i,_⟩ := s.often.above (max_lt u yd)
  obtain ⟨wz,yz⟩ := max_lt_iff.mp i
  exact m z wz j (s.transport c pq qy yz.le (k.mono le_rfl le_rfl j.le) h)

theorem escape_losses (v : EscapeAt d p) (c : Cut q) (pq : p < q) (qd : q < d) :
    LossCuts reg q d := by
  obtain ⟨_,_,_,s⟩ := escape_iff_single.mp v
  intro y l
  obtain ⟨z,j,i,_⟩ := s.often.above (max_lt qd l)
  have e := max_lt_iff.mp i
  obtain ⟨t,u,k,h⟩ := ImageCoreCrestNextLoss.exists_unitLoss_of_not_local reg
    (s.boundary reg c pq e.1.le j)
  exact ⟨t,e.2.trans_le u,k,h,Cut.unit_after reg c h (e.1.le.trans u)⟩

include reg in
theorem escape_forces_cut_limit (v : EscapeAt d p) (c : Cut q) (pq : p < q) (qd : q < d) :
    CutLimit d :=
  (escape_losses reg v c pq qd).limit reg qd

include reg in
theorem escape_forces_stage (v : EscapeAt d p) (c : Cut q) (pq : p < q) (qd : q < d)
    (cq : (Set.Iio q).Countable) : d ≤ posNext q := by
  by_contra! l
  obtain ⟨r,t,_,h,_⟩ := escape_losses reg v c pq qd _ l
  exact t.not_gt (h.bound reg cq)

include reg in
theorem escape_at_positive (v : EscapeAt d p) (c : Cut q) (pq : p < q) (qd : q < d)
    (cq : (Set.Iio q).Countable) (w : PosCoreI d) : posNext q = d :=
  le_antisymm ((posNext_spec reg cq).2.2.1 _
    (ImageCorePosCollapseAndTruncation.posCovers_mono_left qd.le w))
    (escape_forces_stage reg v c pq qd cq)

include reg in
theorem escape_after_positive (v : EscapeAt d p) (c : Cut q) (qd : q < d)
    (w : PosCoreI q) : q ≤ p := by
  by_contra! h
  obtain ⟨t,i,_,j,_⟩ := escape_losses reg v c h qd _ qd
  exact j ((Local.of_covers w).mono le_rfl i.le le_rfl)

theorem signed_of_posNext_cofinal (v : CutLimit S)
    (h : ∀ p < S, ∃ q, p < q ∧ q < S ∧ posNext q < S) : S = K := by
  apply (v.signed_stage reg).mpr
  intro p w e
  obtain ⟨a,m,i,c⟩ := v {p} (by simpa)
  obtain ⟨q,b,j,t⟩ := h a m
  have cq : (Set.Iio q).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono (fun _ l => l.trans j)
  have ca : (Set.Iio a).Countable := cq.mono (fun _ l => l.trans b)
  exact t.not_ge ((escape_forces_stage reg e c (i _ (by simp)) m ca).trans
    (posNext_mono reg cq b.le))

#print axioms SingleEscape.boundary
#print axioms escape_losses
#print axioms escape_forces_cut_limit
#print axioms escape_forces_stage
#print axioms escape_at_positive
#print axioms escape_after_positive
#print axioms signed_of_posNext_cofinal

end LogicUnity.CrossRepo.ImageCoreCofinalLift
