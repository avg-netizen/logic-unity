import LogicUnity.CrossRepo.ImageCoreCrossingLifetime

/-!
# A missing internal endpoint, already excluded at the chosen cut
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

include reg

theorem ReplyLimit.raise_cut (u : ReplyLimit d p xs l x q f b) (c : Cut r)
    (w : q ≤ r) (k : r < d) : ReplyLimit d p xs l x r f b := by
  refine ⟨⟨u.toSingleEscape,c,u.above.trans_le w,k,
    fun y h => u.reply y (w.trans h),fun y h => u.minimal y (w.trans h)⟩,
    u.cap.trans w,fun _ h => u.upper _ (w.trans h),?_⟩
  intro a ab
  obtain ⟨y,_,ry,yd,h⟩ := u.tail reg ab k
  exact ⟨y,ry.le,yd,h.le⟩

/-- After going to a later interior cut, the least-reply limit
is strictly below the cut. It is a lower answer, but its completed
row fails even at the first roof under consideration. -/
theorem ReplyLimit.missing (u : ReplyLimit d p xs l x q f b) (k : t < d) :
    ∃ r, q < r ∧ t < r ∧ b < r ∧ ReplyLimit d p xs l x r f b ∧
      Answer (BelowR Fact r) (xs ++ [r]) l [x] [b] ∧
      ∀ y, r ≤ y → y < d → ¬Fact (extendPair xs l x b ++ [y]) (l+1) := by
  obtain ⟨z,zd,h⟩ := u.gone b
  obtain ⟨r,j,l,_,c⟩ := escape_losses reg u.escape u.cut u.above u.room _
    (max_lt (max_lt u.room k) zd)
  obtain ⟨m,i⟩ := max_lt_iff.mp j
  obtain ⟨qr,tr⟩ := max_lt_iff.mp m
  have br := u.cap.trans_lt qr
  exact ⟨r,qr,tr,br,u.raise_cut reg c qr.le l,u.answer reg br,
    fun y ry yd v => h _ (i.trans_le ry) yd ⟨u.answer reg (br.trans_le ry),v⟩⟩

theorem ReplyLimit.record (u : ReplyLimit d p xs l x q f b)
    (iy : q ≤ y) (yd : y < d) (iz : q ≤ z) (zd : z < d) :
    Fact (extendPair xs l x (f y) ++ [z]) (l+1) ↔ f z ≤ f y := by
  rcases le_total z y with t | t
  · exact iff_of_true (u.descend reg u.cut u.above iz t (u.reply _ iy yd)).2
      (u.increases reg iz t yd)
  exact not_iff_not.mp ((u.erase_iff reg iy yd t zd).symm.trans not_le.symm)

theorem ReplyLimit.visit (u : ReplyLimit d p xs l x q f b) (k : t < d) (ab : a < b) :
    ∃ y, TestLoss reg q d y ∧ t < y ∧ a < f y := by
  obtain ⟨z,i,m,n,h⟩ := u.tail reg ab k
  obtain ⟨y,l,w,r,c⟩ := escape_losses reg u.escape u.cut u.above u.room _ n
  exact ⟨y,⟨i.trans_lt l,w,r,c⟩,m.trans l,h.trans_le (u.increases reg i l.le w)⟩

/-- Any competitor at q loses on a later test to a record
strictly beyond any prescribed lower threshold. -/
theorem ReplyLimit.overtake (u : ReplyLimit d p xs l x q f b) (k : t < d) (ab : a < b)
    (j : Reply q xs l [x] [c]) :
    ∃ y, TestLoss reg q d y ∧ t < y ∧ a < f y ∧ Outlasts reg q d xs l x (f y) c := by
  obtain ⟨z,m,h⟩ := u.gone c
  obtain ⟨y,l,e,g⟩ := u.visit reg (max_lt k m) ab
  obtain ⟨ty,zy⟩ := max_lt_iff.mp e
  exact ⟨y,l,ty,g,(u.interior reg u.cut u.above u.room).lifetime reg j
    (u.descend reg u.cut u.above le_rfl l.1.le (u.reply _ l.1.le l.2.1)) |>.mpr
      ⟨y,l,u.reply _ l.1.le l.2.1,h _ zy l.2.1⟩⟩

#print axioms ReplyLimit.raise_cut
#print axioms ReplyLimit.missing
#print axioms ReplyLimit.record
#print axioms ReplyLimit.visit
#print axioms ReplyLimit.overtake

end LogicUnity.CrossRepo.ImageCoreCofinalLift
