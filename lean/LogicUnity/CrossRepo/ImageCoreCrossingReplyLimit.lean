import LogicUnity.CrossRepo.ImageCoreCrossingReplyChange

/-!
# The limit of least replies still answers the lower part of the request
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

structure ReplyLimit (d p : Ω) (xs : List Ω) (l : ℕ) (x q : Ω) (f : Ω → Ω) (b : Ω) : Prop
    extends LeastReplies d p xs l x q f where
  cap : b ≤ q
  upper : ∀ y, q ≤ y → y < d → f y < b
  least : ∀ a < b, ∃ y, q ≤ y ∧ y < d ∧ a ≤ f y

theorem LeastReplies.endpoint (s : LeastReplies d p xs l x q f) :
    ∃ b, ReplyLimit d p xs l x q f b := by
  let V := {b | ∀ y, q ≤ y → y < d → f y < b}
  have i : q ∈ V := fun _ u v => s.below u v
  let b := wellFounded_lt.min V ⟨_,i⟩
  have t : b ∈ V := wellFounded_lt.min_mem _ _
  refine ⟨b,s,wellFounded_lt.min_le i,t,?_⟩
  intro a l
  by_contra! h
  exact wellFounded_lt.not_lt_min V (show a ∈ V from h) l

namespace ReplyLimit
variable (r₀ : ReplyLimit d p xs l x q f b)
include r₀

theorem floor (a) (j : a ∈ xs) : a < b :=
  (((answer_one_iff r₀.toSingleEscape.len).mp
    (r₀.reply q le_rfl r₀.room).1).1 _ j).trans (r₀.upper _ le_rfl r₀.room)

include reg in
theorem tail (v : a < b) (zd : z < d) :
    ∃ y, q ≤ y ∧ z < y ∧ y < d ∧ a < f y := by
  obtain ⟨y,m,i,h⟩ := r₀.least _ v
  obtain ⟨w,t,k,_⟩ := r₀.often.above (max_lt i zd)
  obtain ⟨yw,zw⟩ := max_lt_iff.mp k
  obtain ⟨u,j,l,e⟩ := r₀.rises reg (m.trans yw.le) t
  exact ⟨_,m.trans (yw.trans j).le,zw.trans j,l,
    (h.trans (r₀.increases reg m yw.le t)).trans_lt e⟩

include reg in
theorem limit (a) : ¬a ⋖ b := by
  intro h
  obtain ⟨_,i,_,l,m⟩ := r₀.tail reg h.1 r₀.room
  exact h.2 m (r₀.upper _ i l)

include reg in
theorem recurring :
    Recurs b (xs.take l ++ [x] ++ xs.drop l) (l+1) := by
  intro F v
  let G := insert p F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have s : G.max' n < b := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt (r₀.floor _ (List.mem_of_head? r₀.head))) (v _)
  obtain ⟨y,i,_,u,j⟩ := r₀.tail reg s r₀.room
  exact ⟨f y,r₀.upper _ i u,fun _ m => (G.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt j,
    ((answer_one_iff r₀.toSingleEscape.len).mp (r₀.reply _ i u).1).2.2⟩

include reg in
theorem answer (bz : b < z) : Answer (BelowR Fact z) (xs ++ [z]) l [x] [b] := by
  have k := r₀.toSingleEscape.len
  refine (answer_one_iff k).mpr ⟨r₀.floor,?_,?_⟩
  · exact bz
  exact (r₀.recurring reg).nonsuitable (fun h => by
    have len := extendPair_len (a:=x) (b:=b) k
    change (xs.take l ++ [x] ++ xs.drop l ++ [b]).length = _ at len
    have e := h.1
    omega)

end ReplyLimit

#print axioms LeastReplies.endpoint
#print axioms ReplyLimit.tail
#print axioms ReplyLimit.limit
#print axioms ReplyLimit.recurring
#print axioms ReplyLimit.answer

end LogicUnity.CrossRepo.ImageCoreCofinalLift
