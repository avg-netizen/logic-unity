import LogicUnity.CrossRepo.ImageCoreCrossingThreadRoof
import LogicUnity.CrossRepo.ImageCoreCrossingReplyReturn
import LogicUnity.CrossRepo.ImageCoreCrossingReplyLoss

/-!
# Testing completion on the cuts of positive unit loss alone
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

/-- An interior test, using only the roofs at cuts of unit loss
strictly between q and d. No signs at d occur. -/
def TestLoss (q d y : Ω) : Prop :=
  q < y ∧ y < d ∧ UnitLoss reg q y ∧ Cut y

structure InteriorRequest (d p : Ω) (xs : List Ω) (l : ℕ) (x q : Ω) : Prop where
  cut : Cut q
  above : p < q
  room : q < d
  head : xs.head? = some p
  size : xs.length = 2*l
  wide : 2 ≤ l
  asks : ReqAt (xs ++ [q]) l [x]
  cofinal : LossCuts reg q d
  rows : ∀ y, TestLoss reg q d y → Fact (xs ++ [y]) l

theorem recurs_on_losses (h : LossCuts reg q d) (room : q < d)
    (rows : ∀ y, TestLoss reg q d y → Fact (xs ++ [y]) l) : Recurs d xs l := by
  intro F k
  have n : (insert q F).Nonempty := Finset.insert_nonempty ..
  have lo : (insert q F).max' n < d :=
    (Finset.mem_insert.mp ((insert q F).max'_mem n)).elim (fun e => e.trans_lt room) (k _)
  obtain ⟨y,i,m,a,c⟩ := h _ lo
  exact ⟨y,m,fun _ j => ((insert q F).le_max' _ (Finset.mem_insert_of_mem j)).trans_lt i,
    rows y ⟨((insert q F).le_max' _ (Finset.mem_insert_self ..)).trans_lt i,m,a,c⟩⟩

theorem cut_shortens_row (c : Cut q) (hd : xs.head? = some p) (a : p < q)
    (n : l+1 ≤ xs.length) (t : Fact (xs ++ [y]) l) : ∀ z ∈ xs, z < q := by
  have k := c t (by simp;omega) ⟨_,List.mem_append_left _ (List.mem_of_head? hd),a⟩
  rwa [List.dropLast_concat] at k

theorem SingleEscape.interior (v : SingleEscape d p xs l x) (c : Cut q) (a : p < q)
    (k : q < d) : InteriorRequest reg d p xs l x q := by
  have w := v.suitable.2
  have n := v.len
  obtain ⟨_,_,t⟩ := v.often.first
  have lo := cut_shortens_row c v.head a (by omega) t
  refine ⟨c,a,k,v.head,n,w,req_change n (by omega) lo v.asks,
    escape_losses reg v.escape c a k,?_⟩
  intro y j
  obtain ⟨_,_,u,h⟩ := v.often.above j.2.1
  exact c.descend reg j.1.le u.le lo h

namespace InteriorRequest
variable (v₀ : InteriorRequest reg d p xs l x q)
include v₀

theorem often : Recurs d xs l :=
  recurs_on_losses reg v₀.cofinal v₀.room v₀.rows

theorem low : ∀ z ∈ xs, z < q := by
  obtain ⟨_,_,k⟩ := v₀.often reg |>.first
  have := v₀.size
  have := v₀.wide
  exact cut_shortens_row v₀.cut v₀.head v₀.above (by omega) k

theorem parent (qy : q ≤ y) (yd : y < d) : Fact (xs ++ [y]) l := by
  obtain ⟨_,_,t,h⟩ := v₀.often reg |>.above yd
  exact Cut.descend reg v₀.cut qy t.le (v₀.low reg) h

theorem exists_reply (qy : q ≤ y) (yd : y < d) : ∃ b, Reply y xs l [x] [b] := by
  have n := v₀.size
  have w := v₀.wide
  have r := req_change n (by omega) (fun z j => (v₀.low reg z j).trans_le qy) v₀.asks
  obtain ⟨ys,t,h⟩ := (fact_unfold (c:=y) (by simp) (v₀.parent reg qy yd)).2
    ⟨by simp [n],w⟩ [x] r
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 from t.1)
  rw [final_eq n] at h
  exact ⟨_,t,h⟩

theorem answer_low (h : Fact (extendPair xs l x b ++ [y]) (l+1)) :
    ∀ z ∈ extendPair xs l x b, z < q := by
  have w := v₀.wide
  exact cut_shortens_row v₀.cut (expand_head (by omega) v₀.head) v₀.above
    (by rw [extendPair_len v₀.size];omega) h

theorem escape_of_none (h : ∀ b, ¬StableOne d xs l x b) : SingleEscape d p xs l x := by
  have w := v₀.wide
  exact ⟨v₀.head,v₀.often reg,⟨by simp [v₀.size],w⟩,
    req_change v₀.size (by omega) (fun _ i => (v₀.low reg _ i).trans v₀.room) v₀.asks,h⟩

end InteriorRequest

#print axioms recurs_on_losses
#print axioms cut_shortens_row
#print axioms SingleEscape.interior
#print axioms InteriorRequest.often
#print axioms InteriorRequest.low
#print axioms InteriorRequest.parent
#print axioms InteriorRequest.exists_reply
#print axioms InteriorRequest.answer_low
#print axioms InteriorRequest.escape_of_none

end LogicUnity.CrossRepo.ImageCoreCofinalLift
