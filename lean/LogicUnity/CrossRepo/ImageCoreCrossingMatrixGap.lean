import LogicUnity.CrossRepo.ImageCoreCrossingLossMatrix

/-!
# The exact cofinal-cut obstruction and its finite signed witness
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

variable {Y B : ℕ → Ω}

theorem ReplyMatrix.no_best (m : ReplyMatrix reg d p xs l x q b Y B) :
    ∀ a, ¬BestReply reg q d xs l x a := by
  rintro a ⟨w,h⟩
  obtain ⟨n,i⟩ := m.loses a w
  exact h _ (m.test.lower_reply reg (m.levels n).1.le (m.correct n))
    ⟨Y n,m.levels n,(m.correct n).2,i⟩

theorem ReplyMatrix.gap (m : ReplyMatrix reg S p xs l x q b Y B) : S < K :=
  m.test.gap reg (m.no_best reg)

theorem CutLimit.matrix_iff (c : CutLimit S) :
    S < K ↔ ∃ p xs l x, ∀ t < S, ∃ q, t < q ∧
      ∃ b Y B, ReplyMatrix reg S p xs l x q b Y B := by
  constructor
  · intro h
    have k : ¬∀ p < S, ¬EscapeAt S p := fun i => h.ne ((c.signed_stage reg).mpr i)
    push Not at k
    obtain ⟨p,j,i⟩ := k
    obtain ⟨xs,l,x,r⟩ := escape_iff_single.mp i
    obtain ⟨q,s,e,v⟩ := c {p} (by simpa)
    obtain ⟨f,u⟩ := r.least_replies reg v (e p (by simp)) s
    obtain ⟨b,w⟩ := u.endpoint
    refine ⟨p,xs,l,x,fun t low => ?_⟩
    obtain ⟨z,m,h⟩ := w.matrix reg (next_spec reg (Iio_botI_countable reg)).2.2.1 low
    exact ⟨z,m,b,h⟩
  rintro ⟨p,xs,l,x,r⟩
  obtain ⟨_,_,_,_,_,m⟩ := r _ (botI_lt_stageOneI reg)
  exact m.gap reg

theorem InteriorRequest.top_fails (v : InteriorRequest reg d p xs l x q)
    (n : ∀ a, ¬BestReply reg q d xs l x a) : ¬Fact (xs ++ [d]) l := by
  intro h
  have w := v.wide
  have r := req_change v.size (by omega) (fun _ i => (v.low reg _ i).trans v.room) v.asks
  obtain ⟨ys,t,u⟩ := (fact_unfold (c:=d) (by simp) h).2 ⟨by simp [v.size],w⟩ [x] r
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 from t.1)
  rw [final_eq v.size] at u
  have e : Fact (extendPair xs l x a ++ [d]) (l+1) := u
  apply n a
  apply (v.best_iff reg).mpr
  exact ⟨t,recurs_on_losses reg v.cofinal v.room fun _ j =>
    Cut.descend reg v.cut j.1.le j.2.1.le (v.answer_low reg e) e⟩

/-- Only the original proper entries, one internal cut and the
external point d are needed. The failed sign is the parent row. -/
theorem InteriorRequest.finite_obstruction (v : InteriorRequest reg d p xs l x q)
    (n : ∀ a, ¬BestReply reg q d xs l x a) :
    ∀ f, Copy d (insert d (insert q xs.toFinset)) f → d ≤ f d := by
  intro f h
  have j (r) (i : r ∈ xs) : r ∈ insert d (insert q xs.toFinset) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr i))
  have k := h.2.2 (xs ++ [d]) l (fun _ i => (List.mem_append.mp i).elim
    (j _) (fun e => Finset.mem_insert.mpr (Or.inl (List.mem_singleton.mp e))))
  have t : xs.map f = xs := (List.map_congr_left (g:=id)
    (fun _ i => h.2.1 _ (j _ i) ((v.low reg _ i).trans v.room))).trans (List.map_id _)
  rw [List.map_append,List.map_singleton,t] at k
  have u : q < f d := (h.2.1 q (by simp) v.room).symm.trans_lt
    (h.1 _ (by simp) _ (by simp) v.room)
  exact le_of_not_gt fun m => v.top_fails reg n (k.mpr (v.parent reg u.le m))

#print axioms ReplyMatrix.no_best
#print axioms ReplyMatrix.gap
#print axioms CutLimit.matrix_iff
#print axioms InteriorRequest.top_fails
#print axioms InteriorRequest.finite_obstruction

end LogicUnity.CrossRepo.ImageCoreCofinalLift
