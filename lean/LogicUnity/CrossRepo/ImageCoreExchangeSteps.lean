import LogicUnity.CrossRepo.ImageCoreExchangeLocal

/-!
# Every late rise needs a strictly earlier loss in the other direction

The upper cut for the interval is the supremum of the least replies.
No sequence or countability assumption is needed.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}


open scoped Ordinal
variable (reg : Reg Ω)
variable (u₀ : ReplyLimit d p xs l x q f b)
include u₀

include reg in
theorem ReplyLimit.tail_iso :
    ∃ r, q ≤ r ∧ r < d ∧
      ∀ y z, r ≤ y → y ≤ z → z < d → f y < f z → ∃ g, IntervalShift (f y) (f z) b g := by
  let σ (i : Ω) := typeLT (Set.Ico (f i) b)
  have m (i j : Ω) (qi : q ≤ i) (ij : i ≤ j) (jd : j < d) : σ j ≤ σ i :=
    Ordinal.type_mono (fun _ h => ⟨(u₀.increases reg qi ij jd).trans h.1,h.2⟩)
  let A := σ '' Set.Ico q d
  have ne : A.Nonempty := ⟨_,q,⟨le_rfl,u₀.room⟩,rfl⟩
  obtain ⟨r,⟨qr,rd⟩,i⟩ := wellFounded_lt.min_mem A ne
  refine ⟨_,qr,rd,fun y z ry yz zd fy => shift_of_equal fy (u₀.upper _ (qr.trans (ry.trans yz)) zd) ?_⟩
  exact le_antisymm ((m _ _ qr ry (yz.trans_lt zd)).trans (i.le.trans
    (wellFounded_lt.min_le (s:=A) ⟨z,⟨qr.trans (ry.trans yz),zd⟩,rfl⟩)))
      (m _ _ (qr.trans ry) yz zd)

include reg in
theorem ReplyLimit.blocked (qy : q ≤ y) (yz : y ≤ z) (zd : z < d) (fy : f y < f z)
    (zr : z ≤ r) (rd : r < d) :
    Blocked p q z (xs.drop l ++ [f y]) (xs.drop l ++ [f r]) := by
  let U := xs.take l ++ [x]
  have w := u₀.suitable.2
  have s := u₀.toSingleEscape.len
  have k : U.length = l+1 := by simp [U,s];omega
  have j₀ : U.head? = some p := by
    unfold U
    rw [List.head?_eq_getElem?,List.getElem?_append_left (by simp [s];omega),
      List.getElem?_take_of_lt (by omega),←List.head?_eq_getElem?]
    exact u₀.head
  have h (a t : Ω) : Fact (U ++ (xs.drop l ++ [a]) ++ [t]) U.length ↔
      Fact (extendPair xs l x a ++ [t]) (l+1) := by
    rw [k,←List.append_assoc _ (xs.drop l) [a]]
    rfl
  have qz := qy.trans yz
  exact blocked_pair u₀.cut qz u₀.above j₀ (by omega)
    (by rw [List.length_drop];omega)
    ((h _ _).mpr (u₀.reply y qy (yz.trans_lt zd)).2)
    ((h _ _).mpr ((u₀.record reg (qz.trans zr) rd qz zd).mpr (u₀.increases reg qz zr rd)))
    (fun t => fy.not_ge ((u₀.record reg qy (yz.trans_lt zd) qz zd).mp ((h _ _).mp t)))

/-- The alternatives only refer to rows at or below c and to unit losses
strictly below the separating height w. -/
def EarlierLoss (a b c w : Ω) (g : Ω → Ω) : Prop :=
  (∃ ys n, LostOn a b (stepUp reg c) g ys n) ∨ StepDefect reg a b c w g

theorem ReplyLimit.reverse_loss (clean : CleanAbove q d)
    (qy : q ≤ y) (yz : y ≤ z) (zd : z < d) (fy : f y < f z)
    (zr : z ≤ r) (rd : r < d) (s : IntervalShift (f y) (f r) b g) :
    EarlierLoss reg (f y) b q z g := by
  have lo := ((answer_one_iff u₀.toSingleEscape.len).mp
    (u₀.reply _ qy (yz.trans_lt zd)).1).1
  obtain ⟨ys,n,h⟩ := s.lost u₀.cap (qy.trans yz) (lo _ (List.mem_of_head? u₀.head))
    (fun _ i => lo _ (List.mem_of_mem_drop i)) (u₀.blocked reg qy yz zd fy zr rd)
  rcases h.localize reg s u₀.cap u₀.cut
    (fun _ i j => clean _ i (j.trans zd)) with ⟨v,t⟩|e
  · exact .inl ⟨v,n,t⟩
  exact .inr e

theorem ReplyLimit.earlier (clean : CleanAbove q d) :
    ∃ r, q ≤ r ∧ r < d ∧ ∀ y, r ≤ y → y < d →
      ∃ t, y ≤ t ∧ stepUp reg t < d ∧ f y = f t ∧ f t < f (stepUp reg t) ∧
        UnitLoss reg q t ∧ Cut t ∧ Cut (stepUp reg t) ∧
        ∀ z, t < z → z < d → ∃ g, IntervalShift (f t) (f z) b g ∧
          EarlierLoss reg (f t) b q (stepUp reg t) g := by
  obtain ⟨r,i,j,T⟩ := u₀.tail_iso reg
  refine ⟨_,i,j,fun y ry yd => ?_⟩
  obtain ⟨t,yt,k,e,m,v,l,S⟩ := u₀.jump reg (i.trans ry) yd
    (fun _ a b => clean _ a b p u₀.above)
  refine ⟨_,yt,k,e,m,v,l,S,fun z tz zd => ?_⟩
  have q₁ := i.trans (ry.trans yt)
  have k₁ := cov_step reg t
  have u : stepUp reg t ≤ z := le_of_not_gt (k₁.2 tz)
  obtain ⟨g,h⟩ := T t z (ry.trans yt) tz.le zd
    (m.trans_le (u₀.increases reg (q₁.trans k₁.1.le) u zd))
  exact ⟨_,h,u₀.reverse_loss reg clean q₁ k₁.1.le k m u zd h⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyLimit.tail_iso
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyLimit.blocked
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyLimit.reverse_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyLimit.earlier
