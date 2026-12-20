import LogicUnity.CrossRepo.ImageCoreCofinalLiftReplyBounds

/-!
# Closure across a gap of order type at most ω

An escaping request must reach the first limit above each old
target.  A bound on the gap between just one old target and one
proper argument persists through every further round, so coinduction
gives terminal closure for the whole row.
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


variable {reg : Reg Ω} {j : ℕ}

def CloseGap (reg : Reg Ω) (xs : List Ω) (l : ℕ) : Prop :=
  ∃ j < l, ∃ a, xs[j]? = some a ∧ ∃ b ∈ xs.drop l, b ≤ crest reg a

theorem CloseGap.persists (v : CloseGap reg xs l) (len : xs.length = 2*l) (us ys : List Ω) :
    CloseGap reg (expand xs us ys l) (l+us.length) := by
  obtain ⟨j,i,a,u,b,t,h⟩ := v
  have A : (xs.take l).length = l := by simp [len];omega
  have C : (xs.take l ++ us).length = l + us.length := by simp [A]
  refine ⟨j,by omega,a,?_,b,?_,h⟩
  · unfold ImageCoreBlocks.expand
    rw [List.append_assoc,List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),List.getElem?_take_of_lt i]
    exact u
  unfold ImageCoreBlocks.expand
  rw [List.append_assoc,← C,List.drop_left]
  exact List.mem_append_left _ t

theorem escaping_long (reg : Reg Ω) (k : Escapes d xs l us) (r : Recurs d xs l)
    (s : Suitable (xs ++ [d]) l) (e : ReqAt (xs ++ [d]) l us)
    (i : j < l) (t : xs[j]? = some a) : ∃ x ∈ us, crest reg a ≤ x := by
  have n : xs.length = 2*l := by simpa using s.1
  rw [List.getElem?_eq_getElem (by omega)] at t
  cases Option.some.inj t
  by_contra! h
  obtain ⟨m,v⟩ := crest_bound (F:=us.toFinset) (reg:=reg) (b:=xs[j]'(by omega))
    (fun _ p => h _ (List.mem_toFinset.mp p))
  obtain ⟨F,w⟩ := reply_finite reg n i (m:=m) (us:=us)
    (fun _ p => v _ (List.mem_toFinset.mpr p))
  obtain ⟨_,z,_⟩ := r.first
  obtain ⟨_,_,_,_,_,a,_,m,o⟩ := k.fresh r s e z F
  exact o (w _ _ a _ m)

theorem CloseGap.stable (v : CloseGap reg xs l) (r : Recurs d xs l)
    (s : Suitable (xs ++ [d]) l) (e : ReqAt (xs ++ [d]) l us) :
    ∃ ys, Answer (BelowR Fact d) (xs ++ [d]) l us ys ∧
      Recurs d (expand xs us ys l) (l + us.length) := by
  obtain ⟨j,i,a,u,b,t,h⟩ := v
  by_contra m
  have n : xs.length = 2*l := by simpa using s.1
  obtain ⟨_,z,_⟩ := r.first
  obtain ⟨x,w,g⟩ := escaping_long reg (escaping z n m) r s e i u
  apply (h.trans g).not_gt
  apply (e.2.2 x w).2
  rw [List.drop_append_of_le_length (by omega)]
  exact List.mem_append_left _ t

theorem CloseGap.closed (v : CloseGap reg xs l) (r : Recurs d xs l) :
    Fact (xs ++ [d]) l := by
  let G : Set (List Ω × ℕ) := {w | ∃ z : List Ω,
    w.1 = z ++ [d] ∧ Recurs d z w.2 ∧ CloseGap reg z w.2}
  suffices h : G ≤ Φ (BelowR Fact d) d G from
    coinduct d G h (xs ++ [d],l) ⟨xs,rfl,r,v⟩
  rintro ⟨_,m⟩ ⟨z,rfl,h,u⟩
  refine ⟨by simp,h.basic,?_⟩
  intro t us g
  obtain ⟨ys,y,w⟩ := u.stable h t g
  have n : z.length = 2*m := by simpa using t.1
  exact ⟨ys,y,_,final_eq n,w,u.persists n _ _⟩

theorem LostCompletion.strict_gap (v : LostCompletion d xs l) (reg : Reg Ω)
    (i : j < l) (t : xs[j]? = some a) (m : b ∈ xs.drop l) :
    crest reg a < b := by
  by_contra! e
  exact v.absent (CloseGap.closed ⟨j,i,a,t,b,m,e⟩ v.returns.recurs)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escaping_long
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CloseGap.closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LostCompletion.strict_gap
