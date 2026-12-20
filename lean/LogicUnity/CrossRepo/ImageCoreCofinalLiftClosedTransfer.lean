import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosedFit

/-!
# A crossing moves every closed diagram into an earlier open room

A common earlier head works for all diagrams. At a first point
the same earlier pivot works as well.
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


variable {t v w : Ω}

/-- A first-order distinction between pin crossings and paired crossings. -/
def Crosses (x : Ω) :=
  (∃ a b, a < x ∧ x ≤ b ∧ Pin a b) ∨
  ∃ a t b y, a < t ∧ t < b ∧ b < x ∧ x ≤ y ∧ Pin a b ∧ Reach a y ∧ Paired a b t y

theorem crosses_of_not_cut (n : ¬Cut x) : Crosses x := by
  by_contra v
  have e {a b} (ax : a < x) (p : Pin a b) : b < x :=
    lt_of_not_ge (fun l => v (.inl ⟨a,b,ax,l,p⟩))
  have d {a t b y} (ax : a < x) (u : a < t) (w : t < b) (k : Pin a b)
      (r : Reach a y) (m : Paired a b t y) : y < x :=
    lt_of_not_ge (fun l => v (.inr ⟨a,t,b,y,u,w,e ax k,l,k,r,m⟩))
  apply n
  apply cut_iff_short.mpr
  refine ⟨fun ax h => e ax ⟨_,h⟩,?_,?_,?_⟩
  · intro a t b y z ax tb h
    have k := List.pairwise_iff_getElem.mp (fact_shape h).1
    exact d ax (t:=t) (k 0 1 (by simp) (by simp) (by decide)) tb.1
      ⟨z,pivot_triple h (by simp) rfl⟩ (reach_member h (by simp) (p:=y) (by simp))
      (paired (zs:=[a,t,b,y]) (c:=z) (l:=2) (i:=0) (j:=1) h rfl rfl rfl rfl)
  · intro a t u w b y z ax h
    have k := List.pairwise_iff_getElem.mp (fact_shape h).1
    exact d ax (t:=t) (b:=b) (k 0 1 (by simp) (by simp) (by decide))
      (k 1 4 (by simp) (by simp) (by decide))
      ⟨z,pivot_triple h (by simp) rfl⟩ (reach_member h (by simp) (p:=y) (by simp))
      (paired (zs:=[a,t,u,w,b,y]) (c:=z) (l:=4) (i:=0) (j:=1) h rfl rfl rfl rfl)
  intro a u t w b c y z ax h
  have k := List.pairwise_iff_getElem.mp (fact_shape h).1
  exact d ax (t:=t) (b:=b) (k 0 2 (by simp) (by simp) (by decide))
    (k 2 4 (by simp) (by simp) (by decide))
    ⟨z,pivot_triple h (by simp) rfl⟩ (reach_member h (by simp) (p:=y) (by simp))
    (paired (zs:=[a,u,t,w,b,c,y]) (c:=z) (l:=4) (i:=0) (j:=2) h rfl rfl rfl rfl)

theorem ClosedRoom.pin (u : ClosedRoom G x) (ax : a < x) (h : Pin a b) (m : x ≤ b) :
    PinRoom G a := by
  rcases m.eq_or_lt with rfl|i
  · have g := u.lower ax
    obtain ⟨q,k,_⟩ := u
    exact ⟨q,h.trans k,g.open_at k.lt⟩
  exact ⟨b,h,(u.lower ax).open_at i⟩

theorem ClosedRoom.pair (u : ClosedRoom G x)
    (tb : t < b) (bx : b < x) (xy : x ≤ y) (k : Paired a b t y) : Fits G a b :=
  (((u.lower bx).mono le_rfl xy).paired k (bx.trans_le xy)).open_at tb

theorem all_earlier_of_not_cut (n : ¬Cut x) :
    ∃ a, a < x ∧ Reach a x ∧ ∀ G, ClosedRoom G x → PinRoom G a := by
  rcases crosses_of_not_cut n with ⟨a,b,ax,m,h⟩|⟨a,t,b,y,_,u,bx,xy,k,r,p⟩
  · exact ⟨a,ax,h.reach.trim ax.le m,fun _ g => g.pin ax h m⟩
  have ax := k.lt.trans bx
  exact ⟨a,ax,r.trim ax.le xy,fun _ g => ⟨b,k,g.pair u bx xy p⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.crosses_of_not_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.all_earlier_of_not_cut
