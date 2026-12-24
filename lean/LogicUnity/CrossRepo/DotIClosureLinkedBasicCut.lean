import LogicUnity.CrossRepo.DotIClosureLinkedFan

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {xs W : List Ω} {l m : ℕ} {z a q : Ω}

/-- A projection of a basic reflection to selected aligned pins.
Unlike stride_refl, no Fact or completion hypothesis is needed. -/
theorem basic_select (sh : ShapedFacts.Shape (xs++[z]) l)
    (r : Refl (BelowR Fact z) xs z l) (head : xs.head?=some a) (mem : a∈W)
    (sel : ∀ j x y,W[j]?=some x→W[j+m]?=some y→Link xs l x y) :
    Refl (BelowR Fact z) W z m := by
  have hmem : ∀ y∈xs,y<z := by
    intro y j
    exact (List.pairwise_append.mp sh.1).2.2 _ j _ (by simp)
  intro F low
  obtain ⟨f,bd,k,fix,pin,keep⟩ := bounded_refl hmem r low
  refine ⟨f,k,?_,?_,?_⟩
  · intro x i u
    apply fix _ i
    intro y j
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp j
    have e : xs[0]'(by omega)=a := by
      have ne : xs≠[] := by intro e; simp [e] at head
      have ll : 0<xs.length := List.length_pos_iff.mpr ne
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem ll] at head
      exact Option.some.inj head
    have pw := (List.pairwise_append.mp sh.1).1
    exact (u _ mem).trans_le (e.ge.trans (low_of_at pw hn (Nat.zero_le _) le_rfl))
  · intro j x y h t i
    obtain ⟨n,e,w⟩ := sel _ _ _ h t
    exact pin _ _ _ e w i
  · intro zs n h sub
    refine ⟨keep _ _ h.1 sub,?_⟩
    intro y h
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
    exact bd _ (sub _ j)

/-- The same cut restriction on a wide suitable row already follows
from its BASIC clause. This is unconditional in the native system
and does not assume the completed row is a fact. -/
theorem basic_cut_wide (cut : Cut q) (w : 3≤l) (len : xs.length=2*l)
    (basic : Basic (BelowR Fact z) z (xs++[z]) l)
    (head : xs.head?=some a) (aq : a<q) : ∀ x∈xs,x<q := by
  have sh := basic.1
  have r : Refl (BelowR Fact z) xs z l := by simpa only [List.dropLast_concat] using basic.2.1
  have pw := (List.pairwise_append.mp sh.1).1
  have eq : xs[0]'(by omega)=a := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at head
    exact Option.some.inj head
  let v := xs[1]'(by omega)
  let t := xs[l-1]'(by omega)
  let b := xs[l]'(by omega)
  let c := xs[l+1]'(by omega)
  let y := xs[2*l-1]'(by omega)
  have av : a<v := eq.ge.trans_lt (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))
  have vt : v<t := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have tb : t<b := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have bc : b<c := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have cy : c<y := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have yz : y<z := (List.pairwise_append.mp sh.1).2.2 _ (List.getElem_mem _) _ (by simp)
  have i0 : Link xs l a b := ⟨0,by rw [List.getElem?_eq_getElem (by omega),eq],
    by rw [Nat.zero_add]; exact List.getElem?_eq_getElem (l:=xs) (i:=l) (by omega)⟩
  have i1 : Link xs l v c := ⟨1,List.getElem?_eq_getElem _,by rw [Nat.add_comm 1 l]; exact List.getElem?_eq_getElem _⟩
  have i2 : Link xs l t y := ⟨l-1,List.getElem?_eq_getElem _,by
    rw [show l-1+l=2*l-1 by omega,List.getElem?_eq_getElem (by omega)]⟩
  have yq : y<q := by
    by_cases gap : ∃ k,t<k ∧ k<b
    · obtain ⟨k,tk,kb⟩ := gap
      have ss : ShapedFacts.Shape [a,v,t,k,b,c,y,z] 4 := by simp [ShapedFacts.Shape];grind
      have rr : Refl (BelowR Fact z) [a,v,t,k,b,c,y] z 4 := by
        apply basic_select sh r head (by simp)
        intro j x y h u
        have n := (List.getElem?_eq_some_iff.mp u).1
        simp only [List.length_cons,List.length_nil] at n
        have : j≤2 := by omega
        interval_cases j
        · simp at h u;subst x y;exact i0
        · simp at h u;subst x y;exact i1
        · simp at h u;subst x y;exact i2
      have fact : Fact [a,v,t,k,b,c,y,z] 4 := fact_of_basic (c:=z) rfl ⟨ss,rr,by simp⟩ (by simp [Suitable])
      exact cut fact (by simp) ⟨a,by simp,aq⟩ y (by simp)
    have cov : t⋖b := ⟨tb,fun x h k=>gap ⟨x,h,k⟩⟩
    have ss : ShapedFacts.Shape [a,t,b,y,z] 2 := by simp [ShapedFacts.Shape];grind
    have rr : Refl (BelowR Fact z) [a,t,b,y] z 2 := by
      apply basic_select sh r head (by simp)
      intro j x y h u
      have n := (List.getElem?_eq_some_iff.mp u).1
      simp only [List.length_cons,List.length_nil] at n
      have : j≤1 := by omega
      interval_cases j
      · simp at h u;subst x y;exact i0
      · simp at h u;subst x y;exact i2
    have fact : Fact [a,t,b,y,z] 2 := by
      apply coinduct z {([a,t,b,y,z],2)} _ ([a,t,b,y,z],2) rfl
      rintro p rfl
      refine ⟨rfl,⟨ss,rr,by simp⟩,?_⟩
      intro _ us req
      obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil _ req.1
      exact (cov.2 ((req.2.2 _ um).1 _ (by simp)) ((req.2.2 _ um).2 _ (by simp))).elim
    exact cut fact (by simp) ⟨a,by simp,aq⟩ y (by simp)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact (low_of_at pw (show 2*l-1<xs.length by omega) (show i≤2*l-1 by omega) le_rfl).trans_lt yq

#print axioms basic_select
#print axioms basic_cut_wide
end LogicUnity.CrossRepo.DotIClosureLinked
