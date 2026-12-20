import LogicUnity.CrossRepo.ImageCoreCofinalLiftShortTests

/-!
# Testing the final proper label by rows of at most eight points

A final incomplete block has the form n*l+k with 0 < k < l.
The first pair and the k-th pair suffice whenever there are
two spare points in the initial block of length n*l. If just
one spare point is available, one more aligned pair suffices.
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


structure ShortCut (x : Ω) : Prop where
  triple : ∀ {a b z}, a < x → Fact [a,b,z] 1 → b < x
  empty : ∀ {a t b y z}, a < x → t ⋖ b → Fact [a,t,b,y,z] 2 → y < x
  two : ∀ {a t v w b y z}, a < x → Fact [a,t,v,w,b,y,z] 4 → y < x
  three : ∀ {a v t w b c y z}, a < x → Fact [a,v,t,w,b,c,y,z] 4 → y < x

def BoundedCut (x : Ω) :=
  ∀ {xs : List Ω} {z : Ω} {l : ℕ}, Fact (xs ++ [z]) l → l < xs.length →
    l ≤ 4 → xs.length ≤ 7 → (∃ a ∈ xs, a < x) → ∀ y ∈ xs, y < x

namespace ShortCut
variable (s : ShortCut x)
include s

theorem multiple (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (ax : a < x) (u : n*l < xs.length) : xs[n*l] < x := by
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  by_cases e : n = 0
  · simpa [e,hd] using ax
  have k := multiple_triple h (c:=z) List.getLast?_concat (n:=n)
    (by omega) (by simp;omega)
  rw [List.getElem_append_left (by omega),List.getElem_append_left u,hd] at k
  exact s.triple ax k

theorem spare_two (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a) (ax : a < x)
    (pos : 0 < m) (room : m+3 ≤ n*l) (u : m+n*l < xs.length) :
    xs[m+n*l] < x := by
  have pw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp (fact_shape h).1).1
  have eq : xs[0]'(by omega) = a :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (List.head?_eq_getElem?.symm.trans hd))
  have t := two_links (n:=n) h hd (t:=xs[m]) (v:=xs[m+1]) (w:=xs[m+2])
    (b:=xs[n*l]) (y:=xs[m+n*l]) (eq.ge.trans_lt (pw _ _ _ _ pos))
    (pw _ _ _ _ (by omega)) (pw _ _ _ _ (by omega)) (pw _ _ _ _ (by omega))
    (pw _ _ _ _ (by omega)) (before_last h _ (List.getElem_mem _))
    ⟨0,by rw [List.getElem?_eq_getElem (by omega),eq],
      by rw [Nat.zero_add,List.getElem?_eq_getElem (by omega)]⟩
    ⟨m,List.getElem?_eq_getElem _,List.getElem?_eq_getElem _⟩
  exact s.two ax t

theorem spare_one (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a) (ax : a < x)
    (pos : 2 ≤ m) (room : m < n*l) (u : m+n*l < xs.length) :
    xs[m+n*l] < x := by
  have pw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp (fact_shape h).1).1
  have eq : xs[0]'(by omega) = a :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (List.head?_eq_getElem?.symm.trans hd))
  have i : Link xs (n*l) a (xs[n*l]'(by omega)) :=
    ⟨0,by rw [List.getElem?_eq_getElem (by omega),eq],
      by rw [Nat.zero_add,List.getElem?_eq_getElem (by omega)]⟩
  have j : Link xs (n*l) (xs[m]'(by omega)) xs[m+n*l] :=
    ⟨m,List.getElem?_eq_getElem _,List.getElem?_eq_getElem _⟩
  have yz := before_last h _ (List.getElem_mem u)
  by_cases e : ∃ w, xs[m]'(by omega) < w ∧ w < xs[n*l]'(by omega)
  · obtain ⟨w,k,b⟩ := e
    have t := three_links h hd (v:=xs[1]) (c:=xs[1+n*l])
      (eq.ge.trans_lt (pw _ _ _ _ (by omega))) (pw _ _ _ _ (by omega)) k b
      (pw _ _ _ _ (by omega)) (pw _ _ _ _ (by omega)) yz i
      ⟨1,List.getElem?_eq_getElem _,List.getElem?_eq_getElem _⟩ j
    exact s.three ax t
  have v : xs[m]'(by omega) ⋖ xs[n*l]'(by omega) :=
    ⟨pw _ _ _ _ room,fun _ k t => e ⟨_,k,t⟩⟩
  have t := closed_pair h hd (eq.ge.trans_lt (pw _ _ _ _ (by omega))) v
    (pw _ _ _ _ (by omega)) yz i j
  exact s.empty ax v t

end ShortCut

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.multiple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.spare_two
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.spare_one
