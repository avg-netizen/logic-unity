import LogicUnity.CrossRepo.ImageCoreExchangeBasic

/-!
# An obstruction on the right coordinates alone

The two lists are the proper right halves before the roof d.
A terminal challenge asks for a finite positive copy with given pins.
Otherwise the challenger extends the second list by one point below q.
Every legal answer on the first list must again be a losing position.
The inductive definition allows unbounded finite play.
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


def FitsPins (p d : Ω) (V W : List Ω) :=
  ∃ f, V.map f = W ∧ MatchAt p d V f

def AboveList (q : Ω) (V : List Ω) (x : Ω) := (∀ u ∈ V, u < x) ∧ x < q

inductive Blocked (p q d : Ω) : List Ω → List Ω → Prop
  | test {V W : List Ω} (bad : ¬ FitsPins p d V W) : Blocked p q d V W
  | more {V W : List Ω} {y : Ω} (fresh : AboveList q W y)
      (next : ∀ x, AboveList q V x → Blocked p q d (V ++ [x]) (W ++ [y])) :
      Blocked p q d V W

theorem extend_open (v : ¬Blocked p q d V W) (h : AboveList q W y) :
    ∃ x, AboveList q V x ∧ ¬Blocked p q d (V ++ [x]) (W ++ [y]) := by
  by_contra! k
  exact v (.more h k)

structure SwapRight (p q d : Ω) (U V W : List Ω) : Prop where
  cut : Cut q
  below : q ≤ d
  left : p < q
  first : U.head? = some p
  many : 3 ≤ U.length
  source : V.length = U.length
  target : W.length = U.length
  ordered : (U ++ V).Pairwise (· < ·)
  low : ∀ v ∈ V, v < q
  gap : ∀ w ∈ W, ∃ v ∈ V, v ≤ w
  available : Fact (U ++ W ++ [d]) U.length
  openPlay : ¬Blocked p q d V W

namespace SwapRight
variable (r₀ : SwapRight p q d U V W)
include r₀

theorem basic : Basic (BelowR Fact d) d (U ++ V ++ [d]) U.length := by
  have m := r₀.many
  have eq := r₀.source
  obtain ⟨f,ef,k⟩ := (show FitsPins p d V W from
    Classical.byContradiction (fun n => r₀.openPlay (.test n)))
  refine ⟨⟨List.pairwise_append.mpr ⟨r₀.ordered,by simp,?_⟩,by omega,by simp⟩,
    ?_,?_⟩
  · intro x j z i
    rw [List.mem_singleton.mp i]
    rcases List.mem_append.mp j with u|u
    · exact before_last r₀.available _ (List.mem_append_left _ u)
    · exact (r₀.low _ u).trans_le r₀.below
  · rw [List.dropLast_concat]
    exact k.reflect r₀.first r₀.source (by rw [ef]; exact r₀.available)
  · simp only [List.length_append,List.length_singleton]
    omega

theorem ask (u : ReqAt (U ++ V ++ [d]) U.length [x]) :
    ReqAt (U ++ W ++ [d]) U.length [x] := by
  refine ⟨u.1,u.2.1,?_⟩
  intro z i
  have b := u.2.2 _ i
  rw [List.append_assoc,List.take_left,List.drop_left] at b ⊢
  refine ⟨b.1,?_⟩
  intro y j
  rcases List.mem_append.mp j with h|h
  · obtain ⟨v,k,t⟩ := r₀.gap y h
    exact (b.2 _ (List.mem_append_left _ k)).trans_le t
  · exact b.2 _ (List.mem_append_right _ h)

theorem next (u : ReqAt (U ++ V ++ [d]) U.length [x]) :
    ∃ z w, AboveList q V z ∧ SwapRight p q d (U ++ [x]) (V ++ [z]) (W ++ [w]) := by
  have m := r₀.many
  have eq := r₀.target
  have su : Suitable (U ++ W ++ [d]) U.length :=
    ⟨by simp only [List.length_append,List.length_singleton];omega,by omega⟩
  obtain ⟨w,o,t⟩ := fact_steps d _ _ r₀.available su _ (r₀.ask u)
  have b := (answer_one_iff (by rw [List.length_append];omega)).mp o
  rw [extendPair_eq,List.append_assoc _ W [w],←show (U ++ [x]).length = U.length+1 by simp] at t
  have first : (U ++ [x]).head? = some p :=
    (List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))).trans r₀.first
  have wq : w < q := by
    have k := r₀.cut t (by simp;omega)
      ⟨p,List.mem_append_left _ (List.mem_append_left _ (List.mem_of_head? first)),r₀.left⟩
    rw [List.dropLast_concat] at k
    exact k w (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have high : AboveList q W w := ⟨fun _ i => b.1 _ (List.mem_append_right _ i),wq⟩
  obtain ⟨z,h,k⟩ := extend_open r₀.openPlay high
  have n := r₀.source
  refine ⟨z,w,h,r₀.cut,r₀.below,r₀.left,first,by simp;omega,by simp [n],by simp [eq],?_,?_,?_,t,k⟩
  · have e := u.2.2 _ (List.mem_singleton_self _)
    rw [List.append_assoc,List.take_left,List.drop_left] at e
    obtain ⟨a,c,j⟩ := List.pairwise_append.mp r₀.ordered
    obtain ⟨v,i⟩ := List.exists_mem_of_ne_nil V (List.ne_nil_of_length_pos (by omega))
    have xz := (e.2 v (List.mem_append_left _ i)).trans (h.1 _ i)
    simp only [List.pairwise_append,List.pairwise_singleton,List.mem_singleton,List.mem_append]
    refine ⟨⟨a,trivial,fun _ l _ g => (e.1 _ l).trans_eq g.symm⟩,
      ⟨c,trivial,fun _ l _ g => (h.1 _ l).trans_eq g.symm⟩,?_⟩
    rintro a (l|rfl) b (j'|rfl)
    · exact j _ l _ j'
    · exact (e.1 _ l).trans xz
    · exact e.2 _ (List.mem_append_left _ j')
    · exact xz
  · intro v i
    exact (List.mem_append.mp i).elim (r₀.low _) (fun a => (List.mem_singleton.mp a).trans_lt h.2)
  intro a i
  obtain ⟨v,j,e⟩ : ∃ v ∈ V, v ≤ a := by
    rcases List.mem_append.mp i with l|l
    · exact r₀.gap a l
    obtain ⟨s,is⟩ := List.exists_mem_of_ne_nil W (List.ne_nil_of_length_pos (by omega))
    obtain ⟨v,j,e⟩ := r₀.gap s is
    exact ⟨v,j,(e.trans (high.1 _ is).le).trans_eq (List.mem_singleton.mp l).symm⟩
  exact ⟨v,List.mem_append_left _ j,e⟩

end SwapRight


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SwapRight.basic
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SwapRight.next
