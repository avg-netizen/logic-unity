import LogicUnity.CrossRepo.ImageCoreCofinalLiftSliceRows

/-!
# Exact deletion of the rows with infinite upper gap

Every finite diagram has an increasing, weakly earlier image, with
one finite bound on all head widths in the ambient system. In this
image a row is true precisely if it was true before and the distance
from the pivot to its last entry was finite. All completion and
pointer clauses are included.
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

variable {reg : Reg Ω} {i : Ω → ℕ} {B Q : Ω → Ω}

def FiniteGap (reg : Reg Ω) (zs : List Ω) (l : ℕ) : Prop :=
  ∀ z, zs.getLast? = some z → ∀ h : l+2 ≤ zs.length, z < crest reg (zs[l]'(by omega))

def FiniteFact (reg : Reg Ω) (zs : List Ω) (l : ℕ) : Prop := Fact zs l ∧ FiniteGap reg zs l

def FiniteDiagram (reg : Reg Ω) (G : Finset Ω) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → z < crest reg y

theorem FiniteDiagram.row (v : FiniteDiagram reg G) (sub : ∀ x ∈ zs, x ∈ G)
    (h : Fact zs l) : FiniteFact reg zs l :=
  ⟨h,fun _ t e => v _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _))
    _ (sub _ (List.mem_of_getLast? t)) (pivot_triple h e t)⟩

theorem finiteDiagram_of_cap (h : ∀ x ∈ G, Cap reg n x) : FiniteDiagram reg G :=
  fun _ i _ _ _ _ t => ((h _ i).bound t).trans_lt (run_lt_crest reg _ _)

theorem SliceMap.row (v : SliceMap reg G n B i Q f) (sub : ∀ x ∈ zs, x ∈ G) :
    Fact (zs.map f) l ↔ FiniteFact reg zs l := by
  have sh := shape_map_iff_of_strictMonoOn (h:=f) (l:=l) (fun _ j _ k t => v.strict j k t) sub
  rcases lt_or_ge zs.length (l+2) with e|e
  · have all : FiniteGap reg zs l := fun _ _ t => (e.not_ge t).elim
    exact (fact_iff_shape_of_len_lt (by simpa using e)).trans
      (sh.symm.trans ((fact_iff_shape_of_len_lt e).symm.trans (and_iff_left all).symm))
  have ne : zs ≠ [] := by intro k; simp [k] at e
  let z := zs.getLast ne
  let a := zs[0]'(by omega)
  let b := zs[l]'(by omega)
  have last : zs.getLast? = some z := List.getLast?_eq_some_getLast ne
  have iz := sub _ (List.getLast_mem ne)
  have ia : a ∈ G := sub _ (List.getElem_mem _)
  have ib : b ∈ G := sub _ (List.getElem_mem _)
  constructor
  · intro t
    have s := sh.mpr (fact_shape t)
    have ab : a < b := List.pairwise_iff_getElem.mp s.1 _ _ _ _ s.2.1
    have bz : b < z := by
      unfold z
      rw [List.getLast_eq_getElem ne]
      exact List.pairwise_iff_getElem.mp s.1 _ _ _ _ (by omega)
    have top : (zs.map f).getLast? = some (f z) := by rw [List.getLast?_map,last]; rfl
    have w := pivot_triple t (by simpa using e) top
    rw [List.getElem_map,List.getElem_map] at w
    have close := ((v.triple_iff ia ib iz ab bz).mp w).2
    refine ⟨(v.finite sub s e last close).mp t,?_⟩
    intro y u _
    rw [Option.some.inj (u.symm.trans last)]
    exact close
  rintro ⟨t,w⟩
  exact (v.finite sub (fact_shape t) e last (w _ last e)).mpr t

theorem SliceMap.finite_image (v : SliceMap reg G n B i Q f) : FiniteDiagram reg (G.image f) := by
  apply finiteDiagram_of_cap (n:=n)
  intro x j
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp j
  exact v.cap _

theorem SliceMap.signed (v : SliceMap reg G n B i Q f) (h : FiniteDiagram reg G)
    (u : ∀ x ∈ G, d ≤ x) : Copy d G f :=
  ⟨fun _ j _ k t => v.strict j k t,fun _ j t => (t.not_ge (u _ j)).elim,
    fun _ _ sub => ⟨fun t => (v.row sub).mpr (h.row sub t),fun t => ((v.row sub).mp t).1⟩⟩

theorem finite_slice (reg : Reg Ω) (G : Finset Ω) :
    ∃ n f, (∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y) ∧
      (∀ x ∈ G, f x ≤ x ∧ Cap reg n (f x)) ∧
      ∀ zs l, (∀ x ∈ zs, x ∈ G) → (Fact (zs.map f) l ↔ FiniteFact reg zs l) := by
  obtain ⟨n,B,i,Q,f,t⟩ := slices reg G
  exact ⟨n,f,fun _ j _ k u => t.strict j k u,fun _ j => ⟨t.le j,t.cap _⟩,
    fun _ _ sub => t.row sub⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.row
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_slice

