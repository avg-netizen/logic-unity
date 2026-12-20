import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidthDrops

/-!
# Competing widths in generated diagrams

Suppose all roofs have a finite gap and each pivot starts its own
successor segment. On a generated diagram every segment start is
globally blank. A failure of the weighted forest test must therefore
display two actual heads with different widths at a common pivot,
and a second positive gap witnessing the demand on the shorter head.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} 


variable {reg : Reg Ω} {B : Ω → Ω} {i : Ω → ℕ}

def Starts (G : Finset Ω) (B : Ω → Ω) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → B y = y ∧ B z = y

def GapDemand (reg : Reg Ω) (G : Finset Ω) (x : Ω) (m : ℕ) :=
  ∃ u ∈ G, ∃ k ≥ m, ∃ v ∈ G, (u = run reg x k ∧ Fact [v,x,u] 1) ∨
    (u = run reg v k ∧ Fact [x,v,u] 1)

def Competing (reg : Reg Ω) (G : Finset Ω) :=
  ∃ x ∈ G, ∃ r ∈ G, ∃ y ∈ G, ∃ z ∈ G, ∃ m : ℕ, 1 < m ∧ z = run reg y m ∧
    x ≠ r ∧ stepUp reg y ∈ G ∧ Fact [x,y,stepUp reg y] 1 ∧
    Fact [r,y,z] 1 ∧ ¬Fact [x,y,z] 1 ∧ GapDemand reg G x m

namespace Generated

variable (t : Generated reg d G) (s : Segments reg G n B i) (h : Starts G B)
include t s h

theorem free_base (j : x ∈ G) : Free G x ↔ B x = x := by
  constructor
  · intro u
    rcases (t.high _ j).eq_or_lt with e|e
    · exact (s.base_le j).antisymm (e.ge.trans (t.high _ (s.mem _ j)))
    obtain ⟨m,k⟩ := t.edge_start j e u
    exact (h _ t.root _ j _ m k).1
  rintro e y k ⟨a,l,v⟩
  exact (triple_shape v).2.ne ((h _ l _ k _ j v).2.symm.trans e)

theorem on_segment (j : z ∈ G) (k : B z = y) (l : y < z) : Edge G y z := by
  have v : ¬ Free G z := fun u => l.ne (k.symm.trans ((t.free_base s h j).mp u))
  unfold Free at v
  push Not at v
  obtain ⟨p,w,a,r,e⟩ := v
  rw [k.symm.trans (h _ r _ w _ j e).2]
  exact ⟨_,r,e⟩

theorem demand {u : Ω} (jx : x ∈ G) (k : u ∈ G) (v : UsesLength G B x u) (l : m ≤ i u) (p : 0 < m) :
    GapDemand reg G x m := by
  have e := (s.run_eq _ k).symm
  refine ⟨u,k,_,l,?_⟩
  rcases v with v|⟨a,j,w⟩
  · rw [v] at e
    have r : x < u := (run_strict reg x (p.trans_le l)).trans_eq e.symm
    obtain ⟨q,w,b⟩ := t.on_segment s h k v r
    exact ⟨_,w,.inl ⟨e,b⟩⟩
  rw [(h _ jx _ j _ k w).2] at e
  exact ⟨_,j,.inr ⟨e,w⟩⟩

theorem competing (sep : Separates d Set.univ)
    (jx : x ∈ G) (jy : y ∈ G) (jz : z ∈ G) (k : DropAt G B i x y z) : Competing reg G := by
  obtain ⟨_,ey,ez,⟨xy,v⟩,yz,r,p⟩ := k
  have free := (t.free_base s h jy).mpr ey
  have pin := pin_of_blank sep (t.high _ jx) xy (cov_step reg y) v ((t.blank jy).mp free)
  have edge := pin.at_succ (cov_step reg y)
  have sz := (s.run_eq _ jz).symm
  rw [ez] at sz
  have pos : 0 < i z := (run_strict reg y).lt_iff_lt.mp (yz.trans_eq sz)
  have l : 1 < i z := by
    by_contra! q
    have a : i z = 1 := by omega
    rw [sz,a] at r
    exact r edge
  obtain ⟨a,u,w⟩ := t.on_segment s h jz ez yz
  obtain ⟨q,m,n,b⟩ := p.resolve_left l.not_ge
  have j := (t.edge_start jy ((t.high _ jx).trans_lt xy) free).1
  exact ⟨x,jx,a,u,y,jy,z,jz,_,l,sz,fun e => r (e.symm ▸ w),
    j,edge,w,r,t.demand s h jx m n b pos⟩

end Generated


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.free_base
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.on_segment
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.demand
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.competing
