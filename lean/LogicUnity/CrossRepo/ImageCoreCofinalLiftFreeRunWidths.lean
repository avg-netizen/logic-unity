import LogicUnity.CrossRepo.ImageCoreCofinalLiftFreeRuns

/-!
# The weighted forest on free entries

Use the actual reach forest on the free entries in a generated
diagram. Unless two real heads compete, the smallest possible
weights already give exactly all triple signs. This argument
allows arbitrarily many free entries at finite mutual distances.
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


variable {reg : Reg Ω} {B : Ω → Ω} {i w : Ω → ℕ}

def RunTable (G : Finset Ω) (B : Ω → Ω) (i w : Ω → ℕ) :=
  (∀ x ∈ G, i x ≤ w (B x) + 1) ∧
    ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z →
      (Fact [x,y,z] 1 ↔ B x = x ∧ B y = y ∧ Desc x y ∧ B z = y ∧ i z ≤ w x + 1)

namespace FreeRuns
variable (s : FreeRuns reg G B i)
include s

theorem demand {u : Ω} (jx : x ∈ G) (k : u ∈ G) (v : UsesLength G B x u)
    (l : m ≤ i u) (p : 0 < m) : GapDemand reg G x m := by
  have e := (s.run_eq _ k).symm
  refine ⟨u,k,_,l,?_⟩
  rcases v with v|⟨a,j,h⟩
  · rw [v] at e
    have r : x < u := (run_strict reg x (p.trans_le l)).trans_eq e.symm
    obtain ⟨_,w,b⟩ := s.edge k v r
    exact ⟨_,w,.inl ⟨e,b⟩⟩
  rw [(s.starts _ jx _ j _ k h).2] at e
  exact ⟨_,j,.inr ⟨e,h⟩⟩

variable (t : Generated reg d G) (sep : Separates d Set.univ)
include t sep

theorem competing (jx : x ∈ G) (jy : y ∈ G) (jz : z ∈ G)
    (k : DropAt G B i x y z) : Competing reg G := by
  obtain ⟨_,ey,ez,⟨xy,v⟩,yz,r,p⟩ := k
  have free := (s.base jy).mpr ey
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
  obtain ⟨a,u,b⟩ := s.edge jz ez yz
  obtain ⟨q,m,n,j⟩ := p.resolve_left l.not_ge
  have e := (t.edge_start jy ((t.high _ jx).trans_lt xy) free).1
  exact ⟨x,jx,a,u,y,jy,z,jz,_,l,sz,fun k => r (k.symm ▸ b),
    e,edge,b,r,s.demand jx m n j pos⟩

theorem table (no : ¬Competing reg G) : ∃ w, RunTable G B i w := by
  obtain ⟨w,len,force⟩ := length_weights G B i
  refine ⟨w,fun _ j => len _ _ j (.inl rfl),?_⟩
  intro x j y k z h xy yz
  constructor
  · intro p
    have v := s.starts _ j _ k _ h p
    have pin : Pin x y := ⟨_,p⟩
    exact ⟨(s.base j).mp (s.finite.free j pin),v.1,⟨xy,pin.reach⟩,v.2,
      len _ _ h (.inr ⟨_,k,p⟩)⟩
  rintro ⟨u,v,l,e,m⟩
  by_contra q
  exact no (s.competing t sep j k h ⟨u,v,e,l,yz,q,or_iff_not_imp_left.mpr
    (fun r => force _ _ m (lt_of_not_ge r))⟩)

theorem lower_segment (jx : x ∈ G) (k : Width reg n x y)
    (jp : p ∈ G) (xp : x ≤ p) (e : p ≤ run reg x n) : B p = x := by
  have w := (s.base jx).mp (s.finite.free jx k.pin)
  apply Eq.symm
  refine (w.ge.trans (s.mono jx jp xp)).eq_of_not_lt ?_
  intro r
  have l := (s.le jp).trans e
  exact k.no_short_pin l (pin_of_blank sep (t.high _ jx) r (cov_step reg _)
    (k.pin.reach.trim r.le (l.trans k.gap.le))
    ((t.blank (s.mem _ jp)).mp (s.free _ jp)))

end FreeRuns


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.competing
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.table
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.lower_segment
