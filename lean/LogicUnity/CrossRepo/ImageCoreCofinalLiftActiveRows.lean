import LogicUnity.CrossRepo.ImageCoreCofinalLiftChainWindows

/-!
# Repeated accumulation of all-width predecessors

An active roof can be certified by a further triple. A finite
sequence of roofs with these certificates strictly separated
forces iterated accumulation of all-width predecessors at the
original head. One reflection step consumes the last roof and
retains every earlier certificate.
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


def WideDepth (reg : Reg Ω) : ℕ → Ω → Prop
  | 0, _ => True
  | n+1, a => Accum a (fun r => Wide reg r a ∧ WideDepth reg n r)

def AllDepths (reg : Reg Ω) (a : Ω) := ∀ n, WideDepth reg n a

def ActiveRows (a b : Ω) : ℕ → Ω → Prop
  | 0, _ => True
  | n+1, p => ∃ x y z, Fact [a,b,x] 1 ∧ Fact [x,y,z] 1 ∧ z < p ∧ ActiveRows a b n x

variable {reg : Reg Ω}

theorem Nest.depth (h : Nest reg n a) : WideDepth reg n a := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    intro F l
    obtain ⟨t,e,m,_,w,k⟩ := h F l
    exact ⟨t,e,m,w,ih k⟩

theorem Beyond.depths (h : Beyond reg a b z) (v : Active z) : AllDepths reg a :=
  fun _ => (h.nest v _).depth

theorem ActiveRows.mono (v : ActiveRows a b n p) (l : p ≤ q) : ActiveRows a b n q := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨x,y,z,h,k,e,t⟩ := v
    exact ⟨x,y,z,h,k,e.trans_le l,t⟩

theorem ActiveRows.test (v : ActiveRows a b n p) :
    ∃ F : Finset Ω, (∀ t ∈ F, t < p) ∧
      ∀ f, PosCopy d F f → ∀ q, (∀ t ∈ F, f t < q) → ActiveRows (f a) (f b) n q := by
  induction n generalizing p with
  | zero => exact ⟨∅,by simp,fun _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨x,y,z,u,w,e,v⟩ := v
    obtain ⟨F,l,t⟩ := ih v
    let G := insert a (insert b (insert x (insert y (insert z F))))
    have sub : F ⊆ G := fun _ i => by simp [G,i]
    have ia : a ∈ G := by simp [G]
    have ib : b ∈ G := by simp [G]
    have ix : x ∈ G := by simp [G]
    have iy : y ∈ G := by simp [G]
    have iz : z ∈ G := by simp [G]
    have yp := (triple_shape w).2.trans e
    have xp := (triple_shape w).1.trans yp
    have bp := (triple_shape u).2.trans xp
    have ap := (triple_shape u).1.trans bp
    refine ⟨G,?_,?_⟩
    · intro r i
      simp only [G,Finset.mem_insert] at i
      rcases i with j|j|j|j|j|j
      exacts [j.trans_lt ap,j.trans_lt bp,j.trans_lt xp,j.trans_lt yp,j.trans_lt e,(l _ j).trans xp]
    intro f k q m
    exact ⟨f x,f y,f z,k.2.2 [a,b,x] 1 (by simp [ia,ib,ix]) u,
      k.2.2 [x,y,z] 1 (by simp [ix,iy,iz]) w,m _ iz,
      t _ (posCopy_mono_subset k sub) _ (fun _ i => k.1 _ (sub i) _ ix (l _ i))⟩

theorem ActiveRows.edge (v : ActiveRows a b (n+1) p) : ActiveEdge a b := by
  obtain ⟨x,y,z,u,w,_⟩ := v
  exact ⟨x,y,z,u,w⟩

theorem ActiveRows.earlier (v : ActiveRows a b (n+1) p) (l : ∀ t ∈ F, t < a) :
    ∃ r < a, (∀ t ∈ F, t < r) ∧ ∃ q, ActiveRows r a n q := by
  obtain ⟨x,y,z,u,_,_,v⟩ := v
  obtain ⟨G,w,t⟩ := v.test (d:=a)
  let H := insert a (insert b (F ∪ G))
  have ia : a ∈ H := by simp [H]
  have ib : b ∈ H := by simp [H]
  have sub : G ⊆ H := fun _ i => by simp [H,i]
  have sf : F ⊆ H := fun _ i => by simp [H,i]
  obtain ⟨ab,bx⟩ := triple_shape u
  have ax := ab.trans bx
  have low (r) (i : r ∈ H) : r < x := by
    simp only [H,Finset.mem_insert,Finset.mem_union] at i
    rcases i with j|j|j|j
    exacts [j.trans_lt ax,j.trans_lt bx,(l _ j).trans ax,w _ j]
  obtain ⟨f,k,e,m⟩ := (triple_iff ab bx).mp u H ib low
  refine ⟨_,(k.1 _ ia _ ib ab).trans_eq e,fun _ i =>
    (k.2.1 _ (sf i) (l _ i)).symm.trans_lt (k.1 _ (sf i) _ ia (l _ i)),x,?_⟩
  exact e ▸ t f (posCopy_mono_subset k sub) x (fun _ i => m _ (sub i))

theorem ActiveRows.depth (reg : Reg Ω) (v : ActiveRows a b (n+1) p) : WideDepth reg n a := by
  induction n generalizing a b p with
  | zero => trivial
  | succ n ih =>
    intro F l
    obtain ⟨r,e,m,q,t⟩ := v.earlier l
    obtain ⟨x,y,z,u,w⟩ := t.edge
    exact ⟨r,e,m,wide_of_active_roof reg u (show Pin x y from ⟨_,w⟩),ih t⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Nest.depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Beyond.depths
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ActiveRows.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ActiveRows.earlier
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ActiveRows.depth

