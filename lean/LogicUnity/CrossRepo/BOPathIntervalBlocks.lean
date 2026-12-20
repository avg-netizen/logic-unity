import LogicUnity.CrossRepo.BOPathIntervalBounds

/-!
# Joining bounded parts of ordinal image systems in consecutive intervals
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


def Answers (R : List O → ℕ → Prop) (rule : O → O → Prop) : Prop :=
  ∀ (xs : List O) (top : O) (l : ℕ), R (xs ++ [top]) l →
    ∀ F : Finset O, (∀ y ∈ F, y < top) →
    ∃ h : O → O, (∀ y ∈ F, rule top (h y)) ∧
      (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, R ys m → (∀ y ∈ ys, y ∈ F) → R (ys.map h) m)

theorem no_limit (T : ImageSys O) : Answers T.Fact (fun _ _=>True) := by
  intro xs top l w F e
  obtain ⟨h,u⟩ := T.reflect _ _ _ w F e
  exact ⟨h,fun _ _=>trivial,u⟩

structure Blocks where
  base : ℕ → O
  inc : StrictMono base
  systems : ℕ → ImageSys O
  rule : O → O → Prop
  accepts_lt : ∀ {x y}, y<x → rule x y
  available : ∀ i, Answers (systems i).Fact (fun z y =>
    up (base i) z ≤ base (i+1) →
      up (base i) y ≤ base (i+1) ∧ rule (up (base i) z) (up (base i) y))

namespace Blocks
noncomputable def internal (e : ℕ → O) (m : StrictMono e) (A : ℕ → ImageSys O)
    (h : ∀ i, Inside (A i).Fact) : Blocks where
  base := e
  inc := m
  systems := A
  rule := fun z y=>y<z
  accepts_lt := id
  available := by
    intro i xs top l d F t
    obtain ⟨g,p,q⟩ := h i _ _ _ d _ t
    exact ⟨g,fun y w a=>⟨(strict _ (p _ w)).le.trans a,strict _ (p _ w)⟩,q⟩

variable (B : Blocks)

def InBlock (i : ℕ) (x : O) : Prop := B.base i < x ∧ x ≤ B.base (i+1)
def Within (i : ℕ) (xs : List O) : Prop := ∀ x∈xs, B.InBlock i x

def Relation (xs : List O) (l : ℕ) :=
  ∃ i, B.Within i xs ∧ (B.systems i).Fact (xs.map (down (B.base i))) l

variable {B} in
theorem InBlock.unique (s : B.InBlock i x) (t : B.InBlock j x) : i=j := by
  apply le_antisymm
  · exact le_of_not_gt fun h=>s.1.not_ge (t.2.trans (B.inc.monotone h))
  · exact le_of_not_gt fun h=>t.1.not_ge (s.2.trans (B.inc.monotone h))

theorem down_lt (h : B.base i < x) (g : x<y) : down (B.base i) x < down (B.base i) y := by
  apply (strict _).lt_iff_lt.mp
  rwa [raise h,raise (h.trans g)]

theorem ptr (u v w x y z : O) (h : B.Relation [u,v,w] 1)
    (g : B.Relation [u,v,w,x,y,z] 3) : B.Relation [x,y,z] 1 := by
  obtain ⟨i,hi,r⟩ := h
  obtain ⟨j,hj,t⟩ := g
  have eq := (hi u (by simp)).unique (hj u (by simp))
  subst j
  refine ⟨i,fun a s=>hj a (by simp at s ⊢;tauto),?_⟩
  exact (B.systems i).pointer _ _ _ _ _ _ r t

noncomputable def act (i : ℕ) (g : O → O) (y : O) :=
  if B.base i < y then up (B.base i) (g (down (B.base i) y)) else y

theorem preserve {F : Finset O} {g : O → O} (p : B.InBlock i a)
    (e : ∀ x∈F,x<a) (r : B.Relation ys l) (m : ∀ y∈ys,y∈F)
    (s : ∀ y∈F, B.base i<y → B.InBlock i (B.act i g y))
    (w : ∀ zs k, (B.systems i).Fact zs k →
      (∀ z∈zs, ∃ y∈F, B.base i<y ∧ down (B.base i) y=z) →
        (B.systems i).Fact (zs.map g) k) :
    B.Relation (ys.map (B.act i g)) l := by
  by_cases h : ∀ y∈ys, y≤B.base i
  · have d : ys.map (B.act i g)=ys :=
      (List.map_congr_left (g:=id) (fun y hy=>by simp [act, (h _ hy).not_gt])).trans (List.map_id _)
    rwa [d]
  push Not at h
  obtain ⟨y,t,u⟩ := h
  obtain ⟨j,o,c⟩ := r
  have b : B.InBlock i y := ⟨u,(e _ (m _ t)).le.trans p.2⟩
  have eq := (o _ t).unique b
  subst j
  refine ⟨i,?_,?_⟩
  · intro z v
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp v
    exact s _ (m _ hx) (o _ hx).1
  · have f := w _ _ c (by
      intro z v
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp v
      exact ⟨x,m _ hx,(o _ hx).1,rfl⟩)
    rw [List.map_map] at f ⊢
    have d : ys.map (down (B.base i) ∘ B.act i g)=ys.map (g ∘ down (B.base i)) :=
      List.map_congr_left fun z v=>by simp [act,(o _ v).1,lower]
    rwa [d]
end Blocks


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.no_limit
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.internal
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.InBlock.unique
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.down_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.ptr
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.preserve
