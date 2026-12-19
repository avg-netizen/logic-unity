import LogicUnity.CrossRepo.JointPinsSmallHull
import LogicUnity.CrossRepo.JointPinsInvariance
import LogicUnity.CrossRepo.RealizeElementaryBack

/-!
# Native suborders for the two systems together

Four kinds of choices suffice for the inclusion and the descent of
movers. These are the existing E and I choices, existential witnesses
for the image language, and copies respecting a prescribed finite graph.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega FactLogic Cardinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

structure CopyTo (c : X) (L K N : List X) (g : X → X) : Prop where
  order : ∀ x ∈ L, ∀ y ∈ L, x < y → g x < g y
  graph : K.map g = N
  bound : ∀ x ∈ L, g x < c
  rows : ∀ n x y, E n x y → (∀ i ≤ n, x i ∈ L ∧ y i ∈ L) → E n (g ∘ x) (g ∘ y)

def CopyClosed (B : Set X) :=
  ∀ c ∈ B, ∀ L K N : List X, (∀ x ∈ L, x ∈ B) → (∀ x ∈ K, x ∈ B) →
    (∀ x ∈ N, x ∈ B) → (∃ g, CopyTo c L K N g) →
    ∃ g, CopyTo c L K N g ∧ ∀ x ∈ L, g x ∈ B

structure Native (B : Set X) : Prop where
  pins : Closed (Subtype.val : B → X)
  images : ImageInvariance.ClosedI (Subtype.val : B → X)
  incl : Elementary (Subtype.val : B → X)
  copies : CopyClosed B

def Skolem (B : Set X) := ∀ φ (v : ℕ → B), (∃ x, Sat φ (push x (Subtype.val ∘ v))) →
  ∃ x ∈ B, Sat φ (push x (Subtype.val ∘ v))

theorem elementary_of_skolem {B : Set X}
    (h : ImageInvariance.ClosedI (Subtype.val : B → X)) (w : Skolem B) :
    Elementary (Subtype.val : B → X) := by
  intro φ
  induction φ with
  | lt => exact fun _ => Iff.rfl
  | eq => exact fun _ => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | fact L l =>
    intro v
    rw [Sat,Sat,←List.map_map]
    exact (ImageInvariance.hull_fact h _ _).symm
  | neg φ ih => exact fun v => not_congr (ih v)
  | and φ ψ a b => exact fun v => and_congr (a v) (b v)
  | ex φ ih =>
    intro v
    have p (x : B) : Subtype.val ∘ push x v = push x.val (Subtype.val ∘ v) := by
      funext i
      cases i <;> rfl
    rw [Sat,Sat]
    constructor
    · intro m
      obtain ⟨x,hx,e⟩ := w φ v m
      exact ⟨⟨x,hx⟩,(ih _).mp ((p ⟨x,hx⟩).symm ▸ e)⟩
    rintro ⟨x,e⟩
    exact ⟨x.val,(p x) ▸ ((ih _).mpr e)⟩

noncomputable def pinsOp (d : X) (n : ℕ) (L K N : List X) : List X :=
  (JointPins.answer d (n,L,K,N.toFinset)).toList

theorem pins_of_stable {B : Set X} (d : X) (v : ∀ n L K N, (∀ x ∈ L, x ∈ B) →
    (∀ x ∈ K, x ∈ B) → (∀ x ∈ N, x ∈ B) → ∀ x ∈ pinsOp d n L K N, x ∈ B) :
    Closed (Subtype.val : B → X) := by
  classical
  apply closed_of_coded d
  intro n x y F
  let seg (z : ℕ → B) := (List.range (n+1)).map (Subtype.val ∘ z)
  have low (z : ℕ → B) (i) (hi : i ≤ n) : (seg z).getD i d = (z i).1 := by
    simp only [seg,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hi)]
    rfl
  have m (z : ℕ → B) (a) (j : a ∈ seg z) : a ∈ B := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp j
    exact (z i).property
  refine ⟨seg x,seg y,low x,low y,?_⟩
  have t := v n _ _ (F.image Subtype.val).toList (m x) (m y) (by
    intro a j
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp j)
    exact p.property)
  simp only [pinsOp,Finset.toList_toFinset,Finset.mem_toList] at t
  exact fun _ a => t _ a

noncomputable def formulaOp (d : X) (φ : Fm) (L : List X) : X :=
  wit φ d (fun i => L.getD i d)

theorem skolem_of_stable {B : Set X} (d : X)
    (v : ∀ φ L, (∀ x ∈ L, x ∈ B) → formulaOp d φ L ∈ B) : Skolem B := by
  intro φ w h
  let L := (List.range (bd φ)).map (Subtype.val ∘ w)
  have l : ∀ x ∈ L, x ∈ B := by
    intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact (w i).property
  have e (x) : Sat φ (push x (Subtype.val ∘ w)) ↔ Sat φ (push x (fun i => L.getD i d)) := by
    apply sat_congr
    rintro (_|i) b
    · rfl
    simp only [push,L,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (by omega : i < bd φ)]
    rfl
  exact ⟨formulaOp d φ L,v _ _ l,(e _).mpr (wit_spec ((exists_congr e).mp h))⟩

open Classical in
noncomputable def copyOp (A K N : List X) : List X :=
  match A with
  | [] => []
  | c :: L => if h : ∃ g, CopyTo c L K N g then L.map h.choose else []

theorem copy_of_stable {B : Set X} (v : ∀ L K N, (∀ x ∈ L, x ∈ B) →
    (∀ x ∈ K, x ∈ B) → (∀ x ∈ N, x ∈ B) → ∀ x ∈ copyOp L K N, x ∈ B) :
    CopyClosed B := by
  intro c hc L K N l k n h
  have e := v (c::L) K N (by
    intro x j
    exact (List.mem_cons.mp j).elim (fun u => u.symm ▸ hc) (l x)) k n
  rw [copyOp,dif_pos h] at e
  exact ⟨h.choose,h.choose_spec,fun _ i => e _ (List.mem_map_of_mem i)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.elementary_of_skolem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.pins_of_stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.skolem_of_stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.copy_of_stable
