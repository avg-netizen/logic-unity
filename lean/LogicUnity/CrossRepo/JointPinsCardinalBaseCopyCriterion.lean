import LogicUnity.CrossRepo.JointPinsCardinalBaseOrderCopy

/-!
# Exact order criterion for simultaneous symmetric copies

The universal support size of copies, even with prescribed seed
profiles and every extra symmetry at once, is unchanged if one
requires only an order retraction on arbitrary subsets of that
size. The right side has no formula, row or closure predicates.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


open RealizePair (slots)
variable {F K : Set (IterUlt M)} {A : Atlas M H} {g : Ω → Ω}
variable {C : Atlas.Code A} {f : IterUlt M → IterUlt M}
variable {e : ℕ → IterUlt M} {r : ℕ → ℕ}
variable {d' : Full.Placement p e}

theorem forget (v : PairSlots.Reflect F) (m : F ⊆ K) {h : K → I}
    (k : Full.Copy p e K h) : ∃ f, OrderCopy k.place F f := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let a : F → K := Set.inclusion m
  let p' := shift M _ k.blocks.mono
  let f (x : I) := if t : x ∈ F then h (a ⟨x,t⟩) else Function.invFun p' x
  have b (x : F) : f x.val = h (a x) := dif_pos x.property
  have d : f ∘ s = h ∘ k.point := funext fun i => b (v.point i)
  refine ⟨f,⟨?_,?_,?_,?_⟩⟩
  · intro x u y w t
    exact (b ⟨x,u⟩).trans_lt ((k.elementary.mono (show a ⟨x,u⟩ < a ⟨y,w⟩ from t)).trans_eq
      (b ⟨y,w⟩).symm)
  · intro x
    by_cases g : p' x ∈ F
    · let y : F := ⟨x,v.reflects k.blocks.mono _ g⟩
      exact (b (v.act k.blocks.mono y)).trans (k.back (a y))
    exact (dif_neg g).trans (Function.leftInverse_invFun
      (shift_strictMono M _ k.blocks.mono).injective x)
  · rw [d]
    exact ⟨k.points,k.across⟩
  intro q r u w l x i
  let X : F := ⟨x,i⟩
  exact (b (v.act u X)).trans (((k.along u w).mpr l (a X)).trans
    (congrArg (shift M r w) (b X).symm))

def OrderRoom (t : Full.Placement p e) (c : Cardinal.{u}) :=
  ∀ F : Set I, #F ≤ c → ∃ f, OrderCopy t F f

def CopyRoom (p : ℕ → ℕ) (e : ℕ → I) (c : Cardinal.{u}) :=
  ∀ F : Set I, #F ≤ c → ∃ H : Set I, F ⊆ H ∧ #H ≤ c ∧ PairSlots.Reflect H ∧
    ∃ f : H → I, Full.Copy p e H f

theorem OrderRoom.on_hull (h : OrderRoom d' c) (l : ℵ₀ ≤ c) (b : #F ≤ c) (v : SeedHull F) :
    ∃ f : F → I, Full.Copy p e F f := by
  obtain ⟨H,A,g,u⟩ := pointed M
  obtain ⟨C,w⟩ := Atlas.Code.marked u
  obtain ⟨f,k⟩ := h (C.support F) (C.size.trans (max_le l b))
  exact ⟨_,k.signed u w v⟩

theorem equivalence (d' : Full.Placement p e) (l : ℵ₀ ≤ c) :
    CopyRoom p e c ↔ OrderRoom d' c := by
  constructor
  · intro w F b
    obtain ⟨H,t,d,v⟩ := PairSlots.reflect_hull l b
    obtain ⟨K,m,_,_,h,u⟩ := w H d
    obtain ⟨f,z⟩ := forget v m u
    exact ⟨f,⟨z.mono.mono t,z.inverse,z.profile,fun a b e x m => z.along a b e _ (t m)⟩⟩
  intro h F b
  obtain ⟨H,t,d,v⟩ := PairSlots.reflect_hull l b
  exact ⟨H,t,d,v,h.on_hull l d v.toSeedHull⟩

theorem all_copies (d' : Full.Placement p e) (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → SeedHull F → ∃ f : F → I, Full.Copy p e F f) ↔ OrderRoom d' c := by
  refine ⟨fun h => (equivalence d' l).mp (fun F b => ?_),fun h _ => h.on_hull l⟩
  obtain ⟨H,t,d,v⟩ := PairSlots.reflect_hull l b
  exact ⟨H,t,d,v,h H d v.toSeedHull⟩

theorem upper (h : OrderRoom d' c) (l : ℵ₀ ≤ c) :
    p = id ∨ c < Order.cof (Set.Iio (s 1)) := by
  apply ((Families.Blocks.every_frame M l p).mp _).2.2
  intro F b
  obtain ⟨K,m,t,_,f,w⟩ := (equivalence d' l).mpr h F b
  exact ⟨K,m,t,f,w.toFrame⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.forget
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.OrderRoom.on_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.equivalence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.all_copies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.upper
