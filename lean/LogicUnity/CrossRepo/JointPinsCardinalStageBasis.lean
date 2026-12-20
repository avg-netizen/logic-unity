import LogicUnity.CrossRepo.JointPinsCardinalStageChart

/-!
# Finite amalgamation over an arbitrary set of labels

Containing every old seed suffices for every finite family to
fit into one chart. The entire union has the size of its labels
when the set of names is countable.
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


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}

def Basis (X : Set I) := ∀ i, s i ∈ X

def hull (A : Atlas M H) (X : Set I) :=
  {y | ∃ w, Good X w ∧ ∃ x : H, A.build x w = y}

theorem mem (A : Atlas M H) (h : Good X w) (x : H) :
    A.build x w ∈ hull A X := ⟨w,h,x,rfl⟩

theorem subset (A : Atlas M H) (m : X ⊆ Z) : hull A X ⊆ hull A Z := by
  rintro _ ⟨w,h,x,rfl⟩
  exact mem A (h.mono m) x

noncomputable def point (a : Good X w) (x : H) (A : Atlas M H) : hull A X :=
  ⟨A.build x w,mem A a x⟩

theorem has (b : Basis X) (x : I) (m : x ∈ X) : ∃ w, Good X w ∧ w 0 = x := by
  obtain ⟨i,l⟩ := RealizePair.seed_cofinal M x
  let f := fun n : ℕ => s (i+n)
  have k : StrictMono f := (seed_strictMono M).comp
    (show StrictMono (fun n : ℕ => i+n) from fun _ _ r => Nat.add_lt_add_left r _)
  refine ⟨FactLogic.push x f,⟨strictMono_nat_of_lt_succ ?_,?_⟩,rfl⟩
  · rintro (_|n)
    · exact l
    exact k (Nat.lt_succ_self _)
  rintro (_|n)
  · exact m
  exact b _

theorem cover (b : Basis X) (F : Finset I) (m : ∀ x ∈ F, x ∈ X) :
    ∃ z, Good X z ∧ ∀ x ∈ F, x ∈ Set.range z := by
  classical
  let G := insert (s 0) F
  have l : G.Nonempty := ⟨s 0,Finset.mem_insert_self _ _⟩
  have u (x) (e : x ∈ G) : x ∈ X := (Finset.mem_insert.mp e).elim
    (fun q => q.symm ▸ b 0) (m x)
  obtain ⟨i,v⟩ := RealizePair.seed_cofinal M (G.max' l)
  obtain ⟨w,k,e⟩ := has b _ (b i)
  let f : Fin G.card ↪o I := G.orderEmbOfFin rfl
  have g (i) : f i ∈ G := G.orderEmbOfFin_mem _ i
  let t (i : ℕ) := if c : i < G.card then f ⟨i,c⟩ else w i
  refine ⟨t,⟨fun i j a => ?_,fun i => ?_⟩,fun x h => ?_⟩
  · unfold t
    split_ifs with u v'
    · exact f.strictMono (show (⟨i,u⟩ : Fin G.card) < ⟨j,v'⟩ from a)
    · exact (Finset.le_max' G _ (g _)).trans_lt
        (v.trans_le (e.symm.trans_le (k.1.monotone (Nat.zero_le j))))
    · omega
    exact k.1 a
  · unfold t
    split
    · exact u _ (g _)
    exact k.2 i
  have p : x ∈ Set.range f := by
    rw [show f = G.orderEmbOfFin rfl from rfl,Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem h
  obtain ⟨i,rfl⟩ := p
  exact ⟨i.val,by simp [t,i.isLt]⟩

theorem basis (v : Pointed A g) (b : Basis X) : Basis (hull A X) := by
  intro i
  exact ⟨s,⟨seed_strictMono M,b⟩,A.point i,(label v (seed_strictMono M) i).trans
    (Full.Thin.fixes g i)⟩

theorem count (l : ℵ₀ ≤ c) (n : #H ≤ c) (d : #X ≤ c) : #(hull A X) ≤ c := by
  let f (p : H × List X) := A.build p.1 (fun i => (p.2.map Subtype.val).getD i (s 0))
  have k : hull A X ⊆ Set.range f := by
    rintro _ ⟨w,h,x,rfl⟩
    let L := (List.range (span x)).map (fun i => (⟨w i,h.2 i⟩ : X))
    refine ⟨(x,L),finite _ _ ?_⟩
    intro i b
    change (L.map Subtype.val).getD i (s 0) = _
    simp [L,List.getD_eq_getElem?_getD,List.getElem?_range b]
  refine (mk_le_mk_of_subset k).trans (mk_range_le.trans ?_)
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le l n ((mk_list_le_max X).trans (max_le l d))

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.subset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.has
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.basis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.count
