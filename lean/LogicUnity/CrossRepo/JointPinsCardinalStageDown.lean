import LogicUnity.CrossRepo.JointPinsCardinalStageSmall

/-!
# A countable reflection lemma for the whole union

Close a countable subset of the ambient iterate simultaneously
under term formation, under taking labels of chosen presentations,
and under the witness operations of the intrinsic union. Its
intersection with the union is exactly the union on the smaller
set of labels. It is native in the original union.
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

noncomputable def code (A : Atlas M H) (x : H) (L : List I) :=
  A.build x (fun i => L.getD i (s 0))

theorem decode (A : Atlas M H) (x : H) (w : ℕ → I) :
    code A x ((List.range (span x)).map w) = A.build x w := by
  apply finite
  intro i b
  simp [List.getD_eq_getElem?_getD,List.getElem?_range b]

theorem closed_under (v : ∀ x : H, ∀ L : List I, (∀ y ∈ L, y ∈ F) → code A x L ∈ F) :
    hull A F ⊆ F := by
  rintro _ ⟨w,u,x,rfl⟩
  rw [←decode A x w]
  refine v _ _ ?_
  intro y m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact u.2 i

theorem down (A : Atlas M H) (a : H.Countable) (b : Basis X) (l : F.Countable) :
    ∃ P : Set I, F ⊆ P ∧ P.Countable ∧ Basis P ∧
      hull A (X ∩ P) = hull A X ∩ P ∧
      Native {x : hull A X | x.val ∈ P} := by
  classical
  haveI := a.to_subtype
  let Y := hull A X
  let d : Y := point (show Good X s from ⟨seed_strictMono M,b⟩) (A.point 0) A
  let j (x : I) : Y := if m : x ∈ Y then ⟨x,m⟩ else d
  have eq : j ∘ (Subtype.val : Y → I) = id := by
    funext x
    exact dif_pos x.property
  choose f k t e using fun x : Y => Read.present x
  let op : H ⊕ ULift.{u} ℕ ⊕ ULift.{u} Need → List I → List I → List I → List I :=
    Sum.elim (fun x L _ _ => [code A x L]) (Sum.elim
      (fun i L _ _ => L.map fun z => f (j z) i.down)
      (fun i L K N => (witness d i.down (L.map j) (K.map j) (N.map j)).map Subtype.val))
  let V := F ∪ Set.range s
  have m : V.Countable := l.union (Set.countable_range _)
  obtain ⟨P,y,n,u⟩ := small_hull (κ:=ℵ₀) le_rfl mk_le_aleph0 op
    (le_aleph0_iff_set_countable.mpr m)
  have cp : hull A P ⊆ P := closed_under (fun x L w =>
    u (.inl x) L [] [] w (by simp) (by simp) _ List.mem_cons_self)
  refine ⟨P,Set.subset_union_left.trans y,le_aleph0_iff_set_countable.mp n,
    fun i => y (Or.inr (Set.mem_range_self i)),?_,?_⟩
  · apply Set.Subset.antisymm
    · exact Set.subset_inter (subset _ Set.inter_subset_left) ((subset _ Set.inter_subset_right).trans cp)
    rintro z ⟨c,g⟩
    let p : Y := ⟨z,c⟩
    refine ⟨f p,⟨(k p).1,fun i => ⟨(k p).2 i,?_⟩⟩,t p,e p⟩
    apply u (.inr (.inl ⟨i⟩)) [p.val] [] [] (by simpa using g) (by simp) (by simp)
    have w : j p.val = p := congrFun eq p
    simp [op,w]
  apply native_of_witness d
  intro q L K N h l n x z
  have p (T : List Y) (r : ∀ x ∈ T, x.val ∈ P) : ∀ x ∈ T.map Subtype.val, x ∈ P := by
    intro y m
    obtain ⟨w,h',rfl⟩ := List.mem_map.mp m
    exact r _ h'
  refine u (.inr (.inr ⟨q⟩)) _ _ _ (p L h) (p K l) (p N n) x.val ?_
  simp only [op,Sum.elim_inr,List.map_map,eq,List.map_id_fun]
  exact List.mem_map_of_mem z

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.decode
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.closed_under
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.down
