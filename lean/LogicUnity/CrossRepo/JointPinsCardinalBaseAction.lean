import LogicUnity.CrossRepo.JointPinsCardinalBaseUnion

/-!
# Relabelling the complete ground hull

Two presentations of a point agree after every increasing relabelling
of the selected set. The resulting action is functorial and is read
at each point using only finitely many labels.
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

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)

local notation "Y" => arena H D
variable (a : Map D r)


noncomputable def readAt (w : Good D t) (x : H) : Y := ⟨sample t x,belongs w x⟩

theorem present (x : Y) : ∃ t, ∃ w : Good D t, ∃ z : H, readAt w z = x := by
  obtain ⟨u,l,b,e⟩ := x.property
  exact ⟨u,l,b,Subtype.ext e⟩

noncomputable def relabel (H : Set I) (a : Map D r) (x : arena H D) : arena H D :=
  let e := present x
  readAt (a.good e.choose_spec.choose) e.choose_spec.choose_spec.choose

include v a

theorem pair (w : Good D t) (l : Good D u) (x : H)
    (m : ∀ i < (rep x.val).arity, t i ∈ Set.range u) :
    ∃ z : H, sample u z = sample t x ∧ sample (r ∘ u) z = sample (r ∘ t) x := by
  obtain ⟨p,b,e⟩ := subindex w.1 l.1 m
  exact ⟨v.act b x,(v.reindex l b x).trans (sample_agree x e),
    (v.reindex (a.good l) b x).trans (sample_agree x fun i k => congrArg r (e i k))⟩

theorem unique (w : Good D t) (l : Good D u) (x z : H)
    (e : sample t x = sample u z) : sample (r ∘ t) x = sample (r ∘ u) z := by
  classical
  obtain ⟨y,d,b⟩ := covers v.large (band t (rep x.val).arity ∪ band u (rep z.val).arity)
    (fun k m => (Finset.mem_union.mp m).elim (band_mem w k) (band_mem l k))
  obtain ⟨X,q,p⟩ := pair v a w d x
    (fun _ m => b _ (Finset.mem_union_left _ (band_at t m)))
  obtain ⟨Z,g,f⟩ := pair v a l d z
    (fun _ m => b _ (Finset.mem_union_right _ (band_at u m)))
  have j := (v.elementary d).mono.injective (q.trans (e.trans g.symm))
  exact p.symm.trans ((congrArg (sample (r ∘ y)) j).trans f)

theorem act (w : Good D t) (x : H) :
    relabel H a (readAt w x) = readAt (a.good w) x := by
  let e := present (readAt w x)
  exact Subtype.ext (unique v a e.choose_spec.choose w e.choose_spec.choose_spec.choose x
    (congrArg Subtype.val e.choose_spec.choose_spec.choose_spec))

theorem comp (b : Map D h) :
    relabel H (a.comp b) = relabel H a ∘ relabel H b := by
  funext x
  obtain ⟨t,w,z,rfl⟩ := present x
  rw [act v (a.comp b),Function.comp_apply,act v b,act v a]
  rfl

omit a in
theorem identity (b : Map D id) : relabel H b = id := by
  funext x
  obtain ⟨t,w,z,rfl⟩ := present x
  rw [act v b]
  rfl

theorem on_seed (x : Ω) (m : x ∈ D) :
    (relabel H a ⟨x,seed_subset v m⟩).val = r x := by
  obtain ⟨t,w,rfl⟩ := starts v.large m
  have e : (⟨t 0,seed_subset v m⟩ : Y) = readAt w (v.point 0) := Subtype.ext (v.seed w 0).symm
  rw [e,act v a]
  exact v.seed (a.good w) 0

theorem agree (b : Map D h) :
    relabel H a = relabel H b ↔ Set.EqOn r h D := by
  constructor
  · intro e x m
    exact (on_seed v a x m).symm.trans ((congrArg (fun f : Y → Y =>
      (f ⟨x,seed_subset v m⟩).val) e).trans (on_seed v b x m))
  intro e
  funext x
  obtain ⟨t,w,z,rfl⟩ := present x
  rw [act v a,act v b]
  exact Subtype.ext (sample_agree _ fun i _ => e (w.2 i))

omit a in
theorem together (F : Finset Y) :
    ∃ t, ∃ w : Good D t, ∃ g : Y → H, ∀ x ∈ F, readAt w (g x) = x := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  obtain ⟨t,w,b⟩ := finite v (F.image Subtype.val) (by
    intro x m
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
    exact y.property)
  refine ⟨t,w,Function.invFun (readAt w : H → Y),fun x m => ?_⟩
  obtain ⟨z,e⟩ := b _ (Finset.mem_image_of_mem _ m)
  exact Function.invFun_eq (f:=readAt w) ⟨z,Subtype.ext e⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.present
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.on_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.together


/-!
# Signed elementary actions on the union

One finite chart suffices to compare a formula or a row before
and after relabelling. The same argument proves invariance for
each requested finitary predicate on the original ground order.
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

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)

local notation "Y" => arena H D
variable (a : Map D r)


theorem readAt_elementary (w : Good D t) (e : Checks M d H D R) :
    Elementary (readAt w : H → Y) := by
  intro φ z
  exact ((native e).incl φ (readAt w ∘ z)).symm.trans (e.elementary w φ z)

theorem readAt_signs (w : Good D t) (e : Checks M d H D R) (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (readAt w ∘ x) (readAt w ∘ y) :=
  (e.pins_at w n x y).trans ((native e).rows n (readAt w ∘ x) (readAt w ∘ y)).symm

include v a

theorem elementary : Elementary (relabel H a) := by
  intro φ x
  obtain ⟨u,l,g,e⟩ := together v ((Finset.range (bd φ)).image x)
  have k (i) (m : i < bd φ) : (readAt l ∘ (g ∘ x)) i = x i :=
    e _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr m))
  have z (i) (m : i < bd φ) : (readAt (a.good l) ∘ (g ∘ x)) i = relabel H a (x i) :=
    (act v a l _).symm.trans (congrArg _ (k i m))
  exact (sat_congr φ z).symm.trans ((readAt_elementary (a.good l) v φ _).trans
    ((readAt_elementary l v φ _).symm.trans (sat_congr φ k)))

theorem signs (n : ℕ) (x y : ℕ → Y) :
    E n x y ↔ E n (relabel H a ∘ x) (relabel H a ∘ y) := by
  classical
  obtain ⟨u,l,g,e⟩ := together v
    (((Finset.range (n+1)).image x) ∪ ((Finset.range (n+1)).image y))
  have X (i) (m : i ≤ n) : (readAt l ∘ (g ∘ x)) i = x i :=
    e _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr
      (Nat.lt_succ_of_le m))))
  have Z (i) (m : i ≤ n) : (readAt l ∘ (g ∘ y)) i = y i :=
    e _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_range.mpr
      (Nat.lt_succ_of_le m))))
  have b (i) (m : i ≤ n) : (readAt (a.good l) ∘ (g ∘ x)) i = relabel H a (x i) :=
    (act v a l _).symm.trans (congrArg _ (X i m))
  have c (i) (m : i ≤ n) : (readAt (a.good l) ∘ (g ∘ y)) i = relabel H a (y i) :=
    (act v a l _).symm.trans (congrArg _ (Z i m))
  exact (ground_rows X Z).symm.trans ((readAt_signs l v _ _ _).symm.trans
    ((readAt_signs (a.good l) v _ _ _).trans (ground_rows b c)))

theorem extra (i : ι) (x : ℕ → Y) : Subtype.val ∘ x ∈ (R i).truth ↔
    Subtype.val ∘ (relabel H a ∘ x) ∈ (R i).truth := by
  obtain ⟨u,l,g,e⟩ := together v ((Finset.range (R i).width).image x)
  have k (j) (m : j < (R i).width) : (readAt l ∘ (g ∘ x)) j = x j :=
    e _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr m))
  have z (j) (m : j < (R i).width) : (readAt (a.good l) ∘ (g ∘ x)) j = relabel H a (x j) :=
    (act v a l _).symm.trans (congrArg _ (k j m))
  have b := (v.extra l i (g ∘ x)).symm.trans (v.extra (a.good l) i (g ∘ x))
  constructor
  · intro h
    exact (R i).finite _ _ (fun j m => congrArg Subtype.val (z j m))
      (b.mp ((R i).finite _ _ (fun j m => congrArg Subtype.val (k j m).symm) h))
  intro h
  exact (R i).finite _ _ (fun j m => congrArg Subtype.val (k j m))
    (b.mpr ((R i).finite _ _ (fun j m => congrArg Subtype.val (z j m).symm) h))

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.readAt_elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.readAt_signs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.signs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.extra

