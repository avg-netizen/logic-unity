import LogicUnity.CrossRepo.JointPinsCardinalExpanded

/-!
# A single binary relation detects every gap obstruction

A parameter at one future seed codes all bits below it. The parameter
is in the range of the old shift, so its image is prescribed. A
binary test between the omitted slot and this parameter reads the
corresponding lifted unary predicate on any proposed image.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Direct

structure Coding (Ω : Type u) [LinearOrder Ω] where
  rel : Ω → Ω → Prop
  code : Set Ω → Ω → Ω
  reads : ∀ T x y, x < y → (rel x (code T y) ↔ x ∈ T)

include M in
theorem coding : Nonempty (Coding Ω) := by
  classical
  haveI := infinite_base M
  obtain ⟨p⟩ : Nonempty ((Ω × Ω) ↪ Ω) := by
    change #(Ω × Ω) ≤ #Ω
    rw [mk_prod,lift_id]
    exact mul_le_of_le (aleph0_le_mk Ω) le_rfl le_rfl
  choose e b h using bounded_codes M
  let part (T : Set Ω) (y : Ω) : Parts y := ⟨T ∩ Set.Iio y,Set.inter_subset_right⟩
  let rel (x a : Ω) := ∃ y, ∃ H : Parts y, p (y,e y H) = a ∧ x ∈ H.val
  refine ⟨⟨rel,fun T y => p (y,e y (part T y)),fun T x y l => ?_⟩⟩
  refine ⟨?_,fun t => ⟨y,part T y,rfl,t,l⟩⟩
  rintro ⟨z,H,q,t⟩
  have j := p.injective q
  obtain rfl : z = y := congrArg Prod.fst j
  have v : H = part T z := (e z).injective (congrArg Prod.snd j)
  rw [v] at t
  exact t.1

namespace Coding
variable (C : Coding Ω) {n : ℕ} {T : Set Ω} {x : IterUlt M}

def marker (M : NormalMeasure Ω) (n : ℕ) (T : Set Ω) := unaryAt M n (C.code T)

theorem read (h : x < s n) :
    Related C.rel x (C.marker M n T) ↔ MemLift M T x := by
  have q : AE M {w | C.rel (val x w) (val (C.marker M n T) w) ↔ val x w ∈ T} := by
    refine ((((lt_iff_ae _ _).mp h).inter (val_seed n)).inter
      (unary_value M n (C.code T))).mono ?_
    rintro w ⟨⟨l,u⟩,v⟩
    change C.rel _ (val (C.marker M n T) w) ↔ _
    rw [show val (C.marker M n T) w = C.code T (w n) from v]
    exact C.reads _ _ _ (lt_of_lt_of_eq l u)
  rw [lift_ae]
  exact ⟨fun t => (AE.inter t q).mono fun _ r => r.2.mp r.1,
    fun t => (t.inter q).mono fun _ r => r.2.mpr r.1⟩

def scene (M : NormalMeasure Ω) (A : Set (Set Ω)) : Set (IterUlt M) :=
  insert (seed 0) (insert (seed 1) (insert (seed 2) (C.marker M 2 '' A)))

def one (_ : PUnit.{u+1}) : Extra Ω := binary C.rel

variable {A : Set (Set Ω)}

theorem shape (M : NormalMeasure Ω) (A : Set (Set Ω)) :
    C.scene M A ⊆ insert (seed (M:=M) 1) (Set.range (kShift M)) := by
  rintro _ (rfl|rfl|rfl|⟨T,_,rfl⟩)
  · exact .inr ⟨_,k_seed0 M⟩
  · exact .inl rfl
  · exact .inr ⟨_,k_seed_succ M 0⟩
  exact .inr ⟨C.marker M 1 T,shift_unaryAt _ _ skipSecond_strict _ _⟩

theorem size (M : NormalMeasure Ω) (l : ℵ₀ ≤ #A) : #(C.scene M A) ≤ #A := by
  have z : 1 ≤ #A := one_le_aleph0.trans l
  exact mk_insert_le.trans (add_le_of_le l (mk_insert_le.trans (add_le_of_le l
    (mk_insert_le.trans (add_le_of_le l mk_image_le z)) z)) z)

theorem necessary (h : Expanded n C.one (C.scene M A)) (u : ∀ T ∈ A, T ∈ M.U) :
    Hits M n A := by
  obtain ⟨f,d,w,e⟩ := h
  have a : s 0 ∈ C.scene M A := .inl rfl
  have b : s 1 ∈ C.scene M A := .inr (.inl rfl)
  have c : s 2 ∈ C.scene M A := .inr (.inr (.inl rfl))
  have l := (d.order a b).mp (seed_strictMono M Nat.zero_lt_one)
  have r := (d.order b c).mp (seed_strictMono M (Nat.lt_succ_self 1))
  have l' : f (s 0) = s n := by
    rw [←k_seed0 M,w,advance,shift_seed,zero_add]
  have r' : f (s 2) = s (n+1) := by
    rw [←k_seed_succ M 0,w,advance,shift_seed,add_comm 1]
  rw [l'] at l
  rw [r'] at r
  refine ⟨f (s 1),l,r,fun H m => ?_⟩
  have v : C.marker M 2 H ∈ C.scene M A :=
    .inr (.inr (.inr (Set.mem_image_of_mem _ m)))
  have j : f (C.marker M 2 H) = C.marker M (n+1) H := by
    have k : kShift M (C.marker M 1 H) = C.marker M 2 H :=
      shift_unaryAt _ _ skipSecond_strict _ _
    rw [←k,w,advance,marker,shift_unaryAt,marker,add_comm 1 n]
  have g := binary_at (C:=C.rel) e b v
  rw [j] at g
  exact (C.read r).mp (g.mp ((C.read (seed_strictMono M (Nat.lt_succ_self 1))).mpr
    ((memLift_seed M H 1).mpr (u H m))))

end Coding
end Direct

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.coding
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.necessary
