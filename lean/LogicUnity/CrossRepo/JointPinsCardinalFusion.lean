import LogicUnity.CrossRepo.JointPinsCardinalTupleArrays

/-!
# Combining different sets of good coordinates

Each finite test can have a separate threshold at each first
coordinate. What matters is the number of distinct measure-one
sets on whose tails the tests work. Two applications of the gap
recursion keep precisely the two free target coordinates.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
namespace Traces

variable {α : Type u} {A : Set (Set Ω)} {n : ℕ}

theorem promote (H : α → Set Ω) (F : α → Set I) (h : Hits M n A)
    (base : ∀ B ⊆ A, Hits M 0 B → ∃ g, Function.LeftInverse g (kShift M) ∧
      ∀ i, H i ∈ B → DiagramOn (F i) g) :
    ∃ r, (∀ z, r (kShift M z) = Direct.advance M n z) ∧ ∀ i, H i ∈ A → DiagramOn (F i) r := by
  classical
  induction n generalizing A with
  | zero =>
    obtain ⟨g,m,d⟩ := base A (Set.Subset.rfl) h
    refine ⟨g,fun z => ?_,d⟩
    rw [m z,Direct.advance]
    exact (shift_id M _).symm
  | succ n ih =>
    obtain ⟨B,v,w⟩ := hits_succ.mp h
    choose G inv good using fun a => ih (v a).2
      (fun C u => base C (u.trans (v a).1))
    choose r t using fun p => assemble fun a => G a p
    refine ⟨r,fun z => ?_,fun i m => (slice_iff G t).mpr ?_⟩
    · have e : Direct.advance M (n+1) z = up M (Direct.advance M n z) := by
        rw [up,Direct.advance,Direct.advance,←shift_comp]
        rfl
      rw [e]
      apply slice_eq_iff.mpr
      refine Filter.mem_of_superset (M.U.inter_mem (t (kShift M z)) (slice_up (Direct.advance M n z))) ?_
      rintro a ⟨l,q⟩
      exact (Eq.trans l (inv a z)).trans (Eq.symm q)
    intro L p
    exact Filter.mem_of_superset (w _ m) fun a u => (good a i u).restrict p

variable {F : Set (IterUlt M)} {G : Ω → IterUlt M → IterUlt M}

def part {F : Set I} (B : Finset F) := Subtype.val '' (B : Set F)

theorem by_tails (b : #F < Order.cof D)
    (inv : ∀ a, Function.LeftInverse (G a) (up M))
    (H : Finset F → Set Ω) (h : ∀ B, H B ∈ M.U) (size : #(Set.range H) < gapSize M 2)
    (w : ∀ B, {a | ∃ c, ∀ y ∈ H B, c < y →
      DiagramOn (part B) (array (fun _ => G) a y)} ∈ M.U) :
    Signed F := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let Q (B : Finset F) (a c : Ω) := ∀ y ∈ H B, c < y →
    DiagramOn (part B) (array (fun _ => G) a y)
  have l (B : Finset F) (a : Ω) : ∃ c, (∃ z, Q B a z) → Q B a c := by
    by_cases m : ∃ z, Q B a z
    · exact ⟨m.choose,fun _ => m.choose_spec⟩
    exact ⟨d,fun p => (m p).elim⟩
  choose c hc using l
  obtain ⟨f,t⟩ := unary_bound (piece_bound b) c
  let club := {y | ∀ x < y, f x < y}
  have large : club ∈ M.U := M.diag (fun x => Set.Ioi (f x)) (fun _ => M.tail _)
  let T (B : Finset F) := H B ∩ club
  have hit : Hits M 2 (Set.range T) := by
    have eq : Set.range T = (fun S => S ∩ club) '' Set.range H :=
      (Set.range_comp (fun S => S ∩ club) H)
    apply hits_small
    · rw [eq]
      exact mk_image_le.trans_lt size
    rintro _ ⟨B,rfl⟩
    exact M.U.inter_mem (h B) large
  have step (A : Set (Set Ω)) (_ : A ⊆ Set.range T) (hit : Hits M 0 A) :
      ∃ g, Function.LeftInverse g (kShift M) ∧ ∀ B, T B ∈ A → DiagramOn (part B) g := by
    obtain ⟨p,v,u⟩ := hits_zero.mp hit
    let J (a : Ω) := array (fun _ => G) a (p a)
    choose g e using fun x => assemble fun a => J a x
    refine ⟨g,?_,fun B m => (slice_iff J e).mpr ?_⟩
    · intro z
      apply slice_eq_iff.mpr
      refine Filter.mem_of_superset (M.U.inter_mem (e (kShift M z)) (slice_k z)) ?_
      rintro a ⟨l,q⟩
      exact (Eq.trans l (congrArg (G (p a)) q)).trans (inv _ (slice z a))
    intro L q
    refine Filter.mem_of_superset (M.U.inter_mem (M.U.inter_mem v (u _ m))
      (M.U.inter_mem (w B) (unary_lt.mp (t B)))) ?_
    rintro a ⟨⟨j,k⟩,r,z⟩
    exact (hc B a r (p a) k.1 (lt_trans z (k.2 a j))).restrict q
  obtain ⟨r,u,v⟩ := promote T part hit step
  refine ⟨r,from_finite ?_,fun z => (u z).trans (Direct.two M z)⟩
  intro B m
  let L := B.attach.image (fun x => (⟨x.val,m x.property⟩ : F))
  refine (v L (Set.mem_range_self L)).restrict ?_
  intro x p
  exact ⟨⟨x,m p⟩,Finset.mem_image.mpr ⟨⟨x,p⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.promote
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.by_tails
