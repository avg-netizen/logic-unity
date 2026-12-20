import LogicUnity.CrossRepo.JointPinsCardinalFamilyHierarchy

/-!
# Signed inverses for individual gaps

Below the level-zero threshold a signed inverse exists for the
omission of any positive slot. Omitting a later slot amounts to
assembling separate earlier inverses on the first-coordinate slices.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

theorem slice_omit (x : I) (n : ℕ) :
    {a | slice (omitSlot M (n+1) x) a = omitSlot M n (slice x a)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_shift (skipAt_mono (n+1)) x)) fun a ha => ?_
  apply (eq_iff_ae _ _).mpr
  have t := ae_comp (skipAt_mono n) (val_slice x a)
  refine (((ha.inter (val_slice (omitSlot M (n+1) x) a)).inter t).inter
    (val_shift (skipAt_mono n) (slice x a))).mono ?_
  rintro w ⟨⟨⟨v,u⟩,e⟩,f⟩
  have c : push a w ∘ skipAt (n+1) = push a (w ∘ skipAt n) := by
    funext i
    cases i with
    | zero => simp [skipAt,push]
    | succ i =>
      by_cases h : i < n <;> simp [skipAt,push,h]
  exact (Eq.trans u v).trans ((congrArg (val x) c).trans (Eq.trans f e).symm)

theorem omitted (b : #F < size M 0) (n : ℕ) :
    ∃ g : I → I, Function.LeftInverse g (omitSlot M (n+1)) ∧ DiagramOn F g := by
  induction n generalizing F with
  | zero =>
    have w : Traces.Layer.On 0 F := by
      by_contra t
      exact b.not_ge ((least M 0).2 ⟨F,rfl,t⟩)
    obtain ⟨g,d,u⟩ := w
    rw [PairSlots.old_one]
    exact ⟨g,fun x => (u x).trans (shift_id M x),d⟩
  | succ n ih =>
    let A (a : Ω) := (fun x => slice x a) '' F
    choose G inv d using fun a => ih (F:=A a) (mk_image_le.trans_lt b)
    choose g w using fun x => assemble fun a => G a (slice x a)
    refine ⟨g,?_,(slice_iff (fun a p => G a (slice p a)) w).mpr ?_⟩
    · intro x
      apply slice_eq_iff.mpr
      refine Filter.mem_of_superset (M.U.inter_mem (w (omitSlot M (n+2) x)) (slice_omit x (n+1))) ?_
      rintro a ⟨v,t⟩
      exact (Eq.trans v (congrArg (G a) t)).trans (inv a (slice x a))
    intro B m
    exact Filter.mem_of_superset (slice_finite B) fun a u =>
      DiagramOn.comp u (d a) (fun x k => ⟨x,m k,rfl⟩)

def stretch (i m j : ℕ) : ℕ := if j ≤ i then j else j + m

theorem stretch_mono (i m : ℕ) : StrictMono (stretch i m) := by
  intro a b h
  unfold stretch
  split_ifs <;> omega

theorem stretch_next (i m : ℕ) : stretch i (m+1) = skipAt (i+1) ∘ stretch i m := by
  funext j
  simp only [Function.comp_apply,stretch,skipAt]
  split_ifs <;> omega

theorem gap (b : #F < size M 0) (i m : ℕ) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ (stretch_mono i m)) ∧ DiagramOn F g := by
  induction m generalizing F with
  | zero =>
    refine ⟨id,fun z => ?_,⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
    have e : stretch i 0 = id := by funext j; simp [stretch]
    exact ((RealizePair.slot_agree (stretch_mono i 0) strictMono_id z).mpr
      (fun j _ => congrFun e j)).trans (shift_id M z)
  | succ m ih =>
    obtain ⟨f,t,d⟩ := omitted b i
    obtain ⟨g,u,w⟩ := ih (F:=f '' F) (mk_image_le.trans_lt b)
    refine ⟨g ∘ f,?_,d.comp w (Set.mapsTo_image _ _)⟩
    intro z
    have a : shift M _ (stretch_mono i (m+1)) z =
        omitSlot M (i+1) (shift M _ (stretch_mono i m) z) := by
      rw [omitSlot,←shift_comp]
      exact (RealizePair.slot_agree _ _ _).mpr fun j _ => congrFun (stretch_next i m) j
    rw [a,Function.comp_apply,t,u]

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.slice_omit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.omitted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.stretch_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.gap
