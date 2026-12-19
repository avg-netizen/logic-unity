import LogicUnity.CrossRepo.JointPinsPairPull
import LogicUnity.CrossRepo.JointPinsPairReflect

/-!
# A paired block copy inside the unchanged iterate

The inclusion of the old hull factors through the lifted base map.
Every ordinary increasing shift acts through its paired lift.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)


structure Copy (H : Set I) (f : H → I) : Prop extends Reflect H where
  elementary : Elementary f
  signs : ∀ n x y, E n x y ↔ E n (f ∘ x) (f ∘ y)
  back : ∀ x, f (toSeedHull.act inc x) = x.val
  along : ∀ {q : ℕ → ℕ} (u : StrictMono q) (x : H),
    f (toSeedHull.act (lift_strict u) x) = shift M q u (f x)

theorem project (v : Reflect H) (b : #H ≤ #Ω) : ∃ f : H → I, Copy H f := by
  haveI := infinite_base M
  have m : #(H × List ℕ) ≤ #Ω := by
    rw [mk_prod,lift_uzero,mk_list_eq_mk,mk_nat,lift_aleph0]
    exact mul_le_of_le (aleph0_le_mk Ω) b (aleph0_le_mk Ω)
  let T (i : H × List ℕ) : Set (ℕ → Ω) :=
    let a := Blocks.read i.1.val i.2
    {t | val (shift M a a.strictMono i.1.val) t = val i.1.val (t ∘ a)}
  obtain ⟨g,F,d,e,Y⟩ := signed b m T (fun i => val_shift _ _)
  have read (x : H) {σ : ℕ → ℕ} (a : StrictMono σ) :
      AE M {t | val (F (shift M _ a x.val)) t = val x.val (fill g t ∘ σ)} := by
    let y := Blocks.read x.val (Blocks.word x.val σ)
    apply ((e _).inter (Y (x,Blocks.word x.val σ))).mono
    rintro t ⟨w,r⟩
    have q : val (shift M y y.strictMono x.val) (fill g t) =
        val x.val (fill g t ∘ y) := r
    rw [show shift M y y.strictMono x.val = shift M σ a x.val from Blocks.read_shift _ a] at q
    exact w.trans (q.trans (Blocks.word_agree _ (Blocks.read_spec x.val a) _))
  refine ⟨F ∘ Subtype.val,v,?_,?_,?_,?_⟩
  · intro φ x
    exact (d.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans (v.incl φ x)
  · intro n x y
    exact (v.rows _ _ _).trans (d.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  · intro x
    apply (eq_iff_ae _ _).mpr
    exact (read x inc).mono fun t w => w.trans
      (congrArg (val x.val) (show fill g t ∘ P = t from funext (fill_base _ _)))
  intro q u x
  apply (eq_iff_ae _ _).mpr
  apply ((read x (lift_strict u)).inter ((ae_comp u (e x.val)).inter (val_shift u (F x.val)))).mono
  rintro t ⟨r,b,c⟩
  exact r.trans ((congrArg (val x.val) (fill_lift g t u)).trans (b.symm.trans c.symm))

theorem copy {F : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #F ≤ κ) (m : κ ≤ #Ω) :
    ∃ H : Set I, F ⊆ H ∧ #H ≤ κ ∧ ∃ f : H → I, Copy H f := by
  obtain ⟨H,x,y,v⟩ := reflect_hull l b
  exact ⟨H,x,y,project v (y.trans m)⟩

namespace Copy
variable (v : Copy H f)
include v

theorem cover : H ⊆ Set.range f := fun x hx => ⟨_,v.back ⟨x,hx⟩⟩

theorem seed_at (i : ℕ) : f (v.point (P i)) = s i := by
  rw [←v.toSeedHull.act_point inc]
  exact v.back _

theorem shifts (u : StrictMono q) : Set.MapsTo (shift M q u) (Set.range f) (Set.range f) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,v.along u x⟩

theorem agree (u : StrictMono q) (w : StrictMono r) (x : H) :
    f (v.toSeedHull.act u x) = f (v.toSeedHull.act w x) ↔
      ∀ i ∈ slots x.val, q i = r i := by
  rw [v.elementary.mono.injective.eq_iff,←Subtype.val_injective.eq_iff]
  exact slot_agree u w _

theorem deps_agree (u : StrictMono q) (w : StrictMono r) (x : H) :
    shift M q u (f x) = shift M r w (f x) ↔
    ∀ i ∈ slots x.val, ∀ j ∈ deps i, q j = r j := by
  rw [←v.along u,←v.along w,v.agree]
  exact forall₂_congr fun i _ => lift_agree u w i

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.project
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.seed_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.shifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.deps_agree
