import LogicUnity.CrossRepo.JointPinsCardinalTests
import LogicUnity.CrossRepo.JointPinsFullCopy

/-!
# Simultaneous symmetries on any support smaller than the selector size

The sequence may have arbitrary finite dependencies. Thinning is
performed on its nonseed points. Shifts are handled by one auxiliary
test for each point and finite word.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Symmetric
open Full Full.Thin
open RealizePair (slots)
variable {H : Set (IterUlt M)} {ι : Type u}
variable {e : ℕ → IterUlt M} {p : ℕ → ℕ}

theorem pull (m : StrictMono e) (o : s 0 ≤ e 0) (l : #ι < selectorSize M)
    (T : ι → Set (ℕ → Ω)) (good : ∀ i, AE M (T i)) :
    ∃ g : {g : Ω → Ω // StrictMono g}, ∀ i, AE M {t | fill e g.val t ∈ T i} := by
  choose H B N V using fun i => large_box (good i)
  obtain ⟨g,u,d⟩ := CardinalGap.thin_sequence e (fun j => o.trans (m.monotone (Nat.zero_le j))) l H B
  refine ⟨⟨g,u⟩,fun i => ?_⟩
  have w (j) : AE M {t | fill e g t j ∈ H i} := by
    by_cases v : e j ∈ Set.range s
    · obtain ⟨k,k'⟩ := v
      simpa only [fill,←k',read_seed] using Full.Thin.ae_coord (B i) k
    simpa only [fill,Full.Thin.read,if_neg v] using d j i
  have h := ae_first (N i) (fun j => {t | fill e g t j ∈ H i}) (fun j _ => w j)
  exact (h.inter (sorted m u (N i))).mono fun _ v => V i _ v.1 v.2

theorem signed_pull (m : StrictMono e) (o : s 0 ≤ e 0) (b : #H < selectorSize M)
    (l : #ι < selectorSize M) (T : ι → Set (ℕ → Ω)) (v : ∀ i, AE M (T i)) :
    ∃ u : Ω → Ω, ∃ g : I → I, StrictMono u ∧ DiagramOn H g ∧
      (∀ x, AE M {t | val (g x) t = val x (fill e u t)}) ∧
      (∀ i, AE M {t | fill e u t ∈ T i}) := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨u,Y,w⟩ := signed_tests (β:={u : Ω → Ω // StrictMono u})
    (fun u => fill e u.val) (Symmetric.pull m o) b l T v
  let g (x : I) := ofFn M (arity e (rep x).arity) d (fun t => val x (fill e u.val t))
  have eq (x) : AE M {t | val (g x) t = val x (fill e u.val t)} :=
    val_ofFn d (fun _ _ r => val_congr x (supported e u.val r))
  exact ⟨u.val,g,u.property,w g eq,eq,Y⟩

theorem projection (a₀ : SeedHull H) (m : StrictMono e) (o : s 0 ≤ e 0) (b : #H < selectorSize M) : ∃ u g, Full.Thin.Projection H e u g := by
  have l := word_bound b
  let T (i : H × List ℕ) : Set (ℕ → Ω) :=
    let a := Blocks.read i.1.val i.2
    {t | val (shift M a a.strictMono i.1.val) t = val i.1.val (t ∘ a)} ∩
    {t | val (s i.2.length) t = t i.2.length}
  obtain ⟨u,g,k,d,Z,R⟩ := Symmetric.signed_pull m o b l T (fun i => (val_shift _ _).inter (val_seed _))
  refine ⟨u,g,k,d,?_,Z,?_⟩
  · intro i
    apply ((Z _).inter (R (a₀.point 0,List.range i))).mono
    rintro t ⟨L,_,r⟩
    change val (s (List.range i).length) (fill e u t) = fill e u t (List.range i).length at r
    rw [List.length_range] at r
    exact L.trans r
  intro x hx σ a
  apply (R (⟨x,hx⟩,Blocks.word x σ)).mono
  intro t w
  let y := Blocks.read x (Blocks.word x σ)
  have q : val (shift M y y.strictMono x) (fill e u t) =
      val x (fill e u t ∘ y) := w.1
  rw [show shift M y y.strictMono x = shift M σ a x from Blocks.read_shift x a] at q
  exact q.trans (Blocks.word_agree x (Blocks.read_spec x a) (fill e u t))

theorem copy (t : Full.Placement p e) (h : SeedHull H) (b : #H < selectorSize M) :
    ∃ f : H → I, Full.Copy p e H f := by
  have w : s 0 ≤ e 0 := (t.axis 0).symm.trans_le (t.mono.monotone t.blocks.zero.le)
  obtain ⟨u,g,d⟩ := Symmetric.projection h t.mono w b
  have a : Full.Frame p H (g ∘ Subtype.val) := by
    refine ⟨h,t.blocks,?_,?_,fun x => d.back t.blocks t.axis x.property⟩
    · intro φ x
      exact (d.diagram.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans
        (h.incl φ x)
    intro n x y
    exact (h.rows _ _ _).trans (d.diagram.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  refine ⟨_,a,t,?_,?_,?_⟩
  · intro q r aq br
    refine ⟨fun v i => ?_,fun z x => d.commutes x.property aq br z⟩
    apply (d.recover br i (q i)).mp
    have y := v (h.point i)
    rw [h.act_point] at y
    exact y
  · intro i
    change slots (g (s i)) = _
    rw [d.target,Full.Thin.dependencies d.strict]
  intro q r aq br i j
  change shift M q aq (g (s i)) < shift M r br (g (s j)) ↔ _
  rw [d.target,d.target,←Full.Thin.natural,←Full.Thin.natural,(Full.Thin.mono d.strict).lt_iff_lt]

end Symmetric

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Symmetric.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Symmetric.signed_pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Symmetric.projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Symmetric.copy
