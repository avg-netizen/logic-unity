import LogicUnity.CrossRepo.JointPinsFullBox

/-!
# One signed projection preserving every symmetry of the sequence

All reindexings are allowed at once. The finite-support readout
only needs the finitely many equalities used by its argument.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Thin
variable {e : ℕ → IterUlt M}

theorem signed_pull (m : StrictMono e) (o : s 0 ≤ e 0) (b : #H ≤ #Ω) {ι : Type u} (l : #ι ≤ #Ω)
    (T : ι → Set (ℕ → Ω)) (v : ∀ i, AE M (T i)) :
    ∃ u : Ω → Ω, ∃ g : I → I, StrictMono u ∧ DiagramOn H g ∧
      (∀ x, AE M {t | val (g x) t = val x (fill e u t)}) ∧
      (∀ i, AE M {t | fill e u t ∈ T i}) := by
  classical
  haveI := infinite_base M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have j : #(Indices Ω ⊕ ι) ≤ #Ω := by
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact add_le_of_le (aleph0_le_mk Ω) (code_tests M) l
  obtain ⟨a⟩ := j
  let B := {u : Ω → Ω // StrictMono u ∧ ∀ i, AE M {t | fill e u t ∈ T i}}
  have w (W : Indices Ω → Set (ℕ → Ω)) (V : ∀ i, AE M (W i)) :
      ∃ u : B, ∀ i, AE M {x | fill e u.val x ∈ W i} := by
    obtain ⟨u,k,R⟩ := pull m o a (Sum.elim W T) (by rintro (i|i); exact V i;exact v i)
    exact ⟨⟨u,k,fun i => R (.inr i)⟩,fun i => R (.inl i)⟩
  obtain ⟨u,_,fm,row⟩ := all_tests_with (β:=B) (fun u => fill e u.val) w b
    (fun _ => Set.univ) (fun _ => ae_univ)
  let g (x : I) := ofFn M (arity e (rep x).arity) d (fun t => val x (fill e u.val t))
  have eq (x) : AE M {t | val (g x) t = val x (fill e u.val t)} :=
    val_ofFn d (fun _ _ r => val_congr x (supported e u.val r))
  refine ⟨u.val,g,u.property.1,⟨?_,?_⟩,eq,u.property.2⟩
  · exact fun φ x r => eval_fm (g:=fill e u.val) (fm _ _ r) (fun _ _ => eq _)
  · exact fun n x y r => eval_row (g:=fill e u.val) (row _ _ _ r)
      (fun _ _ => eq _) (fun _ _ => eq _)

structure Projection (H : Set I) (e : ℕ → I) (u : Ω → Ω) (g : I → I) : Prop where
  strict : StrictMono u
  diagram : DiagramOn H g
  reads : ∀ i, AE M {t | val (g (s i)) t = read u (e i) t}
  eval : ∀ x, AE M {t | val (g x) t = val x (fill e u t)}
  readAll : ∀ x ∈ H, ∀ {σ : ℕ → ℕ} (a : StrictMono σ),
    AE M {t | val (shift M σ a x) (fill e u t) = val x (fill e u t ∘ σ)}

variable {H : Set (IterUlt M)} {u : Ω → Ω} {g : IterUlt M → IterUlt M}

theorem projection (a₀ : SeedHull H) (m : StrictMono e) (o : s 0 ≤ e 0) (b : #H ≤ #Ω) : ∃ u g, Projection H e u g := by
  haveI := infinite_base M
  have l : #(H × List ℕ) ≤ #Ω := by
    rw [mk_prod,lift_uzero,mk_list_eq_mk,mk_nat,lift_aleph0]
    exact mul_le_of_le (aleph0_le_mk Ω) b (aleph0_le_mk Ω)
  let T (i : H × List ℕ) : Set (ℕ → Ω) :=
    let a := Blocks.read i.1.val i.2
    {t | val (shift M a a.strictMono i.1.val) t = val i.1.val (t ∘ a)} ∩
    {t | val (s i.2.length) t = t i.2.length}
  obtain ⟨u,g,k,d,Z,R⟩ := signed_pull m o b l T (fun i => (val_shift _ _).inter (val_seed _))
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

namespace Projection
variable (v : Projection H e u g)
include v

theorem along {x : I} (hx : x ∈ H) {σ : ℕ → ℕ} (a : StrictMono σ) :
    AE M {t | val (g (shift M σ a x)) t = val x (fill e u t ∘ σ)} :=
  ((v.eval _).inter (v.readAll _ hx a)).mono (fun _ w => w.1.trans w.2)


theorem back {x : I} (b : Blocks p) (t : ∀ i, e (p i) = s i) (hx : x ∈ H) :
    g (shift M _ b.mono x) = x := by
  apply (eq_iff_ae _ _).mpr
  have h : AE M {z | ∀ j < (rep x).arity, (fill e u z ∘ p) j = z j} := by
    apply ae_first _ (fun j => {z | (fill e u z ∘ p) j = z j})
    intro j _
    simp only [Function.comp_apply,fill,t,read_seed]
    exact val_seed _
  exact ((v.along hx b.mono).inter h).mono fun _ r => r.1.trans (val_congr _ r.2)

theorem commutes {x : I} (hx : x ∈ H) (a : StrictMono q) (b : StrictMono r)
    (t : ∀ i, e (q i) = shift M r b (e i)) :
    g (shift M _ a x) = shift M _ b (g x) := by
  have h : AE M {z | ∀ j < (rep x).arity, (fill e u z ∘ q) j = fill e u (z ∘ r) j} := by
    apply ae_first _ (fun j => {z | (fill e u z ∘ q) j = fill e u (z ∘ r) j})
    intro j _
    simp only [Function.comp_apply,fill,t]
    exact reindex u b _
  apply (eq_iff_ae _ _).mpr
  apply ((v.along hx a).inter (h.inter ((ae_comp b (v.eval x)).inter (val_shift b (g x))))).mono
  rintro z ⟨d,l,f,k⟩
  exact d.trans ((val_congr _ l).trans (f.symm.trans k.symm))

end Projection
end Thin

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.signed_pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.Projection.back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.Projection.commutes
