import LogicUnity.CrossRepo.JointPinsBlockValues

/-!
# Retraction to the unchanged iterate on prescribed parameters

A single map g is signed on H and reads every reindexing of every
member of H by one block evaluation. It inverts the axis embedding
on H. For canonical spacing it commutes with both original shifts.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}

namespace Blocks
open RealizePair

structure Projection (H : Set I) (p : ℕ → ℕ) (u : Ω → Ω) (g : I → I) : Prop where
  diagram : DiagramOn H g
  eval : ∀ x, AE M {t | val (g x) t = val x (fill p u t)}
  readAll : ∀ x ∈ H, ∀ {σ : ℕ → ℕ} (a : StrictMono σ),
    AE M {t | val (shift M σ a x) (fill p u t) = val x (fill p u t ∘ σ)}

variable {H : Set (IterUlt M)} {u : Ω → Ω} {g : IterUlt M → IterUlt M}

theorem projection (h : Blocks p) (b : #H ≤ #Ω) : ∃ u g, Projection H p u g := by
  haveI := infinite_base M
  have m : #(H × List ℕ) ≤ #Ω := by
    rw [mk_prod,lift_uzero,mk_list_eq_mk,mk_nat,lift_aleph0]
    exact mul_le_of_le (aleph0_le_mk Ω) b (aleph0_le_mk Ω)
  let T (i : H × List ℕ) : Set (ℕ → Ω) :=
    let a := read i.1.val i.2
    {t | val (shift M a a.strictMono i.1.val) t = val i.1.val (t ∘ a)}
  obtain ⟨u,g,d,e,R⟩ := h.signed_pull b m T (fun i => val_shift _ _)
  refine ⟨u,g,d,e,?_⟩
  intro x hx σ a
  apply (R (⟨x,hx⟩,word x σ)).mono
  intro t w
  let y := read x (word x σ)
  have q : val (shift M y y.strictMono x) (fill p u t) =
      val x (fill p u t ∘ y) := w
  rw [show shift M y y.strictMono x = shift M σ a x from read_shift x a] at q
  exact q.trans (word_agree x (read_spec x a) (fill p u t))

namespace Projection
variable (v : Projection H p u g)
include v

theorem along {x : I} (hx : x ∈ H) {σ : ℕ → ℕ} (a : StrictMono σ) :
    AE M {t | val (g (shift M σ a x)) t = val x (fill p u t ∘ σ)} :=
  ((v.eval _).inter (v.readAll _ hx a)).mono (fun _ w => w.1.trans w.2)

theorem back (h : Blocks p) {x : I} (hx : x ∈ H) : g (shift M p h.mono x) = x := by
  apply (eq_iff_ae _ _).mpr
  exact (v.along hx h.mono).mono (fun t e => e.trans (congrArg (val x) (h.project u t)))

theorem commutes {x : I} (hx : x ∈ H) {σ τ : ℕ → ℕ} (a : StrictMono σ) (b : StrictMono τ)
    (q : ∀ t, fill p u t ∘ σ = fill p u (t ∘ τ)) :
    g (shift M σ a x) = shift M τ b (g x) := by
  apply (eq_iff_ae _ _).mpr
  apply ((v.along hx a).inter ((ae_comp b (v.eval x)).inter (val_shift b (g x)))).mono
  rintro t ⟨r,f,s⟩
  exact r.trans ((congrArg (val x) (q t)).trans (f.symm.trans s.symm))

theorem first_eq (h : Blocks p) (w : Spacing p) {x : I} (hx : x ∈ H) :
    g (shift M (RealizePair.first p) (first_mono _) x) = up M (g x) :=
  v.commutes hx (first_mono _) succ_strict (fun t => h.first u t w)

theorem second_eq (h : Blocks p) (w : Spacing p) {x : I} (hx : x ∈ H) :
    g (shift M (RealizePair.second p) (second_mono _) x) = kShift M (g x) :=
  v.commutes hx (second_mono _) skipSecond_strict (fun t => h.second u t w)

theorem injective : Set.InjOn g H := by
  intro x a y b e
  exact le_antisymm (le_of_not_gt fun l => ((v.diagram.order b a).mp l).ne e.symm)
    (le_of_not_gt fun l => ((v.diagram.order a b).mp l).ne e)
end Projection
end Blocks


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.Projection.back
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.Projection.commutes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.Projection.first_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.Projection.second_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.Projection.injective
