import LogicUnity.CrossRepo.RealizeSeedFixed
import LogicUnity.CrossRepo.RealizePowerAlgebra

/-!
# A cofinal sequence internal to the first fixed point

Unroll a point, take its least support, and roll back the seed map.
Iteration of the resulting map from the least element exhausts the
fixed point in omega stages. Conjugating the dilator action gives an
elementary endomorphism for each increasing self-map of the order.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U

noncomputable def deps (x : X) := support D (e x)

noncomputable def next (x : X) := (e).symm (seed D x)

theorem below (x y : X) : x < next U y ↔ ∀ z ∈ deps U x, z < y :=
  (e).lt_symm_apply.trans (lt_seed_iff D _ _)

theorem raises (x : X) : x < next U x :=
  (e).lt_symm_apply.mpr (unroll_lt (thm_2_9 _ _) x)

theorem descending (x : X) : ∀ z ∈ deps U x, z < x := (below U x x).mp (raises U x)

theorem next_mono : StrictMono (next U) := (e).symm.strictMono.comp (seed_increasing D)

noncomputable def lift (f : X ↪o X) : X ↪o X :=
  (e).toOrderEmbedding.trans ((liftIndex U f).trans (e).symm.toOrderEmbedding)

theorem roll_lift (f : X ↪o X) (x : X) : e (lift U f x) = liftIndex U f (e x) :=
  (e).apply_symm_apply _

theorem lift_next (f : X ↪o X) (x : X) : lift U f (next U x) = next U (f x) := by
  apply (e).injective
  rw [roll_lift,next,next,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply,lift_seed]

theorem deps_next (x : X) : deps U (next U x) = {x} := by
  rw [deps,next,OrderIso.apply_symm_apply,support_seed]

theorem deps_lift (f : X ↪o X) (x : X) : deps U (lift U f x) = (deps U x).image f := by
  rw [deps,roll_lift,lift_support]
  rfl

theorem lift_agree (f g : X ↪o X) (x : X) :
    lift U f x = lift U g x ↔ ∀ z ∈ deps U x, f z = g z := by
  rw [←(e).injective.eq_iff,roll_lift,roll_lift]
  exact emb_eq_iff D D f.strictMono (fun _ => rfl) g.strictMono (fun _ => rfl) _

theorem lift_fixed (f : X ↪o X) (x : X) :
    lift U f x = x ↔ ∀ z ∈ deps U x, f z = z := by
  rw [←(e).injective.eq_iff,roll_lift]
  exact fixed_iff D f.strictMono (fun _ => rfl) _

theorem lift_product (f g : X ↪o X) (x : X) :
    lift U (f.trans g) x = lift U g (lift U f x) := by
  apply (e).injective
  rw [roll_lift,roll_lift,roll_lift,lift_comp]

instance hasPoint : Nonempty X :=
  (TriplesMeasureSeeds.nonempty_of_normalMeasure U).map (fun c => (e).symm (konst D c))

variable [WellFoundedLT Ω]

noncomputable def least : X := wellFounded_lt.min Set.univ Set.univ_nonempty

theorem least_le (x : X) : least U ≤ x :=
  wellFounded_lt.min_le (Set.mem_univ x)

theorem lift_least (f : X ↪o X) : lift U f (least U) = least U :=
  (lift_fixed U _ _).mpr fun z h => ((least_le U z).not_gt (descending U _ z h)).elim

noncomputable def mark (n : ℕ) := (next U)^[n] (least U)

theorem mark_zero : mark U 0 = least U := rfl

theorem mark_next (n : ℕ) : mark U (n+1) = next U (mark U n) :=
  Function.iterate_succ_apply' _ _ _

theorem mark_mono : StrictMono (mark U) :=
  strictMono_nat_of_lt_succ fun n => by rw [mark_next];exact raises U _

theorem covers (x : X) : ∃ n, x < mark U n := by
  have w : WellFounded (fun a b : X => a < b) := wellFounded_lt
  induction x using w.induction with
  | h x ih =>
    have t : ∀ᶠ n in atTop, ∀ z ∈ deps U x, z < mark U n := by
      refine (eventually_all_finset _).mpr ?_
      intro z h
      obtain ⟨j,b⟩ := ih z (descending U _ z h)
      exact (eventually_ge_atTop j).mono fun _ v => b.trans_le ((mark_mono U).monotone v)
    obtain ⟨n,l⟩ := t.exists
    exact ⟨n+1,by rw [mark_next,below];exact l⟩

theorem elementary_roll : Elementary (e) :=
  fun φ v => (MeasuresAgree.sat_iso (e) (fun x => ⟨_,raises U x⟩) φ v).symm

theorem elementary_unroll : Elementary (e).symm := by
  intro φ v
  have h := elementary_roll U φ ((e).symm ∘ v)
  rw [show (e) ∘ ((e).symm ∘ v) = v from funext fun _ => (e).apply_symm_apply _] at h
  exact h.symm

theorem elementary_lift (f : X ↪o X) : Elementary (lift U f) :=
  (elementary_unroll U).comp ((emb_el D D f.strictMono (fun _ => rfl)).comp (elementary_roll U))

theorem mover_lift (f : X ↪o X) {k : X} (a : ∀ z < k, f z = z) (b : k < f k) :
    MoverI (lift U f) (next U k) := by
  apply (elementary_lift U f).mover
  · exact fun x h => (lift_fixed U _ _).mpr fun z t => a _ ((below U _ _).mp h _ t)
  · rw [lift_next]
    exact next_mono U b

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.below
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.raises
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.deps_lift
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.lift_agree
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.lift_product
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.covers
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.elementary_lift
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.mover_lift
