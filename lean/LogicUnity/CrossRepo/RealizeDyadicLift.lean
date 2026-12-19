import LogicUnity.CrossRepo.RealizeDyadicApplication
import LogicUnity.CrossRepo.LaverDoughertyJech
import LogicUnity.CrossRepo.RealizeSlotLimit

/-!
# An algebra of actual movers on the iterated ultrapower

The general lift is functorial on increasing slot maps. We specialize it to
the dyadic blocks. On the range of that representation, application is
defined on functions. Its values on seeds use the four-query rule.
-/

namespace LogicUnity.CrossRepo.RealizeDyadicLift

open LogicUnity.TrackA LaverFBridge AppDyadicCritical LaverDoughertyJech
open RealizeDyadicSlots RealizeDyadicApplication
open TriplesMeasureSeeds SubtleOmega ImageMover CompletionLos AlgebraGappedShift

universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
variable (E : EmbeddingAlgebra.{0,v} ℕ)

def lift (a : E.A) := shift U (E.act a) (E.act_strictMono a)

local notation "s" => seed (M:=U)

@[simp] theorem lift_seed (a : E.A) (i : ℕ) : lift U E a (s i) = s (E.act a i) :=
  shift_seed U _ _ _

theorem lift_app (a b : E.A) (x : IterUlt U) :
    lift U E (E.app a b) (lift U E a x) = lift U E a (lift U E b x) := by
  unfold lift
  rw [←shift_comp,←shift_comp]
  have e : E.act (E.app a b) ∘ E.act a = E.act a ∘ E.act b := funext (E.act_app a b)
  congr 1

theorem lift_eq {a b : E.A} : lift U E a = lift U E b ↔ E.act a = E.act b := by
  constructor
  · intro h
    funext i
    have e := congrFun h (s i)
    rw [lift_seed,lift_seed] at e
    exact (seed_strictMono U).injective e
  · intro e
    unfold lift
    congr 1

variable [WellFoundedLT Ω]

theorem mover (a : E.A) : MoverI (lift U E a) (s (E.crit a)) :=
  shift_moverI U (E.act_strictMono a) _ (E.crit_fix a) (E.crit_lt a)

def lifted : EmbeddingAlgebra.{u,v} (IterUlt U) where
  A := E.A
  app := E.app
  act := lift U E
  crit := seed ∘ E.crit
  ld := E.ld
  act_strictMono := fun a => (mover U E a).mono
  crit_lt := fun a => (mover U E a).moves
  crit_fix := fun a => (mover U E a).fix
  crit_app := by intro a b; simp only [Function.comp_apply,E.crit_app,lift_seed]
  act_app := lift_app U E

theorem fact (a : E.A) (xs : List (IterUlt U)) (l : ℕ) :
    SubtleOmega.Fact (xs.map (lift U E a)) l ↔ SubtleOmega.Fact xs l :=
  fact_shift (E.act_strictMono a) _ _

/-- The same answer works before and after transporting the word. -/
theorem completion (a b : E.A) (z : IterUlt U) (xs us : List (IterUlt U)) (l : ℕ) :
    let f := lift U E a
    let g := lift U E b
    let h := lift U E (E.app a b)
    (Answer (BelowR SubtleOmega.Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      SubtleOmega.Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact z) xs l us (us.map g) ∧
      SubtleOmega.Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro f g h
  have e : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => lift_app U E a b x
  rw [e]
  exact shift_answer (E.act_strictMono a) z xs us _ l

variable (H : Leveled)

noncomputable def realize (a : Canonical) := lift U (algebra H) a

omit [WellFoundedLT Ω] in
theorem realize_injective : Function.Injective (realize U H) := by
  intro a b e
  exact slots_injective H ((lift_eq U (algebra H)).mp e)

omit [WellFoundedLT Ω] in
theorem free (a b : LTerm) :
    realize U H (Quotient.mk termSetoid a) = realize U H (Quotient.mk termSetoid b) ↔
    LDEq a b := by
  rw [(realize_injective U H).eq_iff]
  have nz : AllTermsNonzero := fun a => by
    obtain ⟨n,h⟩ := H a
    exact ⟨n,laver_val_ne_zero.mp h⟩
  have hf := dj_iv_to_i (dj_v_to_iv (dj_vi_to_v nz))
  exact ⟨fun e => hf a b (Quotient.exact e),fun e => Quotient.sound (infEq_of_ldEq e)⟩

abbrev Carrier := Set.range (realize U H)

noncomputable def name := Equiv.ofInjective _ (realize_injective U H)
noncomputable def indices (f : Carrier U H) := slots H ((name U H).symm f)

omit [WellFoundedLT Ω] in
theorem indices_spec (f : Carrier U H) (n : ℕ) : f.val (s n) = s (indices U H f n) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  rw [indices,Equiv.symm_apply_apply]
  exact lift_seed U (algebra H) a n

omit [WellFoundedLT Ω] in
theorem indices_mono (f : Carrier U H) : StrictMono (indices U H f) :=
  (algebra H).act_strictMono _

omit [WellFoundedLT Ω] in
theorem query_strict (f g : Carrier U H) :
    StrictMono (query (indices U H f) (indices U H g)) := by
  rw [indices,indices,query_slots]
  exact (algebra H).act_strictMono _

noncomputable def applyMaps (f g : Carrier U H) : Carrier U H :=
  ⟨shift U _ (query_strict U H f g), by
    refine ⟨canonDot ((name U H).symm f) ((name U H).symm g),?_⟩
    unfold realize lift
    congr 1
    exact (query_slots H _ _).symm⟩

omit [WellFoundedLT Ω] in
theorem apply_name (a b : Canonical) :
    applyMaps U H (name U H a) (name U H b) = name U H (canonDot a b) := by
  apply Subtype.ext
  change shift U _ (query_strict U H (name U H a) (name U H b)) = realize U H _
  unfold realize lift
  congr 1
  have eq (t : Canonical) : indices U H (name U H t) = slots H t :=
    congrArg (slots H) ((name U H).symm_apply_apply t)
  exact (congrArg₂ query (eq a) (eq b)).trans (query_slots H a b)

omit [WellFoundedLT Ω] in
theorem apply_seed (f g : Carrier U H) (i : ℕ) :
    (applyMaps U H f g).val (s i) = s (query (indices U H f) (indices U H g) i) :=
  shift_seed U _ _ _

omit [WellFoundedLT Ω] in
theorem ld (f g h : Carrier U H) :
    applyMaps U H f (applyMaps U H g h) =
    applyMaps U H (applyMaps U H f g) (applyMaps U H f h) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  obtain ⟨b,rfl⟩ := (name U H).surjective g
  obtain ⟨c,rfl⟩ := (name U H).surjective h
  simp only [apply_name]
  rw [canonDot_ld]

omit [WellFoundedLT Ω] in
theorem intertwines (f g : Carrier U H) (x : IterUlt U) :
    (applyMaps U H f g).val (f.val x) = f.val (g.val x) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  obtain ⟨b,rfl⟩ := (name U H).surjective g
  rw [apply_name]
  exact lift_app U (algebra H) a b x

noncomputable def critical (f : Carrier U H) := s ((algebra H).crit ((name U H).symm f))

theorem carrier_mover (f : Carrier U H) : MoverI f.val (critical U H f) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  rw [critical,Equiv.symm_apply_apply]
  exact mover U (algebra H) a

omit [WellFoundedLT Ω] in
theorem critical_app (f g : Carrier U H) :
    critical U H (applyMaps U H f g) = f.val (critical U H g) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  obtain ⟨b,rfl⟩ := (name U H).surjective g
  simp only [apply_name,critical,Equiv.symm_apply_apply]
  exact (congrArg (seed (M:=U)) ((algebra H).crit_app a b)).trans
    (lift_seed U (algebra H) a ((algebra H).crit b)).symm

noncomputable def functionAlgebra : EmbeddingAlgebra (IterUlt U) where
  A := Carrier U H
  app := applyMaps U H
  act := fun f => f.val
  crit := critical U H
  ld := ld U H
  act_strictMono := fun f => (carrier_mover U H f).mono
  crit_lt := fun f => (carrier_mover U H f).moves
  crit_fix := fun f => (carrier_mover U H f).fix
  crit_app := critical_app U H
  act_app := intertwines U H

theorem map_completion (f g : Carrier U H) (z : IterUlt U) (xs us : List (IterUlt U)) (l : ℕ) :
    let h := applyMaps U H f g
    (Answer (BelowR SubtleOmega.Fact (f.val z)) (xs.map f.val) l (us.map f.val)
      ((us.map f.val).map h.val) ∧
      SubtleOmega.Fact (fList (xs.map f.val) (us.map f.val) ((us.map f.val).map h.val) l)
        (l + us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact z) xs l us (us.map g.val) ∧
      SubtleOmega.Fact (fList xs us (us.map g.val) l) (l + us.length)) := by
  obtain ⟨a,rfl⟩ := (name U H).surjective f
  obtain ⟨b,rfl⟩ := (name U H).surjective g
  rw [apply_name]
  exact completion U (algebra H) a b _ _ _ _

end LogicUnity.CrossRepo.RealizeDyadicLift

#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.lifted
#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.realize_injective
#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.free
#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.apply_seed
#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.functionAlgebra
#print axioms LogicUnity.CrossRepo.RealizeDyadicLift.map_completion
