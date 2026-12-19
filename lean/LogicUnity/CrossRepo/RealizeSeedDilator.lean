import LogicUnity.CrossRepo.RealizeMixedPullback
import LogicUnity.CrossRepo.RnDilatorIteratedCollapse

/-!
# The normal-measure iteration as a dilator

This is the existing mixed iterated ultrapower, with a constant family of measures.
The support, trace and seed cut statements describe its actual equivalence classes.
-/

namespace LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.RnDilatorIteratedCollapse

universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

abbrev uniform (I : Type v) (_ : I) := U
abbrev Power (I : Type v) [LinearOrder I] := Ult (uniform U I)

variable {I J K : Type v} [LinearOrder I] [LinearOrder J] [LinearOrder K]

noncomputable def liftIndex (f : I ↪o J) : Power U I ↪o Power U J :=
  OrderEmbedding.ofStrictMono _ (emb_strictMono (uniform U I) (uniform U J)
    f.strictMono (fun _ => rfl))

theorem lift_seed (f : I ↪o J) (i : I) :
    liftIndex U f (seed (uniform U I) i) = seed (uniform U J) (f i) :=
  emb_seed _ _ f.strictMono (fun _ => rfl) i

theorem lift_const (f : I ↪o J) (c : Ω) :
    liftIndex U f (konst (uniform U I) c) = konst (uniform U J) c :=
  emb_konst _ _ f.strictMono (fun _ => rfl) c

theorem lift_comp (g : J ↪o K) (f : I ↪o J) (p : Power U I) :
    liftIndex U (f.trans g) p = liftIndex U g (liftIndex U f p) :=
  emb_comp (uniform U I) (uniform U J) f.strictMono (fun _ => rfl) (uniform U K) g.strictMono (fun _ => rfl) p

theorem lift_support (f : I ↪o J) (p : Power U I) :
    support (uniform U J) (liftIndex U f p) = (support (uniform U I) p).image f :=
  support_emb _ _ f.strictMono (fun _ => rfl) _

theorem lift_range (f : I ↪o J) (q : Power U J) :
    q ∈ Set.range (liftIndex U f) ↔ ∀ j ∈ support (uniform U J) q, j ∈ Set.range f :=
  emb_range _ _ f.strictMono (fun _ => rfl) _

theorem lift_faithful {f g : I ↪o J} : liftIndex U f = liftIndex U g ↔ f = g := by
  refine ⟨fun e => DFunLike.ext f g fun i => (seed_increasing (uniform U J)).injective ?_,
    congrArg _⟩
  rw [← lift_seed,← lift_seed,e]

section Small
variable {A : Type} [LinearOrder A] (M : NormalMeasure A)

noncomputable def seedPredilator : Predilator where
  obj X _ := Power M X
  lin X _ := inferInstanceAs (LinearOrder (Power M X))
  map {_ _} _ _ f := liftIndex M f
  map_id {X} _ p := emb_id (uniform M X) p
  map_comp {_ _ _} _ _ _ g f p := lift_comp M g f p
  supp {X} _ p := support (uniform M X) p
  supp_natural {_ _} _ _ f p := lift_support M f p
  supp_cond {_ _} _ _ f q c := (lift_range M f q).mpr c

/-- The seed marks precisely the cut where a new coordinate becomes available. -/
theorem seed_normal {X : Type} [LinearOrder X] (x : X) (p : Power M X) :
    p < seed (uniform M X) x ↔ ∀ y ∈ (seedPredilator M).supp p, y < x :=
  lt_seed_iff _ _ _

theorem seed_trace {X : Type} [LinearOrder X] (p : Power M X) :
    ∃! a : Σ t : Trace (seedPredilator M), Fin t.1.1 ↪o X,
      liftIndex M a.2 a.1.1.2 = p := normalForm_exists_unique (seedPredilator M) p

variable [WellFoundedLT A]

noncomputable def seedDilator : Dilator where
  toPredilator := seedPredilator M
  preserves_wf {X} _ h := by
    haveI : WellFoundedLT X := ⟨h⟩
    exact wellFounded_lt (α := Power M X)

theorem seed_psi (ν : Type) [LinearOrder ν] [WellFoundedLT ν] :
    WellFoundedLT (Psi ν (seedPredilator M)) :=
  psi_wellFounded ν (seedDilator M)

end Small
end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.lift_faithful
#print axioms LogicUnity.CrossRepo.MixedIter.seed_normal
#print axioms LogicUnity.CrossRepo.MixedIter.seed_trace
#print axioms LogicUnity.CrossRepo.MixedIter.seedDilator
#print axioms LogicUnity.CrossRepo.MixedIter.seed_psi
