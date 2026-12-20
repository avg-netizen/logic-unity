import LogicUnity.CrossRepo.BOPathCanonical

/-!
# The order of the canonical numbers

Only the comparison of finite paths is used in the order instance.
The isomorphism to an ordinal segment supplies its exact length.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

@[ext] structure Code where
  num : ℕ
  ok : valid num = true
deriving DecidableEq

namespace Code

noncomputable def val (c : Code) := (valid_iff.mp c.ok).choose

theorem below (c : Code) : c.val < coreBound := (valid_iff.mp c.ok).choose_spec.1
theorem least (c : Code) : Least c.num c.val := (valid_iff.mp c.ok).choose_spec.2
theorem holds (c : Code) : Holds c.num c.val := c.least.1

theorem injective : Function.Injective val := by
  intro c d e
  apply Code.ext
  exact c.least.unique (e.symm ▸ d.least)

theorem onto (l : a < coreBound) : ∃ c : Code, c.val = a := by
  obtain ⟨n,⟨v,h⟩,_⟩ := exact_coverage.mpr l
  exact ⟨⟨n,v⟩,(Code.mk n v).holds.unique h⟩

instance : LT Code := ⟨fun c d => ltCode c.num d.num = true⟩
instance : LE Code := ⟨fun c d => ¬ d < c⟩

theorem lt (c d : Code) : c < d ↔ c.val < d.val := c.holds.lt d.holds
theorem le (c d : Code) : c ≤ d ↔ c.val ≤ d.val := (not_congr (lt d c)).trans not_lt

instance : LinearOrder Code where
  le_refl c := (le c c).mpr le_rfl
  le_trans c d e p q := (le c e).mpr (((le c d).mp p).trans ((le d e).mp q))
  le_antisymm c d p q := injective (le_antisymm ((le c d).mp p) ((le d c).mp q))
  le_total c d := (or_congr (le c d) (le d c)).mpr (le_total _ _)
  lt_iff_le_not_ge c d := by rw [lt,le,le,lt_iff_le_not_ge]
  toDecidableLE c d := inferInstanceAs (Decidable (¬ ltCode d.num c.num = true))
  toDecidableLT c d := inferInstanceAs (Decidable (ltCode c.num d.num = true))
  toDecidableEq := inferInstance

theorem check (c d : Code) : decide (c < d) = ltCode c.num d.num := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff

noncomputable def orderIso : Code ≃o Set.Iio coreBound where
  toEquiv := Equiv.ofBijective (fun c => (⟨c.val,c.below⟩ : Set.Iio coreBound)) (by
    constructor
    · exact fun _ _ e => injective (congrArg Subtype.val e)
    · rintro ⟨a,h⟩
      obtain ⟨c,e⟩ := onto h
      exact ⟨c,Subtype.ext e⟩)
  map_rel_iff' := (le _ _).symm

theorem wf : WellFounded ((· < ·) : Code → Code → Prop) :=
  Subrelation.wf (fun {c d} h => (lt c d).mp h) (InvImage.wf val wellFounded_lt)

instance : WellFoundedLT Code := ⟨wf⟩

theorem induction {P : Code → Prop} (step : ∀ c, (∀ d < c, P d) → P c)
    (c : Code) : P c := wf.induction c step

end Code

end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.onto
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.check
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.orderIso
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.wf
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.induction
