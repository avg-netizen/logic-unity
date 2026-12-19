import LogicUnity.CrossRepo.RealizeAllWalks

/-!
# Comparing whole iterates, not only their named points

A chart with strictly increasing slot sequence p represents an elementary
copy of the old iterate. Agreement, inclusion and finite-prefix inclusion
are all detected exactly by the slots.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p q f g : ℕ → ℕ}

local notation "s" => seed (M:=U)
open RawBLPWellFormed
open MixedIter (prefixIso prefix_seed prefix_shift uniform emb_eq_iff support_seed lt_seed_iff)

omit [WellFoundedLT Ω] in
theorem slots_seed (i : ℕ) : slots (s i) = {i} := by
  rw [slots,prefix_seed,support_seed]

omit [WellFoundedLT Ω] in
theorem slots_below (x : IterUlt U) (n : ℕ) : x < s n ↔ ∀ i ∈ slots x, i < n := by
  rw [←(prefixIso U).lt_iff_lt,prefix_seed,lt_seed_iff]
  rfl

omit [WellFoundedLT Ω] in
theorem slot_agree (m : StrictMono p) (n : StrictMono q) (x : IterUlt U) :
    shift U p m x = shift U q n x ↔ ∀ i ∈ slots x, p i = q i := by
  rw [←(prefixIso U).injective.eq_iff,prefix_shift,prefix_shift]
  exact emb_eq_iff (uniform U ℕ) (uniform U ℕ) m (fun _ => rfl) n (fun _ => rfl) _

namespace Representation
variable (D : Representation U Y)

theorem chart_el (m : StrictMono p) : Elementary (D.includeOld m) := D.incl.comp (shift_el U m)

theorem image (m : StrictMono p) (x : IterUlt U) :
    D.into x ∈ Set.range (D.includeOld m) ↔ ∀ i ∈ slots x, i ∈ Set.range p := by
  rw [←range_iff m]
  exact ⟨by rintro ⟨z,h⟩;exact ⟨z,D.incl.mono.injective h⟩,
    by rintro ⟨z,rfl⟩;exact ⟨z,rfl⟩⟩

theorem named (m : StrictMono p) (i : ℕ) :
    D.into (s i) ∈ Set.range (D.includeOld m) ↔ i ∈ Set.range p := by
  rw [D.image,slots_seed]
  simp

theorem compare (m : StrictMono p) (n : StrictMono q) (x : IterUlt U) :
    D.includeOld m x ∈ Set.range (D.includeOld n) ↔ ∀ i ∈ slots x, p i ∈ Set.range q := by
  change D.into (shift U p m x) ∈ Set.range (D.includeOld n) ↔ _
  rw [D.image,slots_shift]
  simp

theorem inclusion (m : StrictMono p) (n : StrictMono q) :
    Set.range (D.includeOld m) ⊆ Set.range (D.includeOld n) ↔ Set.range p ⊆ Set.range q := by
  constructor
  · rintro a _ ⟨i,rfl⟩
    exact (D.named n _).mp (a ((D.named m _).mpr ⟨i,rfl⟩))
  · rintro a _ ⟨x,rfl⟩
    exact (D.compare m n x).mpr fun i _ => a ⟨i,rfl⟩

theorem agree (m : StrictMono p) (n : StrictMono q) (x : IterUlt U) :
    D.includeOld m x = D.includeOld n x ↔ ∀ i ∈ slots x, p i = q i :=
  D.incl.mono.injective.eq_iff.trans (slot_agree m n x)

theorem commutes (m : StrictMono p) (n : StrictMono q) (b : StrictMono f) (x : IterUlt U) :
    D.includeOld n (shift U f b x) = D.includeOld m x ↔ ∀ i ∈ slots x, q (f i) = p i := by
  rw [includeOld,Function.comp_apply,←shift_comp]
  exact D.agree (n.comp b) m x

theorem factor (m : StrictMono p) (n : StrictMono q) (b : StrictMono f) :
    D.includeOld n ∘ shift U f b = D.includeOld m ↔ q ∘ f = p := by
  constructor
  · intro e
    funext i
    exact (D.commutes m n b (s i)).mp (congrFun e _) _ (by rw [slots_seed];simp)
  · intro e
    exact funext fun x => (D.commutes m n b x).mpr fun i _ => congrFun e i

theorem universal (m : StrictMono p) (n : StrictMono q) :
    Set.range (D.includeOld m) ⊆ Set.range (D.includeOld n) ↔
    ∃! F : IterUlt U → IterUlt U, Elementary F ∧ D.includeOld n ∘ F = D.includeOld m := by
  constructor
  · intro a
    have sub := (D.inclusion m n).mp a
    choose b e using (show ∀ i, ∃ k, q k = p i from fun i => sub ⟨i,rfl⟩)
    have mb : StrictMono b := fun i j l => n.lt_iff_lt.mp (by rw [e,e];exact m l)
    have z := (D.factor m n mb).mpr (funext e)
    refine ⟨_,⟨shift_el U mb,z⟩,fun g h => funext fun x => ?_⟩
    exact (D.chart_el n).mono.injective (congrFun (h.2.trans z.symm) x)
  · rintro ⟨F,⟨_,e⟩,_⟩ _ ⟨x,rfl⟩
    exact ⟨_,congrFun e x⟩

theorem through (m : StrictMono p) (n : StrictMono q) (b : StrictMono f) (k : ℕ) :
    (∀ x < s k, D.includeOld n (shift U f b x) = D.includeOld m x) ↔
      ∀ i < k, q (f i) = p i := by
  refine ⟨fun e i hi => ?_,fun e x hx => (D.commutes m n b x).mpr
    fun i l => e i ((slots_below _ _).mp hx i l)⟩
  exact (D.commutes m n b _).mp (e _ (seed_strictMono U hi)) _ (by rw [slots_seed];simp)

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.slots_below
#print axioms LogicUnity.CrossRepo.RealizePair.slot_agree
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.image
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.compare
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.inclusion
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.factor
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.universal
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.through
