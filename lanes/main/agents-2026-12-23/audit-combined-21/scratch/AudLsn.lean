import LogicUnity.CrossRepo.RoadWeakBaseLsnList
import LogicUnity.CrossRepo.RoadWeakBaseLsnSen

/-! Second reading of RoadWeakBaseLsn{List,Pat,Lie,Sen}: control theorems. -/

universe u

namespace AudLsn
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Lsn Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS Shift)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- `closed_parts` as it stands says that some T has `Conc`: the same formula, by definition. -/
theorem conc_is {S : Ordinal.{0} → Ordinal.{0}} (h : Shift S) {m : ℕ} (hm : 0 < m) (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) (inv : Sys.InvS S m Φ) : ∃ T : Set (Prs S m), Conc S m Φ T :=
  MainBenchMrp.closed_parts h hm Φ inv

/-- ω·ξ, with the link between Φ and Θ, and for EVERY T with the conclusion of `closed_parts`. -/
theorem resM_every {m : ℕ} (hm : 0 < m) (Θ : Set ℕ) : ∃ Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop, Sys.InvS (fun x => ω * x) m Φ ∧
    (∀ i s ρ, sysM.Pn i s ρ → (Φ (ω ^ sysM.κ i) ρ ↔ sysM.TyIn i Θ s) ∧ (Minimal (Φ (ω ^ sysM.κ i)) ρ ↔ sysM.Mi i m Θ s)) ∧
    ∀ T, Conc (fun x => ω * x) m Φ T → (Lst sysM T).Finite ∧ Lst sysM T ⊆ Θ ∧ ∀ i, (∀ s, sysM.Mi i m Θ s ↔ ∃ t ∈ Lst sysM T, sysM.Le i m t s) ∧
      ∀ s, Pts (𝔐 := standard) (sysM.D i) (sysM.L i) m s → sysM.TyIn i Θ s → ∃ t ∈ Lst sysM T, ∃ s', sysM.Le i m t s' ∧ Abv (𝔐 := standard) (sysM.L i) m s' s := by
  have ex (i : sysM.I) (s : ℕ) (hs : Pts (𝔐 := standard) (sysM.D i) (sysM.L i) m s) := typM_ex (𝔐 := standard) i.2.1 hs
  obtain ⟨Φ, inv, E⟩ := (sysM.parts_core mul_strict hm ex).2 Θ
  exact ⟨Φ, inv, E, fun T hT => list_core mul_strict sysM hm (Shift.least (.inr rfl)) ex hT E⟩

/-- ξ ↦ β + ξ, the same. -/
theorem rebB_every (β : Ordinal.{0}) {m : ℕ} (hm : 0 < m) (Θ : Set ℕ) : ∃ Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop, Sys.InvS (fun x => β + x) m Φ ∧
    (∀ i s ρ, (sysB β).Pn i s ρ → (Φ (ω ^ (sysB β).κ i) ρ ↔ (sysB β).TyIn i Θ s) ∧ (Minimal (Φ (ω ^ (sysB β).κ i)) ρ ↔ (sysB β).Mi i m Θ s)) ∧
    ∀ T, Conc (fun x => β + x) m Φ T → (Lst (sysB β) T).Finite ∧ Lst (sysB β) T ⊆ Θ ∧ ∀ i, (∀ s, (sysB β).Mi i m Θ s ↔ ∃ t ∈ Lst (sysB β) T, (sysB β).Le i m t s) ∧
      ∀ s, Pts (𝔐 := standard) ((sysB β).D i) ((sysB β).L i) m s → (sysB β).TyIn i Θ s → ∃ t ∈ Lst (sysB β) T, ∃ s', (sysB β).Le i m t s' ∧ Abv (𝔐 := standard) ((sysB β).L i) m s' s := by
  have ex (i : (sysB β).I) (s : ℕ) (hs : Pts (𝔐 := standard) ((sysB β).D i) ((sysB β).L i) m s) := typB_ex (𝔐 := standard) i.2.1 i.2.2.2.1 hs
  obtain ⟨Φ, inv, E⟩ := ((sysB β).parts_core (add_strict β) hm ex).2 Θ
  exact ⟨Φ, inv, E, fun T hT => list_core (add_strict β) (sysB β) hm (Shift.least (.inl ⟨β, rfl⟩)) ex hT E⟩

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

/-- All places of y, in order. -/
theorem all_places (y : 𝔐.N) (hy : IsSeq y) : ∃ u, len u = len y ∧ Sub y u y ∧ ∀ y', IsSeq y' → len y' = len y → Sub y' u y' := by
  obtain ⟨u, -, u2, u3⟩ := seq_fn (𝔐 := 𝔐) (g := fun i => i) (by bdd) (len y)
  refine ⟨u, u2, ⟨hy, u2.symm, fun i hi => ?_⟩, fun y' h' e => ⟨h', e.trans u2.symm, fun i hi => ?_⟩⟩ <;> rw [u3 i (u2 ▸ hi)]
  exacts [⟨u2 ▸ hi, rfl⟩, ⟨by rw [e]; exact u2 ▸ hi, rfl⟩]

/-- "Looks the same" is not weaker than "has the same datum": for a closed tuple y the two agree. -/
theorem lookB_iff {D L D' L' : Set 𝔐.N} {B B' y y' P : 𝔐.N} (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (hy : ClosedB D L B y) (d : DatB D L B P y) (s : IsSeq y') :
    LookB D L B D' L' B' y y' ↔ ClosedB D' L' B' y' ∧ DatB D' L' B' P y' := by
  refine ⟨fun h => ?_, fun h => lookB l l' hB hB' hy d h.1 h.2⟩
  obtain ⟨u, -, a, b⟩ := all_places y hy.tup.seq
  exact (h.2 u y y' P a (b y' s h.1)).mp ⟨hy, d⟩

theorem lookM_iff {D L D' L' : Set 𝔐.N} {y y' P : 𝔐.N} (l : Lin D L) (l' : Lin D' L') (hy : ClosedM D L y) (d : DatM D L P y) (s : IsSeq y') :
    LookM D L D' L' y y' ↔ ClosedM D' L' y' ∧ DatM D' L' P y' := by
  refine ⟨fun h => ?_, fun h => lookM l l' hy d h.1 h.2⟩
  obtain ⟨u, -, a, b⟩ := all_places y hy.1.tup.seq
  exact (h.2 u y y' P a (b y' s h.1)).mp ⟨hy, d⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B y P : 𝔐.N}
include l
/-- **Only the first n terms of β count**, n the number of members. -/
theorem cut_ex2 (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (d : DatB D L B P y) : ∃ B', B' ∈ Pw D L ∧ len B' ≤ len y ∧ ClosedB D L B' y ∧ DatB D L B' P y ∧ ∀ i, i < len B' → ent B' i = ent B i := by
  rcases le_or_gt (len B) (len y) with h | h
  · exact ⟨B, hB, h, hy, d, fun _ _ => rfl⟩
  obtain ⟨C, c1, c2, c3⟩ := seq_fn (g := fun i => ent B i) (by bdd [Fn0.ent]) (len y)
  have hC : C ∈ Pw D L := pw_pre c1 hB (c2.trans_le h.le) fun i hi => c3 i (c2 ▸ hi)
  have ml {p : 𝔐.N} (hp : p < len y) : len (ent y p) < len y := mem_len l (cl_zero l hy) hp
  -- sums
  have cu {k t : 𝔐.N} (ht : t ∈ D) (hk : k < len y) : Cut L B t k ↔ Cut L C t k := by
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨c2.symm ▸ hk.le, fun i hi => by rw [c3 i (hi.trans hk)]; exact h2 i hi, fun i hi hk' => by have hi := c2 ▸ hi; rw [c3 i hi]; exact h3 i (hi.trans h) hk'⟩
    · rintro ⟨-, h2, h3⟩
      have low : Less L (ent B k) t := by have := h3 k (c2.symm ▸ hk) le_rfl; rwa [c3 k hk] at this
      refine ⟨(hk.trans h).le, fun i hi => by have := h2 i hi; rwa [c3 i (hi.trans hk)] at this, fun i hi hk' => ?_⟩
      rcases hk'.eq_or_lt with rfl | lt
      · exact low
      · have dk := hB.2.1 k (hk.trans h); have di := hB.2.1 i hi
        rcases l.tot _ _ di dk with q | q | q
        exacts [l.tr _ _ _ di dk ht q low, q ▸ low, absurd q (hB.2.2 i hi k lt)]
  have ad {a c : 𝔐.N} (ha : a ∈ Pw D L) (hc : len c < len y) : AddR L B a c ↔ AddR L C a c := by
    refine or_congr (and_congr_right fun _ => ⟨fun e => absurd (e ▸ hc) (not_lt.mpr h.le), fun e => absurd (e ▸ hc) (not_lt.mpr c2.ge)⟩) (and_congr_right fun a0 => exists_congr fun k => ?_)
    have a1 : ent a 0 ∈ D := ha.2.1 0 (pos_iff_ne_zero.mpr a0)
    have kn (e : len c = k + len a) : k < len y := lt_of_le_of_lt (le_self_add.trans_eq e.symm) hc
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      have k1 := kn h2
      exact ⟨c2.symm ▸ k1.trans (lt_succ_self _), (cu a1 k1).mp h1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)).symm, h4⟩
    · rintro ⟨-, h1, h2, h3, h4⟩
      have k1 := kn h2
      exact ⟨(k1.trans h).trans (lt_succ_self _), (cu a1 k1).mpr h1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)), h4⟩
  -- values
  have lx {x : 𝔐.N} (hx : len x < len y) : LexS L x B ↔ LexS L x C := by
    constructor
    · rintro ⟨k, -, h2, h3, h4⟩
      have k1 := h2.trans_lt hx
      exact ⟨k, c2.symm ▸ k1, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)).symm, h4.imp id fun q => ⟨q.1, by rw [c3 k k1]; exact q.2⟩⟩
    · rintro ⟨k, -, h2, h3, h4⟩
      have k1 := h2.trans_lt hx
      exact ⟨k, k1.trans h, h2, fun i hi => (h3 i hi).trans (c3 i (hi.trans k1)), h4.imp id fun q => ⟨q.1, by have := q.2; rwa [c3 k k1] at this⟩⟩
  have va {q : 𝔐.N} (hq : q < len y) : ValR D L B (ent y q) ↔ ValR D L C (ent y q) :=
    (val_iff l hB (hy.tup.dom q hq)).trans ((not_congr (lx (ml hq))).trans (val_iff l hC (hy.tup.dom q hq)).symm)
  have am (p : 𝔐.N) (hp : p < len y) (q : 𝔐.N) (hq : q < len y) := ad (hy.tup.dom p hp) (ml hq)
  refine ⟨C, hC, c2.le, ⟨hy.tup, hy.zero, hy.stop, fun z hz q hq a => ?_⟩, (dat_sam d).mpr ⟨rfl, fun _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, am, fun q hq => va hq⟩, fun i hi => c3 i (c2 ▸ hi)⟩
  exact hy.pre z hz q hq ((ad hz (ml hq)).mpr a)

end
end
end AudLsn
#print axioms AudLsn.conc_is
#print axioms AudLsn.resM_every
#print axioms AudLsn.rebB_every
#print axioms AudLsn.all_places
#print axioms AudLsn.lookB_iff
#print axioms AudLsn.lookM_iff
#print axioms AudLsn.cut_ex2
