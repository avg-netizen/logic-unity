import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg

/-!
# Patterns with moving maps: the first score fails, the second holds along ω

The level `movers f`: a pattern is a number of seeds with finitely many movers (`MainMeasMov.Data`, read off by f); the
worlds are the infinite ordinals α as index orders; a copy places the seeds increasingly so that every mover extends to an
increasing map of the indices. `oneMover` is the case of exactly one mover, `allMovers` the case of any finite number.
As embeddings we take the increasing maps of the indices, which are the embeddings of the calculus without movers.

* `oneMover_not_least`: along no α does every pattern that occurs have a least copy. So `Compare`, `Agree` and
  `Passes` fail too (`oneMover_not_compare`, `oneMover_not_agree`, `oneMover_not_passes`).
* `movers_front`: along ω a program lists the minimal copies.
* `movers_occ_pow`, `movers_occ_high`: which patterns occur is decidable along ω^r, r ≥ 1, and along every α ≥ ω^ω.
* `oneMover_not_recover`: the patterns do not recover the increasing maps along ω: not every increasing map carries
  copies to copies.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

universe u

/-- The infinite index orders. -/
abbrev Inf : Type (u+1) := {α : Ordinal.{u} // ω ≤ α}

/-- **Patterns with movers.** -/
noncomputable def movers {Q : Type} [Primcodable Q] (f : Q → Data) (hf : Computable f) : Level.{u+1, u+1} where
  Pat := Q
  size q := (f q).1
  size_comp := Computable.fst.comp hf
  World := Inf.{u}
  Pt w := Iio w.1
  Copy q _ ρ := StrictMono ρ ∧ Ext (rel (f q)) ρ
  Emb _ _ g := StrictMono g

/-- One mover: the number of seeds and the list of its pairs. -/
def single (q : ℕ × List (ℕ × ℕ)) : Data := (q.1, [q.2])

theorem single_comp : Computable single :=
  (Primrec.fst.pair (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp

noncomputable def oneMover : Level.{u+1, u+1} := movers single single_comp
noncomputable def allMovers : Level.{u+1, u+1} := movers id Computable.id

/-! ### The first score fails -/

/-- The pattern of `one_mover`. -/
def oneCode : ℕ × List (ℕ × ℕ) := (9, [(0, 3), (3, 5), (4, 7), (5, 8)])

theorem oneCode_ext {I : Type*} [Preorder I] (ρ : Fin 9 → I) : Ext (rel (single oneCode)) ρ ↔ Ext MainMeasMov.one ρ := by
  have e (i j : Fin 9) : (i.val, j.val) ∈ oneCode.2 ↔ MainMeasMov.one () i j := by
    revert i j; unfold MainMeasMov.one oneCode; decide
  constructor
  · intro h a
    obtain ⟨σ, hσ, H⟩ := h ⟨oneCode.2, List.mem_singleton.mpr rfl⟩
    exact ⟨σ, hσ, fun i j g => H i j ((e i j).mpr g)⟩
  · rintro h ⟨l, hl⟩
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨σ, hσ, H⟩ := h ()
    exact ⟨σ, hσ, fun i j g => H i j ((e i j).mp g)⟩

theorem oneMover_occurs (w : Inf.{u}) : oneMover.Occurs oneCode w := by
  obtain ⟨ρ, h, E⟩ := (one_mover w.2).1
  exact ⟨ρ, h, (oneCode_ext ρ).mpr E⟩

theorem oneMover_no_least (w : Inf.{u}) : ¬ ∃ c, oneMover.LeastCopy oneCode w c := by
  rintro ⟨ρ, ⟨h, E⟩, l⟩
  exact (one_mover w.2).2 ⟨ρ, ⟨h, (oneCode_ext ρ).mp E⟩, fun ρ' h' E' => l ρ' ⟨h', (oneCode_ext ρ').mpr E'⟩⟩

/-- **Along no infinite index order do patterns with one mover have least copies** (`one_mover`). -/
theorem oneMover_not_least (w : Inf.{u}) : ¬ oneMover.Least w :=
  fun h => oneMover_no_least w (h oneCode (oneMover_occurs w))

theorem oneMover_not_compare (w : Inf.{u}) : ¬ oneMover.Compare w := fun h => oneMover_not_least w h.least

theorem oneMover_not_agree (w w' : Inf.{u}) : ¬ oneMover.Agree w w' := fun h =>
  have ⟨c, _, _, _, hc, _⟩ := h oneCode oneCode (oneMover_occurs w) (oneMover_occurs w') (oneMover_occurs w)
    (oneMover_occurs w')
  oneMover_no_least w ⟨c, hc⟩

theorem oneMover_not_passes : ¬ (oneMover.{u}).Passes := fun h => oneMover_not_least ⟨ω, le_rfl⟩ (h.2.1 _)

/-! ### The second score along ω -/

/-- ω as an index order. -/
def om : Inf.{u} := ⟨ω, le_rfl⟩

/-- The n-th index. -/
def nth (n : ℕ) : Iio (ω : Ordinal.{u}) := ⟨n, natCast_lt_omega0 n⟩

theorem nth_le {a b : ℕ} : nth.{u} a ≤ nth b ↔ a ≤ b := by
  rw [← Subtype.coe_le_coe]; exact Nat.cast_le

/-- ℕ is the order of the indices below ω. -/
noncomputable def natIso : ℕ ≃o Iio (ω : Ordinal.{u}) where
  toEquiv := Equiv.ofBijective nth ⟨fun a b e => le_antisymm (nth_le.mp e.le) (nth_le.mp e.ge), fun x => by
    obtain ⟨n, hn⟩ := lt_omega0.mp x.2
    exact ⟨n, Subtype.ext hn.symm⟩⟩
  map_rel_iff' := nth_le

theorem ext_iso {ι I J : Type*} [LinearOrder I] [LinearOrder J] {m : ℕ} (e : I ≃o J) (G : ι → Fin m → Fin m → Prop)
    (ρ : Fin m → I) : Ext G (e ∘ ρ) ↔ Ext G ρ := by
  constructor
  · intro h a
    obtain ⟨σ, hσ, H⟩ := h a
    refine ⟨fun i => e.symm (σ (e i)), e.symm.strictMono.comp (hσ.comp e.strictMono), fun i j g => ?_⟩
    have : σ (e (ρ i)) = e (ρ j) := H i j g
    change e.symm (σ (e (ρ i))) = ρ j
    rw [this, e.symm_apply_apply]
  · intro h a
    obtain ⟨σ, hσ, H⟩ := h a
    refine ⟨fun j => e (σ (e.symm j)), e.strictMono.comp (hσ.comp e.symm.strictMono), fun i j g => ?_⟩
    simp [H i j g]

section
variable {Q : Type} [Primcodable Q] (f : Q → Data) (hf : Computable f)

theorem movers_copy_om (q : Q) (ρ : Fin (f q).1 → ℕ) :
    (movers.{u} f hf).Copy q om (natIso ∘ ρ) ↔ StrictMono ρ ∧ Ext (rel (f q)) ρ :=
  and_congr ⟨fun h _ _ l => natIso.lt_iff_lt.mp (h l), fun h => natIso.strictMono.comp h⟩ (ext_iso natIso _ ρ)

theorem movers_minimal_om (q : Q) (ρ : Fin (f q).1 → ℕ) :
    Minimal ((movers.{u} f hf).Copy q om) (natIso ∘ ρ) ↔
      Minimal (fun ρ : Fin (f q).1 → ℕ => StrictMono ρ ∧ Ext (rel (f q)) ρ) ρ := by
  constructor
  · intro m
    refine ⟨(movers_copy_om f hf q ρ).mp m.prop, fun τ hτ l i => ?_⟩
    exact natIso.le_iff_le.mp (m.le_of_le ((movers_copy_om f hf q τ).mpr hτ) (fun i => natIso.monotone (l i)) i)
  · intro m
    refine ⟨(movers_copy_om f hf q ρ).mpr m.prop, fun c hc l => ?_⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : Fin (f q).1 → ℕ, c = natIso ∘ τ := ⟨natIso.symm ∘ c, by funext i; simp⟩
    exact fun i => natIso.monotone (m.le_of_le ((movers_copy_om f hf q τ).mp hc) (fun i => natIso.le_iff_le.mp (l i)) i)

/-- **The second score holds along ω**, from `minCopies_iff`, `minCopies_below`, `minCopies_primrec`. The names of the
points are the natural numbers. -/
theorem movers_front : (movers.{u} f hf).Front om := by
  have nm {n : ℕ} (ρ : Fin n → ℕ) : Level.Names (L := movers.{u} f hf) (w := om) (fun n => some (natIso n)) (List.ofFn ρ)
      (natIso ∘ ρ) := by
    simp only [Level.Names, List.map_ofFn]; rfl
  refine ⟨ℕ, inferInstance, fun n => some (natIso n), fun p => decide (p.1 ≤ p.2), fun q => minCopies (f q),
    Primrec.nat_le.decide.to_comp, minCopies_primrec.to_comp.comp hf, ?_, fun q => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
  · rintro a b x y ha hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact decide_eq_true_iff.trans natIso.le_iff_le.symm
  · obtain ⟨ρ, rfl, m⟩ := (minCopies_iff (f q) v).mp hv
    exact ⟨_, (movers_minimal_om f hf q ρ).mpr m, nm ρ⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : Fin (f q).1 → ℕ, d = natIso ∘ τ := ⟨natIso.symm ∘ d, by funext i; simp⟩
    have h := (movers_copy_om f hf q τ).mp hd
    obtain ⟨ρ, le, hρ⟩ := minCopies_below (f q) τ h.1 h.2
    obtain ⟨ρ', e, m⟩ := (minCopies_iff (f q) _).mp hρ
    obtain rfl := List.ofFn_injective e
    exact ⟨_, fun i => natIso.monotone (le i), (movers_minimal_om f hf q ρ).mpr m, _, hρ, nm ρ⟩

/-! ### Which patterns occur -/

/-- Along ω^r. For r = 1 this is ω. -/
theorem movers_occ_pow (r : ℕ) (h : ω ≤ W.{u} r) : (movers.{u} f hf).Occ ⟨W r, h⟩ := by
  obtain ⟨_, k⟩ := occursPow_primrec.comp (Primrec.const r) Primrec.id
  refine computablePred_of (k.to_comp.comp hf) fun q => decide_eq_true_iff.trans ?_
  exact occursPow_iff r (f q)

/-- Along every α from ω^ω on the same patterns occur, and this is decidable. -/
theorem movers_occ_high (w : Inf.{u}) (h : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) ≤ w.1) :
    (movers.{u} f hf).Occ w := by
  obtain ⟨_, k⟩ := occursPow_primrec.comp Primrec.fst Primrec.id
  refine computablePred_of (k.to_comp.comp hf) fun q => decide_eq_true_iff.trans ((occursPow_iff.{u} _ (f q)).trans ?_)
  refine ⟨fun a => along_mono ?_ a, fun a => along_pow (Nat.le_succ _) (Along.good (α := w.1) a)⟩
  exact (MainMeasCalc.W_dl (MainMeasCalc.W_strict (Nat.lt_succ_self (f q).1))).le.trans h

end

/-! ### Recovery -/

/-- 0 goes to 0, every other n to n + 9. -/
def jump (n : ℕ) : ℕ := if n = 0 then 0 else n + 9

/-- **One mover does not recover the increasing maps along ω**: `jump` is increasing and carries the copy (0, 1, 2) of
the pattern 0 ↦ 1, 1 ↦ 2 to a tuple that is no copy. -/
theorem oneMover_not_recover : ¬ (oneMover.{u}).Recover om om := by
  intro H
  have mono : StrictMono jump := fun a b l => by unfold jump; split <;> split <;> omega
  have key := (H (fun x => natIso (jump (natIso.symm x)))).mpr
    (natIso.strictMono.comp (mono.comp natIso.symm.strictMono))
  let q : ℕ × List (ℕ × ℕ) := (3, [(0, 1), (1, 2)])
  have c : StrictMono (fun i : Fin 3 => i.val) ∧ Ext (rel (single q)) (fun i : Fin 3 => i.val) := by
    refine ⟨Fin.val_strictMono, fun a => ⟨fun n => n + 1, fun _ _ l => Nat.add_lt_add_right l 1, ?_⟩⟩
    obtain ⟨l, hl⟩ := a
    obtain rfl := List.mem_singleton.mp hl
    have k : ∀ i j : Fin 3, (i.val, j.val) ∈ [(0, 1), (1, 2)] → i.val + 1 = j.val := by decide
    exact fun i j g => k i j g
  have d := key q _ ((movers_copy_om single single_comp q _).mpr c)
  have e : (fun x => natIso.{u} (jump (natIso.symm x))) ∘ (natIso ∘ fun i : Fin 3 => i.val) =
      natIso ∘ fun i : Fin 3 => jump i.val := by funext i; simp
  have d := (congrArg (oneMover.Copy q om) e).mp d
  have E := ((movers_copy_om single single_comp q _).mp d).2
  let i (n : ℕ) (h : n < 3) : Fin (single q).1 := ⟨n, h⟩
  have := (MainMeasMov.ext_nat.mp E ⟨q.2, List.mem_singleton.mpr rfl⟩ (i 0 (by decide)) (i 1 (by decide))
    (show (0, 1) ∈ [(0, 1), (1, 2)] by decide) (i 1 (by decide)) (i 2 (by decide))
    (show (1, 2) ∈ [(0, 1), (1, 2)] by decide)).2
  simp [jump, i] at this

/-- Any two index orders embed in one: the shorter is a beginning of the longer. -/
theorem movers_common {Q : Type} [Primcodable Q] (f : Q → Data) (hf : Computable f) : (movers.{u} f hf).Common := by
  intro w w'
  exact ⟨⟨max w.1 w'.1, w.2.trans (le_max_left _ _)⟩, fun x => ⟨x.1, lt_of_lt_of_le x.2 (le_max_left w.1 w'.1)⟩,
    fun x => ⟨x.1, lt_of_lt_of_le x.2 (le_max_right w.1 w'.1)⟩, fun _ _ l => l, fun _ _ l => l⟩

end LogicUnity.CrossRepo.MainBench
