import LogicUnity.CrossRepo.JointPinsCountable

/-! The core of the joint-pin relation.

A *core point* reaches every later point by a width-zero row.  For pure `R₂` the point
`coreBound` has this property (`RnBeyondCore.coreBound_rowOne_all`).

* Every finite set of points comes below a core point with all its rows (`Core.reflect`), so every
  certificate of a Qi pattern does (`Core.cert_below`).
* Under a normal measure the core points have measure one (`core_of_measure`), so there is a least
  one, and it does not change on passing to the iterated ultrapower (`core_const_iff`,
  `least_core_const`).  The seeds are core points there (`seed_core`). -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

def Core (a : Ω) : Prop := ∀ c, a < c → Reach a c

/-- A row whose roof is a core point has every later roof. -/
theorem Core.roofs {n : ℕ} {x y : ℕ → Ω} (h : E n x y) (core : Core (y n)) {c : Ω} (lt : y n < c) :
    E n x (Function.update y n c) := h.lift (core c lt)

/-- **Every finite set of points comes below a core point**, fixing what is already below it
and keeping all rows. -/
theorem Core.reflect [NoMaxOrder Ω] {a : Ω} (core : Core a) (F : Finset Ω) : ∃ h : Ω → Ω,
    (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ p ∈ F, p < a → h p = p) ∧ (∀ p ∈ F, h p < a) ∧
      ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, a < c ∧ ∀ p ∈ F, p < c := by
    obtain ⟨c, hc⟩ := exists_gt ((insert a F).max' (Finset.insert_nonempty a F))
    exact ⟨c, (Finset.le_max' _ a (Finset.mem_insert_self a F)).trans_lt hc,
      fun p hp => (Finset.le_max' _ p (Finset.mem_insert_of_mem hp)).trans_lt hc⟩
  obtain ⟨h, r⟩ := (core c hc.1).respond F hc.2
  exact ⟨h, r.mono, r.fix, r.bound, r.keep⟩

theorem act_map {F : Finset Ω} {h : Ω → Ω}
    (keep : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → E m (h ∘ u) (h ∘ v))
    {zs : List Ω} {l : ℕ} (act : Act zs l) (inF : ∀ z ∈ zs, z ∈ F) : Act (zs.map h) l := by
  obtain ⟨l0, n, w, rfl, row⟩ := act
  have mem (i) (hi : i < n + l + 1) : w i ∈ F :=
    inF _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  exact ⟨l0, n, h ∘ w, by rw [List.map_map],
    keep n w _ row fun i hi => ⟨mem i (by omega), mem (i + l) (by omega)⟩⟩

/-- **Every certificate of a valid Qi pattern has a copy below each core point.** -/
theorem Core.cert_below [NoMaxOrder Ω] {a : Ω} (core : Core a) {P : Pat} (v : Valid P)
    {θ : ℕ → Ω} (c : ReflectionCertificates.CleanRows.Cert (system Ω) P θ) :
    ∃ θ' : ℕ → Ω, ReflectionCertificates.CleanRows.Cert (system Ω) P θ' ∧
      ∀ i ≤ P.length + 1, θ' i < a := by
  classical
  let F : Finset Ω := (Finset.range (P.length + 2)).image θ
  have inF (i) (hi : i ≤ P.length + 1) : θ i ∈ F :=
    Finset.mem_image_of_mem θ (Finset.mem_range.mpr (by omega))
  obtain ⟨h, mono, -, bound, keep⟩ := core.reflect F
  refine ⟨h ∘ θ, ⟨fun i j ij hj => mono _ (inF i (by omega)) _ (inF j hj) (c.mono i j ij hj), ?_⟩,
    fun i hi => bound _ (inF i hi)⟩
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows k hk
  have ent (x) (hx : x ∈ P[k].1) : θ x ∈ F := inF x (by have := row.entry_le hx; omega)
  obtain ⟨main, ptr⟩ := c.rows _ hr
  refine ⟨fun three => ?_, fun p i j eq => ?_⟩
  · have := act_map keep (main three) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact ent x hx
    rwa [List.map_map] at this
  · have mem (x) (hx : x ∈ [p, i, j]) : θ x ∈ F :=
      ent x (by rw [eq]; exact List.mem_append_right [0, 1, 2] hx)
    exact act_map keep (ptr p i j eq) fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      exacts [mem p (by simp), mem i (by simp), mem j (by simp)]

/-! ### Core points from a normal measure -/

open LogicUnity.CrossRepo.SubtleReflection (HomogFor) in
/-- **Core points have measure one.** -/
theorem core_of_measure (M : NormalMeasure Ω) : {a : Ω | Core a} ∈ M.U := by
  obtain ⟨G, GU, charts⟩ := chart_set M
  refine Filter.mem_of_superset GU fun a ha c ac => ?_
  obtain ⟨b, hb, cb⟩ := M.above GU c
  let X : ℕ → Ω := fun i => if i = 0 then a else b
  have H : HomogFor (types (Ω := Ω)) 1 X := charts 1 X
    (by intro i j ij j1; obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
        simpa [X] using ac.trans cb)
    (by intro i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals simpa [X])
  have row : E 0 (X ∘ fun _ => 0) (X ∘ fun _ => 1) :=
    chart H (n := 0) (I := fun _ => 0) (J := fun _ => 1) (by omega) (by omega) (by omega) le_rfl
  have reach : Reach a b := row.congr (fun _ _ => by simp [X]) fun _ _ => by simp [X]
  exact reach.lower ac.le cb.le

/-- So there is a least core point. -/
theorem exists_least_core (M : NormalMeasure Ω) : ∃ a : Ω, Core a ∧ ∀ b, Core b → a ≤ b := by
  obtain ⟨a₀, h₀⟩ := M.U.nonempty_of_mem (core_of_measure M)
  obtain ⟨a, ha, least⟩ := wellFounded_lt.has_min {a : Ω | Core a} ⟨a₀, h₀⟩
  exact ⟨a, ha, fun b hb => not_lt.mp (least b hb)⟩

/-- **A point is a core point iff its image in the iterated ultrapower is.** -/
theorem core_const_iff (M : NormalMeasure Ω) (a : Ω) :
    Core a ↔ Core (cls M 0 fun _ => a) := by
  constructor
  · intro core c ac
    obtain ⟨N, -, R, hR⟩ := common (M := M) {c} 0
    have rc : c = cls M N (R c) := hR c (by simp)
    have ra : cls M 0 (fun _ => a) = cls M N fun _ => a := cls_lift (Nat.zero_le N) _
    rw [ra, rc] at ac
    have row : E 0 (fun _ => cls M N fun _ => a) (fun _ => cls M N (R c)) :=
      los_cls.mpr (prodMem_mono M (fun xs hx => core _ hx) (cls_lt.mp ac))
    exact row.congr (fun _ _ => ra.symm) fun _ _ => rc.symm
  · intro core c ac
    have lt : cls M 0 (fun _ => a) < cls M 0 fun _ => c := cls_lt.mpr (show prodMem M 0 _ from ac)
    exact (const_row M 0 (fun _ => a) (fun _ => c)).mpr (core _ lt)

/-- The seeds are core points of the iterated ultrapower. -/
theorem seed_core (M : NormalMeasure Ω) (i : ℕ) : Core (seed (M := M) i) := by
  intro c ic
  obtain ⟨N, -, R, hR⟩ := common (M := M) {c} 0
  have rc : c = cls M N (R c) := hR c (by simp)
  have cN : c < seed (M := M) N := rc ▸ arity_le_lt_seed M (R c)
  have iN : i < N := (seed_strictMono M).lt_iff_lt.mp (ic.trans cN)
  have row : E 0 (fun _ => seed (M := M) i) (fun _ => seed (M := M) N) :=
    seed_rows M (n := 0) (I := fun _ => i) (K := fun _ => N) (by omega) (by omega) fun _ _ => iN.le
  exact Reach.lower row ic.le cN.le

/-- **The least core point is the same in the ultrapower**: it is the image of the least core
point of the measured order. -/
theorem least_core_const (M : NormalMeasure Ω) {a : Ω} (least : ∀ b, Core b → a ≤ b)
    {b : IterUlt M} (hb : Core b) : cls M 0 (fun _ => a) ≤ b := by
  by_contra lt
  rw [not_le] at lt
  have below : b < seed (M := M) 0 := lt.trans (arity_le_lt_seed M fun _ => a)
  obtain ⟨f, rfl⟩ := exists_arity_le_of_lt_seed M below
  have eq : (IterUlt.mk ⟨0, f⟩ : IterUlt M) = cls M 0 fun _ => f Fin.elim0 :=
    congrArg (cls M 0) (funext fun xs => congrArg f (funext fun i => i.elim0))
  rw [eq] at hb lt
  have := least _ ((core_const_iff M _).mpr hb)
  exact absurd (cls_lt.mp lt : prodMem M 0 _) (not_lt.mpr this)

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.Core.cert_below
#print axioms LogicUnity.CrossRepo.JointPins.core_of_measure
#print axioms LogicUnity.CrossRepo.JointPins.core_const_iff
#print axioms LogicUnity.CrossRepo.JointPins.least_core_const
