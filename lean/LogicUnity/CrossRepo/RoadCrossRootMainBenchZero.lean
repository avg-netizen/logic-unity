import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RnCategoricity
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg

/-!
# Stage 0 passes the test

The level `zero`: patterns are the codes c with `pattern 2 c` (Carlson's patterns of order two); the worlds are the
sound order-two hierarchies on well-orders (`RnCategoricity.SoundHierarchy`); a copy is an increasing tuple with
exactly the relations of the pattern; the embeddings are the increasing maps that keep and reflect both relations.

`zero_passes`: this level passes. For recovery this says little: the patterns with two points already are the relations.
-/

namespace LogicUnity.CrossRepo.MainBench
open OriginalProblems.Patterns Alexander313.Carlson Alexander313.Carlson.ComputablePointedPresentation
open Alexander313.Carlson.Finite PrimitiveFiniteOperations PrimitiveRationalData
open LogicUnity.CrossRepo.RnCategoricity LogicUnity.CrossRepo.RnCarlson313
open LogicUnity.CrossRepo.MainMeasMov (pr_all_lt pr_imp pr_lt pr_le)

set_option autoImplicit false

universe u

/-- A well-order with a sound hierarchy of order two. -/
structure Hier where
  β : Type u
  [ord : LinearOrder β]
  B : SoundHierarchy β

attribute [instance] Hier.ord

/-- The tuple has exactly the relations of the code. -/
def Exact {β : Type u} [LinearOrder β] (B : SoundHierarchy β) (c : ℕ) (f : Fin (size c) → β) : Prop :=
  StrictMono f ∧ ∀ i j : Fin (size c), (rel c 1 i j ↔ B.r₁ (f i) (f j)) ∧ (rel c 2 i j ↔ B.r₂ (f i) (f j))

theorem size_prim : Primrec size := Primrec.fst.comp Primrec.unpair

/-- **Stage 0.** -/
def zero : Level.{u+1, u} where
  Pat := ℕ
  size := size
  size_comp := size_prim.to_comp
  World := Hier.{u}
  Pt w := w.β
  Copy c w f := pattern 2 c ∧ Exact w.B c f
  Emb w w' g := StrictMono g ∧ (∀ x y, w.B.r₁ x y ↔ w'.B.r₁ (g x) (g y)) ∧ ∀ x y, w.B.r₂ x y ↔ w'.B.r₂ (g x) (g y)

section
variable {β : Type u} [LinearOrder β] (B : SoundHierarchy β) {c d : ℕ}

/-- A covering of the seed, from a tuple. -/
theorem covering_of {f : Fin (size c) → β} (hc : 0 < size c) (hf : StrictMono f)
    (h1 : ∀ i j : Fin (size c), rel c 1 i j → B.r₁ (f i) (f j))
    (h2 : ∀ i j : Fin (size c), rel c 2 i j → B.r₂ (f i) (f j)) :
    ∃ g : ℚ → β, (∀ i : Fin (size c), g (slot i) = f i) ∧ BCovering B (seed c).toStr g := by
  have : Nonempty (Fin (size c)) := ⟨⟨0, hc⟩⟩
  have eq (j : Fin (size c)) : (f ∘ Function.invFun (slot (c := c))) (slot j) = f j :=
    congrArg f (Function.leftInverse_invFun slot_mono.injective j)
  refine ⟨_, eq, ?_, ?_, ?_⟩
  all_goals
    intro x hx y hy
    obtain ⟨j, rfl⟩ := mem.mp hx
    obtain ⟨l, rfl⟩ := mem.mp hy
    rw [eq, eq]
  · exact fun e => hf (slot_mono.lt_iff_lt.mp e)
  · exact fun e => h1 j l ((first j l).mp e)
  · exact fun e => h2 j l ((second j l).mp e)

/-- The least covering, as a tuple. -/
noncomputable def low (hc : pattern 2 c) (h : BCovered B (seed c).toStr) (i : Fin (size c)) : β :=
  bLeast B (pattern_iff.mp hc).2 h (slot i)

theorem low_exact (hc : pattern 2 c) (h : BCovered B (seed c).toStr) : Exact B c (low B hc h) := by
  have e := bLeast_isIso B (pattern_iff.mp hc).2 h
  refine ⟨fun i j l => e.2.1 _ (inside i) _ (inside j) (slot_mono l), fun i j => ?_⟩
  have := e.2.2 _ (inside i) _ (inside j)
  exact ⟨(first i j).symm.trans this.1, (second i j).symm.trans this.2⟩

theorem occurs_covered : (∃ f, pattern 2 c ∧ Exact B c f) ↔ pattern 2 c ∧ BCovered B (seed c).toStr := by
  constructor
  · rintro ⟨f, hc, hf, h⟩
    obtain ⟨g, -, hg⟩ := covering_of B hc.1 hf (fun i j => (h i j).1.mp) fun i j => (h i j).2.mp
    exact ⟨hc, g, hg⟩
  · rintro ⟨hc, h⟩
    exact ⟨_, hc, low_exact B hc h⟩

theorem low_least (hc : pattern 2 c) (h : BCovered B (seed c).toStr) {f : Fin (size c) → β} (hf : Exact B c f) :
    low B hc h ≤ f := by
  obtain ⟨g, e, hg⟩ := covering_of B hc.1 hf.1 (fun i j => (hf.2 i j).1.mp) fun i j => (hf.2 i j).2.mp
  intro i
  rw [← e i]
  exact bLeast_le B _ h hg _ (inside i)

/-- The point of the core. -/
noncomputable def lowCore (hc : pattern 2 c) (h : BCovered B (seed c).toStr) (i : Fin (size c)) :
    {x : β // CorePointB B x} :=
  ⟨low B hc h i, (seed c).toStr.U.image (bLeast B (pattern_iff.mp hc).2 h),
    Finset.mem_image_of_mem _ (inside i), bLeast_isominimal B _ h⟩

/-- The place of a point of a least copy is the ordinal of the pointed pattern, as in
`bValue_le_iff_carlson_value_le`. -/
theorem lowCore_label (hc : pattern 2 c) (h : BCovered B (seed c).toStr) (i : Fin (size c)) :
    coreEmbed B (lowCore B hc h i) = label (pointCode c i) := by
  let s : CoreSeed := ⟨seed c, (pattern_iff.mp hc).2⟩
  have h1 := coreEmbed_bLeast B (pattern_iff.mp hc).2 h (coreRealization s).seed_isIso
    (fun ψ hψ x hx => (coreRealization s).seed_minimal hψ hx) (inside i)
  refine h1.trans ?_
  let p : PointedPattern := ⟨s, slot i, inside i⟩
  change p.iota = label (encodePoint p)
  rw [label, point_encodePoint]

theorem low_le (hc : pattern 2 c) (h : BCovered B (seed c).toStr) (hd : pattern 2 d)
    (h' : BCovered B (seed d).toStr) (i : Fin (size c)) (j : Fin (size d)) :
    low B hc h i ≤ low B hd h' j ↔ label (pointCode c i) ≤ label (pointCode d j) := by
  rw [← lowCore_label B hc h i, ← lowCore_label B hd h' j]
  exact ((coreEmbed_strictMono B).le_iff_le (a := lowCore B hc h i) (b := lowCore B hd h' j)).symm

/-- A pattern is covered iff its value lies below the height of the core. -/
theorem covered_iff (hc : pattern 2 c) : BCovered B (seed c).toStr ↔ value c < coreHeight B := by
  have top : size c - 1 < size c := by have := hc.1; omega
  constructor
  · intro h
    have := coreEmbed_lt_coreHeight B (lowCore B hc h ⟨size c - 1, top⟩)
    rwa [lowCore_label] at this
  · intro h
    obtain ⟨m, H⟩ := coord_covers hc
    have lt (i : Fin (size c)) : coord c i < coreHeight B :=
      (m.monotone (show i ≤ ⟨size c - 1, top⟩ from Nat.le_sub_one_of_lt i.2)).trans_lt h
    choose f hf using fun i => exists_coreEmbed_of_lt_coreHeight B (lt i)
    obtain ⟨g, -, hg⟩ := covering_of B hc.1 (f := fun i => (f i).1)
      (fun i j l => (coreEmbed_strictMono B).lt_iff_lt.mp (by rw [hf, hf]; exact m l))
      (fun i j e => (coreEmbed_r₁_iff B _ _).mpr (by rw [hf, hf]; exact H 1 (by decide) i j e))
      (fun i j e => (coreEmbed_r₂_iff B _ _).mpr (by rw [hf, hf]; exact H 2 le_rfl i j e))
    exact ⟨g, hg⟩

end

/-! ### The tests -/

theorem bit_prim : PrimrecPred fun q : ℕ × ℕ × ℕ × ℕ => rel q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have k : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have ij : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have b : PrimrecPred fun q : ℕ × ℕ × ℕ × ℕ => Proofs.N61.rawRowBit q.1 q.2.1 q.2.2.1 q.2.2.2 = true :=
    Primrec.eq.comp (Proofs.N61.primrec_rawRowBit.comp (Primrec.fst.pair (k.pair ij))) (Primrec.const true)
  have z : PrimrecPred fun q : ℕ × ℕ × ℕ × ℕ => q.2.1 = 0 := Primrec.eq.comp k (Primrec.const 0)
  have l : PrimrecPred fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 ≤ q.2.2.2 :=
    Primrec.nat_le.comp (Primrec.fst.comp ij) (Primrec.snd.comp ij)
  refine ((z.and l).or (z.not.and b)).of_eq fun q => ?_
  unfold rel Proofs.N61.rawRowBit
  by_cases h : q.2.1 = 0 <;> simp [h]

/-- Whether a code is a pattern is a primitive recursive question. -/
theorem pattern_prim (n : ℕ) : PrimrecPred (pattern n) := by
  have at4 {A : Type} [Primcodable A] {c k x y : A → ℕ} (hc : Primrec c) (hk : Primrec k) (hx : Primrec x)
      (hy : Primrec y) : PrimrecPred fun q => rel (c q) (k q) (x q) (y q) :=
    bit_prim.comp (hc.pair (hk.pair (hx.pair hy)))
  have f {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C] {g : A → C} (h : Primrec g) :
      Primrec fun q : A × B => g q.1 := h.comp Primrec.fst
  refine (pr_lt (Primrec.const 0) size_prim).and (pr_all_lt (Primrec.const n) (pr_all_lt (f size_prim)
    (pr_all_lt (f (f size_prim)) (pr_all_lt (f (f (f size_prim))) ?_))))
  have c : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 := f (f (f Primrec.fst))
  have k : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 := f (f (f Primrec.snd))
  have k' : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 + 1 := Primrec.succ.comp k
  have x : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 := f (f Primrec.snd)
  have y : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := f Primrec.snd
  have z : Primrec fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
  exact (at4 c k' x x).and ((pr_imp (at4 c k' x y) (at4 c k x y)).and
    ((pr_imp (at4 c k' x y) (pr_imp (at4 c k' y z) (at4 c k' x z))).and
      (pr_imp (at4 c k x y) (pr_imp (at4 c k y z) (pr_imp (at4 c k' x z) (at4 c k' x y))))))

theorem zero_occ (w : Hier.{u}) : zero.Occ w := by
  classical
  have key : ComputablePred fun c : ℕ => pattern 2 c ∧ value c < coreHeight w.B := by
    by_cases h : ∃ d, coreHeight w.B ≤ value d
    · obtain ⟨d, hd, hm⟩ : ∃ d, coreHeight w.B ≤ value d ∧ ∀ e, coreHeight w.B ≤ value e → value d ≤ value e := by
        obtain ⟨d, hd⟩ := h
        obtain ⟨_, ⟨d, hd, rfl⟩, m⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min
          (value '' {d | coreHeight w.B ≤ value d}) ⟨_, d, hd, rfl⟩
        exact ⟨d, hd, fun e he => not_lt.mp (m _ ⟨e, he, rfl⟩)⟩
      have e (c : ℕ) : value c < coreHeight w.B ↔ test (d, c) = false := by
        rw [← Bool.not_eq_true, test_correct, not_le]
        refine ⟨fun l => l.trans_le hd, fun l => not_le.mp fun k => ?_⟩
        exact absurd (hm c k) (not_le.mpr l)
      have t : Computable fun c : ℕ => !test (d, c) :=
        Primrec.not.to_comp.comp (test_computable.comp ((Computable.const d).pair Computable.id))
      obtain ⟨_, p⟩ := (pattern_prim 2).computablePred
      exact computablePred_of (Primrec.and.to_comp.comp p t) fun c => by
        rw [Bool.and_eq_true, decide_eq_true_iff, e, Bool.not_eq_true']
    · simp only [not_exists, not_le] at h
      exact ((pattern_prim 2).of_eq fun c => ⟨fun hc => ⟨hc, h c⟩, fun hc => hc.1⟩).computablePred
  exact key.of_eq fun c => ((occurs_covered w.B).trans (and_congr_right fun hc => covered_iff w.B hc)).symm

/-- The comparison of pointed patterns: Carlson's program on the codes of the points. -/
def zeroTest (n : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (comparison (pointCode n.1.1 n.1.2) (pointCode n.2.1 n.2.2)).2.1

theorem pointCode_prim : Primrec₂ pointCode := by
  have cast : Primrec fun n : ℕ => (n : ℚ) :=
    (rat_mkRat.comp int_ofNat (Primrec.const 1)).of_eq fun n => by simp [Rat.mkRat_one]
  exact Primrec.encode.comp ((seed_primrec.comp Primrec.fst).pair (cast.comp Primrec.snd))

theorem zeroTest_computable : Computable zeroTest :=
  Computable.fst.comp (Computable.snd.comp (comparison_computable.comp
    (pointCode_prim.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
    (pointCode_prim.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))

/-- **One comparison for all hierarchies.** -/
theorem zero_uniform : (zero.{u}).Uniform := by
  refine ⟨zeroTest, zeroTest_computable, fun w p q hp hq => ?_⟩
  obtain ⟨hc, h⟩ := (occurs_covered w.B).mp hp
  obtain ⟨hd, h'⟩ := (occurs_covered w.B).mp hq
  exact ⟨low w.B hc h, low w.B hd h', ⟨⟨hc, low_exact w.B hc h⟩, fun f hf => low_least w.B hc h hf.2⟩,
    ⟨⟨hd, low_exact w.B hd h'⟩, fun f hf => low_least w.B hd h' hf.2⟩,
    fun i j => (comparison_correct _ _).2.1.trans (low_le w.B hc h hd h' i j).symm⟩

/-- The bits of the pattern of two points x < y; `a`: x ≤₁ y, `b`: x ≤₂ y. -/
def pairBits (a b : Bool) : ℕ := 3140 + (if a then 8 else 0) + if b then 128 else 0

/-- `rel` in terms of the bits. -/
def relBit (N k i j : ℕ) : Prop := if k = 0 then i ≤ j else N.testBit (Nat.pair k (Nat.pair i j)) = true

instance (N k i j : ℕ) : Decidable (relBit N k i j) := by unfold relBit; infer_instance

/-- The pattern of two points. -/
def pairCode (a b : Bool) : ℕ := Nat.pair 2 (pairBits a b)

theorem pairCode_rel (a b : Bool) (k i j : ℕ) : rel (pairCode a b) k i j ↔ relBit (pairBits a b) k i j := by
  rw [rel, relBit, pairCode, Nat.unpair_pair]

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pairBits_law : ∀ a b : Bool, (b = true → a = true) → ∀ k < 2, ∀ x < 2, ∀ y < 2, ∀ z < 2,
    relBit (pairBits a b) (k+1) x x ∧ (relBit (pairBits a b) (k+1) x y → relBit (pairBits a b) k x y) ∧
    (relBit (pairBits a b) (k+1) x y → relBit (pairBits a b) (k+1) y z → relBit (pairBits a b) (k+1) x z) ∧
    (relBit (pairBits a b) k x y → relBit (pairBits a b) k y z → relBit (pairBits a b) (k+1) x z →
      relBit (pairBits a b) (k+1) x y) := by decide

theorem pairBits_rel : ∀ a b : Bool, ∀ i < 2, ∀ j < 2, (relBit (pairBits a b) 1 i j ↔ i = j ∨ (i < j ∧ a = true)) ∧
    (relBit (pairBits a b) 2 i j ↔ i = j ∨ (i < j ∧ b = true)) := by decide

theorem pairCode_spec (a b : Bool) (h : b = true → a = true) : size (pairCode a b) = 2 ∧ pattern 2 (pairCode a b) ∧
    ∀ i < 2, ∀ j < 2, (rel (pairCode a b) 1 i j ↔ i = j ∨ (i < j ∧ a = true)) ∧
      (rel (pairCode a b) 2 i j ↔ i = j ∨ (i < j ∧ b = true)) := by
  have s : size (pairCode a b) = 2 := by rw [size, pairCode, Nat.unpair_pair]
  refine ⟨s, ?_, ?_⟩
  · unfold pattern
    simp only [s, pairCode_rel]
    exact ⟨by decide, pairBits_law a b h⟩
  · simp only [pairCode_rel]
    exact pairBits_rel a b

theorem zero_recover (w w' : Hier.{u}) : zero.Recover w w' := by
  classical
  intro g
  constructor
  · intro H
    have two {x y : w.β} (l : x < y) : g x < g y ∧ (w.B.r₁ x y ↔ w'.B.r₁ (g x) (g y)) ∧
        (w.B.r₂ x y ↔ w'.B.r₂ (g x) (g y)) := by
      obtain ⟨s, hp, R⟩ := pairCode_spec (decide (w.B.r₁ x y)) (decide (w.B.r₂ x y))
        (by simpa using w.B.sub₂)
      generalize pairCode (decide (w.B.r₁ x y)) (decide (w.B.r₂ x y)) = c at s hp R
      let f (i : Fin (size c)) : w.β := if i.val = 0 then x else y
      have v (i : Fin (size c)) : i.val = 0 ∨ i.val = 1 := by have := i.2; omega
      have hf : Exact w.B c f := by
        refine ⟨fun i j l' => ?_, fun i j => ?_⟩
        · have l' : i.val < j.val := l'
          have hi : i.val = 0 := by rcases v i with h | h <;> rcases v j with h' | h' <;> omega
          have hj : j.val ≠ 0 := by omega
          simp only [f, if_pos hi, if_neg hj]
          exact l
        · have r := R i (by have := i.2; omega) j (by have := j.2; omega)
          rw [r.1, r.2]
          rcases v i with h | h <;> rcases v j with h' | h' <;>
            simp [f, h, h', w.B.refl₁, w.B.refl₂]
          · exact ⟨fun k => absurd (w.B.le₁ k) (not_le.mpr l), fun k => absurd (w.B.le₁ (w.B.sub₂ k)) (not_le.mpr l)⟩
      obtain ⟨-, m, E⟩ := H c f ⟨hp, hf⟩
      let i0 : Fin (size c) := ⟨0, by omega⟩
      let i1 : Fin (size c) := ⟨1, by omega⟩
      have f0 : f i0 = x := if_pos rfl
      have f1 : f i1 = y := if_neg Nat.one_ne_zero
      have m := m (show i0 < i1 from Nat.zero_lt_one)
      have E := E i0 i1
      have F := hf.2 i0 i1
      simp only [Function.comp, f0, f1] at m E F
      exact ⟨m, F.1.symm.trans E.1, F.2.symm.trans E.2⟩
    have m : StrictMono g := fun x y l => (two l).1
    refine ⟨m, fun x y => ?_, fun x y => ?_⟩ <;> rcases lt_trichotomy x y with l | rfl | l
    · exact (two l).2.1
    · exact iff_of_true (w.B.refl₁ _) (w'.B.refl₁ _)
    · exact iff_of_false (fun k => absurd (w.B.le₁ k) (not_le.mpr l)) fun k => absurd (w'.B.le₁ k) (not_le.mpr (m l))
    · exact (two l).2.2
    · exact iff_of_true (w.B.refl₂ _) (w'.B.refl₂ _)
    · exact iff_of_false (fun k => absurd (w.B.le₁ (w.B.sub₂ k)) (not_le.mpr l))
        fun k => absurd (w'.B.le₁ (w'.B.sub₂ k)) (not_le.mpr (m l))
  · rintro ⟨m, h1, h2⟩ c f ⟨hc, hf, h⟩
    exact ⟨hc, m.comp hf, fun i j => ⟨(h i j).1.trans (h1 _ _), (h i j).2.trans (h2 _ _)⟩⟩

/-- **Stage 0 passes the test**, for all sound order-two hierarchies. -/
theorem zero_passes : (zero.{u}).Passes := Level.passes_of zero_occ zero_uniform zero_recover

/-- The test is not empty here: in Carlson's hierarchy on the ordinals every pattern occurs. -/
theorem zero_full : ∃ w : Hier.{1}, ∀ c, pattern 2 c → zero.Occurs c w :=
  ⟨⟨Ordinal.{0}, carlsonHierarchy⟩, fun c hc => (occurs_covered _).mpr ⟨hc, (covered_iff _ hc).mpr (by
    exact (value_lt_coreBound c).trans_eq carlsonHierarchy_coreHeight.symm)⟩⟩

end LogicUnity.CrossRepo.MainBench
