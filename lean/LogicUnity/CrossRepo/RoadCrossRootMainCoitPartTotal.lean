import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartCompare

/-!
# Total measures as a special case

`total`: a normal measure on all subsets of Ω and a family of functions that contains the coordinates, is
closed under composition and has the constants of pressing down; all sets are relations of the structure.
`iso`: the iterate is the iterate of the frame of these functions in `RoadCrossRootMainCoitIterate`.
`compare_total`: the comparison theorem `MainCoit.compare` for such frames, derived from `Measured.compare`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open SubtleOmega (NormalMeasure)
open MixedIter (uniform Power val val_mk mk_lt eq_iff_ae)
open MainCoit (Frame Stage point val_point Mem)

set_option autoImplicit false

universe u

/-- Functions closed under what `Measured` asks, for a total measure. -/
structure ClosedFns {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω) where
  fn : ∀ n : ℕ, Set ((Fin n → Ω) → Ω)
  coord : ∀ {n : ℕ} (i : Fin n), (fun s => s i) ∈ fn n
  comp : ∀ {n m : ℕ} {f : (Fin m → Ω) → Ω} {g : Fin m → (Fin n → Ω) → Ω},
    f ∈ fn m → (∀ k, g k ∈ fn n) → (fun s => f fun k => g k s) ∈ fn n
  press : ∀ {n : ℕ} {f : (Fin (n+1) → Ω) → Ω}, f ∈ fn (n+1) → ∃ h ∈ fn n, ∀ s : Fin n → Ω,
    {x | f (sn s x) < x} ∈ U.U → {x | f (sn s x) = h s} ∈ U.U

variable {Ω : Type u} [LinearOrder Ω] {U : NormalMeasure Ω}

/-- All functions. -/
def everything (U : NormalMeasure Ω) : ClosedFns U where
  fn _ := univ
  coord _ := trivial
  comp _ _ := trivial
  press {n f} _ := by
    classical
    obtain ⟨d⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure U
    refine ⟨fun s => if h : {x | f (sn s x) < x} ∈ U.U then
      (TriplesMeasureSeeds.fodor U h).choose else d, trivial, fun s h => ?_⟩
    simp only [dif_pos h]
    exact (TriplesMeasureSeeds.fodor U h).choose_spec

namespace ClosedFns
variable (F : ClosedFns U) {I : Type u} [LinearOrder I]

/-- The structure in which every set is a relation. -/
def total : Measured Ω where
  fn := F.fn
  rel _ := univ
  D := U.U
  neBot := inferInstance
  coord := F.coord
  comp := F.comp
  lt _ _ := trivial
  compl _ := trivial
  inter _ _ := trivial
  pull _ _ := trivial
  tail := U.tail
  decide _ _ := U.U.mem_or_compl_mem _
  amen _ := trivial
  press := F.press

theorem total_common : Common F.total.D := fun H hH => by
  have m : (⋂ n, H n) ∈ (U.U : Filter Ω) := U.countable H hH
  exact Filter.nonempty_of_mem m

instance [WellFoundedLT Ω] [WellFoundedLT I] : WellFoundedLT (F.total.Iter I) :=
  F.total.wellFounded F.total_common

/-- The frame of the functions. -/
def frame : Frame Ω := ⟨{x | x.2 ∈ F.fn x.1},
  show (fun s : Fin 1 → Ω => s 0) ∈ F.fn 1 from F.coord 0⟩

theorem Q_iff : ∀ (L : List I) (T : Set (I → Ω)) (b : I → Ω),
    Q (fun _ => F.total.D) L T b ↔ MixedIter.Q (uniform U I) L T b
  | [], _, _ => Iff.rfl
  | i :: L, T, b => by
    have e : {x | Q (fun _ => F.total.D) L T (Function.update b i x)} =
        {x | MixedIter.Q (uniform U I) L T (Function.update b i x)} := by
      ext x; exact Q_iff L T _
    change {x | Q (fun _ => F.total.D) L T (Function.update b i x)} ∈ U.U ↔
      {x | MixedIter.Q (uniform U I) L T (Function.update b i x)} ∈ U.U
    rw [e]

theorem ae_iff {T : Set (I → Ω)} : F.total.ae T ↔ MixedIter.AE (uniform U I) T := by
  constructor
  · rintro ⟨G, T', sub, hS, h⟩
    exact ⟨G, T', sub, hS, fun b => (F.Q_iff _ _ _).mp (h b)⟩
  · rintro ⟨G, T', sub, hS, h⟩
    exact ⟨G, T', sub, hS, fun b => (F.Q_iff _ _ _).mpr (h b)⟩

theorem finite_support {f : (I → Ω) → Ω} (h : f ∈ F.total.names I) :
    ∃ G : Finset I, ∀ s s' : I → Ω, (∀ i ∈ G, s i = s' i) → f s = f s' := by
  obtain ⟨n, g, a, -, rfl⟩ := h
  refine ⟨Finset.univ.image a, fun s s' e => ?_⟩
  have : s ∘ a = s' ∘ a := funext fun k => e _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
  change g (s ∘ a) = g (s' ∘ a)
  rw [this]

/-- The chosen name as a function of finite support; `toPower` is its value in the library's iterate. -/
noncomputable def rep (p : F.total.Iter I) : MixedIter.Fn I Ω :=
  ⟨F.total.nm p, (F.finite_support (F.total.nm_mem p)).choose,
    (F.finite_support (F.total.nm_mem p)).choose_spec⟩

noncomputable def toPower (p : F.total.Iter I) : Power U I := MixedIter.mk (uniform U I) (F.rep p)

theorem val_toPower (p : F.total.Iter I) :
    MixedIter.AE (uniform U I) {s | val _ (F.toPower p) s = F.total.nm p s} := val_mk (uniform U I) (F.rep p)

theorem toPower_strict : StrictMono (F.toPower (I := I)) := by
  intro p q h
  rw [← F.total.el_nm p, ← F.total.el_nm q, Measured.el_lt] at h
  have h : MixedIter.AE (uniform U I) {s | (F.rep p).f s < (F.rep q).f s} := F.ae_iff.mp h
  exact (mk_lt (uniform U I)).mpr h

theorem toPower_eq {p : F.total.Iter I} {q : Power U I} {g : (I → Ω) → Ω}
    (h : F.total.ae {s | F.total.nm p s = g s}) (h' : MixedIter.AE (uniform U I) {s | val _ q s = g s}) :
    F.toPower p = q := by
  refine (eq_iff_ae (uniform U I) _ _).mpr (((F.val_toPower p).inter ((F.ae_iff.mp h).inter h')).mono ?_)
  rintro s ⟨h1, h2, h3⟩
  exact Eq.trans h1 (Eq.trans h2 (Eq.symm h3))

theorem toPower_mem (p : F.total.Iter I) : F.toPower p ∈ F.frame.iter U I := by
  obtain ⟨n, f, a, hf, ha, e⟩ := F.total.name_increasing p
  refine ⟨⟨n, f⟩, hf, OrderEmbedding.ofStrictMono a ha, ?_⟩
  subst e
  exact F.toPower_eq (F.total.nm_el ⟨n, f, a, hf, rfl⟩) (val_point U f (OrderEmbedding.ofStrictMono a ha))

theorem toPower_onto {q : Power U I} (h : q ∈ F.frame.iter U I) : ∃ p, F.toPower p = q := by
  obtain ⟨⟨n, f⟩, hf, a, rfl⟩ := h
  have hn : (fun s : I → Ω => f (s ∘ a)) ∈ F.total.names I := ⟨n, f, a, hf, rfl⟩
  exact ⟨F.total.el _ hn, F.toPower_eq (F.total.nm_el hn) (val_point U f a)⟩

variable (I) in
/-- **The two iterates are the same order.** -/
noncomputable def iso : F.total.Iter I ≃o F.frame.iter U I :=
  StrictMono.orderIsoOfSurjective (fun p => ⟨F.toPower p, F.toPower_mem p⟩)
    (fun _ _ h => F.toPower_strict h)
    fun q => (F.toPower_onto q.2).imp fun _ e => Subtype.ext e

theorem iso_val (p : F.total.Iter I) : (F.iso I p).1 = F.toPower p := rfl

/-- The name of a set in the two forms. -/
def flat {n : ℕ} (S : (Fin n → Ω) → Set Ω) : Set (Fin (n+1) → Ω) :=
  {t | t (Fin.last n) ∈ S (t ∘ Fin.castSucc)}

omit [LinearOrder Ω] in
theorem flat_iff {n : ℕ} (S : (Fin n → Ω) → Set Ω) (s : Fin n → Ω) (x : Ω) : sn s x ∈ flat S ↔ x ∈ S s := by
  have : sn s x ∘ Fin.castSucc = s := by funext k; simp [sn]
  change sn s x (Fin.last n) ∈ S (sn s x ∘ Fin.castSucc) ↔ _
  rw [this]; simp [sn]

variable {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I)

theorem mem_iff (p : F.total.Iter I) : p ∈ F.total.Sect (flat S) a ↔ Mem U S a (F.iso I p).1 := by
  rw [iso_val]
  refine Iff.trans F.ae_iff ?_
  simp only [flat_iff]
  constructor
  · intro h
    refine (h.inter (F.val_toPower p)).mono ?_
    rintro s ⟨m, e⟩
    have e : val (uniform U I) (F.toPower p) s = F.total.nm p s := e
    change val (uniform U I) (F.toPower p) s ∈ S (s ∘ a)
    rw [e]; exact m
  · intro h
    refine (MixedIter.AE.inter h (F.val_toPower p)).mono ?_
    rintro s ⟨m, e⟩
    have e : val (uniform U I) (F.toPower p) s = F.total.nm p s := e
    have m : val (uniform U I) (F.toPower p) s ∈ S (s ∘ a) := m
    change F.total.nm p s ∈ S (s ∘ a)
    rw [← e]; exact m

theorem large_iff : F.total.Large (flat S) a ↔ MainCoit.Large U S a := by
  unfold Measured.Large
  simp only [flat_iff]
  exact F.ae_iff

section Well
variable [WellFoundedLT Ω] [WellFoundedLT I]

theorem pos_iso (p : F.total.Iter I) : F.frame.pos U (F.iso I p) = F.total.pos p :=
  typein_apply (F.iso I).toRelIsoLT.toInitialSeg p

theorem shadow_eq : F.total.shadow (flat S) a = F.frame.shadow U S a := by
  ext o
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨F.iso I p, (F.mem_iff S a p).mp hp, F.pos_iso p⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := (F.iso I).surjective q
    exact ⟨p, (F.mem_iff S a p).mpr hq, (F.pos_iso p).symm⟩

theorem height_iso : F.total.height I = F.frame.height U I := (F.iso I).toRelIsoLT.ordinalType_congr

end Well

theorem size_eq : F.total.size = #F.frame.fn := by
  refine mk_congr ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- **The comparison for total measures** follows from the comparison for measures on the sets of a structure,
for frames closed in the sense of `ClosedFns`. -/
theorem compare_total {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Ω] [WellFoundedLT Λ] {V : NormalMeasure Λ}
    (H : ClosedFns V) {θ : Cardinal.{u}} {n m : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o Stage θ)
    (T : (Fin m → Λ) → Set Λ) (b : Fin m ↪o Stage θ) (r : θ.IsRegular) (h : ℵ₀ < θ)
    (f : #F.frame.fn < θ) (g : #H.frame.fn < θ) :
    F.frame.height U (Stage θ) = θ.ord ∧ H.frame.height V (Stage θ) = θ.ord ∧
      (F.frame.shadow U S a = H.frame.shadow V T b → (MainCoit.Large U S a ↔ MainCoit.Large V T b)) := by
  have := F.total.compare H.total (R := flat S) (T := flat T) a b trivial trivial r h
    (F.size_eq.trans_lt f) (H.size_eq.trans_lt g)
  rwa [F.height_iso, H.height_iso, F.shadow_eq, H.shadow_eq, F.large_iff, H.large_iff] at this

end ClosedFns
end LogicUnity.CrossRepo.MainCoitPart
