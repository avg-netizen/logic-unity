import LogicUnity.CrossRepo.RealizeFiniteCocones

/-!
# The universal map into compact algebras separated by finite quotients

We use arbitrary binary algebras. A finite reading is a continuous
natural-valued map of finite range whose kernel respects the operation.
Separation means that these readings distinguish every pair.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology

variable {X Y : Type*}

def Preserves (d : X → X → X) (m : Y → Y → Y) (g : X → Y) :=
  ∀ x y, g (d x y) = m (g x) (g y)

variable [TopologicalSpace Y]

structure Reading (m : Y → Y → Y) where
  val : Y → ℕ
  cont : Continuous val
  finite : (Set.range val).Finite
  resp : ∀ ⦃a b c d⦄, val a = val b → val c = val d → val (m a c) = val (m b d)

def Separates (m : Y → Y → Y) := ∀ x y, (∀ q : Reading m, q.val x = q.val y) → x = y

variable {m : Y → Y → Y} {g : Point → Y}

theorem Reading.through (q : Reading m) (h : Preserves app m g) :
    Respects (q.val ∘ g) := by
  intro a b c d e t
  simp only [Function.comp_apply,h _ _]
  exact q.resp e t

theorem Through.cont {f : Point → Y} {k : ℕ} (t : Through f k) : Continuous f := by
  constructor
  intro s _
  apply isOpen_iff_forall_mem_open.mpr
  intro x p
  refine ⟨cylinder x k,fun y e => ?_,(clopen_cylinder _ _).isOpen,rfl⟩
  change f y ∈ s
  rw [t e]
  exact p

def table_reading (n : ℕ) : Reading app where
  val x := x.val n
  cont := cont_read n
  finite := (Set.finite_Iic (2^n)).subset (by rintro _ ⟨x,rfl⟩;exact (range _ _).2)
  resp := fun _ _ _ _ h e => by simp only [app_at,h,e]

theorem separates_tables : Separates app :=
  fun _ _ h => ext _ _ fun n => h (table_reading n)

variable [CompactSpace Y]

theorem Separates.continuous (p : Separates m) (h : Preserves app m g) : Continuous g := by
  let test (y : Y) (q : Reading m) := q.val y
  have a : Continuous test := continuous_pi fun q => q.cont
  have b : Function.Injective test := fun _ _ e => p _ _ fun q => congrFun e q
  apply (a.isClosedEmbedding b).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro q
  obtain ⟨k,t⟩ := (q.through h).finite_iff.mp
    (q.finite.subset (Set.range_comp_subset_range ..))
  exact t.cont

theorem Separates.hausdorff (p : Separates m) : T2Space Y := by
  let test (y : Y) (q : Reading m) := q.val y
  have a : Continuous test := continuous_pi fun q => q.cont
  have b : Function.Injective test := fun _ _ e => p _ _ fun q => congrFun e q
  exact (a.isClosedEmbedding b).isEmbedding.t2Space

variable {f : ℕ → Point} {a : ℕ → Point → Y}

/-- Any finite quotient reads a single stationary map on the whole
domain, with the time of stabilization allowed to depend on the quotient. -/
def Settles (a : ℕ → Point → Y) (m : Y → Y → Y) (g : Point → Y) :=
  ∀ q : Reading m, ∀ᶠ i in atTop, q.val ∘ a i = q.val ∘ g

theorem settles_exists (c : Compatible (Bonds f) a) (h : ∀ i, Preserves app m (a i)) :
    ∃ G, Settles a m G := by
  obtain ⟨U,l⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have p (x : Point) : ∃ y, Tendsto (fun i => a i x) (U : Filter ℕ) (𝓝 y) := by
    obtain ⟨y,_,b⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (fun i => a i x)) (by simp)
    rw [Ultrafilter.coe_map] at b
    exact ⟨y,b⟩
  choose G v using p
  refine ⟨G,fun q => ?_⟩
  have b : (⋃ i, Set.range (q.val ∘ a i)).Finite :=
    q.finite.subset (Set.iUnion_subset (fun i => Set.range_comp_subset_range _ _))
  obtain ⟨w,_,_,s⟩ := (c.compose q.val).stabilizes (fun i => q.through (h i)) b
  have e : q.val ∘ G = w := by
    funext x
    have t : Tendsto (fun i => q.val (a i x)) (U : Filter ℕ) (𝓝 (q.val (G x))) :=
      q.cont.continuousAt.tendsto.comp (v x)
    exact tendsto_nhds_unique t (tendsto_nhds_of_eventually_eq ((s.filter_mono l).mono
      fun i e => congrFun e x))
  rwa [e]

omit [CompactSpace Y] in
theorem Settles.preserves (s : Settles a m g) (p : Separates m)
    (h : ∀ i, Preserves app m (a i)) : Preserves app m g := by
  intro x y
  apply p
  intro q
  obtain ⟨i,e⟩ := (s q).exists
  have t (z) : q.val (a i z) = q.val (g z) := congrFun e z
  rw [←t,h i]
  exact q.resp (t x) (t y)

omit [CompactSpace Y] in
theorem Settles.factors (s : Settles a m g) (p : Separates m)
    (c : Compatible (Bonds f) a) (h : Preserves app m g) :
    (∀ i x, g (Legs f i x) = a i x) ∧ ∀ x, g (app (cutoff f) x) = g x := by
  have b (q : Reading m) := q.finite.subset (Set.range_comp_subset_range g q.val)
  constructor
  · exact fun i x => p _ _ fun q =>
      (c.compose q.val).factor (q.through h) (b q) (s q) i x
  · exact fun x => p _ _ fun q =>
      (c.compose q.val).boundary (q.through h) (b q) (s q) x

theorem canonical_map (p : Separates m)
    (c : Compatible (Bonds f) a) (h : ∀ i, Preserves app m (a i)) :
    ∃! G : Point → Y, Preserves app m G ∧ (∀ i x, G (Legs f i x) = a i x) ∧
      ∀ x, G (app (cutoff f) x) = G x := by
  obtain ⟨G,s⟩ := settles_exists c h
  have r := s.preserves p h
  obtain ⟨e,t⟩ := s.factors p c r
  refine ⟨G,⟨r,e,t⟩,?_⟩
  rintro H ⟨v,w,u⟩
  funext x
  letI := p.hausdorff
  have b : Tendsto (fun i => a i x) atTop (𝓝 (G x)) := by
    have l := (p.continuous r).continuousAt.tendsto.comp (legs_tend f x)
    simpa only [Function.comp_def,e,t] using l
  have d : Tendsto (fun i => a i x) atTop (𝓝 (H x)) := by
    have l := (p.continuous v).continuousAt.tendsto.comp (legs_tend f x)
    simpa only [Function.comp_def,w,u] using l
  exact tendsto_nhds_unique d b

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.separates_tables
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Separates.continuous
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.settles_exists
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.canonical_map
