import LogicUnity.CrossRepo.MeasuresAgree

/-! Measured well-orders form an elementary chain.

Let `Ω` and `Λ` be well-orders with normal measures, `Ω` isomorphic to a proper initial segment
of `Λ` by `ι`.  Then the iteration of `Ω` along the index set `Λ` is isomorphic to `Λ`
(`chain_iso`), by a map that sends the constant `c` to `ι c`.  So `ι` is elementary for order
and the facts of the image system with completion (`elementary`).

The isomorphism comes from a counting argument done with the measure on `Λ`: every function
from `Λ` into a small type is constant on a set of measure one (`Small`), the part of the
iteration below any seed is small in this sense (`no_inj`), so `Λ` does not embed below a seed
and the two well-orders have the same length. -/

namespace LogicUnity.CrossRepo.MeasuredChain

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.MeasuresAgree
open LogicUnity.CrossRepo.FactLogic (Fm Sat bd sat_congr push)
open LogicUnity.CrossRepo.TriplesMeasureSeeds (fodor bounded_const nonempty_of_normalMeasure)

set_option linter.unusedSectionVars false

universe u w

/-! ### Small types -/

section Small

variable {Λ : Type u} [LinearOrder Λ]

/-- Intersections indexed by `J` stay in the measure. -/
def Idx (W : NormalMeasure Λ) (J : Type w) : Prop :=
  ∀ H : J → Set Λ, (∀ j, H j ∈ W.U) → (⋂ j, H j) ∈ W.U

/-- Every function into `D` is constant on a set of measure one. -/
def Small (W : NormalMeasure Λ) (D : Type w) : Prop :=
  ∀ f : Λ → D, ∃ d, {x | f x = d} ∈ W.U

variable {W : NormalMeasure Λ}

theorem idx_iio (b : Λ) : Idx W (Set.Iio b) := by
  classical
  intro H hH
  let H' : Λ → Set Λ := fun y => if h : y < b then H ⟨y, h⟩ else Set.univ
  have hH' : ∀ y, H' y ∈ W.U := fun y => by
    by_cases h : y < b
    · simp only [H', dif_pos h]
      exact hH _
    · simp only [H', dif_neg h]
      exact Filter.univ_mem
  refine Filter.mem_of_superset (W.U.inter_mem (W.diag H' hH') (W.tail b)) ?_
  rintro x ⟨hx, bx⟩
  refine Set.mem_iInter.mpr fun j => ?_
  have jb : j.1 < b := j.2
  have m := hx j.1 (lt_trans jb bx)
  simpa only [H', dif_pos jb] using m

theorem Idx.of_surjective {J J' : Type*} {g : J → J'} (hg : Function.Surjective g)
    (h : Idx W J) : Idx W J' := by
  intro H hH
  refine Filter.mem_of_superset (h (fun j => H (g j)) fun j => hH _) ?_
  intro x hx
  refine Set.mem_iInter.mpr fun j' => ?_
  obtain ⟨j, rfl⟩ := hg j'
  exact Set.mem_iInter.mp hx j

theorem Idx.prod {J J' : Type*} (h : Idx W J) (h' : Idx W J') : Idx W (J × J') := by
  intro H hH
  have h1 : ∀ j, (⋂ j', H (j, j')) ∈ W.U := fun j => h' _ fun j' => hH _
  refine Filter.mem_of_superset (h _ h1) ?_
  intro x hx
  refine Set.mem_iInter.mpr fun p => ?_
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hx p.1) p.2

theorem idx_fin_pow {J : Type*} (h : Idx W J) : ∀ k : ℕ, Idx W (Fin k → J)
  | 0 => by
    intro H hH
    refine Filter.mem_of_superset (hH Fin.elim0) ?_
    intro x hx
    refine Set.mem_iInter.mpr fun t => ?_
    rw [Subsingleton.elim t Fin.elim0]
    exact hx
  | k + 1 =>
    Idx.of_surjective (g := fun p : J × (Fin k → J) => (Fin.cons p.1 p.2 : Fin (k + 1) → J))
      (fun t => ⟨(t 0, Fin.tail t), Fin.cons_self_tail t⟩) (h.prod (idx_fin_pow h k))

theorem Small.pi {J D : Type*} (hJ : Idx W J) (hD : Small W D) : Small W (J → D) := by
  intro f
  choose d hd using fun j => hD fun x => f x j
  refine ⟨d, Filter.mem_of_superset (hJ _ hd) fun x hx => ?_⟩
  funext j
  exact Set.mem_iInter.mp hx j

theorem Small.of_injective {D D' : Type*} {g : D' → D} (hg : Function.Injective g)
    (h : Small W D) : Small W D' := by
  intro f
  obtain ⟨d, hd⟩ := h (g ∘ f)
  obtain ⟨x, hx⟩ := W.U.nonempty_of_mem hd
  exact ⟨f x, Filter.mem_of_superset hd fun y hy =>
    hg ((show g (f y) = d from hy).trans (show g (f x) = d from hx).symm)⟩

theorem small_iio (b : Λ) : Small W (Set.Iio b) := by
  intro f
  obtain ⟨c, cb, hc⟩ := bounded_const W (f := fun x => (f x).1) (a := b)
    (Filter.mem_of_superset Filter.univ_mem fun x _ => (f x).2)
  exact ⟨⟨c, cb⟩, Filter.mem_of_superset hc fun x hx => Subtype.ext hx⟩

theorem small_prop : Small W Prop := by
  intro f
  by_cases h : {x | f x} ∈ W.U
  · exact ⟨True, Filter.mem_of_superset h fun x hx => eq_true hx⟩
  · exact ⟨False, Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h)
      fun x hx => eq_false hx⟩

/-- The measured order does not inject into a small type. -/
theorem Small.no_inj {D : Type*} (h : Small W D) {e : Λ → D} (inj : Function.Injective e) :
    False := by
  obtain ⟨d, hd⟩ := h e
  obtain ⟨x, hx⟩ := W.U.nonempty_of_mem hd
  obtain ⟨y, hy, xy⟩ := W.U.nonempty_of_mem (W.U.inter_mem hd (W.tail x))
  have xy' : x < y := xy
  exact (ne_of_gt xy') (inj ((show e y = d from hy).trans (show e x = d from hx).symm))

end Small

/-! ### The iteration of `Ω` along `Λ` is `Λ` -/

section Chain

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {Λ : Type u} [LinearOrder Λ]
  [WellFoundedLT Λ] (W : NormalMeasure Λ) (S : Λ → NormalMeasure Ω)

/-- The sample point with the values `t` on `F`. -/
noncomputable def ext (F : Finset Λ) (t : ↥F → Ω) : Λ → Ω :=
  fun j => if h : j ∈ F then t ⟨j, h⟩ else dflt S j

theorem small_base {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ}
    (rng : ∀ y, y ∈ Set.range ι ↔ y < a) : Small W Ω :=
  Small.of_injective (g := fun x : Ω => (⟨ι x, (rng _).mp ⟨x, rfl⟩⟩ : Set.Iio a))
    (fun _ _ e => hι.injective (congrArg Subtype.val e)) (small_iio a)

theorem idx_base {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ}
    (rng : ∀ y, y ∈ Set.range ι ↔ y < a) : Idx W Ω :=
  Idx.of_surjective (g := fun y : Set.Iio a => ((rng y.1).mpr y.2).choose)
    (fun x => ⟨⟨ι x, (rng _).mp ⟨x, rfl⟩⟩,
      hι.injective ((rng (ι x)).mpr ((rng _).mp ⟨x, rfl⟩)).choose_spec⟩) (idx_iio a)

theorem seed_strictMono : StrictMono (seed S) := fun i j h =>
  lt_seed_of_sup S (g := ⟨fun s => s i, {i}, fun _ _ a => a i (Finset.mem_singleton_self i)⟩)
    fun k hk => by rw [Finset.mem_singleton.mp hk]; exact h

theorem init_unique {X Y : Type*} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y]
    {f g : X → Y} (hf : StrictMono f) (hg : StrictMono g)
    (fi : ∀ x y, y < f x → y ∈ Set.range f) (gi : ∀ x y, y < g x → y ∈ Set.range g) :
    ∀ x, f x = g x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (f x) (g x) with l | e | l
    · obtain ⟨x', hx'⟩ := gi x _ l
      have lt : x' < x := hg.lt_iff_lt.mp (hx' ▸ l)
      exact absurd (hf.injective ((ih x' lt).trans hx')) (ne_of_lt lt)
    · exact e
    · obtain ⟨x', hx'⟩ := fi x _ l
      have lt : x' < x := hf.lt_iff_lt.mp (hx' ▸ l)
      exact absurd (hg.injective ((ih x' lt).symm.trans hx')) (ne_of_lt lt)

/-- Below a constant there are only constants. -/
theorem konst_init {i0 : Λ} (hmin : ∀ j : Λ, ¬ j < i0) {y : Ult S} {c : Ω}
    (h : y < konst S c) : ∃ c', y = konst S c' := by
  obtain ⟨g, rfl, lo⟩ := below_seed S (h.trans (konst_lt_seed S c i0))
  have e : g.F = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hmin j (lo j hj)
  exact ⟨_, mk_empty S e⟩

include W

/-- **The measured order does not embed below a seed.** -/
theorem no_inj {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ} (rng : ∀ y, y ∈ Set.range ι ↔ y < a)
    (i : Λ) (e : Λ → Ult S) (inj : Function.Injective e) (lo : ∀ x, e x < seed S i) : False := by
  classical
  choose g hg hF using fun x => below_seed S (lo x)
  have s1 : Small W (Set.Iio i → Prop) := Small.pi (idx_iio i) small_prop
  obtain ⟨P, hP⟩ := s1 fun x j => j.1 ∈ (g x).F
  obtain ⟨x0, hx0⟩ := W.U.nonempty_of_mem hP
  let F := (g x0).F
  have Feq : ∀ x, (fun j : Set.Iio i => j.1 ∈ (g x).F) = P → (g x).F = F := by
    intro x hx
    have both : (fun j : Set.Iio i => j.1 ∈ (g x).F) = fun j : Set.Iio i => j.1 ∈ (g x0).F :=
      hx.trans (show _ = P from hx0).symm
    ext j
    constructor
    · intro hj
      exact Eq.mp (congrFun both ⟨j, hF x j hj⟩) hj
    · intro hj
      exact Eq.mpr (congrFun both ⟨j, hF x0 j hj⟩) hj
  have idxT : Idx W (↥F → Ω) :=
    Idx.of_surjective (g := fun t : Fin F.card → Ω => t ∘ F.equivFin)
      (fun t => ⟨t ∘ F.equivFin.symm, by funext j; simp⟩)
      (idx_fin_pow (idx_base W hι rng) F.card)
  have s2 : Small W ((↥F → Ω) → Ω) := Small.pi idxT (small_base W hι rng)
  obtain ⟨G, hG⟩ := s2 fun x t => (g x).f (ext S F t)
  have key : ∀ x y, (fun j : Set.Iio i => j.1 ∈ (g x).F) = P →
      (fun j : Set.Iio i => j.1 ∈ (g y).F) = P →
      (fun t => (g x).f (ext S F t)) = G → (fun t => (g y).f (ext S F t)) = G → e x = e y := by
    intro x y hx hy gx gy
    rw [hg x, hg y]
    refine (mk_eq S).mpr (ae_of_forall S fun s => ?_)
    have ex : ∀ z, (g z).F = F → (g z).f s = (g z).f (ext S F fun j => s j.1) := by
      intro z hz
      refine (g z).sup _ _ fun j hj => ?_
      have jF : j ∈ F := hz ▸ hj
      simp only [ext, dif_pos jF]
    change (g x).f s = (g y).f s
    rw [ex x (Feq x hx), ex y (Feq y hy)]
    exact (congrFun gx _).trans (congrFun gy _).symm
  have big := W.U.inter_mem hP hG
  obtain ⟨x, hx⟩ := W.U.nonempty_of_mem big
  obtain ⟨y, hy, xy⟩ := W.U.nonempty_of_mem (W.U.inter_mem big (W.tail x))
  have xy' : x < y := xy
  exact (ne_of_gt xy') (inj (key y x hy.1 hx.1 hy.2 hx.2))

theorem exists_above (F : Finset Λ) : ∃ i, ∀ j ∈ F, j < i := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨x, -, hx⟩ := W.above Filter.univ_mem (F.max' hne)
    exact ⟨x, fun j hj => (Finset.le_max' F j hj).trans_lt hx⟩
  · obtain ⟨x⟩ := nonempty_of_normalMeasure W
    exact ⟨x, fun j hj => absurd ⟨j, hj⟩ hne⟩

theorem lt_some_seed (p : Ult S) : ∃ i, p < seed S i := by
  obtain ⟨g, rfl⟩ : ∃ g, p = mk S g := ⟨out S p, (mk_out S p).symm⟩
  obtain ⟨i, hi⟩ := exists_above W g.F
  exact ⟨i, lt_seed_of_sup S hi⟩

/-- **The iteration of `Ω` along `Λ` is isomorphic to `Λ`**, constants going to their images. -/
theorem chain_iso {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ} (rng : ∀ y, y ∈ Set.range ι ↔ y < a) :
    ∃ h : Ult S ≃o Λ, ∀ c, h (konst S c) = ι c := by
  have le1 : Ordinal.type (α := Λ) (· < ·) ≤ Ordinal.type (α := Ult S) (· < ·) :=
    RelEmbedding.ordinal_type_le (OrderEmbedding.ofStrictMono _ (seed_strictMono S)).ltEmbedding
  have le2 : Ordinal.type (α := Ult S) (· < ·) ≤ Ordinal.type (α := Λ) (· < ·) := by
    by_contra no
    obtain ⟨p, hp⟩ := Ordinal.typein_surj (· < ·) (not_le.mp no)
    obtain ⟨i, hi⟩ := lt_some_seed W S p
    rw [← Ordinal.type_subrel] at hp
    obtain ⟨r⟩ := Ordinal.type_eq.mp hp
    refine no_inj W S hι rng i (fun x => (r.symm x).1) ?_ fun x => lt_trans (r.symm x).2 hi
    intro x y exy
    exact r.symm.injective (Subtype.ext exy)
  obtain ⟨r⟩ := Ordinal.type_eq.mp (le_antisymm le2 le1)
  let h : Ult S ≃o Λ := OrderIso.ofRelIsoLT r
  obtain ⟨i0, -, hmin⟩ := wellFounded_lt.has_min (Set.univ : Set Λ)
    ⟨Classical.choice (nonempty_of_normalMeasure W), trivial⟩
  have hmin' : ∀ j : Λ, ¬ j < i0 := fun j => hmin j trivial
  refine ⟨h, init_unique (f := fun c => h (konst S c)) (g := ι)
    (fun c c' l => h.strictMono ((konst_lt S).mpr l)) hι ?_ ?_⟩
  · intro c y hy
    have l : h.symm y < konst S c := by
      have := h.symm.strictMono hy
      rwa [h.symm_apply_apply] at this
    obtain ⟨c', hc'⟩ := konst_init S hmin' l
    refine ⟨c', ?_⟩
    change h (konst S c') = y
    rw [← hc', h.apply_symm_apply]
  · intro c y hy
    exact (rng y).mpr (hy.trans ((rng _).mp ⟨c, rfl⟩))

/-- **The inclusion of a measured well-order into a longer one is elementary.** -/
theorem elementary (M : NormalMeasure Ω) {ι : Ω → Λ} (hι : StrictMono ι) {a : Λ}
    (rng : ∀ y, y ∈ Set.range ι ↔ y < a) (φ : Fm) (v : ℕ → Ω) :
    Sat φ v ↔ Sat φ (fun k => ι (v k)) := by
  haveI : Nonempty Λ := nonempty_of_normalMeasure W
  obtain ⟨h, hk⟩ := chain_iso W (fun _ => M) hι rng
  have e : Sat φ (fun k => konst (fun _ : Λ => M) (v k)) ↔ Sat φ v :=
    seeds_sat (fun _ : Λ => M) [] List.Pairwise.nil φ v
  have nm : ∀ p : Ult (fun _ : Λ => M), ∃ q, p < q := fun p => by
    obtain ⟨i, hi⟩ := lt_some_seed W (fun _ : Λ => M) p
    exact ⟨_, hi⟩
  rw [← e, sat_iso h nm φ]
  have ev : (fun k => h (konst (fun _ : Λ => M) (v k))) = fun k => ι (v k) :=
    funext fun k => hk _
  rw [ev]

end Chain

end LogicUnity.CrossRepo.MeasuredChain

#print axioms LogicUnity.CrossRepo.MeasuredChain.chain_iso
#print axioms LogicUnity.CrossRepo.MeasuredChain.elementary
