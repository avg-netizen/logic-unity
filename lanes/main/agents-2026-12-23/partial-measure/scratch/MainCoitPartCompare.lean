import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCompare

/-!
# Comparison at a regular cardinal for measures on the sets of a structure

`large_iff_club`: if θ is regular and uncountable, the structure has fewer than θ functions and the iterate
along θ is well-ordered, then a set of the iterate is large exactly if it contains a club of θ.
`compare`: two such iterates have height θ, and their measures agree on the common sets.
No measure on all subsets of Ω is assumed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (Stage above_finite ClubIn clubs_meet)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

/-- The number of functions of the structure. -/
def size : Cardinal.{u} := #(Σ n, M.fn n)

section Size
variable {I : Type u} [LinearOrder I]

theorem tuples_small (X : Type u) (n : ℕ) : #(Fin n → X) ≤ max ℵ₀ #X := by
  rcases lt_or_ge #X ℵ₀ with h | h
  · have := lt_aleph0_iff_finite.mp h
    exact (lt_aleph0_of_finite _).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have e : #(Fin n → X) = #X ^ n := by simp
    rw [e]
    exact power_nat_le h

/-- Below a seed there are at most (functions) · max(ℵ₀, earlier indices) elements. -/
theorem card_below_seed (i : I) : #{p : M.Iter I | p < M.seed i} ≤ M.size * max ℵ₀ #(Iio i) := by
  let T := Σ x : (Σ n, M.fn n), (Fin x.1 → Iio i)
  let g (t : T) : M.Iter I := M.el _ ⟨t.1.1, t.1.2.1, fun k => (t.2 k).1, t.1.2.2, rfl⟩
  have sub : {p : M.Iter I | p < M.seed i} ⊆ range g := by
    intro p l
    obtain ⟨n, f, a, hf, -, lt, e⟩ := M.below_seed l
    exact ⟨⟨⟨n, f, hf⟩, fun k => ⟨a k, lt k⟩⟩, e.symm⟩
  refine (mk_le_mk_of_subset sub).trans (mk_range_le.trans ?_)
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => max ℵ₀ #(Iio i)) fun x => tuples_small _ _).trans ?_
  rw [sum_const']; rfl

end Size

section Place
variable (I : Type u) [LinearOrder I] [WellFoundedLT (M.Iter I)]

/-- The order type of the iterate. -/
noncomputable def height : Ordinal.{u} := typeLT (M.Iter I)

variable {I}

/-- The place of an element among the ordinals of the iterate. -/
noncomputable def pos (p : M.Iter I) : Ordinal.{u} := typein (α := M.Iter I) (· < ·) p

theorem pos_lt {p q : M.Iter I} : M.pos p < M.pos q ↔ p < q := typein_lt_typein _

theorem pos_onto {o : Ordinal.{u}} (h : o < M.height I) : ∃ p : M.Iter I, M.pos p = o :=
  typein_surj (α := M.Iter I) (· < ·) h

/-- A set of the iterate as a set of ordinals. -/
def shadow {n : ℕ} (R : Set (Fin (n+1) → Ω)) (a : Fin n → I) : Set Ordinal.{u} := M.pos '' M.Sect R a

theorem type_le_height [WellFoundedLT I] : typeLT I ≤ M.height I :=
  (OrderEmbedding.ofStrictMono _ M.seed_strict).ltEmbedding.ordinal_type_le

end Place

section Stages
variable {θ : Cardinal.{u}} [WellFoundedLT (M.Iter (Stage θ))]

/-- Each element is below a seed. -/
theorem below_some (h : ℵ₀ ≤ θ) (p : M.Iter (Stage θ)) (b : Stage θ) : ∃ i, b < i ∧ p < M.seed i := by
  classical
  obtain ⟨n, f, a, hf, -, rfl⟩ := M.name_increasing p
  obtain ⟨i, hi⟩ := above_finite h (insert b (Finset.univ.image a))
  exact ⟨i, hi b (Finset.mem_insert_self _ _), M.lt_seed hf fun k =>
    hi _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ k)))⟩

theorem pos_lt_theta (h : ℵ₀ < θ) (f : M.size < θ) (p : M.Iter (Stage θ)) : M.pos p < θ.ord := by
  obtain ⟨b, -⟩ := above_finite h.le (∅ : Finset (Stage θ))
  obtain ⟨i, -, l⟩ := M.below_some h.le p b
  refine lt_ord.mpr ?_
  have c : (M.pos p).card = #{q : M.Iter (Stage θ) | q < p} := (card_typein _).symm
  rw [c]
  refine (mk_le_mk_of_subset (fun q (hq : q < p) => hq.trans l)).trans_lt ((M.card_below_seed i).trans_lt ?_)
  exact mul_lt_of_lt h.le f (max_lt h (by simpa using mk_Iio_lt i (by simp)))

/-- **The height of the iterate is θ**: θ uncountable, fewer than θ functions, the iterate well-ordered. -/
theorem height_eq (h : ℵ₀ < θ) (f : M.size < θ) : M.height (Stage θ) = θ.ord := by
  apply le_antisymm
  · refine le_of_forall_lt fun o ho => ?_
    obtain ⟨p, rfl⟩ := M.pos_onto ho
    exact M.pos_lt_theta h f p
  · simpa using M.type_le_height (I := Stage θ)

/-- The places of the seeds above b. -/
def crit (b : Stage θ) : Set Ordinal.{u} := {o | ∃ i, b < i ∧ M.pos (M.seed i) = o}

theorem crit_club (h : ℵ₀ < θ) (f : M.size < θ) (b : Stage θ) : ClubIn θ (M.crit b) := by
  classical
  have lt (p) : M.pos p < θ.ord := M.pos_lt_theta h f p
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact lt _
  · intro t ht ne _ x hx
    by_cases xt : x ∈ t
    · exact ht xt
    obtain ⟨p, hp⟩ := M.pos_onto (I := Stage θ) (o := x.1) (by rw [M.height_eq h f]; exact x.2)
    have strict (y) (hy : y ∈ t) : y < x := lt_of_le_of_ne (hx.1 hy) fun e => xt (e ▸ hy)
    obtain ⟨k, -, pk⟩ := M.below_some h.le p b
    let A : Set (Stage θ) := {i | ∀ j, M.pos (M.seed j) ∈ (Subtype.val '' t) → j ≤ i}
    have kA : k ∈ A := by
      rintro j ⟨y, hy, e⟩
      by_contra c
      have := M.pos_lt.mpr (pk.trans (M.seed_strict (not_le.mp c)))
      rw [hp, ← e] at this
      exact absurd (strict y hy) (not_lt.mpr (le_of_lt this))
    let l := wellFounded_lt.min A ⟨k, kA⟩
    have lA : l ∈ A := wellFounded_lt.min_mem A ⟨k, kA⟩
    have lmin (j) (hj : j < l) : ∃ i, M.pos (M.seed i) ∈ (Subtype.val '' t) ∧ j < i := by
      have : j ∉ A := fun m => wellFounded_lt.not_lt_min A m hj
      simp only [A, mem_setOf_eq, not_forall, not_le] at this
      obtain ⟨i, hi, l⟩ := this
      exact ⟨i, hi, l⟩
    obtain ⟨y0, hy0⟩ := ne
    obtain ⟨i0, bi, e0⟩ := ht hy0
    have i0l : i0 ≤ l := lA i0 ⟨y0, hy0, e0.symm⟩
    refine ⟨l, bi.trans_le i0l, le_antisymm (not_lt.mp fun c => ?_) ?_⟩
    · -- x lies below the seed l; a name of it has indices below an earlier seed whose place is in t
      rw [← hp, M.pos_lt] at c
      obtain ⟨n, g, a, hg, -, low, e⟩ := M.below_seed c
      have : ∃ i, M.pos (M.seed i) ∈ (Subtype.val '' t) ∧ ∀ k, a k < i := by
        rcases (Finset.univ.image a).eq_empty_or_nonempty with e | ne
        · refine ⟨i0, ⟨y0, hy0, e0.symm⟩, fun k => ?_⟩
          have := Finset.mem_image_of_mem a (Finset.mem_univ k)
          rw [e] at this
          exact absurd this (Finset.notMem_empty _)
        · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.max'_mem _ ne)
          obtain ⟨i, hi, m⟩ := lmin _ (hk ▸ low k)
          exact ⟨i, hi, fun j => (Finset.le_max' _ _
            (Finset.mem_image_of_mem a (Finset.mem_univ j))).trans_lt m⟩
      obtain ⟨i, ⟨y, hy, e'⟩, m⟩ := this
      have := M.pos_lt.mpr (e ▸ M.lt_seed hg m : p < M.seed i)
      rw [hp, ← e'] at this
      exact absurd (strict y hy) (not_lt.mpr this.le)
    · have : x ≤ (⟨_, lt (M.seed l)⟩ : Iio θ.ord) := hx.2 (by
        intro y hy
        obtain ⟨i, -, e⟩ := ht hy
        change y.1 ≤ _
        rw [← e]
        exact (M.seed_strict.le_iff_le.mpr (lA i ⟨y, hy, e.symm⟩)).lt_or_eq.elim
          (fun q => (M.pos_lt.mpr q).le) fun q => (congrArg M.pos q).le)
      exact this
  · intro x
    obtain ⟨p, hp⟩ := M.pos_onto (I := Stage θ) (o := x.1) (by rw [M.height_eq h f]; exact x.2)
    obtain ⟨i, hi, l⟩ := M.below_some h.le p b
    refine ⟨⟨_, lt (M.seed i)⟩, ⟨i, hi, rfl⟩, ?_⟩
    change x.1 ≤ _
    rw [← hp]
    exact (M.pos_lt.mpr l).le

variable {n : ℕ} {R : Set (Fin (n+1) → Ω)} (a : Fin n → Stage θ)

/-- A large set contains a tail of the critical points. -/
theorem crit_sub (hR : R ∈ M.rel (n+1)) (h : ℵ₀ < θ) (l : M.Large R a) :
    ∃ b : Stage θ, M.crit b ⊆ M.shadow R a := by
  classical
  obtain ⟨b, hb⟩ := above_finite h.le (Finset.univ.image a)
  refine ⟨b, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨M.seed i, (M.seed_mem_iff hR a fun k =>
    (hb _ (Finset.mem_image_of_mem a (Finset.mem_univ k))).trans hi).mpr l, rfl⟩

/-- **The image measure at θ is the club filter on the sets of the iterate.** -/
theorem large_iff_club (hR : R ∈ M.rel (n+1)) (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) :
    M.Large R a ↔ ∃ C, ClubIn θ C ∧ C ⊆ M.shadow R a := by
  constructor
  · intro l
    obtain ⟨b, hb⟩ := M.crit_sub a hR h l
    exact ⟨_, M.crit_club h f b, hb⟩
  · rintro ⟨C, hC, sub⟩
    by_contra l
    obtain ⟨b, hb⟩ := M.crit_sub a (M.compl hR) h ((M.large_compl hR a).mpr l)
    obtain ⟨o, o1, o2⟩ := clubs_meet r h hC (M.crit_club h f b)
    obtain ⟨p, hp, ep⟩ := sub o1
    obtain ⟨q, hq, eq⟩ := hb o2
    have e : p = q := typein_injective _ (ep.trans eq.symm)
    rw [M.sect_compl hR] at hq
    exact hq (e ▸ hp)

end Stages

section Compare
variable {Λ : Type u} [LinearOrder Λ] (N : Measured Λ) {θ : Cardinal.{u}}
  [WellFoundedLT (M.Iter (Stage θ))] [WellFoundedLT (N.Iter (Stage θ))] {n m : ℕ}
  {R : Set (Fin (n+1) → Ω)} (a : Fin n → Stage θ) {T : Set (Fin (m+1) → Λ)} (b : Fin m → Stage θ)

/-- **Comparison at θ** for measures that decide only the sets of their structure. -/
theorem compare (hR : R ∈ M.rel (n+1)) (hT : T ∈ N.rel (m+1)) (r : θ.IsRegular) (h : ℵ₀ < θ)
    (f : M.size < θ) (g : N.size < θ) :
    M.height (Stage θ) = θ.ord ∧ N.height (Stage θ) = θ.ord ∧
      (M.shadow R a = N.shadow T b → (M.Large R a ↔ N.Large T b)) := by
  refine ⟨M.height_eq h f, N.height_eq h g, fun e => ?_⟩
  rw [M.large_iff_club a hR r h f, N.large_iff_club b hT r h g, e]

end Compare
end Measured
end LogicUnity.CrossRepo.MainCoitPart
