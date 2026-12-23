import LogicUnity.CrossRepo.RealizeSeedOrdinal
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# A small structure with one normal measure, iterated θ times

`U` is a normal measure on the well-order Ω. `Frame Ω` is a set of functions Ωⁿ → Ω with the identity.
It gives the ordinals of a structure. The iterate along a well-order I consists of the values f(seeds)
of these functions in the iterated ultrapower of the library (`MixedIter.Ult`), so it uses names with
finite support from the frame only (`Frame.iter`).

A set in the iterate is named by S : Ωⁿ → P(Ω) and an increasing tuple of seeds. `shadow` is the set of
the positions of its members among the ordinals of the iterate, that is, its transitive collapse.
`Large` is the image measure: S(x) ∈ U for almost all x.

* `type_iter`: if the frame has fewer than θ functions, θ uncountable, the iterate along θ has
  order type θ.
* `large_iff_club`: if θ is regular too, the image measure is the club filter of θ on the sets with a name.
-/

namespace LogicUnity.CrossRepo.MainCoit
open Cardinal Ordinal Order Set
open SubtleOmega MixedIter

set_option autoImplicit false

universe u
variable {Ω : Type u} [LinearOrder Ω]

/-- The functions of a structure with values in the ordinals; the identity is one of them. -/
structure Frame (Ω : Type u) where
  fn : Set (Σ n : ℕ, (Fin n → Ω) → Ω)
  id_mem : (⟨1, fun s => s 0⟩ : Σ n : ℕ, (Fin n → Ω) → Ω) ∈ fn

section Names
variable (U : NormalMeasure Ω) {I : Type u} [LinearOrder I]

/-- The element with the name f, before the seeds are chosen. -/
def base {n : ℕ} (f : (Fin n → Ω) → Ω) : Power U (ULift.{u} (Fin n)) :=
  mk _ ⟨fun s => f fun i => s ⟨i⟩, Finset.univ, fun s s' a => by
    congr 1; funext i; exact a ⟨i⟩ (Finset.mem_univ _)⟩

/-- The tuple with a lifted index. -/
def up {n : ℕ} (a : Fin n ↪o I) : ULift.{u} (Fin n) → I := fun i => a i.down

theorem up_strict {n : ℕ} (a : Fin n ↪o I) : StrictMono (up a) := fun _ _ l => a.strictMono l

/-- The value of f at the seeds with the indices a. -/
def point {n : ℕ} (f : (Fin n → Ω) → Ω) (a : Fin n ↪o I) : Power U I :=
  emb (uniform U _) (uniform U I) (up_strict a) (fun _ => rfl) (base U f)

theorem val_point {n : ℕ} (f : (Fin n → Ω) → Ω) (a : Fin n ↪o I) :
    AE (uniform U I) {s | val _ (point U f a) s = f (s ∘ a)} := val_mk _ _

/-- A name and the support of its value determine the value. -/
theorem point_eq {n : ℕ} (f : (Fin n → Ω) → Ω) (a b : Fin n ↪o I)
    (h : support (uniform U I) (point U f a) = support (uniform U I) (point U f b)) :
    point U f a = point U f b := by
  unfold point at h ⊢
  rw [support_emb, support_emb] at h
  exact (emb_eq_iff _ _ _ _ _ _ _).mpr (finite_rigidity (up_strict a) (up_strict b) h)

/-- Membership of an element in the set with the name S at the seeds a. -/
def Mem {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I) (p : Power U I) : Prop :=
  AE (uniform U I) {s | val _ p s ∈ S (s ∘ a)}

/-- The image measure: S(x) is in U for almost all x. -/
def Large {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I) : Prop :=
  AE (uniform U I) {s | S (s ∘ a) ∈ U.U}

variable {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I)

omit [LinearOrder Ω] in
theorem sup_tuple (T : (Fin n → Ω) → Prop) :
    Sup (Finset.univ.image a) {s : I → Ω | T (s ∘ a)} := by
  intro s s' h (t : T (s ∘ a))
  have e : s ∘ a = s' ∘ a :=
    funext fun i => h (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  change T (s' ∘ a)
  exact e ▸ t

theorem seed_of_large {i : I} (h : ∀ k, a k < i) (l : Large U S a) :
    Mem U S a (seed (uniform U I) i) := by
  have t : AE (uniform U I) {s : I → Ω | s i ∈ S (s ∘ a)} := by
    let F := Finset.univ.image a
    have hF : ∀ j ∈ F, j < i := by
      intro j hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
      exact h k
    have hS : Sup (F ∪ {i}) {s : I → Ω | s i ∈ S (s ∘ a)} := by
      intro s s' e (m : s i ∈ S (s ∘ a))
      have e1 : s ∘ a = s' ∘ a := funext fun k => e (a k)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ k)))
      have e2 : s i = s' i := e i (Finset.mem_union_right _ (Finset.mem_singleton_self i))
      change s' i ∈ S (s' ∘ a)
      rw [← e1, ← e2]; exact m
    refine ae_of_sup hS fun b => ?_
    rw [srt_snoc hF, Q_append]
    refine Q_mono _ _ ?_ b (l.at (sup_tuple a fun x => S x ∈ U.U) b)
    intro s (m : S (s ∘ a) ∈ U.U)
    refine Filter.mem_of_superset m fun x hx => ?_
    change Function.update s i x i ∈ S (Function.update s i x ∘ a)
    have e : Function.update s i x ∘ a = s ∘ a :=
      funext fun k => Function.update_of_ne (h k).ne _ _
    rw [e, Function.update_self]
    exact hx
  refine (t.inter (val_seed (uniform U I) i)).mono ?_
  rintro s ⟨m, e⟩
  change val _ _ s ∈ S (s ∘ a)
  rw [show val _ _ s = s i from e]
  exact m

/-- A name is large, or the name of the complement is. -/
theorem large_or : Large U S a ∨ Large U (fun x => (S x)ᶜ) a := by
  rcases dich (uniform U I) (sup_tuple a fun x => S x ∈ U.U) with h | h
  · exact .inl h
  · exact .inr (h.mono fun s m => Ultrafilter.compl_mem_iff_notMem.mpr m)

theorem not_mem_both (p : Power U I) (h : Mem U S a p) : ¬ Mem U (fun x => (S x)ᶜ) a p := by
  intro h'
  obtain ⟨s, m, m'⟩ := (h.inter h').ne
  exact m' m

/-- **The seed above the support tests the measure.** -/
theorem seed_iff {i : I} (h : ∀ k, a k < i) : Mem U S a (seed (uniform U I) i) ↔ Large U S a := by
  refine ⟨fun m => ?_, seed_of_large U S a h⟩
  rcases large_or U S a with l | l
  · exact l
  · exact absurd (seed_of_large U _ a h l) (not_mem_both U S a _ m)

end Names

namespace Frame
variable (F : Frame Ω) (U : NormalMeasure Ω) (I : Type u) [LinearOrder I]

/-- The ordinals of the iterate along I: values of functions of the frame at seeds. -/
def iter : Set (Power U I) := {p | ∃ x ∈ F.fn, ∃ a : Fin x.1 ↪o I, p = point U x.2 a}

variable {I}

theorem seed_mem (i : I) : seed (uniform U I) i ∈ F.iter U I := by
  let a : Fin 1 ↪o I := OrderEmbedding.ofStrictMono (fun _ => i) fun x y l => by omega
  refine ⟨_, F.id_mem, a, ?_⟩
  refine (eq_iff_ae _ _ _).mpr (((val_seed (uniform U I) i).inter
    (val_point U (fun s : Fin 1 → Ω => s 0) a)).mono ?_)
  rintro s ⟨e, e'⟩
  exact Eq.trans e (Eq.symm e')

def seedAt (i : I) : F.iter U I := ⟨_, F.seed_mem U i⟩

theorem seedAt_strict : StrictMono (F.seedAt U (I := I)) := fun _ _ l => seed_increasing (uniform U I) l

section Well
variable [WellFoundedLT Ω] [WellFoundedLT I]

/-- The place of an element among the ordinals of the iterate. -/
noncomputable def pos (p : F.iter U I) : Ordinal.{u} :=
  typein (α := F.iter U I) (· < ·) p

theorem pos_lt {p q : F.iter U I} : F.pos U p < F.pos U q ↔ p < q := typein_lt_typein _

/-- The set with the name S at the seeds a, as a set of ordinals. -/
def shadow {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I) : Set Ordinal.{u} :=
  {o | ∃ p : F.iter U I, Mem U S a p ∧ F.pos U p = o}

variable (I) in
/-- The order type of the iterate. -/
noncomputable def height : Ordinal.{u} := typeLT (F.iter U I)

theorem pos_lt_height (p : F.iter U I) : F.pos U p < F.height U I := typein_lt_type _ _

theorem pos_onto {o : Ordinal.{u}} (h : o < F.height U I) : ∃ p : F.iter U I, F.pos U p = o :=
  typein_surj (α := F.iter U I) (· < ·) h

theorem type_le_height : typeLT I ≤ F.height U I :=
  (OrderEmbedding.ofStrictMono _ (F.seedAt_strict U)).ltEmbedding.ordinal_type_le

end Well

/-! ### The size condition -/

/-- Below a seed there are at most (functions) · (finite sets of earlier indices) elements. -/
theorem card_below_seed (i : I) :
    #{p : F.iter U I | p < F.seedAt U i} ≤ #F.fn * #(Finset (Iio i)) := by
  classical
  have ex (p : {p : F.iter U I | p < F.seedAt U i}) :
      ∃ x : F.fn, ∃ a : Fin x.1.1 ↪o I, p.1.1 = point U x.1.2 a := by
    obtain ⟨x, hx, a, e⟩ := p.1.2
    exact ⟨⟨x, hx⟩, a, e⟩
  choose x a e using ex
  have low (p : {p : F.iter U I | p < F.seedAt U i}) :
      ∀ j ∈ support (uniform U I) p.1.1, j < i := (lt_seed_iff _ _ _).mp p.2
  let g (p : {p : F.iter U I | p < F.seedAt U i}) : F.fn × Finset (Iio i) :=
    (x p, (support (uniform U I) p.1.1).subtype (· ∈ Iio i))
  refine (mk_le_of_injective (f := g) fun p q h => ?_).trans_eq (mul_def _ _).symm
  have h1 : x p = x q := congrArg Prod.fst h
  have h2 : support (uniform U I) p.1.1 = support (uniform U I) q.1.1 := by
    have h2 : (g p).2 = (g q).2 := congrArg Prod.snd h
    have mem (p : {p : F.iter U I | p < F.seedAt U i}) (j : Iio i) :
        j ∈ (g p).2 ↔ j.1 ∈ support (uniform U I) p.1.1 := Finset.mem_subtype
    ext j
    constructor
    · intro hj
      have m := (mem p ⟨j, low p j hj⟩).mpr hj
      rw [h2] at m
      exact (mem q _).mp m
    · intro hj
      have m := (mem q ⟨j, low q j hj⟩).mpr hj
      rw [← h2] at m
      exact (mem p _).mp m
  apply Subtype.ext; apply Subtype.ext
  have ep := e p; have eq := e q
  revert ep eq h2
  generalize a p = a1; generalize a q = a2
  revert a1 a2
  rw [h1]
  intro a1 a2 s ep eq
  rw [ep, eq] at s ⊢
  exact point_eq U _ a1 a2 s

end Frame

theorem finset_small {θ : Cardinal.{u}} (h : ℵ₀ < θ) {α : Type u} (l : #α < θ) : #(Finset α) < θ := by
  cases finite_or_infinite α
  · exact (lt_aleph0_of_finite _).trans h
  · rwa [mk_finset_of_infinite]

/-- The indices below θ. -/
abbrev Stage (θ : Cardinal.{u}) : Type u := θ.ord.ToType

section Size
variable [WellFoundedLT Ω] {θ : Cardinal.{u}} (F : Frame Ω) (U : NormalMeasure Ω)

theorem above_finite (h : ℵ₀ ≤ θ) (G : Finset (Stage θ)) : ∃ i, ∀ j ∈ G, j < i :=
  finite_below (isSuccLimit_ord h) G

theorem pos_lt_theta (h : ℵ₀ < θ) (f : #F.fn < θ) (p : F.iter U (Stage θ)) :
    F.pos U p < θ.ord := by
  obtain ⟨i, hi⟩ := above_finite h.le (support (uniform U (Stage θ)) p.1)
  have l : p < F.seedAt U i := (lt_seed_iff _ _ _).mpr hi
  refine lt_ord.mpr ?_
  have c : (F.pos U p).card = #{q : F.iter U (Stage θ) | q < p} := (card_typein _).symm
  rw [c]
  refine (mk_le_mk_of_subset (fun q (hq : q < p) => hq.trans l)).trans_lt
    ((F.card_below_seed U i).trans_lt ?_)
  exact mul_lt_of_lt h.le f (finset_small h (by simpa using mk_Iio_lt i (by simp)))

/-- **The size condition gives the height θ.** θ is uncountable, not necessarily regular. -/
theorem type_iter (h : ℵ₀ < θ) (f : #F.fn < θ) : F.height U (Stage θ) = θ.ord := by
  apply le_antisymm
  · refine le_of_forall_lt fun o ho => ?_
    obtain ⟨p, rfl⟩ := F.pos_onto U ho
    exact pos_lt_theta F U h f p
  · simpa using F.type_le_height U (I := Stage θ)

/-! ### The club of critical points -/

/-- C is closed and unbounded in θ. -/
def ClubIn (θ : Cardinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  C ⊆ Iio θ.ord ∧ IsClub ((↑) ⁻¹' C : Set (Iio θ.ord))

/-- The places of the seeds above b. -/
def crit (b : Stage θ) : Set Ordinal.{u} := {o | ∃ i, b < i ∧ F.pos U (F.seedAt U i) = o}

theorem crit_club (h : ℵ₀ < θ) (f : #F.fn < θ) (b : Stage θ) : ClubIn θ (crit F U b) := by
  have lt (p) : F.pos U p < θ.ord := pos_lt_theta F U h f p
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact lt _
  · intro t ht ne _ x hx
    by_cases xt : x ∈ t
    · exact ht xt
    obtain ⟨p, hp⟩ := F.pos_onto U (I := Stage θ) (o := x.1) (by rw [type_iter F U h f]; exact x.2)
    obtain ⟨k, hk⟩ := above_finite h.le (support (uniform U (Stage θ)) p.1)
    have pk : p < F.seedAt U k := (lt_seed_iff _ _ _).mpr hk
    have strict (y) (hy : y ∈ t) : y < x := lt_of_le_of_ne (hx.1 hy) fun e => xt (e ▸ hy)
    let A : Set (Stage θ) := {i | ∀ j, F.pos U (F.seedAt U j) ∈ (Subtype.val '' t) → j ≤ i}
    have kA : k ∈ A := by
      rintro j ⟨y, hy, e⟩
      by_contra c
      have := (F.pos_lt U).mpr (pk.trans (F.seedAt_strict U (not_le.mp c)))
      rw [hp, ← e] at this
      exact absurd (strict y hy) (not_lt.mpr (le_of_lt this))
    let l := wellFounded_lt.min A ⟨k, kA⟩
    have lA : l ∈ A := wellFounded_lt.min_mem A ⟨k, kA⟩
    have lmin (j) (hj : j < l) : ∃ i, F.pos U (F.seedAt U i) ∈ (Subtype.val '' t) ∧ j < i := by
      have : j ∉ A := fun m => wellFounded_lt.not_lt_min A m hj
      simp only [A, mem_setOf_eq, not_forall, not_le] at this
      obtain ⟨i, hi, l⟩ := this
      exact ⟨i, hi, l⟩
    obtain ⟨y0, hy0⟩ := ne
    obtain ⟨i0, bi, e0⟩ := ht hy0
    have i0l : i0 ≤ l := lA i0 ⟨y0, hy0, e0.symm⟩
    refine ⟨l, bi.trans_le i0l, le_antisymm (not_lt.mp fun c => ?_) ?_⟩
    · -- x lies below the seed l, so below an earlier seed whose place is in t
      rw [← hp, F.pos_lt U] at c
      have low : ∀ j ∈ support (uniform U (Stage θ)) p.1, j < l := (lt_seed_iff _ _ _).mp c
      have : ∃ i, F.pos U (F.seedAt U i) ∈ (Subtype.val '' t) ∧
          ∀ j ∈ support (uniform U (Stage θ)) p.1, j < i := by
        rcases (support (uniform U (Stage θ)) p.1).eq_empty_or_nonempty with e | ne
        · exact ⟨i0, ⟨y0, hy0, e0.symm⟩, by simp [e]⟩
        · obtain ⟨i, hi, m⟩ := lmin _ (low _ (Finset.max'_mem _ ne))
          exact ⟨i, hi, fun j hj => (Finset.le_max' _ j hj).trans_lt m⟩
      obtain ⟨i, ⟨y, hy, e⟩, m⟩ := this
      have := (F.pos_lt U).mpr (show p < F.seedAt U i from (lt_seed_iff _ _ _).mpr m)
      rw [hp, ← e] at this
      exact absurd (strict y hy) (not_lt.mpr this.le)
    · have : x ≤ (⟨_, lt (F.seedAt U l)⟩ : Iio θ.ord) := hx.2 (by
        intro y hy
        obtain ⟨i, -, e⟩ := ht hy
        change y.1 ≤ _
        rw [← e]
        exact ((F.seedAt_strict U).le_iff_le.mpr (lA i ⟨y, hy, e.symm⟩)).lt_or_eq.elim
          (fun q => ((F.pos_lt U).mpr q).le) fun q => (congrArg (F.pos U) q).le)
      exact this
  · intro x
    obtain ⟨p, hp⟩ := F.pos_onto U (I := Stage θ) (o := x.1) (by rw [type_iter F U h f]; exact x.2)
    obtain ⟨i, hi⟩ := above_finite h.le (insert b (support (uniform U (Stage θ)) p.1))
    refine ⟨⟨_, lt (F.seedAt U i)⟩, ⟨i, hi b (Finset.mem_insert_self _ _), rfl⟩, ?_⟩
    change x.1 ≤ _
    rw [← hp]
    exact ((F.pos_lt U).mpr (show p < F.seedAt U i from (lt_seed_iff _ _ _).mpr fun j hj =>
      hi j (Finset.mem_insert_of_mem hj))).le

theorem clubs_meet (r : θ.IsRegular) (h : ℵ₀ < θ) {C D : Set Ordinal.{u}} (hC : ClubIn θ C)
    (hD : ClubIn θ D) : (C ∩ D).Nonempty := by
  have c : Order.cof (Iio θ.ord) ≠ ℵ₀ := by
    rw [cof_Iio, ← lift_cof, r.cof_ord]
    exact ne_of_gt (by simpa using h)
  have z : (0 : Ordinal.{u}) < θ.ord := by
    rw [← ord_zero]; exact ord_lt_ord.mpr (aleph0_pos.trans h)
  obtain ⟨y, hy, -⟩ := (IsClub.inter c hC.2 hD.2).isCofinal ⟨0, z⟩
  exact ⟨y.1, hy.1, hy.2⟩

variable {n : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o Stage θ)

/-- A large set contains a tail of the critical points. -/
theorem crit_sub (h : ℵ₀ < θ) (l : Large U S a) : ∃ b : Stage θ, crit F U b ⊆ F.shadow U S a := by
  obtain ⟨b, hb⟩ := above_finite h.le (Finset.univ.image a)
  refine ⟨b, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨F.seedAt U i, seed_of_large U S a
    (fun k => (hb _ (Finset.mem_image_of_mem a (Finset.mem_univ k))).trans hi) l, rfl⟩

/-- **The image measure at θ is the club filter**, on every set with a name: θ regular and uncountable,
fewer than θ functions in the frame. The number of names of sets is not bounded. -/
theorem large_iff_club (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ) :
    Large U S a ↔ ∃ C, ClubIn θ C ∧ C ⊆ F.shadow U S a := by
  constructor
  · intro l
    obtain ⟨b, hb⟩ := crit_sub F U S a h l
    exact ⟨_, crit_club F U h f b, hb⟩
  · rintro ⟨C, hC, sub⟩
    rcases large_or U S a with l | l
    · exact l
    · obtain ⟨b, hb⟩ := crit_sub F U _ a h l
      obtain ⟨o, o1, o2⟩ := clubs_meet r h hC (crit_club F U h f b)
      obtain ⟨p, hp, ep⟩ := sub o1
      obtain ⟨q, hq, eq⟩ := hb o2
      have e : p = q := typein_injective _ (ep.trans eq.symm)
      exact absurd (e ▸ hq) (not_mem_both U S a _ hp)

/-- The same with the tails of the critical points in place of clubs. -/
theorem large_iff_tail (h : ℵ₀ < θ) :
    Large U S a ↔ ∃ b : Stage θ, crit F U b ⊆ F.shadow U S a := by
  refine ⟨crit_sub F U S a h, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨i, hi⟩ := above_finite h.le (insert b (Finset.univ.image a))
  obtain ⟨p, hp, e⟩ := hb ⟨i, hi b (Finset.mem_insert_self _ _), rfl⟩
  obtain rfl : p = F.seedAt U i := typein_injective _ e
  exact (seed_iff U S a fun k => hi _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem a (Finset.mem_univ k)))).mp hp

end Size
end LogicUnity.CrossRepo.MainCoit
