import LogicUnity.CrossRepo.JointPins
import Mathlib.Order.InitialSeg
import Mathlib.SetTheory.Cardinal.Ordinal

/-! The joint-pin relation does not depend on the well-order it is read in.

* `E_unique`: only one relation satisfies the defining condition.
* `E_initial`: an initial segment, or an isomorphic copy, has the same rows.
* `E_closed`: so does a subset that contains its own responses and its own failed tests.
* `copy_everywhere`: every countable family of points in any well-order has a copy with exactly the
  same order and the same rows, of every width, in every uncountable well-order. -/
namespace LogicUnity.CrossRepo.JointPins

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Uniqueness.** -/
theorem E_unique (S : ℕ → (ℕ → Ω) → (ℕ → Ω) → Prop)
    (eq : ∀ n x y, S n x y ↔ Shape n x y ∧
      ∀ F : Finset Ω, (∀ p ∈ F, p < y n) → ∃ h, Response n x y S S F h) :
    ∀ n x y, S n x y ↔ E n x y := by
  suffices H : ∀ c : Ω, ∀ n x y, y n = c → (S n x y ↔ E n x y) from fun n x y => H _ n x y rfl
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  rintro n x y rfl
  rw [eq, unfold_E]
  refine and_congr_right fun sh => forall_congr' fun F => forall_congr' fun low =>
    exists_congr fun h => ?_
  constructor
  · rintro ⟨a, b, c, d, k⟩
    refine ⟨a, b, c, d, fun m u v old inF => ?_⟩
    have lt := low _ (inF m le_rfl).2
    exact (ih (h (v m)) ((d _ (inF m le_rfl).2).trans_le (sh.le n le_rfl)) m _ _ rfl).mp
      (k m u v ((ih _ lt m u v rfl).mpr old) inF)
  · rintro ⟨a, b, c, d, k⟩
    refine ⟨a, b, c, d, fun m u v old inF => ?_⟩
    have lt := low _ (inF m le_rfl).2
    exact (ih (h (v m)) ((d _ (inF m le_rfl).2).trans_le (sh.le n le_rfl)) m _ _ rfl).mpr
      (k m u v ((ih _ lt m u v rfl).mp old) inF)

section Transfer
variable {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] {f : Λ → Ω}

/-- Responses to tests in the range can be chosen in the range, and a failed row has a failed
test in the range. -/
structure Closed (f : Λ → Ω) : Prop where
  good : ∀ n (x y : ℕ → Λ), E n (f ∘ x) (f ∘ y) → ∀ F : Finset Λ, (∀ a ∈ F, a < y n) →
    ∃ h, Response n (f ∘ x) (f ∘ y) E E (F.image f) h ∧ ∀ a ∈ F, h (f a) ∈ Set.range f
  bad : ∀ n (x y : ℕ → Λ), Shape n (f ∘ x) (f ∘ y) → ¬ E n (f ∘ x) (f ∘ y) →
    ∃ F : Finset Λ, (∀ a ∈ F, a < y n) ∧
      ¬ ∃ h, Response n (f ∘ x) (f ∘ y) E E (F.image f) h

omit [WellFoundedLT Ω] [WellFoundedLT Λ] in
theorem shape_map (mono : StrictMono f) {n : ℕ} {x y : ℕ → Λ} :
    Shape n (f ∘ x) (f ∘ y) ↔ Shape n x y :=
  ⟨fun s => ⟨fun i j a b => mono.lt_iff_lt.mp (s.left i j a b),
      fun i j a b => mono.lt_iff_lt.mp (s.right i j a b), fun i a => mono.le_iff_le.mp (s.le i a)⟩,
    fun s => ⟨fun i j a b => mono (s.left i j a b), fun i j a b => mono (s.right i j a b),
      fun i a => mono.monotone (s.le i a)⟩⟩

/-- **A closed copy has the same rows.** -/
theorem E_closed (mono : StrictMono f) (cl : Closed f) :
    ∀ n (x y : ℕ → Λ), E n x y ↔ E n (f ∘ x) (f ∘ y) := by
  classical
  suffices H : ∀ c : Λ, ∀ n (x y : ℕ → Λ), y n = c → (E n x y ↔ E n (f ∘ x) (f ∘ y)) from
    fun n x y => H _ n x y rfl
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  rintro n x y rfl
  haveI : Nonempty Λ := ⟨x 0⟩
  let g := Function.invFun f
  have gf (a : Λ) : g (f a) = a := Function.leftInverse_invFun mono.injective a
  have fg {p : Ω} (h : p ∈ Set.range f) : f (g p) = p := by
    obtain ⟨a, rfl⟩ := h; rw [gf]
  constructor
  · intro h
    by_contra no
    obtain ⟨F, low, fail⟩ := cl.bad n x y ((shape_map mono).mpr h.shape) no
    obtain ⟨r, R⟩ := h.respond F low
    have g' (p) (hp : p ∈ F.image f) : g p ∈ F ∧ f (g p) = p := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨by rwa [gf], by rw [gf]⟩
    refine fail ⟨fun p => f (r (g p)), ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq l
      refine mono (R.mono _ (g' p hp).1 _ (g' q hq).1 (mono.lt_iff_lt.mp ?_))
      rwa [(g' p hp).2, (g' q hq).2]
    · intro p hp l
      have : g p < x 0 := mono.lt_iff_lt.mp (by rw [(g' p hp).2]; exact l)
      change f (r (g p)) = p
      rw [R.fix _ (g' p hp).1 this, (g' p hp).2]
    · intro i hi hy
      have := (g' _ hy).1
      change f (r (g (f (y i)))) = f (x i)
      rw [show g ((f ∘ y) i) = y i from gf _] at this
      rw [gf, R.pin i hi this]
    · exact fun p hp => mono (R.bound _ (g' p hp).1)
    · intro m u v old inF
      have gu (i) (hi : i ≤ m) := g' _ (inF i hi).1
      have gv (i) (hi : i ≤ m) := g' _ (inF i hi).2
      have lt : g (v m) < y n := low _ (gv m le_rfl).1
      have old' : E m (g ∘ u) (g ∘ v) := (ih _ lt m (g ∘ u) (g ∘ v) rfl).mpr
        (old.congr (fun i hi => ((gu i hi).2).symm) fun i hi => ((gv i hi).2).symm)
      have new := R.keep m _ _ old' fun i hi => ⟨(gu i hi).1, (gv i hi).1⟩
      exact (ih _ ((R.bound _ (gv m le_rfl).1).trans_le (h.shape.le n le_rfl)) m _ _ rfl).mp new
  · intro h
    refine unfold_E.mpr ⟨(shape_map mono).mp h.shape, fun F low => ?_⟩
    obtain ⟨r, R, inr⟩ := cl.good n x y h F low
    have mem (a) (ha : a ∈ F) : f a ∈ F.image f := Finset.mem_image_of_mem f ha
    have back (a) (ha : a ∈ F) : f (g (r (f a))) = r (f a) := fg (inr a ha)
    refine ⟨fun a => g (r (f a)), ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb l
      refine mono.lt_iff_lt.mp ?_
      rw [back a ha, back b hb]; exact R.mono _ (mem a ha) _ (mem b hb) (mono l)
    · intro a ha l
      rw [R.fix _ (mem a ha) (mono l), gf]
    · intro i hi hy
      rw [show r (f (y i)) = f (x i) from R.pin i hi (mem _ hy), gf]
    · intro a ha
      refine mono.lt_iff_lt.mp ?_
      rw [back a ha]; exact R.bound _ (mem a ha)
    · intro m u v old inF
      have lt : v m < y n := low _ (inF m le_rfl).2
      have new := R.keep m _ _ ((ih _ lt m u v rfl).mp old)
        fun i hi => ⟨mem _ (inF i hi).1, mem _ (inF i hi).2⟩
      have top : g (r (f (v m))) < y n := by
        refine mono.lt_iff_lt.mp ?_
        rw [back _ (inF m le_rfl).2]
        exact (R.bound _ (mem _ (inF m le_rfl).2)).trans_le (h.shape.le n le_rfl)
      refine (ih _ top m _ _ rfl).mpr (new.congr (fun i hi => ?_) fun i hi => ?_)
      · exact (back _ (inF i hi).1).symm
      · exact (back _ (inF i hi).2).symm

/-- **Initial segments and isomorphic copies have the same rows.** -/
theorem E_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f) :
    ∀ n (x y : ℕ → Λ), E n x y ↔ E n (f ∘ x) (f ∘ y) := by
  classical
  refine E_closed mono ⟨fun n x y h F low => ?_, fun n x y sh no => ?_⟩
  · obtain ⟨r, R⟩ := h.respond (F.image f) (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact mono (low a ha))
    exact ⟨r, R, fun a ha => init _ _ (R.bound _ (Finset.mem_image_of_mem f ha))⟩
  · rw [unfold_E] at no
    push Not at no
    obtain ⟨F, low, fail⟩ := no sh
    have eq : (F.preimage f mono.injective.injOn).image f = F := by
      ext p
      simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hp
        obtain ⟨a, rfl⟩ := init _ _ (low p hp)
        exact ⟨a, hp, rfl⟩
    refine ⟨F.preimage f mono.injective.injOn, fun a ha =>
      mono.lt_iff_lt.mp (low _ (Finset.mem_preimage.mp ha)), ?_⟩
    rw [eq]
    rintro ⟨h, R⟩
    exact fail h R
end Transfer

/-! ### Countable closed copies -/

section Hull
open Classical in
/-- Points added for one coded test: the images under a chosen response, and a chosen failed test of
the row, where they exist. -/
noncomputable def answer (d : Ω) (q : ℕ × List Ω × List Ω × Finset Ω) : Finset Ω :=
  let x := fun i => q.2.1.getD i d
  let y := fun i => q.2.2.1.getD i d
  (if h : ∃ r, Response q.1 x y E E q.2.2.2 r then q.2.2.2.image h.choose else ∅) ∪
    (if k : ∃ F : Finset Ω, (∀ p ∈ F, p < y q.1) ∧ ¬ ∃ r, Response q.1 x y E E F r then k.choose
      else ∅)

noncomputable def grow (d : Ω) (A : Set Ω) : ℕ → Set Ω
  | 0 => A
  | k + 1 => grow d A k ∪ ⋃ q : ℕ × List (grow d A k) × List (grow d A k) × Finset (grow d A k),
      (answer d (q.1, q.2.1.map Subtype.val, q.2.2.1.map Subtype.val,
        q.2.2.2.map (Function.Embedding.subtype _)) : Set Ω)

theorem grow_countable (d : Ω) {A : Set Ω} (hA : A.Countable) : ∀ k, (grow d A k).Countable
  | 0 => hA
  | k + 1 => by
    haveI := (grow_countable d hA k).to_subtype
    exact (grow_countable d hA k).union (Set.countable_iUnion fun _ => Finset.countable_toSet _)

theorem grow_mono (d : Ω) (A : Set Ω) : Monotone (grow d A) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

/-- Closure under the coded responses and failed tests suffices, with no bound
on the size of the suborder. -/
theorem closed_of_coded {B : Set Ω} (d : Ω)
    (coded : ∀ (n : ℕ) (x y : ℕ → B) (F : Finset B),
      ∃ xs ys : List Ω, (∀ i ≤ n, xs.getD i d = (x i).1) ∧ (∀ i ≤ n, ys.getD i d = (y i).1) ∧
        (answer d (n, xs, ys, F.image Subtype.val) : Set Ω) ⊆ B) :
    Closed (Subtype.val : B → Ω) := by
  classical
  refine ⟨fun n x y h F low => ?_, ?_⟩
  · obtain ⟨xs, ys, hx, hy, sub⟩ := coded n x y F
    have row : E n (fun i => xs.getD i d) (fun i => ys.getD i d) :=
      h.congr (fun i hi => (hx i hi).symm) fun i hi => (hy i hi).symm
    have ex := row.respond (F.image Subtype.val) (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      rw [hy n le_rfl]; exact low a ha)
    have R := ex.choose_spec
    refine ⟨ex.choose, ⟨R.mono, ?_, ?_, ?_, R.keep⟩, fun a ha => ?_⟩
    · intro p hp l
      exact R.fix p hp (by rw [hx 0 (Nat.zero_le _)]; exact l)
    · intro i hi hp
      have q := R.pin i hi
      rw [hy i hi, hx i hi] at q
      exact q hp
    · intro p hp
      have q := R.bound p hp
      rwa [hx n le_rfl] at q
    · have : ex.choose a.1 ∈ B := sub (by
        simp only [answer]
        rw [dif_pos ex]
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))))
      exact ⟨⟨_, this⟩, rfl⟩
  · intro n x y sh no
    rw [unfold_E] at no
    push Not at no
    obtain ⟨F, low, fail⟩ := no sh
    obtain ⟨xs, ys, hx, hy, sub⟩ := coded n x y ∅
    have same (F : Finset Ω) (r : Ω → Ω) :
        Response n (fun i => xs.getD i d) (fun i => ys.getD i d) E E F r ↔
          Response n (Subtype.val ∘ x) (Subtype.val ∘ y) E E F r := by
      constructor <;> intro R <;> refine ⟨R.mono, ?_, ?_, ?_, R.keep⟩
      · have := R.fix; rwa [hx 0 (Nat.zero_le _)] at this
      · intro i hi hp; have q := R.pin i hi; rw [hy i hi, hx i hi] at q; exact q hp
      · have := R.bound; rwa [hx n le_rfl] at this
      · have := R.fix; rw [hx 0 (Nat.zero_le _)]; exact this
      · intro i hi; rw [hy i hi, hx i hi]; exact R.pin i hi
      · rw [hx n le_rfl]; exact R.bound
    have ex : ∃ F : Finset Ω, (∀ p ∈ F, p < ys.getD n d) ∧
        ¬ ∃ r, Response n (fun i => xs.getD i d) (fun i => ys.getD i d) E E F r :=
      ⟨F, fun p hp => by rw [hy n le_rfl]; exact low p hp, fun ⟨r, R⟩ => fail r ((same F r).mp R)⟩
    have mem (p) (hp : p ∈ ex.choose) : p ∈ B := sub (by
      simp only [answer]
      rw [dif_pos ex]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ hp))
    have eq : (ex.choose.subtype (· ∈ B)).image Subtype.val = ex.choose := by
      ext p
      simp only [Finset.mem_image, Finset.mem_subtype]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hp => ⟨⟨p, mem p hp⟩, hp, rfl⟩⟩
    refine ⟨ex.choose.subtype (· ∈ B), fun a ha => ?_, ?_⟩
    · have := ex.choose_spec.1 a.1 (Finset.mem_subtype.mp ha)
      rwa [hy n le_rfl] at this
    · rw [eq]
      rintro ⟨r, R⟩
      exact ex.choose_spec.2 ⟨r, (same _ r).mpr R⟩

/-- **Every countable set lies in a countable set with the same rows.** -/
theorem countable_hull {A : Set Ω} (hA : A.Countable) (ne : A.Nonempty) :
    ∃ B : Set Ω, A ⊆ B ∧ B.Countable ∧ Closed (Subtype.val : B → Ω) := by
  classical
  obtain ⟨d, hd⟩ := ne
  let B : Set Ω := ⋃ k, grow d A k
  -- finitely many points of `B` lie in one stage
  have stage (F : Finset B) : ∃ k, ∀ b ∈ F, b.1 ∈ grow d A k := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b F _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp b.2
      refine ⟨max k l, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      exacts [grow_mono d A (le_max_right _ _) hl, grow_mono d A (le_max_left _ _) (hk c hc)]
  have coded (n : ℕ) (x y : ℕ → B) (F : Finset B) :
      ∃ xs ys : List Ω, (∀ i ≤ n, xs.getD i d = (x i).1) ∧ (∀ i ≤ n, ys.getD i d = (y i).1) ∧
        (answer d (n, xs, ys, F.image Subtype.val) : Set Ω) ⊆ B := by
    let G := F ∪ ((Finset.range (n + 1)).image x ∪ (Finset.range (n + 1)).image y)
    obtain ⟨k, hk⟩ := stage G
    have mx (i) (hi : i ∈ List.range (n + 1)) : (x i).1 ∈ grow d A k :=
      hk _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x
        (Finset.mem_range.mpr (List.mem_range.mp hi)))))
    have my (i) (hi : i ∈ List.range (n + 1)) : (y i).1 ∈ grow d A k :=
      hk _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y
        (Finset.mem_range.mpr (List.mem_range.mp hi)))))
    let xs : List (grow d A k) := (List.range (n + 1)).pmap (fun i h => ⟨(x i).1, h⟩) mx
    let ys : List (grow d A k) := (List.range (n + 1)).pmap (fun i h => ⟨(y i).1, h⟩) my
    let T : Finset (grow d A k) := F.attach.image fun b =>
      ⟨b.1.1, hk _ (Finset.mem_union_left _ b.2)⟩
    have ex : xs.map Subtype.val = (List.range (n + 1)).map fun i => (x i).1 := by
      simp [xs, List.map_pmap]
    have ey : ys.map Subtype.val = (List.range (n + 1)).map fun i => (y i).1 := by
      simp [ys, List.map_pmap]
    have eT : T.map (Function.Embedding.subtype _) = F.image Subtype.val := by
      ext p
      simp only [T, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b.1, b.2, rfl⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    have val (w : ℕ → B) (i) (hi : i ≤ n) :
        ((List.range (n + 1)).map fun i => (w i).1).getD i d = (w i).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    refine ⟨_, _, val x, val y, fun p hp => Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨(n, xs, ys, T), ?_⟩
    simpa only [ex, ey, eT] using hp
  exact ⟨B, fun a ha => Set.mem_iUnion.mpr ⟨0, ha⟩,
    Set.countable_iUnion fun k => grow_countable d hA k, closed_of_coded d coded⟩

/-- **Every countable family has an exact copy in every uncountable well-order**: the same order and
the same rows, of every width and along every choice of indices. -/
theorem copy_everywhere {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] [Uncountable Λ]
    (v : ℕ → Ω) : ∃ w : ℕ → Λ, (∀ i j, v i < v j ↔ w i < w j) ∧
      ∀ n (φ ψ : ℕ → ℕ), E n (v ∘ φ) (v ∘ ψ) ↔ E n (w ∘ φ) (w ∘ ψ) := by
  obtain ⟨B, sub, cB, cl⟩ := countable_hull (Set.countable_range v) (Set.range_nonempty v)
  haveI := cB.to_subtype
  let b : ℕ → B := fun i => ⟨v i, sub ⟨i, rfl⟩⟩
  have valmono : StrictMono (Subtype.val : B → Ω) := fun _ _ h => h
  have here (n) (φ ψ : ℕ → ℕ) : E n (b ∘ φ) (b ∘ ψ) ↔ E n (v ∘ φ) (v ∘ ψ) :=
    E_closed valmono cl n (b ∘ φ) (b ∘ ψ)
  rcases InitialSeg.total (α := B) (β := Λ) (· < ·) (· < ·) with f | f
  · have mono : StrictMono f := fun a c h => f.map_rel_iff.mpr h
    have init : ∀ a p, p < f a → p ∈ Set.range f := fun a p h => f.mem_range_of_rel h
    refine ⟨f ∘ b, fun i j => (mono.lt_iff_lt (a := b i) (b := b j)).symm, fun n φ ψ => ?_⟩
    rw [← here]
    exact E_initial mono init n (b ∘ φ) (b ∘ ψ)
  · exact absurd (f.injective.countable) (not_countable (α := Λ))
end Hull
end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.E_unique
#print axioms LogicUnity.CrossRepo.JointPins.E_initial
#print axioms LogicUnity.CrossRepo.JointPins.copy_everywhere
