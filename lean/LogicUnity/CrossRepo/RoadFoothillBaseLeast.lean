import LogicUnity.CrossRepo.RoadFoothillBaseTwo
import LogicUnity.CrossRepo.RoadFoothillsMinimal

/-!
# A least covering over parameters

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`least` is a form of lane F's `RoadFoothillsMinimal.exact` for bases in which points are named by powers and labels. `I` is a
finite set, `𝓕` a set of maps. Only the points with `gen` need care: `free` says that all others are exact under each map of
`𝓕`. `swap` says that a piece `[p, u)` can be exchanged. Then a map that leaves the points with `gen` where they are and lowers
the others has below it a map that keeps `≤₁` in both directions.

The relation has to behave only on the set `O`.

`tied`, `succ_iso`: two reasons for a point to reach nothing. `low_ok`: parameters.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP)
open Region (refl le trans lost)
open Label (On copy_on)

variable {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R : M → M → Prop}

/-- A point that is determined by lower points reaches nothing. -/
theorem tied (h : ResP P R) {X Y c y : M} (hX : X < c) (hY : Y < c) (hP : P X Y c) (uni : ∀ c', P X Y c' → c' = c)
    (k : R c y) : y = c := by
  by_contra q
  have l : c < y := lt_of_le_of_ne (le h k) (Ne.symm q)
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {X, Y, c}) (by simp)
    (by rintro x (rfl | rfl | rfl); exacts [hX.trans l, hY.trans l, l])
  have := (f1.2.1 X (by simp) Y (by simp) c (by simp)).1 hP
  rw [f3 X (by simp) hX, f3 Y (by simp) hY] at this
  exact (f2 c (by simp)).ne (uni _ this)

/-- The same for a point that is joined to a lower point and to itself. -/
theorem tied' (h : ResP P R) {X c y : M} (hX : X < c) (hP : P X c c) (uni : ∀ c', P X c' c' → c' = c) (k : R c y) : y = c := by
  by_contra q
  have l : c < y := lt_of_le_of_ne (le h k) (Ne.symm q)
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {X, c}) (by simp) (by rintro x (rfl | rfl); exacts [hX.trans l, l])
  have := (f1.2.1 X (by simp) c (by simp) c (by simp)).1 hP
  rw [f3 X (by simp) hX] at this
  exact (f2 c (by simp)).ne (uni _ this)

/-- A successor reaches nothing. -/
theorem succ_iso (h : ResP P R) {c' c y : M} (l : c' < c) (hs : ∀ m, c' < m → c ≤ m) (k : R c y) : y = c := by
  by_contra q
  have l2 : c < y := lt_of_le_of_ne (le h k) (Ne.symm q)
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {c', c}) (by simp) (by rintro x (rfl | rfl); exacts [l.trans l2, l2])
  have := (f1.1 c' (by simp) c (by simp)).1 l
  rw [f3 c' (by simp) l] at this
  exact (f2 c (by simp)).not_ge (hs _ this)

theorem bound {z : M} {E : Set M} (hE : E.Finite) (f : M → M) (hf : ∀ l ∈ E, f l < z) (m₀ : M) (hm : m₀ < z) :
    ∃ m, m₀ ≤ m ∧ m < z ∧ ∀ l ∈ E, f l ≤ m := by
  classical
  obtain ⟨s, rfl⟩ := hE.exists_finset_coe
  induction s using Finset.induction_on with
  | empty => exact ⟨m₀, le_rfl, hm, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, m1, m2, m3⟩ := ih (Finset.finite_toSet _) fun l hl => hf l (by simp at hl ⊢; exact .inr hl)
    refine ⟨max m (f a), m1.trans (le_max_left _ _), max_lt m2 (hf a (by simp)), fun l hl => ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hl
    rcases hl with rfl | hl
    · exact le_max_right _ _
    · exact (m3 l (by simpa using hl)).trans (le_max_left _ _)

/-- Below `z` finitely many points see no difference between the points beyond some `m < z`. -/
theorem low_ok (h : ResP P R) {z γ : M} (hz : R z γ) {E : Set M} (hE : E.Finite) (m₀ : M) (hm : m₀ < z) :
    ∃ m, m₀ ≤ m ∧ m < z ∧ ∀ l ∈ E, l < z → l ≤ m ∧ ∀ y y', z ≤ y → y ≤ γ → m < y' → y' ≤ γ → (R l y ↔ R l y') := by
  classical
  have a : ∀ l, ∃ m, m < z ∧ (l < z → l ≤ m ∧ (¬ R l z → ∀ b, m < b → ¬ R l b)) := fun l => by
    by_cases hl : l < z
    · by_cases k : R l z
      · exact ⟨l, hl, fun _ => ⟨le_rfl, fun q => absurd k q⟩⟩
      · obtain ⟨m, m1, m2⟩ := lost h hl k
        exact ⟨max m l, max_lt m1 hl, fun _ => ⟨le_max_right _ _, fun _ b hb => m2 b ((le_max_left _ _).trans_lt hb)⟩⟩
    · exact ⟨m₀, hm, fun q => absurd q hl⟩
  choose f f1 f2 using a
  obtain ⟨m, m1, m2, m3⟩ := bound hE f (fun l _ => f1 l) m₀ hm
  refine ⟨m, m1, m2, fun l hl lz => ⟨((f2 l lz).1).trans (m3 l hl), fun y y' h1 h2 h3 h4 => ?_⟩⟩
  have lm := ((f2 l lz).1).trans (m3 l hl)
  by_cases k : R l z
  · have := trans h k hz
    exact iff_of_true (h.mid this (lz.le.trans h1) h2) (h.mid this (lm.trans h3.le) h4)
  · exact iff_of_false (fun q => k (h.mid q lz.le h1)) ((f2 l lz).2 k _ ((m3 l hl).trans_lt h3))

/-- **A least covering is exact**, if the points without `gen` are exact under all maps and pieces can be exchanged. -/
theorem least [WellFoundedLT M] {O : Set M} (rfl' : ∀ x ∈ O, R x x) (le' : ∀ x y, R x y → x ≤ y)
    (trans' : ∀ x y z, R x y → R y z → R x z) (mid' : ∀ x z, R x z → ∀ y ∈ O, x ≤ y → y ≤ z → R x y)
    {I : Set M} (hI : I.Finite) (hO : I ⊆ O) (gen : M → Prop) (𝓕 : Set (M → M)) (into : ∀ f ∈ 𝓕, ∀ x ∈ I, f x ∈ O)
    (mono : ∀ f ∈ 𝓕, ∀ x ∈ I, ∀ y ∈ I, x < y → f x < f y)
    (free : ∀ f ∈ 𝓕, ∀ p ∈ I, ¬ gen p → ∀ y ∈ I, R p y ↔ R (f p) (f y))
    (swap : ∀ f ∈ 𝓕, (∀ x ∈ I, ∀ y ∈ I, R x y → R (f x) (f y)) → ∀ p ∈ I, ∀ u ∈ I, gen p → p < u →
      (∀ q ∈ I, p ≤ q → q < u → R p q) → ¬ R p u → R (f p) (f u) →
      ∃ g ∈ 𝓕, (∀ x ∈ I, g x ≤ f x) ∧ g p < f p ∧ (∀ q ∈ I, gen q → q < p ∨ u ≤ q → g q = f q) ∧
        ∀ q ∈ I, gen q → p ≤ q → ∀ b ∈ I, q < b → b < u → R q b → R (g q) (g b))
    (f₀ : M → M) (h0 : f₀ ∈ 𝓕) (hid : ∀ x ∈ I, f₀ x ≤ x) (hg : ∀ x ∈ I, gen x → f₀ x = x) :
    ∃ f ∈ 𝓕, (∀ x ∈ I, f x ≤ f₀ x) ∧ ∀ x ∈ I, ∀ y ∈ I, R x y ↔ R (f x) (f y) := by
  classical
  have := hI.to_subtype
  let ρ : (M → M) → (I → M) := fun f x => f x
  let S : Set (M → M) := {f | f ∈ 𝓕 ∧ (∀ x ∈ I, f x ≤ f₀ x) ∧ ∀ x ∈ I, ∀ y ∈ I, R x y → R (f x) (f y)}
  have h0S : f₀ ∈ S := ⟨h0, fun _ _ => le_rfl, fun x hx y hy k => by
    by_cases gx : gen x
    · rw [hg x hx gx]
      rcases (le' _ _ k).eq_or_lt with rfl | l
      · rw [hg x hx gx]; exact k
      · exact mid' _ _ k _ (into _ h0 _ hy) ((hg x hx gx).symm.le.trans (mono _ h0 _ hx _ hy l).le) (hid y hy)
    · exact (free _ h0 x hx gx y hy).1 k⟩
  obtain ⟨f, ⟨hf, hle, hcov⟩, hmin⟩ := (InvImage.wf ρ (wellFounded_lt (α := I → M))).has_min S ⟨f₀, h0S⟩
  refine ⟨f, hf, hle, fun p hp y hy => ⟨hcov p hp y hy, fun hR => ?_⟩⟩
  by_contra hn
  have gp : gen p := by by_contra q; exact hn ((free f hf p hp q y hy).2 hR)
  have hpy : p < y := by
    rcases lt_trichotomy p y with l | rfl | l
    · exact l
    · exact absurd (rfl' _ (hO hp)) hn
    · exact absurd (mono f hf y hy p hp l) (not_lt.2 (le' _ _ hR))
  -- the first point that `p` should not reach
  obtain ⟨⟨u, hu⟩, ⟨pu, nu⟩, umin⟩ := (wellFounded_lt (α := I)).has_min {u : I | p < u.1 ∧ ¬ R p u.1} ⟨⟨y, hy⟩, hpy, hn⟩
  have uy : u ≤ y := not_lt.1 fun l => umin ⟨y, hy⟩ ⟨hpy, hn⟩ l
  have first : ∀ q ∈ I, p ≤ q → q < u → R p q := fun q hq pq qu => by
    rcases pq.eq_or_lt with rfl | pq
    · exact rfl' _ (hO hp)
    · by_contra k; exact umin ⟨q, hq⟩ ⟨pq, k⟩ qu
  have mle : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y := fun x hx y hy l => by
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact (mono f hf x hx y hy l).le
  obtain ⟨g, hG, g1, g2, g3, g4⟩ := swap f hf hcov p hp u hu gp pu first nu (mid' _ _ hR _ (into _ hf _ hu) (mle _ hp _ hu pu.le) (mle _ hu _ hy uy))
  have hgS : g ∈ S := by
    refine ⟨hG, fun x hx => (g1 x hx).trans (hle x hx), fun x hx b hb k => ?_⟩
    by_cases gx : gen x
    · rcases (le' _ _ k).eq_or_lt with rfl | l
      · exact rfl' _ (into _ hG _ hx)
      have gl := (mono g hG x hx b hb l).le
      have old : g x = f x → R (g x) (g b) := fun e => by
        rw [e] at gl ⊢; exact mid' _ _ (hcov x hx b hb k) _ (into _ hG _ hb) gl (g1 b hb)
      rcases lt_or_ge x p with xp | px
      · exact old (g3 x hx gx (.inl xp))
      · rcases lt_or_ge x u with xu | ux
        · rcases lt_or_ge b u with bu | ub
          · exact g4 x hx gx px b hb l bu k
          · exact absurd (mid' _ _ (trans' _ _ _ (first x hx px xu) k) _ (hO hu) pu.le ub) nu
        · exact old (g3 x hx gx (.inr ux))
    · exact (free g hG x hx gx b hb).1 k
  exact hmin g hgS (Pi.lt_def.2 ⟨fun x => g1 x x.2, ⟨p, hp⟩, g2⟩)

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
