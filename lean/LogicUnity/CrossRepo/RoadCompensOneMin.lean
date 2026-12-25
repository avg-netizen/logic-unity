import LogicUnity.CrossRepo.RoadCompensOneSums
import LogicUnity.CrossRepo.RoadWallsAddCore
import LogicUnity.CrossRepo.RnSigmaBackAndForth
import LogicUnity.CrossRepo.RnWilken2007SkolemHull
import LogicUnity.CrossRepo.OneRowCore

/-!
# Order one with addition: least finite sets

`Cv R U φ`: `φ` is a covering of the finite set `U`, given on its principal ordinals. `Mn R U`: `U` contains the terms of its
points, the end `lh1 R r` of the reach of each principal point, and has no covering that lowers a point.

* `copy`: finite copies below `a` from `a <₁ b`, for maps on principal ordinals.
* `lowering`: the part `[a, b₀)` of a covering moves down, if no relation from it reaches `b₀`.
* `exact_one`: a pointwise minimal covering adds no relation (for one row; for two and three rows see `RoadWallsAddThree`).
* `exists_mn`: every ordinal below `μ` lies in a set `U` with `Mn R U`.
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns Proofs.N61
open RoadWallsAddHat (ACov AMin Ind)
open RoadWallsAddCore (MinSet Core core_eq_of_exact)
open RnWilken2007SkolemHull (lh1 rowOne_iff_le_lh1 rowOne_lh1 le_lh1)
open RnKappaIndex (BoundedReach)
open RnAdditiveComponents (addR1_laws)
open RnSigmaBackAndForth (row1_iff_BFDown1)
open DotBuchholzWilken (sumL Desc Principal Heads head_le_sumL sumL_lt_of)
open PatMat.Add (lead lead_pos lead_le lead_principal lead_of_principal lt_lead principal_of_row)

variable {R : Rows} {U : Finset O} {f φ : O → O} {a b c d p q r x y ξ : O}

/-- A finite set below `b` has a copy with the same sums and relations that fixes the points below `a <₁ b`. -/
theorem copy_exact (hR : presents (· ≤ 1) true R) (h : R 1 a b) (Z : Finset O) (hZ : ∀ z ∈ Z, z < b) (hξ : ξ < a) :
    ∃ κ : O → O, (∀ z ∈ Z, z < a → κ z = z) ∧ (∀ z ∈ Z, a ≤ z → ξ < κ z ∧ κ z < a) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, x < y → κ x < κ y) ∧ (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, x + y = z ↔ κ x + κ y = κ z) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, R 1 x y → R 1 (κ x) (κ y) := by
  obtain ⟨ab, H⟩ := (row1_iff_BFDown1 (N := 1) hR le_rfl fun _ h => h).1 h
  obtain ⟨-, H⟩ := H (insert ξ (Z.filter (· < a))) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hξ
    · exact (Finset.mem_filter.1 hx).2)
  obtain ⟨X', g, h1, h2, h3, h4⟩ := H (insert ξ Z) (Finset.insert_subset_insert _ (Finset.filter_subset _ _)) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hξ.trans_le ab
    · exact hZ x hx)
  have I := RnSigmaBackAndForth.BFUp_finIso h4
  have sj : ∀ z, ∃ x, z ∈ Z → x ∈ X' ∧ g x = z := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨x, hx, e⟩ := I.surj z (Finset.mem_insert_of_mem hz); exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose κ hκ using sj
  have lo : ∀ x ∈ insert ξ (Z.filter (· < a)), g x = x := fun x hx => h3 x hx
  refine ⟨κ, fun z hz l => ?_, fun z hz l => ⟨?_, h2 _ (hκ z hz).1⟩, fun x hx y hy l => ?_, fun x hx y hy z hz => ?_, fun x hx y hy r => ?_⟩
  · have m : z ∈ insert ξ (Z.filter (· < a)) := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hz, l⟩)
    exact I.injOn (hκ z hz).1 (h1 m) ((hκ z hz).2.trans (lo z m).symm)
  · have m : ξ ∈ insert ξ (Z.filter (· < a)) := Finset.mem_insert_self _ _
    refine (I.lt_iff (h1 m) (hκ z hz).1).2 ?_
    rw [lo ξ m, (hκ z hz).2]; exact hξ.trans_le l
  · refine (I.lt_iff (hκ x hx).1 (hκ y hy).1).2 ?_
    rwa [(hκ x hx).2, (hκ y hy).2]
  · rw [I.add_iff rfl _ (hκ x hx).1 _ (hκ y hy).1 _ (hκ z hz).1, (hκ x hx).2, (hκ y hy).2, (hκ z hz).2]
  · rw [I.row_iff 1 le_rfl _ (hκ x hx).1 _ (hκ y hy).1, (hκ x hx).2, (hκ y hy).2]; exact r

/-- The sums of the end parts of the normal form. -/
noncomputable def sfx (d : O) : Finset O := ((pt d).tails.map sumL).toFinset

lemma mem_sfx {l : List O} (h : l <:+ pt d) : sumL l ∈ sfx d :=
  List.mem_toFinset.2 (List.mem_map_of_mem ((List.mem_tails _ _).2 h))

lemma le_of_mem_sfx (h : x ∈ sfx d) : x ≤ d := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  obtain ⟨m, e⟩ := (List.mem_tails _ _).1 hl
  conv_rhs => rw [← pt_sum d, ← e, DotBuchholzWilken.sumL_append]
  exact le_add_self

/-- **Copies, for maps on principal ordinals.** -/
theorem copy (hR : presents (· ≤ 1) true R) (h : R 1 a b) (ha : 0 < a) (Q E : Finset O) (hQ : ∀ q ∈ Q, Principal q ∧ q < b)
    (hξ : ξ < a) : ∃ κ : O → O, Gd (· ∈ Q) κ ∧ (∀ q ∈ Q, q < a → κ q = q) ∧ (∀ q ∈ Q, a ≤ q → ξ < κ q ∧ κ q < a) ∧
      ∀ r ∈ Q, ∀ d ∈ E, Ls (· ∈ Q) d → r + d < b → R 1 r (r + d) → R 1 (κ r) (κ r + hat κ d) := by
  have ab : a ≤ b := (addR1_laws hR).le h
  let Z : Finset O := (insert 0 (insert ξ (Q ∪ E.biUnion sfx ∪ (Q ×ˢ E).image fun z => z.1 + z.2))).filter (· < b)
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := copy_exact hR h Z (fun z hz => (Finset.mem_filter.1 hz).2) hξ
  have zZ : (0 : O) ∈ Z := Finset.mem_filter.2 ⟨by simp, ha.trans_le ab⟩
  have xZ : ξ ∈ Z := Finset.mem_filter.2 ⟨by simp, hξ.trans_le ab⟩
  have qZ : ∀ q ∈ Q, q ∈ Z := fun q hq => Finset.mem_filter.2 ⟨by simp [hq], (hQ q hq).2⟩
  have k0 : κ 0 = 0 := k1 0 zZ ha
  have kn : ∀ q ∈ Q, κ q ≠ 0 := fun q hq e => by
    have := k3 0 zZ q (qZ q hq) (hQ q hq).1.1
    rw [e] at this; exact not_lt_zero this
  have ab' : ∀ x ∈ Z, ∀ q ∈ Q, x < q → κ x < lead (κ q) := fun x hx q hq l =>
    lt_lead (kn q hq) ((k4 x hx q (qZ q hq) q (qZ q hq)).1 (absorb (hQ q hq).1 l))
  refine ⟨fun q => lead (κ q), ⟨fun p _ _ => ⟨lead_pos _, lead_principal _⟩, fun p q _ _ dp dq l => ?_⟩, fun q hq l => ?_,
    fun q hq l => ⟨?_, (lead_le (kn q hq)).trans_lt (k2 q (qZ q hq) l).2⟩, fun r hr d hd ld rb row => ?_⟩
  · exact (lead_le (kn p dp)).trans_lt (ab' p (qZ p dp) q dq l)
  · change lead (κ q) = q
    rw [k1 q (qZ q hq) l]; exact lead_of_principal (hQ q hq).1.1.ne' (hQ q hq).1.2
  · have := ab' ξ xZ q hq (hξ.trans_le l)
    rwa [k1 ξ xZ hξ] at this
  · rcases eq_or_ne d 0 with rfl | d0
    · rw [hat_zero, add_zero]; exact (addR1_laws hR).refl _
    have dZ : ∀ l, l <:+ pt d → sumL l ∈ Z := fun l hl => by
      have m := mem_sfx hl
      refine Finset.mem_filter.2 ⟨?_, ((le_of_mem_sfx m).trans le_add_self).trans_lt rb⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact .inr (.inr (.inl (.inr ⟨d, hd, m⟩)))
    have rZ : r + d ∈ Z := by
      refine Finset.mem_filter.2 ⟨?_, rb⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      exact .inr (.inr (.inr ⟨(r, d), ⟨hr, hd⟩, rfl⟩))
    have dZ' : d ∈ Z := by have := dZ _ List.suffix_rfl; rwa [pt_sum] at this
    have low : ∀ l, l <:+ pt d → sumL (l.map fun q => lead (κ q)) ≤ κ (sumL l) := by
      intro l
      induction l with
      | nil => intro _; simp [sumL, k0]
      | cons q l ih =>
        intro hl
        have hl' : l <:+ pt d := (List.suffix_cons q l).trans hl
        have hq : q ∈ Q := ld q (hl.subset (by simp))
        rw [← (k4 q (qZ q hq) _ (dZ l hl') _ (dZ _ hl)).1 rfl]
        exact add_le_add (lead_le (kn q hq)) (ih hl')
    have e := (k4 r (qZ r hr) d dZ' _ rZ).1 rfl
    have row' := k5 r (qZ r hr) _ rZ row
    have lt : κ r < κ (r + d) := k3 r (qZ r hr) _ rZ (lt_add_of_pos_right _ (pos_iff_ne_zero.2 d0))
    have pr := principal_of_row hR le_rfl row' lt
    change R 1 (lead (κ r)) (lead (κ r) + hat (fun q => lead (κ q)) d)
    rw [lead_of_principal pr.1 pr.2]
    refine (addR1_laws hR).between row' le_self_add ?_
    rw [← e]
    have := low _ List.suffix_rfl
    rw [pt_sum] at this
    exact (add_le_add_iff_left _).2 this

/-- The terms of the points are points. -/
def Tc (U : Finset O) : Prop := ∀ x ∈ U, Ls (· ∈ U) x

/-- A covering, given on the principal points. -/
structure Cv (R : Rows) (U : Finset O) (φ : O → O) : Prop where
  gd : Gd (· ∈ U) φ
  row : ∀ r ∈ U, Principal r → ∀ d, r + d ∈ U → R 1 r (r + d) → R 1 (φ r) (φ r + hat φ d)

/-- **Lowering a part of a covering.** -/
theorem lowering (hR : presents (· ≤ 1) true R) (hU : Tc U) (hf : Cv R U f) (aU : a ∈ U) (pa : Principal a) (ab : a < b)
    (hr : R 1 (f a) c) (hc : ∀ p ∈ U, Principal p → p < b → f p < c)
    (hs : ∀ r ∈ U, Principal r → a ≤ r → r < b → ∀ d, r + d ∈ U → r + d < b → f r + hat f d < c)
    (cut : ∀ r ∈ U, Principal r → a ≤ r → r < b → ∀ d, r + d ∈ U → R 1 r (r + d) → r + d < b) :
    ∃ g, Cv R U g ∧ (∀ p ∈ U, Principal p → g p ≤ f p) ∧ g a < f a := by
  let Q : Finset O := (U.filter fun p => Principal p ∧ p < b).image f
  have mQ : ∀ p ∈ U, Principal p → p < b → f p ∈ Q := fun p h1 h2 h3 =>
    Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨h1, h2, h3⟩)
  let E : Finset O := (U ×ˢ U).image fun z => hat f (z.2 - z.1)
  have fa := hf.gd.pr a pa aU
  obtain ⟨κ, k1, k2, k3, k4⟩ := copy hR hr fa.1 Q E (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    exact ⟨hf.gd.pr p h2 h1, hc p h1 h2 h3⟩) fa.1
  let g : O → O := fun p => if p < b then κ (f p) else f p
  have g1 : ∀ p, p < b → g p = κ (f p) := fun p h => if_pos h
  have g2 : ∀ p, ¬ p < b → g p = f p := fun p h => if_neg h
  have glow : ∀ p ∈ U, Principal p → p < a → g p = f p := fun p h1 h2 h3 => by
    rw [g1 p (h3.trans ab)]; exact k2 _ (mQ p h1 h2 (h3.trans ab)) (hf.gd.lt p a h2 pa h1 aU h3)
  have gle : ∀ p ∈ U, Principal p → g p ≤ f p := fun p h1 h2 => by
    by_cases h3 : p < b
    · rcases lt_or_ge p a with h4 | h4
      · exact (glow p h1 h2 h4).le
      · have h5 := hf.gd.le pa h2 aU h1 h4
        rw [g1 p h3]; exact (k3 _ (mQ p h1 h2 h3) h5).2.le.trans h5
    · exact (g2 p h3).le
  refine ⟨g, ⟨⟨fun p hp dp => ?_, fun p q hp hq dp dq l => ?_⟩, fun r rU pr d dU row => ?_⟩, gle, ?_⟩
  · by_cases h : p < b
    · rw [g1 p h]; exact k1.pr _ (hf.gd.pr p hp dp) (mQ p dp hp h)
    · rw [g2 p h]; exact hf.gd.pr p hp dp
  · by_cases h : q < b
    · rw [g1 p (l.trans h), g1 q h]
      exact k1.lt _ _ (hf.gd.pr p hp dp) (hf.gd.pr q hq dq) (mQ p dp hp (l.trans h)) (mQ q dq hq h) (hf.gd.lt p q hp hq dp dq l)
    · rw [g2 q h]; exact (gle p dp hp).trans_lt (hf.gd.lt p q hp hq dp dq l)
  · have ld : Ls (· ∈ U) d := (hU _ dU).right
    have old := hf.row r rU pr d dU row
    have hle : hat g d ≤ hat f d := hat_le_hat fun p hp => gle p (ld p hp) (pt_heads d p hp)
    have stay : g r = f r → R 1 (g r) (g r + hat g d) := fun e => by
      rw [e]; exact (addR1_laws hR).between old le_self_add ((add_le_add_iff_left _).2 hle)
    by_cases h : r < b
    · rcases lt_or_ge r a with h4 | h4
      · exact stay (glow r rU pr h4)
      · have rb := cut r rU pr h4 h d dU row
        have db : ∀ p ∈ pt d, p < b := fun p hp => ((pt_le hp).trans le_add_self).trans_lt rb
        have hg : hat κ (hat f d) = hat g d := by
          rw [hat_hat hf.gd ld]; exact hat_congr fun p hp => (g1 p (db p hp)).symm
        have := k4 (f r) (mQ r rU pr h) (hat f d) (Finset.mem_image.2 ⟨(r, r + d), by simp [rU, dU], by simp⟩)
          (ls_hat hf.gd ld fun p hp => mQ p (ld p hp) (pt_heads d p hp) (db p hp)) (hs r rU pr h4 h d dU rb) old
        rwa [hg, ← g1 r h] at this
    · exact stay (g2 r h)
  · rw [g1 a ab]; exact (k3 _ (mQ a aU pa ab) le_rfl).2

lemma tc_of_closed (h : AddClosed (U : Set O)) : Tc U := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    by_cases h0 : x = 0
    · rw [h0]; exact ls_zero
    by_cases hi : IsPrincipal (· + ·) x
    · exact (ls_prin ⟨pos_iff_ne_zero.2 h0, hi⟩).2 hx
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := h x hx (RoadWallsAddCore.split h0 fun h => hi h.2)
    rw [← e]; exact (ih a l1 ha).add (ih b l2 hb)

lemma ind_iff : Ind x ↔ DotBuchholzWilken.Principal x := and_congr_left' pos_iff_ne_zero.symm

lemma acov_of_cv (hR : presents (· ≤ 1) true R) (hU : Tc U) (h : Cv R U φ) : ACov R 1 U (hat φ) := by
  refine ⟨fun x hx y hy l => hat_lt h.gd (hU x hx) (hU y hy) l, fun _ => hat_zero _,
    fun x hx y hy z hz e => by rw [← e, hat_add h.gd (hU x hx) (hU y hy)], fun x hx i => ?_, fun x hx y hy k k1 kn r => ?_⟩
  · rw [ind_iff] at *; rw [hat_prin i]; exact h.gd.pr x i hx
  · obtain rfl : k = 1 := by omega
    rcases ((addR1_laws hR).le r).eq_or_lt with rfl | l
    · exact (addR1_laws hR).refl _
    have p := ind_iff.1 (principal_of_row hR le_rfl r l)
    obtain ⟨d, rfl⟩ := exists_add_of_le l.le
    rw [hat_add h.gd (hU x hx) (hU _ hy).right, hat_prin p]
    exact h.row x hx p d hy r

lemma cv_of_acov (hU : AddClosed (U : Set O)) (h : ACov R 1 U f) : Cv R U f ∧ ∀ x ∈ U, f x = hat f x := by
  have tc := tc_of_closed hU
  have gd : Gd (· ∈ U) f := ⟨fun p hp d => ind_iff.1 (h.ind p d (ind_iff.2 hp)), fun p q _ _ d d' l => h.mono p d q d' l⟩
  have e : ∀ x ∈ U, f x = hat f x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      by_cases h0 : x = 0
      · rw [h0, hat_zero]; exact h.zero (h0 ▸ hx)
      by_cases hi : IsPrincipal (· + ·) x
      · exact (hat_prin ⟨pos_iff_ne_zero.2 h0, hi⟩ f).symm
      obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hU x hx (RoadWallsAddCore.split h0 fun h => hi h.2)
      rw [← h.add a ha b hb x hx e, ih a l1 ha, ih b l2 hb, ← hat_add gd (tc a ha) (tc b hb), e]
  refine ⟨⟨gd, fun r rU pr d dU row => ?_⟩, e⟩
  have := h.row r rU _ dU 1 le_rfl le_rfl row
  rwa [e _ dU, hat_add gd ((ls_prin pr).2 rU) (tc _ dU).right, hat_prin pr] at this

/-- **With one row, a pointwise minimal covering adds no relation.** -/
theorem exact_one (hR : presents (· ≤ 1) true R) (hU : AddClosed (U : Set O)) (m : AMin R 1 U f) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ 1 → (R k (f x) (f y) ↔ R k x y) := by
  have tc := tc_of_closed hU
  obtain ⟨cv, fe⟩ := cv_of_acov hU m.1
  intro a ha y hy k k1 kn
  refine ⟨fun r => ?_, m.1.row a ha y hy k k1 kn⟩
  obtain rfl : k = 1 := by omega
  have ay : a ≤ y := not_lt.1 fun l => (m.1.mono y hy a ha l).not_ge ((addR1_laws hR).le r)
  rcases ay.eq_or_lt with rfl | ay
  · exact (addR1_laws hR).refl _
  by_contra no
  have ne : (U.filter fun b => a < b ∧ ¬ R 1 a b).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, ay, no⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ id ne
  obtain ⟨bU, ab, nb⟩ := Finset.mem_filter.1 hb
  have bdy : b ≤ y := hmin y (Finset.mem_filter.2 ⟨hy, ay, no⟩)
  have early : ∀ u ∈ U, a ≤ u → u < b → R 1 a u := fun u hu l l' => by
    rcases l.eq_or_lt with rfl | l
    · exact (addR1_laws hR).refl _
    by_contra h; exact (hmin u (Finset.mem_filter.2 ⟨hu, l, h⟩)).not_gt l'
  have fm : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → f u ≤ f v := fun u hu v hv l => by
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact (m.1.mono u hu v hv l).le
  have rb : R 1 (f a) (f b) := (addR1_laws hR).between r (fm a ha b bU ab.le) (fm b bU y hy bdy)
  have fp := ind_iff.1 (principal_of_row hR le_rfl rb (m.1.mono a ha b bU ab))
  have pa : Principal a := by
    have e := pt_hat cv.gd (tc a ha)
    rw [← fe a ha, pt_prin fp] at e
    obtain ⟨p, hp, -⟩ := List.map_eq_singleton_iff.1 e.symm
    have := pt_sum a
    rw [hp] at this
    rw [show a = p by simpa [sumL] using this.symm]
    exact pt_heads a p (by rw [hp]; simp)
  obtain ⟨g, g1, g2, g3⟩ := lowering hR tc cv ha pa ab rb (fun p h1 _ h3 => m.1.mono p h1 b bU h3)
    (fun r rU pr _ _ d dU l => by
      have := m.1.mono _ dU b bU l
      rwa [fe _ dU, hat_add cv.gd ((ls_prin pr).2 rU) (tc _ dU).right, hat_prin pr] at this)
    (fun r rU pr h1 h2 d dU row => not_le.1 fun l =>
      nb ((addR1_laws hR).between ((addR1_laws hR).trans (early r rU h1 h2) row) ab.le l))
  have := m.2 (hat g) (acov_of_cv hR tc g1) (fun x hx => by
    rw [fe x hx]; exact hat_le_hat fun p hp => g2 p (tc x hx p hp) (pt_heads x p hp)) a ha
  rw [hat_prin pa] at this
  exact this.not_gt g3

/-- A least finite set. -/
structure Mn (R : Rows) (U : Finset O) : Prop where
  tc : Tc U
  fix : ∀ φ, Cv R U φ → (∀ p ∈ U, Principal p → φ p ≤ p) → ∀ p ∈ U, Principal p → φ p = p

theorem exists_mn (hR : presents (· ≤ 1) true R) (hx : x < epsilonIntersectionMin) : ∃ U, Mn R U ∧ x ∈ U := by
  have : x ∈ sourceCore 1 true R := by rw [one_row_core hR]; exact hx
  obtain ⟨V, h, xV⟩ := (core_eq_of_exact hR (fun U f hU m => exact_one hR hU m) x).2 this
  have tc := tc_of_closed h.1
  refine ⟨V, ⟨tc, fun φ c l p hp pp => ?_⟩, xV⟩
  have := h.fix (acov_of_cv hR tc c) (fun y hy => ?_) p hp
  · rwa [hat_prin pp] at this
  · conv_rhs => rw [← pt_sum y, ← List.map_id (pt y)]
    exact hat_le_hat (g := id) fun q hq => l q (tc y hy q hq) (pt_heads y q hq)

lemma Mn.union {V : Finset O} (hU : Mn R U) (hV : Mn R V) : Mn R (U ∪ V) := by
  have sub : ∀ {W φ}, W ⊆ U ∪ V → Cv R (U ∪ V) φ → Cv R W φ := fun s c =>
    ⟨c.gd.mono fun _ _ h => s h, fun r rU pr d dU row => c.row r (s rU) pr d (s dU) row⟩
  refine ⟨fun x hx => ?_, fun φ c l p hp pp => ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact (hU.tc x h).mono fun _ _ _ h => Finset.mem_union_left _ h
    · exact (hV.tc x h).mono fun _ _ _ h => Finset.mem_union_right _ h
  · rcases Finset.mem_union.1 hp with h | h
    · exact hU.fix φ (sub Finset.subset_union_left c) (fun q hq => l q (Finset.mem_union_left _ hq)) p h pp
    · exact hV.fix φ (sub Finset.subset_union_right c) (fun q hq => l q (Finset.mem_union_right _ hq)) p h pp

lemma cv_id (U : Finset O) : Cv R U id :=
  ⟨⟨fun _ h _ => h, fun _ _ _ _ _ _ l => l⟩, fun r _ _ d _ row => by
    rw [show hat id d = d by unfold hat; rw [List.map_id, pt_sum]]; exact row⟩

lemma hat_id (d : O) : hat id d = d := by unfold hat; rw [List.map_id, pt_sum]

/-- A least set contains the end of the reach of its principal points. -/
theorem Mn.reach (hR : presents (· ≤ 1) true R) (hU : Mn R U) (rU : r ∈ U) (pr : Principal r) (hb : BoundedReach (R 1) r) :
    lh1 R r ∈ U := by
  by_contra no
  have L := addR1_laws hR
  have h1 := rowOne_lh1 hR hb
  have lt : r < lh1 R r := (L.le h1).lt_of_ne fun e => no (e ▸ rU)
  obtain ⟨g, g1, g2, g3⟩ := lowering hR hU.tc (cv_id U) rU pr lt h1 (fun p _ _ h => h)
    (fun r' _ _ _ _ d _ l => by rw [hat_id]; exact l)
    (fun r' _ _ h2 h3 d dU row => by
      have := ((rowOne_iff_le_lh1 hR hb).1 (L.trans (L.between h1 h2 h3.le) row)).2
      exact this.lt_of_ne fun e => no (e ▸ dU))
  exact g3.ne (hU.fix g g1 g2 r rU pr)

#print axioms exact_one
#print axioms exists_mn
#print axioms Mn.reach

end LogicUnity.CrossRepo.RoadCompensOne
