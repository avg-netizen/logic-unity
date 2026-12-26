import LogicUnity.CrossRepo.RoadFootIndexRank
import LogicUnity.CrossRepo.RoadCrossRootFoothillPassValue

/-!
# The normal term of any hydra with labels: definition and first facts

`f Λ X j`: the normal contents that a point of label `j` has in place of `X`; the finite set `Λ` contains the labels of `X` (`lev`: more labels do no harm).
See `foothills/R/NOTE.md`, section 36.

* `mono`, `good`, `nrm`: higher levels are smaller; the values are normal contents.
* `up_lt`, `op_hi`, `op_lo`: **calls make the values smaller.** On the levels a new point can see, the changed part is compared with everything up to the
  place where the call lands.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexTerm
open RoadFootIndex
open FoothillLabels (G)
universe u
variable {ι : Type u} [LinearOrder ι]

abbrev ch (k : ι) (X : T ι) : ι ×ₗ T ι := toLex (k, X)
theorem ch_lt {k X k' X'} : (ch k X : ι ×ₗ T ι) < ch k' X' ↔ k < k' ∨ k = k' ∧ X < X' := Prod.Lex.lt_iff
theorem ch_le {k X k' X'} : (ch k X : ι ×ₗ T ι) ≤ ch k' X' ↔ k < k' ∨ k = k' ∧ X ≤ X' := Prod.Lex.le_iff
def cn (e : ι ×ₗ T ι) (R : T ι) : T ι := .cons (ofLex e).1 (ofLex e).2 R
omit [LinearOrder ι] in
theorem ind {p : T ι → Prop} (h : p .nil) (h' : ∀ e R, p R → p (cn e R)) : ∀ V, p V
  | .nil => h
  | .cons k X R => h' (ch k X) R (ind h h' R)
theorem cn_lt {e R e' R'} : (cn e R : T ι) < cn e' R' ↔ e < e' ∨ e = e' ∧ R < R' := by
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective e
  obtain ⟨⟨k', X'⟩, rfl⟩ := toLex.surjective e'
  rw [ch_lt, toLex.injective.eq_iff, Prod.mk.injEq]
  constructor
  · intro h
    rcases cons_lt.1 (show T.cons k X R < T.cons k' X' R' from h) with h | ⟨a, h | ⟨b, h⟩⟩
    exacts [.inl (.inl h), .inl (.inr ⟨a, h⟩), .inr ⟨⟨a, b⟩, h⟩]
  · intro h
    refine cons_lt.2 (show k < k' ∨ k = k' ∧ (X < X' ∨ X = X' ∧ R < R') from ?_)
    rcases h with (h | ⟨a, h⟩) | ⟨⟨a, b⟩, h⟩
    exacts [.inl h, .inr ⟨a, .inl h⟩, .inr ⟨a, .inr ⟨b, h⟩⟩]
theorem nil_cn {e R} : (T.nil : T ι) < cn e R := nil_lt
def Big (e : ι ×ₗ T ι) : T ι → Prop | .nil => True | .cons k X R => e ≤ ch k X ∧ Big e R
theorem big_cn {e d R} : Big e (cn d R : T ι) ↔ e ≤ d ∧ Big e R := Iff.rfl
open Classical in
/-- `e` behind `a`; from the first child below `e` on, `a` is cut off. -/
noncomputable def ad (e : ι ×ₗ T ι) : T ι → T ι | .nil => cn e .nil | .cons k X R => if e ≤ ch k X then .cons k X (ad e R) else cn e .nil
theorem ad_nil {e} : ad e (.nil : T ι) = cn e .nil := rfl
theorem ad_ge {e d : ι ×ₗ T ι} {R} (h : e ≤ d) : ad e (cn d R) = cn d (ad e R) := if_pos h
theorem ad_cut {e d : ι ×ₗ T ι} {R} (h : d < e) : ad e (cn d R) = cn e .nil := if_neg h.not_ge
theorem lt_ad (e : ι ×ₗ T ι) (a) : a < ad e a := by
  induction a using ind with
  | h => exact nil_cn
  | h' d R ih =>
    rcases le_or_gt e d with h | h
    · rw [ad_ge h]; exact cn_lt.2 (.inr ⟨rfl, ih⟩)
    · rw [ad_cut h]; exact cn_lt.2 (.inl h)
theorem big_ad (e : ι ×ₗ T ι) (a) : Big e (ad e a) := by
  induction a using ind with
  | h => exact ⟨le_rfl, trivial⟩
  | h' d R ih =>
    rcases le_or_gt e d with h | h
    · rw [ad_ge h]; exact ⟨h, ih⟩
    · rw [ad_cut h]; exact ⟨le_rfl, trivial⟩
theorem big_mono {e e' : ι ×ₗ T ι} (h : e' ≤ e) {a} : Big e a → Big e' a := by
  induction a using ind with
  | h => exact id
  | h' d R ih => exact fun g => ⟨h.trans g.1, ih g.2⟩
theorem ad_le {e : ι ×ₗ T ι} {a b} (h : a < b) (hb : Big e b) : ad e a ≤ b := by
  induction a using ind generalizing b with
  | h =>
    induction b using ind with
    | h => exact absurd h (not_lt_nil _)
    | h' d R _ =>
      rw [ad_nil]
      rcases hb.1.lt_or_eq with q | q
      · exact (cn_lt.2 (.inl q)).le
      · rcases (nil_le R).lt_or_eq with r | r
        · exact (cn_lt.2 (.inr ⟨q, r⟩)).le
        · rw [← r, show e = d from q]
  | h' c A ih =>
    induction b using ind with
    | h => exact absurd h (not_lt_nil _)
    | h' d R _ =>
      rcases cn_lt.1 h with q | ⟨rfl, q⟩
      · rcases le_or_gt e c with g | g
        · rw [ad_ge g]; exact (cn_lt.2 (.inl q)).le
        · rw [ad_cut g]
          rcases hb.1.lt_or_eq with q | q
          · exact (cn_lt.2 (.inl q)).le
          · rcases (nil_le R).lt_or_eq with r | r
            · exact (cn_lt.2 (.inr ⟨q, r⟩)).le
            · rw [← r, show e = d from q]
      · rw [ad_ge (show e ≤ c from hb.1)]
        rcases (ih q hb.2).lt_or_eq with r | r
        · exact (cn_lt.2 (.inr ⟨rfl, r⟩)).le
        · rw [r]
theorem ad_lt {e e' : ι ×ₗ T ι} {a b} (h : a < b) (hb : Big e b) (he : e' < e) : ad e' a < b := by
  induction a using ind generalizing b with
  | h =>
    induction b using ind with
    | h => exact absurd h (not_lt_nil _)
    | h' d R _ => rw [ad_nil]; exact cn_lt.2 (.inl (he.trans_le hb.1))
  | h' c A ih =>
    induction b using ind with
    | h => exact absurd h (not_lt_nil _)
    | h' d R _ =>
      rcases cn_lt.1 h with q | ⟨rfl, q⟩
      · rcases le_or_gt e' c with g | g
        · rw [ad_ge g]; exact cn_lt.2 (.inl q)
        · rw [ad_cut g]; exact cn_lt.2 (.inl (he.trans_le hb.1))
      · rw [ad_ge (he.le.trans (show e ≤ c from hb.1))]; exact cn_lt.2 (.inr ⟨rfl, ih q hb.2⟩)
open Classical in
/-- `V` and then a child `e`, whose contents are worth `m` at least. -/
noncomputable def cb (V m : T ι) (e : ι ×ₗ T ι) : T ι := if m < ad e V then ad e V else if Big e m then m else ad e m
theorem cb_big (V m : T ι) (e) : Big e (cb V m e) := by
  unfold cb; split_ifs with h h'
  exacts [big_ad _ _, h', big_ad _ _]
theorem cb_V (V m : T ι) (e) : V < cb V m e := by
  unfold cb; split_ifs with h h'
  exacts [lt_ad _ _, (lt_ad _ _).trans_le (not_lt.1 h), (lt_ad _ _).trans_le ((not_lt.1 h).trans (lt_ad _ _).le)]
theorem cb_m (V m : T ι) (e) : m ≤ cb V m e := by
  unfold cb; split_ifs with h h'
  exacts [h.le, le_rfl, (lt_ad _ _).le]
theorem cb_le {V m r : T ι} {e} (h : V < r) (h' : m ≤ r) (hb : Big e r) : cb V m e ≤ r := by
  unfold cb; split_ifs with g g'
  · exact ad_le h hb
  · exact h'
  · exact ad_le (h'.lt_of_ne fun q => g' (q ▸ hb)) hb
theorem cb_lt {V m r : T ι} {e e'} (h : V < r) (h' : m < r) (hb : Big e r) (he : e' < e) : cb V m e' < r := by
  unfold cb; split_ifs with g g'
  exacts [ad_lt h hb he, h', ad_lt h' hb he]
theorem ad_cb (V m : T ι) (e) : ad e V ≤ cb V m e := ad_le (cb_V _ _ _) (cb_big _ _ _)
theorem adm_cb {V m : T ι} {e} (h : ¬ Big e m) : ad e m ≤ cb V m e :=
  ad_le ((cb_m V m e).lt_of_ne fun q => h (by have := cb_big V m e; rwa [← q] at this)) (cb_big _ _ _)

/-! ### Levels -/

/-- `q` comes next after the least label `l ≥ j` in `Λ`. -/
def Nx (Λ : Finset ι) (j q : ι) : Prop := ∃ l ∈ Λ, j ≤ l ∧ (∀ l' ∈ Λ, j ≤ l' → l ≤ l') ∧ l < q ∧ ∀ x, l < x → q ≤ x
variable {Λ : Finset ι}
theorem nx_lt {j q : ι} (h : Nx Λ j q) : j < q := by obtain ⟨l, _, a, _, b, _⟩ := h; exact a.trans_lt b
theorem nx_uniq {j q q' : ι} (h : Nx Λ j q) (h' : Nx Λ j q') : q = q' := by
  obtain ⟨l, m, a, b, c, d⟩ := h
  obtain ⟨l', m', a', b', c', d'⟩ := h'
  obtain rfl : l = l' := le_antisymm (b _ m' a') (b' _ m a)
  exact le_antisymm (d _ c') (d' _ c)
theorem nx_wf (Λ : Finset ι) : WellFounded fun q j => Nx Λ j q := by
  refine Subrelation.wf (r := InvImage (· < ·) fun j => (Λ.filter (j ≤ ·)).card) ?_ (InvImage.wf _ wellFounded_lt)
  intro q j h
  have hj := nx_lt h
  obtain ⟨l, m, a, _, c, _⟩ := h
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨l, by simp [m, a], by simp [m, c]⟩)
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hj.le.trans hx.2⟩
theorem nx_mid {j j' q : ι} (h : Nx Λ j q) (h1 : j ≤ j') (h2 : j' < q) : Nx Λ j' q := by
  obtain ⟨l, m, a, b, c, d⟩ := h
  exact ⟨l, m, not_lt.1 fun g => (d _ g).not_gt h2, fun l' m' g => b _ m' (h1.trans g), c, d⟩
theorem nx_ex [WellFoundedLT ι] {j l₀ x : ι} (h : l₀ ∈ Λ) (h1 : j ≤ l₀) (h2 : l₀ < x) : ∃ q, Nx Λ j q ∧ ∀ y, l₀ < y → q ≤ y := by
  obtain ⟨l, ⟨m, a⟩, b⟩ := WellFounded.has_min (wellFounded_lt (α := ι)) {l | l ∈ Λ ∧ j ≤ l} ⟨l₀, h, h1⟩
  have hl : l ≤ l₀ := not_lt.1 (b l₀ ⟨h, h1⟩)
  obtain ⟨q, c, d⟩ := WellFounded.has_min (wellFounded_lt (α := ι)) {q | l < q} ⟨x, hl.trans_lt h2⟩
  exact ⟨q, ⟨l, m, a, fun l' m' g => not_lt.1 (b l' ⟨m', g⟩), c, fun y hy => not_lt.1 (d y hy)⟩, fun y hy => not_lt.1 (d y (hl.trans_lt hy))⟩

open Classical in
noncomputable def lv (Λ : Finset ι) (V m : ι → T ι) (k : ι) (w : T ι) : ι → T ι := (nx_wf Λ).fix fun j rec =>
  if h : ∃ q, Nx Λ j q ∧ q < k then max (rec h.choose h.choose_spec.1) (cb (V j) (m j) (ch h.choose (rec h.choose h.choose_spec.1)))
  else cb (V j) (m j) (ch k w)
theorem lv_lo {V m : ι → T ι} {k w j q} (h : Nx Λ j q) (hq : q < k) :
    lv Λ V m k w j = max (lv Λ V m k w q) (cb (V j) (m j) (ch q (lv Λ V m k w q))) := by
  have e : ∃ q, Nx Λ j q ∧ q < k := ⟨q, h, hq⟩
  have : e.choose = q := nx_uniq e.choose_spec.1 h
  conv_lhs => rw [lv, WellFounded.fix_eq, dif_pos e]
  change max (lv Λ V m k w e.choose) (cb (V j) (m j) (ch e.choose (lv Λ V m k w e.choose))) = _
  rw [this]
theorem lv_hi {V m : ι → T ι} {k w j} (h : ¬ ∃ q, Nx Λ j q ∧ q < k) : lv Λ V m k w j = cb (V j) (m j) (ch k w) := by
  rw [lv, WellFounded.fix_eq, dif_neg h]
open Classical in
/-- The contents that a point of label `j` has in place of `X`. -/
noncomputable def f (Λ : Finset ι) : G ι → ι → T ι
  | .nil => fun _ => .nil
  | .pt S k Z => fun j => if k < j then ad (ch k (f Λ Z k)) (f Λ S j) else lv Λ (f Λ S) (f Λ Z) k (f Λ Z k) j
section basic
variable {S Z : G ι} {k j q : ι}
theorem f_gt (h : k < j) : f Λ (.pt S k Z) j = ad (ch k (f Λ Z k)) (f Λ S j) := by rw [f]; exact if_pos h
theorem f_lo (h : j ≤ k) (n : Nx Λ j q) (hq : q < k) :
    f Λ (.pt S k Z) j = max (f Λ (.pt S k Z) q) (cb (f Λ S j) (f Λ Z j) (ch q (f Λ (.pt S k Z) q))) := by
  have a : ∀ i, i ≤ k → f Λ (.pt S k Z) i = lv Λ (f Λ S) (f Λ Z) k (f Λ Z k) i := fun i hi => by rw [f]; exact if_neg hi.not_gt
  rw [a j h, a q hq.le]; exact lv_lo n hq
theorem f_hi (h : j ≤ k) (n : ¬ ∃ q, Nx Λ j q ∧ q < k) : f Λ (.pt S k Z) j = cb (f Λ S j) (f Λ Z j) (ch k (f Λ Z k)) := by
  rw [f]; exact (if_neg h.not_gt).trans (lv_hi n)
theorem f_V : f Λ S j < f Λ (.pt S k Z) j := by
  rcases lt_or_ge k j with h | h
  · rw [f_gt h]; exact lt_ad _ _
  by_cases n : ∃ q, Nx Λ j q ∧ q < k
  · obtain ⟨q, n, hq⟩ := n; rw [f_lo h n hq]; exact (cb_V _ _ _).trans_le (le_max_right _ _)
  · rw [f_hi h n]; exact cb_V _ _ _
theorem f_m (h : j ≤ k) : f Λ Z j ≤ f Λ (.pt S k Z) j := by
  by_cases n : ∃ q, Nx Λ j q ∧ q < k
  · obtain ⟨q, n, hq⟩ := n; rw [f_lo h n hq]; exact (cb_m _ _ _).trans (le_max_right _ _)
  · rw [f_hi h n]; exact cb_m _ _ _
theorem f_u (h : j ≤ k) (n : Nx Λ j q) (hq : q < k) : f Λ (.pt S k Z) q ≤ f Λ (.pt S k Z) j := by
  rw [f_lo h n hq]; exact le_max_left _ _
theorem big (e) : ∀ j, j ≤ k → (∀ q, Nx Λ j q → q < k → e ≤ ch q (f Λ (.pt S k Z) q)) →
    ((¬ ∃ q, Nx Λ j q ∧ q < k) → e ≤ ch k (f Λ Z k)) → Big e (f Λ (.pt S k Z) j) := by
  intro j
  induction j using (nx_wf Λ).induction with
  | _ j ih =>
    intro h h1 h2
    by_cases n : ∃ q, Nx Λ j q ∧ q < k
    · obtain ⟨q, n, hq⟩ := n
      rw [f_lo h n hq]
      rcases max_choice (f Λ (.pt S k Z) q) (cb (f Λ S j) (f Λ Z j) (ch q (f Λ (.pt S k Z) q))) with c | c <;> rw [c]
      · refine ih q n hq.le (fun q' n' _ => (h1 q n hq).trans (ch_lt.2 (.inl (nx_lt n'))).le) fun _ => (h1 q n hq).trans (ch_lt.2 (.inl hq)).le
      · exact big_mono (h1 q n hq) (cb_big _ _ _)
    · rw [f_hi h n]; exact big_mono (h2 n) (cb_big _ _ _)
theorem big_lo (h : j ≤ k) (n : Nx Λ j q) (hq : q < k) : Big (ch q (f Λ (.pt S k Z) q)) (f Λ (.pt S k Z) j) :=
  big _ j h (fun q' n' _ => by rw [nx_uniq n n']) fun c => absurd ⟨q, n, hq⟩ c
theorem big_hi (h : j ≤ k) (n : ¬ ∃ q, Nx Λ j q ∧ q < k) : Big (ch k (f Λ Z k)) (f Λ (.pt S k Z) j) :=
  big _ j h (fun q' n' h' => absurd ⟨q', n', h'⟩ n) fun _ => le_rfl
end basic

variable [WellFoundedLT ι]
/-- **Higher levels are smaller.** -/
theorem mono : ∀ (X : G ι) {j q : ι}, j ≤ q → f Λ X q ≤ f Λ X j
  | .nil, _, _, _ => le_rfl
  | .pt S k Z, j, q, h => by
    have hS := fun {j q : ι} => mono S (j := j) (q := q)
    have hZ := fun {j q : ι} => mono Z (j := j) (q := q)
    induction j using (nx_wf Λ).induction generalizing q with
    | _ j ih =>
      rcases lt_or_ge k j with c | c
      · rw [f_gt c, f_gt (c.trans_le h)]
        exact ad_le ((hS h).trans_lt (lt_ad _ _)) (big_ad _ _)
      by_cases n : ∃ q, Nx Λ j q ∧ q < k
      · obtain ⟨q₁, n, hq⟩ := n
        rcases le_or_gt q₁ q with d | d
        · exact (ih q₁ n q d).trans (f_u c n hq)
        · rw [f_lo (d.trans hq).le (nx_mid n h d) hq]
          exact max_le (f_u c n hq) (cb_le ((hS h).trans_lt f_V) ((hZ h).trans (f_m c)) (big_lo c n hq))
      · rcases lt_or_ge k q with d | d
        · rw [f_gt d]; exact ad_le ((hS h).trans_lt f_V) (big_hi c n)
        · have n' : ¬ ∃ r, Nx Λ q r ∧ r < k := by
            rintro ⟨r, ⟨l, m, a, b, e, g⟩, hr⟩
            obtain ⟨r', h1, h2⟩ := nx_ex m (h.trans a) e
            exact n ⟨r', h1, (h2 r e).trans_lt hr⟩
          rw [f_hi d n']
          exact cb_le ((hS h).trans_lt f_V) ((hZ h).trans (f_m c)) (big_hi c n)

omit [WellFoundedLT ι] in
theorem gb_ad {j q : ι} {c a x} : x ∈ Gb j (ad (ch q c) a) → x ∈ Gb j a ∨ j ≤ q ∧ (x = c ∨ x ∈ Gb j c) := by
  induction a using ind with
  | h => rintro (h | h); exacts [.inr h, h.elim]
  | h' d R ih =>
    rcases le_or_gt (ch q c) d with h | h
    · rw [ad_ge h]
      rintro (g | g)
      · exact .inl (.inl g)
      · exact (ih g).imp_left .inr
    · rw [ad_cut h]; rintro (h | h); exacts [.inr h, h.elim]
omit [WellFoundedLT ι] in
theorem gb_cb {j q : ι} {c V m x} (h : x ∈ Gb j (cb V m (ch q c))) : x ∈ Gb j V ∨ x ∈ Gb j m ∨ j ≤ q ∧ (x = c ∨ x ∈ Gb j c) := by
  unfold cb at h; split_ifs at h
  · exact (gb_ad h).imp_right .inr
  · exact .inr (.inl h)
  · exact .inr (gb_ad h)
theorem contents : ∀ (X : G ι) {j q : ι}, j ≤ q → ∀ x ∈ Gb j (f Λ X q), x ≤ f Λ X j
  | .nil, _, _, _, _, h => h.elim
  | .pt S k Z, j, q, h, x, hx => by
    have hS := contents S h
    have hZ := fun {q : ι} => contents Z (j := j) (q := q)
    have aS : ∀ x ∈ Gb j (f Λ S q), x ≤ f Λ (.pt S k Z) j := fun x hx => (hS x hx).trans f_V.le
    have aZ : j ≤ k → ∀ {q}, j ≤ q → ∀ x, x = f Λ Z q ∨ x ∈ Gb j (f Λ Z q) → x ≤ f Λ (.pt S k Z) j := by
      rintro c q h x (rfl | hx)
      exacts [(mono Z h).trans (f_m c), (hZ h x hx).trans (f_m c)]
    clear hS hZ
    induction q using (nx_wf Λ).induction with
    | _ q ih =>
      have aS : ∀ x ∈ Gb j (f Λ S q), x ≤ f Λ (.pt S k Z) j := fun x hx => (contents S h x hx).trans f_V.le
      rcases lt_or_ge k q with c | c
      · rw [f_gt c] at hx
        rcases gb_ad hx with g | ⟨a, g⟩
        exacts [aS x g, aZ a a x g]
      by_cases n : ∃ r, Nx Λ q r ∧ r < k
      · obtain ⟨r, n, hr⟩ := n
        have hj : j ≤ r := h.trans (nx_lt n).le
        have ih' := fun hx => ih r n hj hx (fun x hx => (contents S hj x hx).trans f_V.le)
        rw [f_lo c n hr] at hx
        rcases max_choice (f Λ (.pt S k Z) r) (cb (f Λ S q) (f Λ Z q) (ch r (f Λ (.pt S k Z) r))) with e | e <;> rw [e] at hx
        · exact ih' hx
        · rcases gb_cb hx with g | g | ⟨_, rfl | g⟩
          exacts [aS x g, aZ (h.trans c) h x (.inr g), mono _ hj, ih' g]
      · rw [f_hi c n] at hx
        rcases gb_cb hx with g | g | ⟨a, g⟩
        exacts [aS x g, aZ (h.trans c) h x (.inr g), aZ a a x g]
theorem good (X : G ι) (j) : ∀ x ∈ Gb j (f Λ X j), x < f Λ X j := fun x hx =>
  (contents X le_rfl x hx).lt_of_ne fun e => (gb_sz hx).ne (e ▸ rfl)
omit [WellFoundedLT ι] in
theorem nrm_ad {a c : T ι} {q} (h : Nrm a) (h' : Nrm c) (g : ∀ x ∈ Gb q c, x < c) : Nrm (ad (ch q c) a) := by
  induction a using ind with
  | h => exact ⟨h', g, trivial, trivial⟩
  | h' d R ih =>
    rcases le_or_gt (ch q c) d with q' | q'
    · rw [ad_ge q']
      refine ⟨h.1, h.2.1, ?_, ih h.2.2.2⟩
      have hd := h.2.2.1
      have q'' := ch_le.1 q'
      cases R with
      | nil => exact q''
      | cons k X R =>
        unfold ad; split_ifs
        exacts [hd, q'']
    · rw [ad_cut q']; exact ⟨h', g, trivial, trivial⟩
omit [WellFoundedLT ι] in
theorem nrm_cb {V m c : T ι} {q} (h : Nrm V) (hm : Nrm m) (h' : Nrm c) (g : ∀ x ∈ Gb q c, x < c) : Nrm (cb V m (ch q c)) := by
  unfold cb; split_ifs
  exacts [nrm_ad h h' g, hm, nrm_ad hm h' g]
/-- **The values are normal.** -/
theorem nrm : ∀ (X : G ι) (j), Nrm (f Λ X j)
  | .nil, _ => trivial
  | .pt S k Z, j => by
    have hS := nrm S
    have hZ := nrm Z
    induction j using (nx_wf Λ).induction with
    | _ j ih =>
      rcases lt_or_ge k j with c | c
      · rw [f_gt c]; exact nrm_ad (hS _) (hZ _) (good Z k)
      by_cases n : ∃ r, Nx Λ j r ∧ r < k
      · obtain ⟨r, n, hr⟩ := n
        rw [f_lo c n hr]
        rcases max_choice (f Λ (.pt S k Z) r) (cb (f Λ S j) (f Λ Z j) (ch r (f Λ (.pt S k Z) r))) with e | e <;> rw [e]
        exacts [ih r n, nrm_cb (hS _) (hZ _) (ih r n) (good _ r)]
      · rw [f_hi c n]; exact nrm_cb (hS _) (hZ _) (hZ _) (good Z k)

/-! ### More levels do no harm -/

def Oc (Λ : Finset ι) : G ι → Prop | .nil => True | .pt S k X => Oc Λ S ∧ k ∈ Λ ∧ Oc Λ X
omit [WellFoundedLT ι] in
theorem same : ∀ (X : G ι), Oc Λ X → ∀ {j q : ι}, j ≤ q → (∀ l ∈ Λ, j ≤ l → q ≤ l) → f Λ X j = f Λ X q
  | .nil, _, _, _, _, _ => rfl
  | .pt S k Z, o, j, q, h, h' => by
    have hS := same S o.1 h h'
    have hZ := same Z o.2.2 h h'
    rcases lt_or_ge k j with c | c
    · rw [f_gt c, f_gt (c.trans_le h), hS]
    have c' := h' k o.2.1 c
    have nn : ∀ r, Nx Λ j r → Nx Λ q r := fun r ⟨l, m, a, b, d, e⟩ => ⟨l, m, h' l m a, fun l' m' g => b l' m' (h.trans g), d, e⟩
    have nn' : ∀ r, Nx Λ q r → Nx Λ j r := fun r ⟨l, m, a, b, d, e⟩ => ⟨l, m, h.trans a, fun l' m' g => b l' m' (h' l' m' g), d, e⟩
    by_cases n : ∃ r, Nx Λ j r ∧ r < k
    · obtain ⟨r, n, hr⟩ := n
      rw [f_lo c n hr, f_lo c' (nn r n) hr, hS, hZ]
    · rw [f_hi c n, f_hi c' fun ⟨r, a, b⟩ => n ⟨r, nn' r a, b⟩, hS, hZ]
theorem lev {Λ' : Finset ι} (hΛ : Λ ⊆ Λ') : ∀ X : G ι, Oc Λ X → f Λ' X = f Λ X
  | .nil, _ => rfl
  | .pt S k Z, o => by
    have hS := lev hΛ S o.1
    have hZ := lev hΛ Z o.2.2
    funext j
    induction j using (nx_wf Λ').induction with
    | _ j ih =>
      rcases lt_or_ge k j with c | c
      · rw [f_gt c, f_gt c, hS, hZ]
      by_cases n : ∃ r, Nx Λ' j r ∧ r < k
      · obtain ⟨r, n, hr⟩ := n
        rw [f_lo c n hr, ih r n, hS, hZ]
        have n0 := n
        obtain ⟨l, m, a, b, d, e⟩ := n
        by_cases m' : l ∈ Λ
        · rw [f_lo c (q := r) ⟨l, m', a, fun l' m'' g => b l' (hΛ m'') g, d, e⟩ hr]
        · have E := same (.pt S k Z) o (nx_lt n0).le fun l' m'' g => e l' ((b l' (hΛ m'') g).lt_of_ne fun q => m' (q ▸ m''))
          rw [E]
          refine max_eq_left (cb_le (E ▸ f_V) (E ▸ f_m c) ?_)
          exact big _ r hr.le (fun q' n' _ => (ch_lt.2 (.inl (nx_lt n'))).le) fun _ => (ch_lt.2 (.inl hr)).le
      · have n' : ¬ ∃ r, Nx Λ j r ∧ r < k := by
          rintro ⟨r, ⟨l, m, a, b, d, e⟩, hr⟩
          obtain ⟨r', h1, h2⟩ := nx_ex (hΛ m) a d
          exact n ⟨r', h1, (h2 r d).trans_lt hr⟩
        rw [f_hi c n, f_hi c n', hS, hZ]

/-! ### Calls make the values smaller -/

omit [WellFoundedLT ι] in
theorem up_lt {S' S Z' Z : G ι} {k l : ι} (hS : ∀ q, l ≤ q → f Λ S' q < f Λ (.pt S k Z) q) (h0 : f Λ Z' k < f Λ Z k)
    (h : ∀ q, l ≤ q → q ≤ k → f Λ Z' q < f Λ Z q) : f Λ (.pt S' k Z') l < f Λ (.pt S k Z) l := by
  induction l using (nx_wf Λ).induction with
  | _ l ih =>
    have e0 : ch k (f Λ Z' k) < ch k (f Λ Z k) := ch_lt.2 (.inr ⟨rfl, h0⟩)
    rcases lt_or_ge k l with c | c
    · have := hS l le_rfl
      rw [f_gt c] at this ⊢; rw [f_gt c]; exact ad_lt this (big_ad _ _) e0
    by_cases n : ∃ r, Nx Λ l r ∧ r < k
    · obtain ⟨r, n, hr⟩ := n
      have i := ih r n (fun q hq => hS q ((nx_lt n).le.trans hq)) fun q hq => h q ((nx_lt n).le.trans hq)
      rw [f_lo c n hr]
      exact max_lt (i.trans_le (f_u c n hr)) (cb_lt (hS l le_rfl) ((h l le_rfl c).trans_le (f_m c)) (big_lo c n hr) (ch_lt.2 (.inr ⟨rfl, i⟩)))
    · rw [f_hi c n]
      exact cb_lt (hS l le_rfl) ((h l le_rfl c).trans_le (f_m c)) (big_hi c n) e0

/-- `W'` comes from `W` by putting a point `i(Y)` for the last leaf `κ`; on the way there are only labels above `i`. -/
inductive Op (i κ : ι) (Y : G ι) : G ι → G ι → Prop
  | base (T) : Op i κ Y (.pt T i Y) (.pt T κ .nil)
  | step (S k) {W' W} : i < k → Op i κ Y W' W → Op i κ Y (.pt S k W') (.pt S k W)
inductive Sub (i : ι) (W : G ι) : G ι → Prop
  | refl : Sub i W W
  | step (S k) {D} : i < k → Sub i W D → Sub i W (.pt S k D)
omit [WellFoundedLT ι] in
theorem Sub.up {i k : ι} {W S D : G ι} (h : Sub i (.pt S k W) D) (hk : i < k) : Sub i W D := by
  induction h with
  | refl => exact .step _ _ hk .refl
  | step S k h _ ih => exact .step S k h ih
omit [WellFoundedLT ι] in
theorem Sub.le {i l : ι} {W D : G ι} (h : Sub i W D) (hl : ∀ x, i < x → l ≤ x) : f Λ W l ≤ f Λ D l := by
  induction h with
  | refl => exact le_rfl
  | step S k h _ ih => exact ih.trans (f_m (hl k h))
omit [WellFoundedLT ι] in
theorem op_hi {i κ : ι} {Y W' W : G ι} (hi : i < κ) (h : Op i κ Y W' W) : ∀ l, i < l → f Λ W' l < f Λ W l := by
  induction h with
  | base T =>
    intro l hl
    rw [f_gt hl]
    rcases lt_or_ge κ l with c | c
    · rw [f_gt c]; exact ad_lt (lt_ad _ _) (big_ad _ _) (ch_lt.2 (.inl hi))
    · refine ad_lt f_V (big (ch l .nil) l c (fun q n _ => (ch_lt.2 (.inl (nx_lt n))).le) fun _ => ?_) (ch_lt.2 (.inl hl))
      exact ch_le.2 (c.lt_or_eq.imp_right fun e => ⟨e, nil_le _⟩)
  | step S k hk _ ih => exact fun l hl => up_lt (fun q _ => f_V) (ih k hk) fun q hq _ => ih q (hl.trans_le hq)
/-- **On low levels the changed part is below the value of all of `D`.** -/
theorem op_lo {i κ : ι} {Y W' W D : G ι} (hi : i < κ) (hΛ : i ∈ Λ) (h : Op i κ Y W' W) (hD : Sub i W D) (hY : ∀ l ≤ i, f Λ Y l < f Λ D l) :
    ∀ l ≤ i, f Λ W' l < f Λ D l := by
  have small : ∀ {l}, l ≤ i → ∀ x, i < x → l ≤ x := fun h x hx => h.trans hx.le
  have shape : ∃ S k Z, D = .pt S k Z ∧ i < k := by
    cases hD with
    | refl => cases h with
      | base T => exact ⟨_, _, _, rfl, hi⟩
      | step S k hk _ => exact ⟨_, _, _, rfl, hk⟩
    | step S k hk _ => exact ⟨_, _, _, rfl, hk⟩
  have low : ∀ {l q}, l ≤ i → Nx Λ l q → q ≤ i → Big (ch q (f Λ D q)) (f Λ D l) := by
    obtain ⟨S, k, Z, rfl, hk⟩ := shape
    exact fun hl n hq => big_lo (hl.trans hk.le) n (hq.trans_lt hk)
  induction h with
  | base T =>
    intro l
    induction l using (nx_wf Λ).induction with
    | _ l ih =>
      intro hl
      have hV : f Λ T l < f Λ D l := f_V.trans_le (hD.le (small hl))
      obtain ⟨q, n, sm⟩ := nx_ex hΛ hl hi
      rcases lt_or_ge q i with c | c
      · have g := ih q n c.le
        rw [f_lo hl n c]
        exact max_lt (g.trans_le (mono D (nx_lt n).le)) (cb_lt hV (hY l hl) (low hl n c.le) (ch_lt.2 (.inr ⟨rfl, g⟩)))
      · rw [f_hi hl fun ⟨q', n', h'⟩ => (nx_uniq n n' ▸ h').not_ge c]
        rcases c.eq_or_lt with rfl | c
        · exact cb_lt hV (hY l hl) (low hl n le_rfl) (ch_lt.2 (.inr ⟨rfl, hY _ le_rfl⟩))
        · obtain ⟨S, k, Z, rfl, hk⟩ := shape
          refine cb_lt hV (hY l hl) (big (ch q .nil) l (hl.trans hk.le) (fun q' n' _ => ?_) fun _ => ?_) (ch_lt.2 (.inl c))
          · rw [nx_uniq n n']; exact ch_le.2 (.inr ⟨rfl, nil_le _⟩)
          · exact ch_le.2 ((sm k hk).lt_or_eq.imp_right fun e => ⟨e, nil_le _⟩)
  | @step S k W' W hk h ihh =>
    have inner := ihh (hD.up hk)
    intro l
    induction l using (nx_wf Λ).induction with
    | _ l ih =>
      intro hl
      have hV : f Λ S l < f Λ D l := f_V.trans_le (hD.le (small hl))
      have lk : l ≤ k := hl.trans hk.le
      obtain ⟨q, n, sm⟩ := nx_ex hΛ hl hk
      rcases le_or_gt q i with c | c
      · have g := ih q n c
        rw [f_lo lk n (c.trans_lt hk)]
        exact max_lt (g.trans_le (mono D (nx_lt n).le)) (cb_lt hV (inner l hl) (low hl n c) (ch_lt.2 (.inr ⟨rfl, g⟩)))
      · have hh := op_hi (Λ := Λ) hi (.step S k hk h)
        have key : ∀ e, (e = ch q (f Λ (.pt S k W') q) ∧ q < k ∨ e = ch k (f Λ W' k) ∧ q = k) → ∃ e', e < e' ∧ Big e' (f Λ D l) := by
          intro e he
          cases hD with
          | refl =>
            rcases he with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
            · exact ⟨_, ch_lt.2 (.inr ⟨rfl, hh q c⟩), big_lo lk n hq⟩
            · exact ⟨_, ch_lt.2 (.inr ⟨rfl, op_hi hi h k hk⟩), big_hi lk fun ⟨q', n', h'⟩ => (nx_uniq n n' ▸ h').ne hq⟩
          | @step S₁ k₁ D₁ hk₁ hD₁ =>
            have e1 : e < ch q (f Λ D₁ q) := by
              have : f Λ (.pt S k W') q < f Λ D₁ q := (hh q c).trans_le (hD₁.le sm)
              rcases he with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
              · exact ch_lt.2 (.inr ⟨rfl, this⟩)
              · exact ch_lt.2 (.inr ⟨rfl, (f_m le_rfl).trans_lt this⟩)
            rcases (sm k₁ hk₁).lt_or_eq with hq | hq
            · exact ⟨_, e1.trans_le (ch_le.2 (.inr ⟨rfl, f_m hq.le⟩)), big_lo (hl.trans hk₁.le) n hq⟩
            · subst hq
              exact ⟨_, e1, big_hi (hl.trans hk₁.le) fun ⟨q', n', h'⟩ => (nx_uniq n n' ▸ h').false⟩
        rcases (sm k hk).lt_or_eq with hq | hq
        · obtain ⟨e', h1, h2⟩ := key _ (.inl ⟨rfl, hq⟩)
          rw [f_lo lk n hq]
          exact max_lt ((hh q c).trans_le ((hD.le sm).trans (mono D (nx_lt n).le))) (cb_lt hV (inner l hl) h2 h1)
        · obtain ⟨e', h1, h2⟩ := key _ (.inr ⟨rfl, hq⟩)
          rw [f_hi lk fun ⟨q', n', h'⟩ => (nx_uniq n n' ▸ h').ne hq]
          exact cb_lt hV (inner l hl) h2 h1
end LogicUnity.CrossRepo.RoadFootIndexTerm
