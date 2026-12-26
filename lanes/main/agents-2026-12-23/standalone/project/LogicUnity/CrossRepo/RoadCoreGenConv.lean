-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenConv; 403 of 465 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Data.DFinsupp.WellFounded
import LogicUnity.CrossRepo.RoadCoreGenRel

/-! (Text of the whole file in the library; not everything it names is kept here.)

# On unions of least sets reflection gives back the relations

`K` is a set of ordinals such that each finite part lies in a least set inside `K` (`Dir`), and `≤₁` reflects inside `K`. If `a ∞₁ b` holds inside `K`,
then `a ≤₁ b`; if `a ∞₂ b` holds inside `K`, then `a ≤₂ b` (`conv_one`, `conv_two`; compare Carlson 2009, 14.8 (8)). The proof is that of
`RoadWallsAddTwo.Cx.row_one`, `row_two`: otherwise a least set has a covering below itself.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore RoadWallsAddTwo

variable {S T : Rows} {K : Set O} {X Y Z W Z₀ Z₁ V : Finset O} {a b c : O} {h g f : O → O} {m : Prop}

/-- Each finite part of `K` lies in a least set inside `K`. -/
def Dir (S : Rows) (K : Set O) : Prop := ∀ F : Finset O, (F : Set O) ⊆ K → ∃ V, MinSet S 2 V ∧ F ⊆ V ∧ (V : Set O) ⊆ K

lemma closed_filter (hV : AddClosed (V : Set O)) (P : O → Prop) [DecidablePred P] (hP : ∀ x ∈ V, ∀ y ∈ V, x < y → P y → P x) :
    AddClosed ((V.filter P : Finset O) : Set O) := by
  intro x hx ex
  have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
  obtain ⟨p, hp, q, hq, l1, l2, e⟩ := hV x hx'.1 ex
  exact ⟨p, by exact_mod_cast Finset.mem_filter.2 ⟨hp, hP p hp x hx'.1 l1 hx'.2⟩, q,
    by exact_mod_cast Finset.mem_filter.2 ⟨hq, hP q hq x hx'.1 l2 hx'.2⟩, l1, l2, e⟩

lemma closed_union (hV : AddClosed (V : Set O)) (hW : AddClosed (W : Set O)) : AddClosed ((V ∪ W : Finset O) : Set O) := by
  intro x hx d
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
  · obtain ⟨a, ha, b, hb, r⟩ := hV x h d
    exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, r⟩
  · obtain ⟨a, ha, b, hb, r⟩ := hW x h d
    exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, r⟩

lemma PCov.comp (p : PCov S Z T h) (q : ACov S 2 W g) (hW : ∀ z ∈ Z, h z ∈ W) : PCov S Z T fun x => g (h x) :=
  ⟨⟨fun x hx y hy l => q.mono _ (hW x hx) _ (hW y hy) (p.1.mono x hx y hy l), fun h0 => by
      have := hW 0 h0
      rw [p.1.zero h0] at this ⊢; exact q.zero this,
    fun x hx y hy z hz e => q.add _ (hW x hx) _ (hW y hy) _ (hW z hz) (p.1.add x hx y hy z hz e),
    fun x hx i => q.ind _ (hW x hx) (p.1.ind x hx i), fun _ _ _ _ k k1 k2 => by omega⟩,
    fun x hx y hy k k1 k2 t => q.row _ (hW x hx) _ (hW y hy) k k1 k2 (p.2 x hx y hy k k1 k2 t)⟩

lemma PCov.of (q : ACov S 2 Z g) : PCov S Z S g :=
  ⟨⟨q.mono, q.zero, q.add, q.ind, fun _ _ _ _ k k1 k2 => by omega⟩, q.row⟩

/-! ### Sums on a part of a frame -/

section Part

variable {ι : Type} [LinearOrder ι] {η : ι → O} {tm : ι → List ι} {n : ℕ}

lemma hat_add_on (F : Frame V η tm) {D : ι → Prop} (hD : ∀ i, D i → Ind (η i)) {g : ι → O} (hg : Ab D g) {i j l : ι}
    (hi : ∀ s ∈ tm i, D s) (hj : ∀ s ∈ tm j, D s) (hl : ∀ s ∈ tm l, D s) (e : η i + η j = η l) :
    hat tm g i + hat tm g j = hat tm g l := by
  have hd : ∀ s ∈ tm i ++ tm j, D s := fun s hs => (List.mem_append.1 hs).elim (hi s) (hj s)
  obtain ⟨M, h1, h2, h3⟩ := norm _ _ hd
  have e1 : ∀ g : ι → O, hat tm g i + hat tm g j = ((tm i ++ tm j).map g).sum := fun g => by simp [hat]
  have e2 : (M.map η).sum = ((tm l).map η).sum := by
    rw [← h3 η (F.ab.mono hD), ← e1 η, F.sum l, ← e, ← F.sum i, ← F.sum j]; rfl
  rw [e1, h3 g hg]
  rcases tri D M (tm l) h1 (F.srt l) (fun s hs => hd s (h2 s hs)) hl with e | e | e
  · rw [e]; rfl
  · exact absurd e2 (e η (F.ab.mono hD)).ne
  · exact absurd e2 (e η (F.ab.mono hD)).ne'

lemma ab_on (F : Frame V η tm) (c : ACov S n Z f) : Ab (fun i => η i ∈ Z ∧ Ind (η i)) fun i => f (η i) := fun i hi =>
  ⟨pos_iff_ne_zero.2 (c.ind _ hi.1 hi.2).1, fun j hj ij => (c.ind _ hj.1 hj.2).absorb (c.mono _ hi.1 _ hj.1 (F.inc ij))⟩

/-- A covering of a closed part that contains the points below its points is the extension of its values. -/
lemma cov_eq_on (F : Frame V η tm) (hZ : ∀ i j, i ≤ j → η j ∈ Z → η i ∈ Z) (hV : Z ⊆ V) (hc : AddClosed (Z : Set O)) (c : ACov S n Z f) :
    ∀ i, η i ∈ Z → f (η i) = hat tm (fun i => f (η i)) i := by
  suffices ∀ x, ∀ i, η i = x → η i ∈ Z → f (η i) = hat tm (fun i => f (η i)) i from fun i => this _ i rfl
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rintro i rfl hi'
    by_cases h0 : η i = 0
    · have : tm i = [] := by
        by_contra ne
        have := F.ab.pos (F.ind i) ne
        rw [F.sum, h0] at this; exact this.false
      rw [h0, c.zero (h0 ▸ hi'), hat, this]; simp
    by_cases hi : Ind (η i)
    · rw [F.hat_ind hi]
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hc _ hi' (split h0 hi)
    obtain ⟨j, rfl⟩ := (F.rng a).1 (hV ha)
    obtain ⟨l, rfl⟩ := (F.rng b).1 (hV hb)
    have q : ∀ t, η t ∈ Z → ∀ s ∈ tm t, η s ∈ Z ∧ Ind (η s) := fun t ht s hs => ⟨hZ s t (F.tm_le hs) ht, F.ind t s hs⟩
    rw [← hat_add_on F (fun _ h => h.2) (ab_on F c) (q j ha) (q l hb) (q i hi') e, ← ih _ l1 j rfl ha, ← ih _ l2 l rfl hb]
    exact (c.add _ ha _ hb _ hi' e).symm

end Part

/-! ### First lemmas on reflection -/

lemma Rl.weak (q : Rl m S K a b) : Rl False S K a b := fun X Y hX hY hc => by
  obtain ⟨h, h1, h2, h3⟩ := q X Y hX hY hc
  exact ⟨h, h1, h2, fun y hy => ⟨(h3 y hy).1, (h3 y hy).2.1, (h3 y hy).2.2.1, False.elim⟩⟩

lemma Rl.le (q : Rl m S K a b) (cb : c ≤ b) (tr : m → ∀ y, S 1 y c → S 1 y b) : Rl m S K a c := fun X Y hX hY hc => by
  obtain ⟨h, h1, h2, h3⟩ := q X Y hX (fun y hy => ⟨(hY y hy).1, (hY y hy).2.1, (hY y hy).2.2.trans_le cb⟩) hc
  exact ⟨h, h1, h2, fun y hy => ⟨(h3 y hy).1, (h3 y hy).2.1, (h3 y hy).2.2.1, fun hm s => (h3 y hy).2.2.2 hm (tr hm y s)⟩⟩

/-- The source is indecomposable. -/
lemma Rl.ind (q : Rl m S K a b) (ab : a < b) (hV : AddClosed (V : Set O)) (VK : (V : Set O) ⊆ K) (aV : a ∈ V) : Ind a := by
  have e : V.filter (· < a) ∪ {a} = V.filter (· ≤ a) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      exacts [⟨h1, h2.le⟩, ⟨aV, le_rfl⟩]
    · rintro ⟨h1, h2⟩
      exact h2.lt_or_eq.imp (fun l => ⟨h1, l⟩) id
  obtain ⟨h, c, h1, h2⟩ := q (V.filter (· < a)) {a} (fun x hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
    (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨VK aV, le_rfl, ab⟩)
    (by rw [e]; exact closed_filter hV _ fun x _ y _ l l' => l.le.trans l')
  have ha := (h2 a (by simp)).2.2.1
  by_contra no
  by_cases a0 : a = 0
  · rw [a0] at ha; exact not_lt_zero ha
  obtain ⟨p, hp, r, hr, l1, l2, s⟩ := hV a aV (split a0 no)
  have mp : p ∈ V.filter (· < a) := Finset.mem_filter.2 ⟨hp, l1⟩
  have mr : r ∈ V.filter (· < a) := Finset.mem_filter.2 ⟨hr, l2⟩
  have := c.add p (Finset.mem_union_left _ mp) r (Finset.mem_union_left _ mr) a (Finset.mem_union_right _ (by simp)) s
  rw [h1 p mp, h1 r mr, s] at this
  exact ha.ne' this

/-- Copies of `Y`, over a larger part. -/
lemma Rl.over (d : Dir S K) (q : Rl m S K a b) {δ : O} (hδ : δ ∈ K) (δa : δ < a) (hX : ∀ x ∈ X, x ∈ K ∧ x < a)
    (hY : ∀ y ∈ Y, y ∈ K ∧ a ≤ y ∧ y < b) (hc : AddClosed ((X ∪ Y : Finset O) : Set O)) : ∃ h : O → O, ACov S 2 (X ∪ Y) h ∧ (∀ x ∈ X, h x = x) ∧
    ∀ y ∈ Y, h y ∈ K ∧ δ < h y ∧ (∀ x ∈ X, x < h y) ∧ h y < a ∧ (m → S 1 y b → S 1 (h y) a) := by
  obtain ⟨V, hV, FV, VK⟩ := d {δ} (by simpa using hδ)
  have e : (V.filter (· < a) ∪ X) ∪ Y = V.filter (· < a) ∪ (X ∪ Y) := Finset.union_assoc _ _ _
  obtain ⟨h, c, h1, h2⟩ := q (V.filter (· < a) ∪ X) Y (fun x hx => (Finset.mem_union.1 hx).elim
      (fun hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩) (hX x)) hY
    (by rw [e]; exact closed_union (closed_filter hV.1 _ fun x _ y _ l l' => l.trans l') hc)
  rw [e] at c
  exact ⟨h, cov_sub c Finset.subset_union_right, fun x hx => h1 x (Finset.mem_union_right _ hx), fun y hy => ⟨(h2 y hy).1,
    (h2 y hy).2.1 δ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨FV (by simp), δa⟩)),
    fun x hx => (h2 y hy).2.1 x (Finset.mem_union_right _ hx), (h2 y hy).2.2⟩⟩

/-- Clause 2 goes down to `c ≤₁ b`. -/
lemma Ul.le (d : Dir S K) (q : Ul S K a b) (cK : c ∈ K) (ac : a < c) (cb : c < b) (r : Rl False S K c b) : Ul S K a c := by
  intro Z₀ Z₁ T e hc hT he low δ hδ δc
  obtain ⟨h, h1, h2, h3⟩ := q Z₀ Z₁ T e hc hT he low δ hδ (δc.trans cb)
  obtain ⟨V, hV, FV, VK⟩ := d ((Z₀ ∪ Z₁).image h ∪ {δ}) (by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with q | q
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 q
      rcases Finset.mem_union.1 hz with q | q
      · rw [h2 z q]; exact (he z q).1
      · exact (h3 z q).1
    · rw [Finset.mem_singleton.1 q]; exact hδ)
  have un : V.filter (· < c) ∪ V.filter (fun x => c ≤ x ∧ x < b) = V.filter (· < b) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -, h2⟩)
      exacts [⟨h1, h2.trans cb⟩, ⟨h1, h2⟩]
    · rintro ⟨h1, h2⟩
      exact (lt_or_ge x c).imp (fun l => ⟨h1, l⟩) fun l => ⟨h1, l, h2⟩
  obtain ⟨g, g1, g2, g3⟩ := r (V.filter (· < c)) (V.filter fun x => c ≤ x ∧ x < b)
    (fun x hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩) (fun x hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
    (by rw [un]; exact closed_filter hV.1 _ fun x _ y _ l l' => l.trans l')
  rw [un] at g1
  have hh : ∀ z ∈ Z₀ ∪ Z₁, h z ∈ V := fun z hz => FV (Finset.mem_union_left _ (Finset.mem_image_of_mem h hz))
  have δV : δ ∈ V.filter (· < c) := Finset.mem_filter.2 ⟨FV (by simp), δc⟩
  refine ⟨fun x => g (h x), h1.comp g1 fun z hz => Finset.mem_filter.2 ⟨hh z hz, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · rcases Finset.mem_union.1 hz with q | q
    · rw [h2 z q]; exact ((he z q).2.trans ac).trans cb
    · exact (h3 z q).2.2
  · show g (h z) = e z
    rw [g2 _ (Finset.mem_filter.2 ⟨hh z (Finset.mem_union_left _ hz), by rw [h2 z hz]; exact (he z hz).2.trans ac⟩), h2 z hz]
  · show g (h z) ∈ K ∧ δ < g (h z) ∧ g (h z) < c
    have hz' := hh z (Finset.mem_union_right _ hz)
    rcases lt_or_ge (h z) c with l | l
    · rw [g2 _ (Finset.mem_filter.2 ⟨hz', l⟩)]; exact ⟨(h3 z hz).1, (h3 z hz).2.1, l⟩
    · have := g3 _ (Finset.mem_filter.2 ⟨hz', l, (h3 z hz).2.2⟩)
      exact ⟨this.1, this.2.1 δ δV, this.2.2.1⟩

/-- The target of clause 2 is indecomposable. -/
lemma Ul.ind (d : Dir S K) (q : Ul S K a b) (r : Rl m S K a b) (ab : a < b) (hV : AddClosed (V : Set O)) (VK : (V : Set O) ⊆ K)
    (aV : a ∈ V) (bV : b ∈ V) : Ind b := by
  have ha := r.ind ab hV VK aV
  have c1 : AddClosed ((∅ ∪ {1} : Finset O) : Set O) := by
    intro x hx ex
    rw [show x = 1 by simpa using hx] at ex
    obtain ⟨p, s, l1, l2, e⟩ := ex
    rw [Order.lt_one_iff.1 l1, Order.lt_one_iff.1 l2] at e; simp at e
  have low : Cf S K ∅ {1} (fun _ _ _ => False) id a := by
    intro δ hδ δa
    have ca : AddClosed ((∅ ∪ {a} : Finset O) : Set O) := by
      intro x hx ex
      rw [show x = a by simpa using hx] at ex
      obtain ⟨p, s, l1, l2, e⟩ := ex
      exact absurd e (Ind.not_split ha l1 l2)
    obtain ⟨h, c, -, h2⟩ := r.over d hδ δa (X := ∅) (Y := {a}) (by simp)
      (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨VK aV, le_rfl, ab⟩) ca
    have h2 := h2 a (by simp)
    have one : ∀ x ∈ (∅ ∪ {1} : Finset O), x = 1 := fun x hx => by simpa using hx
    refine ⟨fun _ => h a, ⟨⟨?_, ?_, ?_, fun x hx _ => c.ind a (by simp) ha, fun _ _ _ _ k k1 k2 => by omega⟩, fun _ _ _ _ _ _ _ t => t.elim⟩,
      by simp, fun z _ => ⟨h2.1, h2.2.1, h2.2.2.2.1⟩⟩
    · intro x hx y hy l; rw [one x hx, one y hy] at l; exact l.false.elim
    · intro h0; exact absurd (one 0 h0) (by simp)
    · intro x hx y hy z hz e
      rw [one x hx, one y hy, one z hz] at e
      exact absurd (add_left_cancel (e.trans (add_zero 1).symm)) one_ne_zero
  by_contra no
  obtain ⟨p, hp, s, hs, l1, l2, e⟩ := hV b bV (split (zero_le.trans_lt ab).ne' no)
  obtain ⟨h, c, -, h2⟩ := q ∅ {1} _ id c1 (by simp) (by simp) low (max p s) (by rcases max_choice p s with h | h <;> rw [h]; exacts [VK hp, VK hs]) (max_lt l1 l2)
  obtain ⟨-, h3, h4⟩ := h2 1 (by simp)
  have i1 : Ind (h 1) := c.1.ind 1 (by simp) ⟨one_ne_zero, by
    have := isPrincipal_add_one; exact this⟩
  have := i1.2 ((le_max_left _ _).trans_lt h3) ((le_max_right _ _).trans_lt h3)
  have t : p + s < h 1 := this
  rw [e] at t; exact t.not_gt h4

/-! ### The converses -/

section Conv

variable {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {tm : ι → List ι}

/-- The places of a covering of the points below `b`. -/
lemma gd_of (hS : presents (· ≤ 2) true S) (F : Frame V η tm) {b : ι} {β : O} (c : ACov S 2 (V.filter (· < η b)) h)
    (lt : ∀ i < b, h (η i) < β) {g : ι → O} (e : ∀ i < b, g i = h (η i)) : Gd S 2 η tm (· < b) (· < b) (· < b) β g := by
  have mem : ∀ i, η i ∈ V.filter (· < η b) ↔ i < b := fun i => by simp [F.mem i, F.inc.lt_iff_lt]
  have hh : ∀ x < b, hat tm g x = h (η x) := fun x hx => by
    rw [cov_eq_on F (fun i j ij hj => (mem i).2 (ij.trans_lt ((mem j).1 hj))) (Finset.filter_subset _ _)
      (closed_filter F.cl _ fun x _ y _ l l' => l.trans l') c x ((mem x).2 hx)]
    unfold hat; congr 1
    exact List.map_congr_left fun t ht => e t ((F.tm_le ht).trans_lt hx)
  refine ⟨((ab_on F c).mono fun i hi => ⟨(mem i).2 hi.1, hi.2⟩).congr fun i hi => (e i hi.1).symm, fun x hx => ?_⟩
  rw [hh x hx]
  refine ⟨lt x hx, fun i hi k r => ?_⟩
  rw [e i hi.1]
  exact c.row _ ((mem i).2 hi.1) _ ((mem x).2 hx) _ (by omega) (by omega) r

lemma filter_union {a b : O} (ab : a ≤ b) (V : Finset O) : V.filter (· < a) ∪ V.filter (fun x => a ≤ x ∧ x < b) = V.filter (· < b) := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -, h2⟩)
    exacts [⟨h1, h2.trans_le ab⟩, ⟨h1, h2⟩]
  · rintro ⟨h1, h2⟩
    exact (lt_or_ge x a).imp (fun l => ⟨h1, l⟩) fun l => ⟨h1, l, h2⟩

/-- The copy of all points below `b`. -/
lemma places (q : Rl m S K a b) (ab : a ≤ b) (hV : AddClosed (V : Set O)) (VK : (V : Set O) ⊆ K) : ∃ h, ACov S 2 (V.filter (· < b)) h ∧
    (∀ x ∈ V, x < a → h x = x) ∧ ∀ y ∈ V, a ≤ y → y < b → h y < a ∧ (m → S 1 y b → S 1 (h y) a) := by
  obtain ⟨h, c, h1, h2⟩ := q (V.filter (· < a)) (V.filter fun x => a ≤ x ∧ x < b)
    (fun x hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩) (fun x hx => ⟨VK (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
    (by rw [filter_union ab]; exact closed_filter hV _ fun x _ y _ l l' => l.trans l')
  rw [filter_union ab] at c
  exact ⟨h, c, fun x hx l => h1 x (Finset.mem_filter.2 ⟨hx, l⟩), fun y hy l1 l2 => (h2 y (Finset.mem_filter.2 ⟨hy, l1, l2⟩)).2.2⟩

theorem conv_one_frame (hS : presents (· ≤ 2) true S) (hV : MinSet S 2 V) (VK : (V : Set O) ⊆ K) (F : Frame V η tm) {a b : ι} (ab : a < b)
    (q : Rl False S K (η a) (η b)) : S 1 (η a) (η b) := by
  have s : Cx S 2 V id η tm := ⟨F, hS, le_rfl, hV.2⟩
  by_contra no
  obtain ⟨b, ⟨ab, q, no⟩, first⟩ := exmin (p := fun b => a < b ∧ Rl False S K (η a) (η b) ∧ ¬ S 1 (η a) (η b)) ⟨b, ab, q, no⟩
  have ha : Ind (η a) := q.ind (F.inc ab) hV.1 VK (F.mem a)
  have early : ∀ i, a ≤ i → i < b → S 1 (η a) (η i) := fun i ai ib => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ le_rfl one_le_two
    · by_contra h
      exact first i ib ⟨ai, q.le (F.inc ib).le False.elim, h⟩
  obtain ⟨h, c, h1, h2⟩ := places q (F.inc ab).le hV.1 VK
  let w : ι → O := fun i => if a ≤ i ∧ i < b then h (η i) else 0
  have a0 : 0 < η a := pos_iff_ne_zero.2 ha.1
  have hw : ∀ i, w i < η a := fun i => by
    dsimp only [w]; split
    · rename_i q; exact (h2 _ (F.mem i) (F.inc.monotone q.1) (F.inc q.2)).1
    · exact a0
  have lt : ∀ i < b, h (η i) < η a := fun i ib => by
    rcases lt_or_ge i a with l | l
    · rw [h1 _ (F.mem i) (F.inc l)]; exact F.inc l
    · exact (h2 _ (F.mem i) (F.inc.monotone l) (F.inc ib)).1
  refine s.absurd_down ab ha (lk := fun _ => False) hw (gd_of hS F c lt fun i ib => ?_) fun i x ai ib bx _ k k1 kn r' => (no ?_).elim
  · by_cases l : i < a
    · simp only [jn, old, l, if_true]; exact (h1 _ (F.mem i) (F.inc l)).symm
    · simp only [jn, l, if_false, w, not_lt.1 l, ib, and_self, if_true]
  · exact s.tr one_le_two (early i ai ib) (s.bet ib.le bx (s.dn le_rfl k1 kn r'))

theorem conv_two_frame (hS : presents (· ≤ 2) true S) (d : Dir S K) (r1 : ∀ a ∈ K, ∀ b ∈ K, a < b → S 1 a b → Rl False S K a b)
    (hV : MinSet S 2 V) (VK : (V : Set O) ⊆ K) (F : Frame V η tm) {a b : ι} (ab : a < b)
    (q : Rl True S K (η a) (η b)) (u : Ul S K (η a) (η b)) : S 2 (η a) (η b) := by
  have s : Cx S 2 V id η tm := ⟨F, hS, le_rfl, hV.2⟩
  have mK : ∀ i, η i ∈ K := fun i => VK (F.mem i)
  by_contra no
  obtain ⟨b, ⟨ab, q, u, no⟩, first⟩ := exmin (p := fun b => a < b ∧ Rl True S K (η a) (η b) ∧ Ul S K (η a) (η b) ∧ ¬ S 2 (η a) (η b)) ⟨b, ab, q, u, no⟩
  have ha : Ind (η a) := q.ind (F.inc ab) hV.1 VK (F.mem a)
  have hb : Ind (η b) := u.ind d q (F.inc ab) hV.1 VK (F.mem a) (F.mem b)
  have rab : S 1 (η a) (η b) := conv_one_frame hS hV VK F ab q.weak
  have early : ∀ i, a ≤ i → i < b → S 1 (η i) (η b) → S 2 (η a) (η i) := fun i ai ib ri => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ one_le_two le_rfl
    · by_contra h
      exact first i ib ⟨ai, q.le (F.inc ib).le fun _ y sy => s.tr one_le_two sy ri,
        u.le d (mK i) (F.inc ai) (F.inc ib) (r1 _ (mK i) _ (mK b) (F.inc ib) ri), h⟩
  have inc : ∀ i x, a ≤ i → i < b → S 1 (η b) (η x) → ¬ S 2 (η i) (η x) := fun i x ai ib bx ix => by
    have i2 : S 2 (η i) (η b) := s.resp le_rfl le_rfl ib.le ix bx
    exact no (s.tr le_rfl (early i ai ib (s.dn le_rfl one_le_two le_rfl i2)) i2)
  by_cases cr : ∃ i j, a ≤ i ∧ i < b ∧ b ≤ j ∧ S 2 (η i) (η j)
  · obtain ⟨i, j, ai, ib, bj, ij⟩ := cr
    have stop : ¬ S 1 (η b) (η j) := fun t => inc i j ai ib t ij
    have aj : S 1 (η a) (η j) := s.tr one_le_two (s.bet ai ib.le rab) (s.dn le_rfl one_le_two le_rfl ij)
    have ltj : ∀ x, S 1 (η b) (η x) → x < j := fun x hx => lt_of_not_ge fun h => stop (s.bet bj h hx)
    have bK : ∀ x, S 1 (η b) (η x) → b ≤ x := fun x hx => s.le' one_le_two hx
    have hZ : ∀ i j, i ≤ j → (j < b ∨ S 1 (η b) (η j)) → (i < b ∨ S 1 (η b) (η i)) := fun i j h hj => by
      by_cases h' : i < b
      · exact .inl h'
      · exact .inr (s.bet (not_lt.1 h') h (hj.resolve_left ((not_lt.1 h').trans h).not_gt))
    let P : O → Prop := fun x => x < η b ∨ S 1 (η b) x
    let Z₀ : Finset O := V.filter (· < η a)
    let Z₁ : Finset O := V.filter fun x => η a ≤ x ∧ P x
    have eZ : Z₀ ∪ Z₁ = V.filter P := by
      ext x; simp only [Z₀, Z₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, -, h2⟩)
        exacts [⟨h1, .inl (h2.trans (F.inc ab))⟩, ⟨h1, h2⟩]
      · rintro ⟨h1, h2⟩
        exact (lt_or_ge x (η a)).imp (fun l => ⟨h1, l⟩) fun l => ⟨h1, l, h2⟩
    have mem : ∀ i, η i ∈ Z₀ ∪ Z₁ ↔ (i < b ∨ S 1 (η b) (η i)) := fun i => by
      rw [eZ]; simp only [P, Finset.mem_filter, F.mem i, F.inc.lt_iff_lt, true_and]
    have cZ : AddClosed ((Z₀ ∪ Z₁ : Finset O) : Set O) := by
      rw [eZ]; refine closed_filter hV.1 _ fun x hx y hy l py => ?_
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      obtain ⟨j, rfl⟩ := (F.rng y).1 hy
      have := hZ i j (F.inc.lt_iff_lt.1 l).le (by simpa only [P, F.inc.lt_iff_lt] using py)
      simpa only [P, F.inc.lt_iff_lt] using this
    have h0 : ∀ z ∈ Z₀, z ∈ K ∧ z < η a := fun z hz => ⟨VK (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
    let T : Rows := fun k x y => S k x y ∧ ¬ (k = 1 ∧ x ∈ Z₀ ∧ y ∈ Z₁)
    have low : Cf S K Z₀ Z₁ T id (η a) := by
      intro δ hδ δa
      obtain ⟨h, c, e1, e2⟩ := (r1 _ (mK a) _ (mK j) (F.inc (ab.trans_le bj)) aj).over d hδ δa h0 (Y := Z₁) (fun y hy => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hy
        refine ⟨VK h1, h2, ?_⟩
        obtain ⟨i, rfl⟩ := (F.rng y).1 h1
        rcases h3 with h3 | h3
        · exact h3.trans_le (F.inc.monotone bj)
        · exact F.inc (ltj i h3)) cZ
      exact ⟨h, ⟨(PCov.of c).1, fun x hx y hy k k1 k2 t => c.row x hx y hy k k1 k2 t.1⟩, e1, fun z hz => ⟨(e2 z hz).1, (e2 z hz).2.1, (e2 z hz).2.2.2.1⟩⟩
    -- the last point below `b`
    have ne : (V.filter (· < η b)).Nonempty := ⟨η a, Finset.mem_filter.2 ⟨F.mem a, F.inc ab⟩⟩
    obtain ⟨δ, hδ, mx⟩ := Finset.exists_max_image _ (fun x : O => x) ne
    obtain ⟨hδ, δb⟩ := Finset.mem_filter.1 hδ
    obtain ⟨h, ⟨c1, c2⟩, e1, e2⟩ := u Z₀ Z₁ T id cZ (fun x hx y hy t => t.2 ⟨rfl, hx, hy⟩) h0 low δ (VK hδ) δb
    have δl : ∀ i, i < b → η i ≤ δ := fun i ib => mx _ (Finset.mem_filter.2 ⟨F.mem i, F.inc ib⟩)
    have up : ∀ i, a ≤ i → (i < b ∨ S 1 (η b) (η i)) → δ < h (η i) ∧ h (η i) < η b := fun i ai hi =>
      (e2 _ (Finset.mem_filter.2 ⟨F.mem i, F.inc.monotone ai, by simpa only [P, F.inc.lt_iff_lt] using hi⟩)).2
    have lo : ∀ i, i < a → h (η i) = η i := fun i ia => e1 _ (Finset.mem_filter.2 ⟨F.mem i, F.inc ia⟩)
    let G : ι → O := fun i => if i < b then η i else h (η i)
    have G1 : ∀ i, i < b → G i = η i := fun i h => if_pos h
    have G2 : ∀ i, ¬ i < b → G i = h (η i) := fun i h => if_neg h
    have Gh : ∀ i, (i < b ∨ S 1 (η b) (η i)) → G i ≤ h (η i) := fun i hi => by
      by_cases ib : i < b
      · rw [G1 i ib]
        rcases lt_or_ge i a with l | l
        · rw [lo i l]
        · exact (δl i ib).trans (up i l hi).1.le
      · rw [G2 i ib]
    have Kb : S 1 (η b) (η b) := s.refl' _ le_rfl one_le_two
    have hG : Ab (fun i => (i < b ∨ S 1 (η b) (η i)) ∧ Ind (η i)) G := by
      rintro i ⟨zi, hi⟩
      by_cases ib : i < b
      · rw [G1 i ib]
        refine ⟨pos_iff_ne_zero.2 hi.1, fun x ⟨zx, hx⟩ ix => ?_⟩
        by_cases xb : x < b
        · rw [G1 x xb]; exact hx.absorb (F.inc ix)
        · rw [G2 x xb]; exact (c1.ind _ ((mem x).2 zx) hx).absorb ((δl i ib).trans_lt (up x (ab.le.trans (not_lt.1 xb)) zx).1)
      · rw [G2 i ib]
        refine ⟨pos_iff_ne_zero.2 (c1.ind _ ((mem i).2 zi) hi).1, fun x ⟨zx, hx⟩ ix => ?_⟩
        rw [G2 x fun xb => ib (ix.trans xb)]
        exact (c1.ind _ ((mem x).2 zx) hx).absorb (c1.mono _ ((mem i).2 zi) _ ((mem x).2 zx) (F.inc ix))
    have hx' : ∀ x, (x < b ∨ S 1 (η b) (η x)) → h (η x) = hat tm (fun i => h (η i)) x := fun x zx =>
      cov_eq_on F (fun i j ij hj => (mem i).2 (hZ i j ij ((mem j).1 hj))) (by rw [eZ]; exact Finset.filter_subset _ _) cZ c1 x ((mem x).2 zx)
    refine s.lower hZ hG (fun i zi _ => ?_) (c := b) (.inr Kb) hb (by rw [G2 b (lt_irrefl b)]; exact (up b ab.le (.inr Kb)).2) ?_ ?_
    · by_cases l : i < b
      · exact (G1 i l).le
      · rw [G2 i l]; exact (up i (ab.le.trans (not_lt.1 l)) zi).2.le.trans (F.inc.monotone (not_lt.1 l))
    · intro i x zx hi ix k k1 kn r' alt
      by_cases xb : x < b
      · have : hat tm G x = η x := by
          rw [← F.sum x]; unfold hat; congr 1
          exact List.map_congr_left fun t ht => G1 t ((F.tm_le ht).trans_lt xb)
        rw [this, G1 i (ix.trans xb)]; exact r'
      have kx := zx.resolve_left xb
      have zi := hZ i x ix.le zx
      have Gi : G i = h (η i) := by
        by_cases ia : i < a
        · rw [G1 i (ia.trans ab), lo i ia]
        by_cases ib : i < b
        · rcases alt with k2 | l
          · exact (inc i x (not_lt.1 ia) ib kx (s.dn one_le_two k2 kn r')).elim
          · rw [G1 i ib] at l; exact l.false.elim
        · exact G2 i ib
      have r2 : S k (h (η i)) (h (η x)) := by
        by_cases q : k = 1 ∧ η i ∈ Z₀ ∧ η x ∈ Z₁
        · obtain ⟨rfl, q, -⟩ := q
          have ia := F.inc.lt_iff_lt.1 (h0 _ q).2
          have l := c1.mono _ ((mem i).2 zi) _ ((mem x).2 zx) (F.inc ix)
          rw [lo i ia] at l ⊢
          exact s.betO l.le ((up x (ab.le.trans (bK x kx)) zx).2.le.trans (F.inc.monotone (bK x kx))) r'
        · exact c2 _ ((mem i).2 zi) _ ((mem x).2 zx) k k1 kn ⟨r', q⟩
      rw [← Gi] at r2
      rcases k1.lt_or_eq with k2 | rfl
      · have hx := s.trg k2 kn r' (F.inc ix)
        rw [F.hat_ind hx, G2 x xb]; exact r2
      · refine s.betO (s.hat_lt hG ⟨zi, hi⟩ (fun t ht => hZ t x (F.tm_le ht) zx) ix).le ?_ r2
        rw [hx' x zx]; exact hat_le_hat fun t ht => Gh t (hZ t x (F.tm_le ht) zx)
    · intro i x zi zx _ _ l k k1 kn r'
      have ib : ¬ i < b := fun h => by rw [G1 i h] at l; exact l.false
      exact (zx (.inr (s.tr one_le_two (zi.resolve_left ib) (s.dn le_rfl k1 kn r')))).elim
  · push Not at cr
    obtain ⟨h, c, h1, h2⟩ := places q (F.inc ab).le hV.1 VK
    let w : ι → O := fun i => if a ≤ i ∧ i < b then h (η i) else 0
    have a0 : 0 < η a := pos_iff_ne_zero.2 ha.1
    have hw : ∀ i, w i < η a := fun i => by
      dsimp only [w]; split
      · rename_i q; exact (h2 _ (F.mem i) (F.inc.monotone q.1) (F.inc q.2)).1
      · exact a0
    have lt : ∀ i < b, h (η i) < η a := fun i ib => by
      rcases lt_or_ge i a with l | l
      · rw [h1 _ (F.mem i) (F.inc l)]; exact F.inc l
      · exact (h2 _ (F.mem i) (F.inc.monotone l) (F.inc ib)).1
    refine s.absurd_down ab ha (lk := fun _ => False) hw (gd_of hS F c lt fun i ib => ?_) fun i x ai ib bx _ k k1 kn r' => ?_
    · by_cases l : i < a
      · simp only [jn, old, l, if_true]; exact (h1 _ (F.mem i) (F.inc l)).symm
      · simp only [jn, l, if_false, w, not_lt.1 l, ib, and_self, if_true]
    · have k0 : k = 1 := by
        by_contra h
        exact cr i x ai ib bx (s.dn one_le_two (by omega) kn r')
      subst k0
      have r2 := s.bet ib.le bx r'
      refine ⟨rfl, s.tr one_le_two (y := η a) ?_ (s.tr one_le_two (s.bet ai ib.le rab) r')⟩
      have := (h2 _ (F.mem i) (F.inc.monotone ai) (F.inc ib)).2 trivial r2
      simpa only [w, ai, ib, and_self, if_true] using this

end Conv

variable (hS : presents (· ≤ 2) true S) (d : Dir S K) (r1 : ∀ a ∈ K, ∀ b ∈ K, a < b → S 1 a b → Rl False S K a b)

include hS d

theorem conv_one (ha : a ∈ K) (hb : b ∈ K) (ab : a < b) (q : Rl False S K a b) : S 1 a b := by
  obtain ⟨V, hV, FV, VK⟩ := d {a, b} (by intro x hx; rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl <;> assumption)
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  obtain ⟨i, rfl⟩ := (F.rng a).1 (FV (by simp))
  obtain ⟨j, rfl⟩ := (F.rng b).1 (FV (by simp))
  exact conv_one_frame hS hV VK F (F.inc.lt_iff_lt.1 ab) q

include r1 in
theorem conv_two (ha : a ∈ K) (hb : b ∈ K) (ab : a < b) (q : Rl True S K a b) (u : Ul S K a b) : S 2 a b := by
  obtain ⟨V, hV, FV, VK⟩ := d {a, b} (by intro x hx; rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl <;> assumption)
  obtain ⟨η, tm, F⟩ := exists_fin_frame hV.1
  obtain ⟨i, rfl⟩ := (F.rng a).1 (FV (by simp))
  obtain ⟨j, rfl⟩ := (F.rng b).1 (FV (by simp))
  exact conv_two_frame hS d r1 hV VK F (F.inc.lt_iff_lt.1 ab) q u

/-- A union of least sets in which the relations reflect has exactly the relations given by reflection. -/
theorem gen_of (cl : Cl K) (r1 : ∀ a ∈ K, ∀ b ∈ K, a < b → S 1 a b → Rl False S K a b)
    (r2 : ∀ a ∈ K, ∀ b ∈ K, a < b → S 2 a b → Rl True S K a b ∧ Ul S K a b) : Gen S K :=
  ⟨cl, fun a ha b hb ab => ⟨r1 a ha b hb ab, conv_one hS d ha hb ab⟩,
    fun a ha b hb ab => ⟨r2 a ha b hb ab, fun h => conv_two hS d r1 ha hb ab h.1 h.2⟩⟩

end LogicUnity.CrossRepo.RoadCoreGen
