import LogicUnity.CrossRepo.RoadWallsAddThree
import Mathlib.Data.DFinsupp.WellFounded

/-!
# With addition, too, minimal coverings are unique (orders 2 and 3)

`lexMin_le`: `U` finite and closed under summands, `n = 2` or `3` rows. The covering of `U` that is least in the lexicographic order lies
pointwise below all others. The proof is the one of `RoadWalls3Unique`, for the indecomposable points; the sums follow.

What addition changes:
* A point that moves occurs as a term of later sums, which then move down. A relation to a sum has row one, and is kept by betweenness.
* Copies need not be indecomposable; at the end each place is replaced by the first term of its normal form (`tidy`).
* In the repair, the points `s` with `r ≤₁ s` get copies cofinal below `g r`. A sum among them may have terms `t < r`, and these have places of
  their own. So the statement that goes from `g z` to `g r` speaks of all places `u` of these terms (`RoadWallsAddTwo.Cx.Slide`). It is used once,
  with the highest places; if the terms move down later, betweenness is enough.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddUnique

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddTwo
open PatMat.Add (lead lead_pos lead_le lead_principal lead_of_principal lt_lead principal_of_row target_principal)

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {R : Rows} {n : ℕ} {U : Finset O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {tm : ι → List ι}

/-- The places `e` of the points of `U` keep order, sums and indecomposable points, and the rows to the points in `E`. -/
structure Cve (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (E : ι → Prop) (e : ι → O) : Prop where
  mono : StrictMono e
  ind : ∀ i, Ind (η i) → Ind (e i)
  sum : ∀ i, hat tm e i = e i
  rowE : ∀ i j k, E j → 1 ≤ k → k ≤ n → R k (η i) (η j) → R k (e i) (e j)

/-- The places `e` of the points of `U` form a covering. -/
abbrev Cv (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (e : ι → O) : Prop := Cve R n η tm (fun _ => True) e

lemma Cve.row {e : ι → O} (c : Cv R n η tm e) (i j : ι) (k : ℕ) (k1 : 1 ≤ k) (kn : k ≤ n) (r : R k (η i) (η j)) : R k (e i) (e j) :=
  c.rowE i j k trivial k1 kn r

/-- `c` is the last point with `z ≤ₖ c`. -/
def Top (R : Rows) (η : ι → O) (k : ℕ) (z c : ι) : Prop := R k (η z) (η c) ∧ ∀ i, R k (η z) (η i) → i ≤ c

/-- The common hypotheses. -/
structure Fr (R : Rows) (n : ℕ) (U : Finset O) (η : ι → O) (tm : ι → List ι) : Prop where
  F : Frame U η tm
  pres : presents (· ≤ n) true R
  two : 2 ≤ n
  three : n ≤ 3

namespace Fr
variable (s : Fr R n U η tm)
include s

lemma one : 1 ≤ n := one_le_two.trans s.two

lemma rf (x : O) {k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : R k x x := RnHardWall.rows_refl_of_allowed s.pres h1 hn x

lemma dn {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) {x y : O} (h : R l x y) : R k x y :=
  presented_row_down s.pres (hkl.trans hl) hl hkl h

lemma tr {k : ℕ} (hk : k ≤ n) {x y z : O} (h1 : R k x y) (h2 : R k y z) : R k x z := presented_row_trans s.pres hk h1 h2

lemma bet {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y := rowOne_between s.pres s.one h1 h2 h

lemma resp {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : O} (h1 : x ≤ y) (h : R (k + 1) x z) (h2 : R k y z) :
    R (k + 1) x y := R3FirstLaws.row_succ_respects s.pres hk (show k ≤ n by omega) hk3 h1 h h2

lemma le' {k : ℕ} (hk : k ≤ n) {x y : ι} (h : R k (η x) (η y)) : x ≤ y := s.F.inc.le_iff_le.1 (presented_row_le s.pres hk h)

lemma src {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind x :=
  principal_of_row s.pres s.one (s.dn h1 hk h) l

lemma trg {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind y :=
  ⟨(zero_le.trans_lt l).ne', target_principal s.pres s.one h2 hk h l⟩

lemma lim {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Order.IsSuccLimit x :=
  strict_row_source_isLimit s.pres h1 hk l h

lemma exists_top {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (z : ι) : ∃ c, Top R η k z c := by
  have ne : (Finset.univ.filter fun i : ι => R k (η z) (η i)).Nonempty := ⟨z, by simpa using s.rf _ k1 kn⟩
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  exact ⟨c, by simpa using hc, fun i hi => hm i (by simpa using hi)⟩

omit s in
lemma tm_nil (F : Frame U η tm) {i : ι} (h0 : η i = 0) : tm i = [] := by
  by_contra ne
  have := F.ab.pos (F.ind i) ne
  rw [F.sum, h0] at this; exact this.false

lemma ab {E : ι → Prop} {e : ι → O} (c : Cve R n η tm E e) : Ab (fun i => Ind (η i)) e := fun i hi =>
  ⟨pos_iff_ne_zero.2 (c.ind i hi).1, fun j hj ij => (c.ind j hj).absorb (c.mono ij)⟩

lemma ind_back {E : ι → Prop} {e : ι → O} (c : Cve R n η tm E e) {i : ι} (h : Ind (e i)) : Ind (η i) := by
  by_contra no
  by_cases h0 : η i = 0
  · refine h.1 ?_
    rw [← c.sum i, hat, tm_nil s.F h0]; simp
  obtain ⟨a, b, l1, l2, e'⟩ : ∃ a b, a < η i ∧ b < η i ∧ a + b = η i := by
    by_contra h'
    push Not at h'
    exact no ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => h' a b ha hb⟩
  obtain ⟨a, ha, b, hb, l1, l2, e'⟩ := s.F.cl _ (s.F.mem i) ⟨a, b, l1, l2, e'⟩
  obtain ⟨j, rfl⟩ := (s.F.rng a).1 ha
  obtain ⟨l, rfl⟩ := (s.F.rng b).1 hb
  have := s.F.hat_add (s.ab c) e'
  rw [c.sum, c.sum, c.sum] at this
  exact isPrincipal_add_iff_add_lt_ne_self.1 h.2 _ (c.mono (s.F.inc.lt_iff_lt.1 l1)) _ (c.mono (s.F.inc.lt_iff_lt.1 l2)) this

/-- **Putting a covering together** from places of the indecomposable points. -/
theorem tidy {E : ι → Prop} {G : ι → O} (hG : Ab (fun i => Ind (η i)) G)
    (row : ∀ i x, E x → Ind (η i) → i < x → G i < hat tm G x → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) → R k (G i) (hat tm G x)) :
    ∃ e, Cve R n η tm E e ∧ (∀ i, e i ≤ hat tm G i) ∧ ∀ i, (∀ t ∈ tm i, Ind (G t)) → e i = hat tm G i := by
  have F := s.F
  let H : ι → O := fun i => lead (G i)
  have G0 : ∀ i, Ind (η i) → G i ≠ 0 := fun i hi => (hG i hi).1.ne'
  have hH : Ab (fun i => Ind (η i)) H := fun i hi => ⟨lead_pos _, fun j hj ij =>
    ind_lead.absorb ((lead_le (G0 i hi)).trans_lt (lt_lead (G0 j hj) ((hG i hi).2 j hj ij)))⟩
  have HG : ∀ x, hat tm H x ≤ hat tm G x := fun x => hat_le_hat fun t ht => lead_le (G0 t (F.ind x t ht))
  have Hlt : ∀ i x, i < x → hat tm H i < hat tm H x := fun i x ix => F.hat_lt (fun _ h => h) hH (F.ind i) (F.ind x) ix
  refine ⟨hat tm H, ⟨fun i j ij => Hlt i j ij, fun i hi => by rw [F.hat_ind hi]; exact ind_lead, fun i => ?_, fun i j k Ej k1 kn r => ?_⟩, HG,
    fun i hi => ?_⟩
  · unfold hat; congr 1
    exact List.map_congr_left fun t ht => F.hat_ind (F.ind i t ht) H
  · rcases (s.le' kn r).eq_or_lt with rfl | ij
    · exact s.rf _ k1 kn
    have hi : Ind (η i) := s.src k1 kn r (F.inc ij)
    have l : G i < hat tm G j := by
      have := F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind j) ij
      rwa [F.hat_ind hi] at this
    have r' := row i j Ej hi ij l k k1 kn r
    have pi := s.src k1 kn r' l
    have ei : hat tm H i = G i := (F.hat_ind hi H).trans (lead_of_principal pi.1 pi.2)
    have l' := Hlt i j ij
    rw [ei] at l' ⊢
    rcases k1.lt_or_eq with k2 | rfl
    · have hj : Ind (η j) := s.trg k2 kn r (F.inc ij)
      have e : hat tm G j = G j := F.hat_ind hj G
      have pj := (s.trg k2 kn r' l).2
      rw [F.hat_ind hj]; rw [e] at r' pj
      rwa [show H j = G j from lead_of_principal (G0 j hj) pj]
    · exact s.bet l'.le (HG j) r'
  · unfold hat; congr 1
    exact List.map_congr_left fun t ht => lead_of_principal (hi t ht).1 (hi t ht).2

/-- The old places are good. -/
lemma self_gd {E : ι → Prop} {e : ι → O} (c : Cve R n η tm E e) {src tgt Z : ι → Prop} {β : O} (h : ∀ x, tgt x → E x ∧ e x < β) {g : ι → O}
    (eq : ∀ i, (Z i ∨ src i ∨ ∃ x, tgt x ∧ i ∈ tm x) → g i = e i) : Gd R n η tm src tgt Z β g := by
  have hh : ∀ x, tgt x → hat tm g x = e x := fun x hx => by
    rw [← c.sum x]; unfold hat; congr 1
    exact List.map_congr_left fun t ht => eq t (.inr (.inr ⟨x, hx, ht⟩))
  refine ⟨(s.ab c).mono (fun i hi => hi.2) |>.congr fun i hi => (eq i (.inl hi.1)).symm, fun x hx => ?_⟩
  rw [hh x hx]
  exact ⟨(h x hx).2, fun i hi k r => by rw [eq i (.inr (.inl hi.1))]; exact c.rowE _ _ _ (h x hx).1 (by omega) (by omega) r⟩

end Fr

/-! ### Moving an initial part down -/

section Lower

/-- `Z` finds places over the parameters below `s`; those in `L` are `≤₁` all later points. -/
def Cop (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (s : ι) (Z L : ι → Prop) : Stmt ι := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (Gd R n η tm Z Z Z β (jn s v w) ∧ ∀ i, L i → ∀ z : Unit → O, (∀ j, z j < β) → w i < z () → R 1 (w i) (z ()))

lemma sg_cop (hn : 1 ≤ n) (a : ι) (Z L : ι → Prop) : Sg R n 2 ι (Cop R n η tm a Z L) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R n η tm Z Z Z β (jn a (fun i => v (.inl i)) fun i => v (.inr i)) ∧
    ∀ i, L i → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → R 1 (v (.inr i)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  exact Sg.and (sg_gd2 _ _ _ a Sum.inl Sum.inr).up (Sg.of_pg (pg_link hn L Sum.inr))

lemma sg_cop_one (a : ι) (Z : ι → Prop) : Sg R n 1 ι fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧ Gd R n η tm Z Z Z β (jn a v w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R n η tm Z Z Z β (jn a (fun i => v (.inl i)) fun i => v (.inr i)))
    ?_).congr fun β v _ _ => Iff.rfl
  exact sg_gd2 _ _ _ a Sum.inl Sum.inr

namespace Fr
variable (s : Fr R n U η tm) {f G : ι → O} {a : ι}
include s

lemma old_lt (c : Cv R n η tm f) (h : Ind (η a)) (i : ι) : old f a i < f a := by
  unfold old; split
  · exact c.mono ‹_›
  · exact pos_iff_ne_zero.2 (c.ind a h).1

/-- The points of `Z` from `a` on move below `f a`. -/
lemma lower (c : Cv R n η tm f) (ha : Ind (η a)) {Z : ι → Prop} (Za : Z a) (Z1 : ∀ j, Z j → a ≤ j → R 1 (η a) (η j))
    (Zd : ∀ i j, i ≤ j → Z j → Z i) {w : ι → O} (w1 : ∀ j, w j < f a) (w2 : Gd R n η tm Z Z Z (f a) (jn a (old f a) w))
    (out : ∀ i j, Z i → a ≤ i → ¬ Z j → i < j → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η j) → k = 1 ∧ R 1 (w i) (f a)) :
    ∃ e, Cv R n η tm e ∧ (∀ i < a, e i = f i) ∧ e a < f a := by
  let g : ι → O := jn a (old f a) w
  let F : ι → O := fun i => if Z i then g i else f i
  have gl : ∀ i, i < a → g i = f i := fun i h => by simp [g, jn, old, h]
  have gr : ∀ i, a ≤ i → g i = w i := fun i h => by simp [g, jn, h.not_gt]
  have Fz : ∀ i, Z i → F i = g i := fun i hi => if_pos hi
  have Fn : ∀ i, ¬ Z i → F i = f i := fun i hi => if_neg hi
  have low : ∀ i, i < a → Z i := fun i hi => Zd i a hi.le Za
  have Fl : ∀ i, i < a → F i = f i := fun i hi => (Fz i (low i hi)).trans (gl i hi)
  have Fr : ∀ i, Z i → a ≤ i → F i = w i := fun i zi hi => (Fz i zi).trans (gr i hi)
  have Fle : ∀ i, F i ≤ f i := fun i => by
    by_cases zi : Z i
    · rcases lt_or_ge i a with h | h
      · exact (Fl i h).le
      · rw [Fr i zi h]; exact (w1 i).le.trans (c.mono.monotone h)
    · exact (Fn i zi).le
  have hF : Ab (fun i => Ind (η i)) F := by
    intro i hi
    by_cases zi : Z i
    · have := w2.1 i ⟨zi, hi⟩
      refine ⟨by rw [Fz i zi]; exact this.1, fun j hj ij => ?_⟩
      by_cases zj : Z j
      · rw [Fz i zi, Fz j zj]; exact this.2 j ⟨zj, hj⟩ ij
      · rw [Fn j zj]; exact (c.ind j hj).absorb ((Fle i).trans_lt (c.mono ij))
    · refine ⟨by rw [Fn i zi]; exact pos_iff_ne_zero.2 (c.ind i hi).1, fun j hj ij => ?_⟩
      rw [Fn j fun h => zi (Zd i j ij.le h)]; exact (c.ind j hj).absorb ((Fle i).trans_lt (c.mono ij))
  have hle : ∀ x, hat tm F x ≤ f x := fun x => by rw [← c.sum x]; exact hat_le_hat fun t _ => Fle t
  have hZ : ∀ x, Z x → hat tm F x = hat tm g x := fun x zx => by
    unfold hat; congr 1
    exact List.map_congr_left fun t ht => Fz t (Zd t x (s.F.tm_le ht) zx)
  obtain ⟨e, ce, le, eq⟩ := s.tidy (E := fun _ => True) hF fun i x _ hi ix lt k k1 kn r => by
    by_cases zx : Z x
    · have zi := Zd i x ix.le zx
      have := (w2.2 x zx).2 i ⟨zi, hi, ix⟩ ⟨k - 1, by omega⟩
      simp only [show k - 1 + 1 = k by omega] at this
      rw [hZ x zx, Fz i zi]; exact this r
    have ax : a ≤ x := le_of_not_gt fun h => zx (low x h)
    by_cases h : Z i ∧ a ≤ i
    · obtain ⟨rfl, r'⟩ := out i x h.1 h.2 zx ix k k1 kn r
      rw [Fr i h.1 h.2] at lt ⊢
      exact s.bet lt.le (hle x) (s.tr kn r' (c.row _ _ _ le_rfl kn (s.tr kn (Z1 i h.1 h.2) r)))
    have ei : F i = f i := by
      by_cases zi : Z i
      · exact Fl i (not_le.1 fun h' => h ⟨zi, h'⟩)
      · exact Fn i zi
    rw [ei] at lt ⊢
    rcases k1.lt_or_eq with k2 | rfl
    · rw [s.F.hat_ind (s.trg k2 kn r (s.F.inc ix)), Fn x zx]; exact c.row _ _ _ k1 kn r
    · exact s.bet lt.le (hle x) (c.row _ _ _ k1 kn r)
  refine ⟨e, ce, fun i hi => ?_, ?_⟩
  · have := fun t (ht : t ∈ tm i) => Fl t ((s.F.tm_le ht).trans_lt hi)
    rw [eq i fun t ht => by rw [this t ht]; exact c.ind t (s.F.ind i t ht), ← c.sum i]
    unfold hat; congr 1
    exact List.map_congr_left this
  · refine (le a).trans_lt ?_
    rw [s.F.hat_ind ha, Fr a Za le_rfl]; exact w1 a

variable {E : ι → Prop} (hf : Cv R n η tm f) (hG : Cve R n η tm E G) (eq : ∀ i < a, G i = f i)
include hf hG eq

lemma wit {Z : ι → Prop} (Zd : ∀ i j, i ≤ j → Z j → Z i) {y : O} (Zy : ∀ i, Z i → E i ∧ G i < y) :
    Gd R n η tm Z Z Z y (jn a (old f a) fun i => if Z i then G i else 0) := by
  refine s.self_gd hG Zy fun i hi => ?_
  have zi : Z i := by
    rcases hi with h | h | ⟨x, hx, h⟩
    · exact h
    · exact h
    · exact Zd _ _ (s.F.tm_le h) hx
  by_cases h : i < a
  · simp [jn, old, h, eq i h]
  · simp [jn, h, zi]

theorem lower_one {c : ι} (hE : ∀ j, j ≤ c → E j) (hc : Top R η 1 a c) {y : O} (sy : R 1 (f a) y) (lt : f a < y) (cy : G c < y) :
    ∃ e, Cv R n η tm e ∧ (∀ i < a, e i = f i) ∧ e a < f a := by
  have ha : Ind (η a) := s.ind_back hf (s.src le_rfl s.one sy lt)
  have ac := s.le' s.one hc.1
  have Zd : ∀ i j : ι, i ≤ j → j ≤ c → i ≤ c := fun _ _ h h' => h.trans h'
  have Zy : ∀ i, i ≤ c → G i < y := fun i hi => (hG.mono.monotone hi).trans_lt cy
  have y0 : 0 < y := zero_le.trans_lt lt
  obtain ⟨w, w1, w2⟩ := (Sg.transfer s.pres le_rfl s.one (sg_cop_one (R := R) (n := n) (η := η) (tm := tm) a (· ≤ c))
    (pos_iff_ne_zero.2 (hf.ind a ha).1) sy (s.old_lt hf ha)).2
    ⟨_, fun j => by split; exacts [Zy j ‹_›, y0], s.wit hf hG eq Zd fun j hj => ⟨hE j hj, Zy j hj⟩⟩
  refine s.lower hf ha (Z := (· ≤ c)) ac (fun j jc aj => s.bet (s.F.inc.monotone aj) (s.F.inc.monotone jc) hc.1) Zd w1 w2 fun i j zi ai zj ij k k1 kn r => ?_
  exact (zj (hc.2 j (s.tr s.one (s.bet (s.F.inc.monotone ai) (s.F.inc.monotone zi) hc.1) (s.dn k1 kn r)))).elim

theorem lower_two {t : ι} (hE : ∀ j, j ≤ t ∨ R 1 (η a) (η j) → E j) (ht : Top R η 2 a t) {y : O} (sy : R 2 (f a) y) (lt : f a < y) (ty : G t < y) :
    ∃ e, Cv R n η tm e ∧ (∀ i < a, e i = f i) ∧ e a < f a := by
  have n1 := s.one
  have n2 := s.two
  have ha : Ind (η a) := s.ind_back hf (s.src one_le_two n2 sy lt)
  have at1 : R 1 (η a) (η t) := s.dn one_le_two n2 ht.1
  have st : a ≤ t := s.le' n2 ht.1
  let Z : ι → Prop := fun j => j ≤ t ∨ (R 1 (η a) (η j) ∧ ∃ i, i ≤ t ∧ ¬ R 1 (G i) y ∧ R 1 (η i) (η j))
  have Zy : ∀ j, Z j → G j < y := by
    rintro j (hj | ⟨aj, i, it, ni, ij⟩)
    · exact (hG.mono.monotone hj).trans_lt ty
    · exact lt_of_not_ge fun le => ni (s.bet ((hG.mono.monotone it).trans ty.le) le (hG.rowE _ _ 1 (hE j (.inr aj)) le_rfl n1 ij))
  have Z1 : ∀ j, Z j → a ≤ j → R 1 (η a) (η j) := by
    rintro j (hj | hj) aj
    · exact s.bet (s.F.inc.monotone aj) (s.F.inc.monotone hj) at1
    · exact hj.1
  have Zd : ∀ i j, i ≤ j → Z j → Z i := by
    rintro i j ij hj
    rcases le_or_gt i t with it | ti
    · exact .inl it
    · obtain ⟨h1, x, xt, nx, xj⟩ := hj.resolve_left (ti.trans_le ij).not_ge
      exact .inr ⟨s.bet (s.F.inc.monotone (st.trans ti.le)) (s.F.inc.monotone ij) h1, x, xt, nx,
        s.bet (s.F.inc.monotone (xt.trans ti.le)) (s.F.inc.monotone ij) xj⟩
  have y0 : 0 < y := zero_le.trans_lt lt
  have al := s.lim one_le_two n2 sy lt
  obtain ⟨w, w1, w2, w3⟩ := (Sg.transfer s.pres one_le_two n2 (sg_cop (R := R) (n := n) (η := η) (tm := tm) n1 a Z fun j => Z j ∧ R 1 (G j) y)
    al.bot_lt sy (s.old_lt hf ha)).2
    ⟨_, fun j => by split; exacts [Zy j ‹_›, y0], s.wit hf hG eq Zd fun j hj => ⟨hE j (hj.imp_right (·.1)), Zy j hj⟩, by
      rintro i ⟨zi, ri⟩ z hz iz
      rw [if_pos zi] at iz ⊢
      exact s.bet iz.le (hz ()).le ri⟩
  refine s.lower hf ha (Z := Z) (.inl st) Z1 Zd w1 w2 fun i j zi ai zj ij k k1 kn r => ?_
  have r' : R 1 (η i) (η j) := s.dn k1 kn r
  have sj : R 1 (η a) (η j) := s.tr n1 (Z1 i zi ai) r'
  have tj : t < j := lt_of_not_ge fun le => zj (.inl le)
  have it : i ≤ t := by
    by_contra ti
    obtain ⟨-, x, xt, nx, xi⟩ := zi.resolve_left ti
    exact zj (.inr ⟨sj, x, xt, nx, s.tr n1 xi r'⟩)
  have li : R 1 (G i) y := by
    by_contra ni
    exact zj (.inr ⟨sj, i, it, ni, r'⟩)
  refine ⟨?_, ?_⟩
  · by_contra kne
    have si : R 2 (η a) (η i) := s.resp le_rfl n2 (s.F.inc.monotone ai) ht.1 (s.bet (s.F.inc.monotone it) (s.F.inc.monotone tj.le) r')
    exact tj.not_ge (ht.2 j (s.tr n2 si (s.dn (by omega) kn r)))
  · refine rowOne_right_at_limit s.pres n1 (w1 i) (fun p hp => ⟨_, al.succ_lt hp, Order.lt_succ p⟩) fun d id da => ?_
    rcases id.eq_or_lt with rfl | id
    · exact s.rf _ le_rfl n1
    · exact w3 i ⟨zi, li⟩ (fun _ => d) (fun _ => da) id

end Fr
end Lower

/-! ### The repair -/

namespace Fr
variable (s : Fr R n U η tm) {f g : ι → O} {v : ι}
include s

/-- **The repair.** Places that are `f` below `v` and nowhere above `g`; the rows are kept to the points of an initial part `E`. -/
theorem repair {E : ι → Prop} (Ed : ∀ i j, i ≤ j → E j → E i) (hf : Cv R n η tm f) (hg : Cv R n η tm g) (fg : ∀ i < v, f i ≤ g i)
    (h1 : ∀ z < v, f z < g z → ∀ r, v ≤ r → E r → R 1 (η z) (η r) → ∀ c, Top R η 1 z c → g z ≤ f c ∧ f c ≤ g c)
    (h2 : ∀ z < v, f z < g z → ∀ r, v ≤ r → E r → R 2 (η z) (η r) → ∀ c, Top R η 2 z c → g z ≤ f c ∧ f c ≤ g c)
    (h3 : 3 ≤ n → ∀ z < v, f z < g z → ∀ r, v ≤ r → E r → R 3 (η z) (η r) → g z ≤ f v) :
    ∃ G : ι → O, Cve R n η tm E G ∧ (∀ i < v, G i = f i) ∧ ∀ i, G i ≤ g i := by
  have n1 := s.one
  have n2 := s.two
  have lη : ∀ {x y : ι}, x ≤ y → η x ≤ η y := fun h => s.F.inc.monotone h
  have mix1 : ∀ i < v, ∀ j, v ≤ j → E j → R 1 (η i) (η j) → R 1 (f i) (g j) := by
    intro i iv j vj Ej r
    rcases (fg i iv).eq_or_lt with e | lt
    · rw [e]; exact hg.row _ _ 1 le_rfl n1 r
    obtain ⟨c, hc⟩ := s.exists_top le_rfl n1 i
    exact s.tr n1 (s.bet lt.le (h1 i iv lt j vj Ej r c hc).1 (hf.row _ _ 1 le_rfl n1 hc.1)) (hg.row _ _ 1 le_rfl n1 r)
  have mix2 : ∀ i < v, ∀ j, v ≤ j → E j → R 2 (η i) (η j) → R 2 (f i) (g j) := by
    intro i iv j vj Ej r
    rcases (fg i iv).eq_or_lt with e | lt
    · rw [e]; exact hg.row _ _ 2 one_le_two n2 r
    obtain ⟨c, hc⟩ := s.exists_top one_le_two n2 i
    have a := (h2 i iv lt j vj Ej r c hc).1
    obtain ⟨d, hd⟩ := s.exists_top le_rfl n1 i
    obtain ⟨-, b⟩ := h1 i iv lt j vj Ej (s.dn one_le_two n2 r) d hd
    refine s.tr n2 (s.resp le_rfl n2 lt.le (hf.row _ _ 2 one_le_two n2 hc.1) ?_) (hg.row _ _ 2 one_le_two n2 r)
    exact s.bet a ((hf.mono.monotone (hd.2 c (s.dn one_le_two n2 hc.1))).trans b) (hg.row _ _ 1 le_rfl n1 hd.1)
  let H : ι → O := fun i => if i < v then f i else g i
  have Hl : ∀ i, i < v → H i = f i := fun i hi => if_pos hi
  have Hr : ∀ i, v ≤ i → H i = g i := fun i hi => if_neg hi.not_gt
  have Hg : ∀ i, H i ≤ g i := fun i => by
    rcases lt_or_ge i v with hi | hi
    · rw [Hl i hi]; exact fg i hi
    · exact (Hr i hi).le
  have Hi : ∀ i, Ind (η i) → Ind (H i) := fun i hi => by
    rcases lt_or_ge i v with h | h
    · rw [Hl i h]; exact hf.ind i hi
    · rw [Hr i h]; exact hg.ind i hi
  have Hm : ∀ i j, i < j → H i < H j := fun i j ij => by
    rcases lt_or_ge j v with hj | hj
    · rw [Hl i (ij.trans hj), Hl j hj]; exact hf.mono ij
    · rw [Hr j hj]; exact (Hg i).trans_lt (hg.mono ij)
  have Hab : Ab (fun i => Ind (η i)) H := fun i hi =>
    ⟨pos_iff_ne_zero.2 (Hi i hi).1, fun j hj ij => (Hi j hj).absorb (Hm i j ij)⟩
  have hatH : ∀ x, hat tm H x ≤ H x := fun x => by
    rcases lt_or_ge x v with hx | hx
    · rw [Hl x hx, ← hf.sum x]
      exact hat_le_hat fun t ht => (Hl t ((s.F.tm_le ht).trans_lt hx)).le
    · rw [Hr x hx, ← hg.sum x]; exact hat_le_hat fun t _ => Hg t
  have H1 : ∀ i j, E j → R 1 (η i) (η j) → R 1 (H i) (H j) := fun i j Ej r => by
    have ij := s.le' n1 r
    rcases lt_or_ge j v with hj | hj
    · rw [Hl i (ij.trans_lt hj), Hl j hj]; exact hf.row _ _ 1 le_rfl n1 r
    · rcases lt_or_ge i v with hi | hi
      · rw [Hl i hi, Hr j hj]; exact mix1 i hi j hj Ej r
      · rw [Hr i hi, Hr j hj]; exact hg.row _ _ 1 le_rfl n1 r
  -- the points where row three fails
  let Bad : ι → ι → Prop := fun z r => 3 ≤ n ∧ E r ∧ z < v ∧ v ≤ r ∧ f z < g z ∧ R 3 (η z) (η r) ∧ ¬ R 2 (g z) (f r)
  have copies : ∀ r, (∃ z, Bad z r) → ∃ (z a : ι) (w : ι → O), Bad z r ∧ (∀ i, i < a ↔ i < v ∧ f i < g z) ∧ (∀ j, w j < g r) ∧
      Gd R n η tm (fun i => i < a ∨ R 1 (η r) (η i)) (fun i => R 1 (η r) (η i)) (fun i => i < r ∨ R 1 (η r) (η i)) (g r) (jn r H w) := by
    rintro r ⟨z, n3, Er, zv, vr, zz, zr, nr⟩
    have zr2 : R 2 (η z) (η r) := s.dn (by decide) n3 zr
    have ir : Ind (η r) := s.trg le_rfl n2 zr2 (s.F.inc (zv.trans_le vr))
    obtain ⟨t, ht⟩ := s.exists_top one_le_two n2 z
    obtain ⟨-, b2⟩ := h2 z zv zz r vr Er zr2 t ht
    have b0 := h3 n3 z zv zz r vr Er zr
    have b3 : g z ≤ f r := b0.trans (hf.mono.monotone vr)
    have gt2 : R 2 (g z) (g t) := hg.row _ _ 2 one_le_two n2 ht.1
    have rt : f r ≤ g t := (hf.mono.monotone (ht.2 r zr2)).trans b2
    have z0 : 0 < g z := zero_le.trans_lt zz
    obtain ⟨a, na, first⟩ := exmin (p := fun i => ¬ (i < v ∧ f i < g z)) ⟨r, fun h => h.1.not_ge vr⟩
    have ha : ∀ i, i < a ↔ i < v ∧ f i < g z := fun i => ⟨fun h => not_not.1 (first i h), fun h => lt_of_not_ge fun l =>
      na ⟨l.trans_lt h.1, (hf.mono.monotone l).trans_lt h.2⟩⟩
    have hge : ∀ i, ¬ i < a → g z ≤ f i := fun i hi => by
      rcases lt_or_ge i v with h | h
      · exact le_of_not_gt fun l => hi ((ha i).2 ⟨h, l⟩)
      · exact b0.trans (hf.mono.monotone h)
    have ar : a ≤ r := le_of_not_gt fun h => ((ha r).1 h).1.not_ge vr
    have vlt : ∀ i, old f a i < g z := fun i => by
      unfold old; split
      · exact ((ha i).1 ‹_›).2
      · exact z0
    let K : ι → Prop := fun i => R 1 (η r) (η i)
    have rK : ∀ x, K x → r ≤ x := fun x hx => s.le' n1 hx
    have Kt : ∀ x, K x → f x < g t := fun x hx => lt_of_not_ge fun le =>
      nr (s.resp le_rfl n2 b3 gt2 (s.bet rt le (hf.row _ _ 1 le_rfl n1 hx)))
    have tK : ∀ x, K x → ∀ t ∈ tm x, t < r ∨ K t := fun x hx t ht => by
      by_cases h : t < r
      · exact .inl h
      · exact .inr (s.bet (lη (not_lt.1 h)) (lη (s.F.tm_le ht)) hx)
    have low : Cx.Slide R n η tm a r K (g z) (old f a) := by
      intro u hu hab
      have vlt' : ∀ i, (Sum.elim (old f a) u : ι ⊕ ι → O) i < g z := by
        rintro (i | i); exacts [vlt i, hu i]
      let wK : ι → O := fun x => if K x then f x else 0
      refine (Sg.transfer s.pres le_rfl n1 (Cx.sg_slide_in (R := R) (η := η) (tm := tm) a r K) z0 (s.dn one_le_two n2 gt2) vlt').2
        ⟨wK, fun x => ?_, ?_⟩
      · dsimp only [wK]; split
        · exact Kt x ‹_›
        · exact z0.trans_le (presented_row_le s.pres n2 gt2)
      set g' : ι → O := jn r (jn a (old f a) u) wK with hg'
      have g1 : ∀ i, i < r → g' i = jn a (old f a) u i := fun i h => by simp [hg', jn, h]
      have g2 : ∀ i, K i → g' i = f i := fun i h => by simp [hg', jn, wK, h, (rK i h).not_gt]
      have g3 : ∀ i, i < a → g' i = f i := fun i h => by simp [hg', jn, old, h, h.trans_le ar]
      have gu : ∀ i, i < r → ¬ i < a → g' i = u i := fun i h h' => by simp [hg', jn, h, h']
      have gle : ∀ i, (i < r ∨ K i) → g' i ≤ f i := fun i h => by
        rcases h with h | h
        · by_cases h' : i < a
          · exact (g3 i h').le
          · rw [gu i h h']; exact (hu i).le.trans (hge i h')
        · exact (g2 i h).le
      have hab' : Ab (fun i => (i < r ∨ K i) ∧ Ind (η i)) g' := by
        rintro i ⟨zi, hi⟩
        by_cases ib : i < r
        · refine ⟨by rw [g1 i ib]; exact (hab i ⟨ib, hi⟩).1, fun x ⟨zx, hx⟩ ix => ?_⟩
          by_cases xb : x < r
          · rw [g1 i ib, g1 x xb]; exact (hab i ⟨ib, hi⟩).2 x ⟨xb, hx⟩ ix
          · rw [g2 x (zx.resolve_left xb)]; exact (hf.ind x hx).absorb ((gle i zi).trans_lt (hf.mono ix))
        · have ki := zi.resolve_left ib
          rw [g2 i ki]
          refine ⟨pos_iff_ne_zero.2 (hf.ind i hi).1, fun x ⟨zx, hx⟩ ix => ?_⟩
          rw [g2 x (zx.resolve_left ((not_lt.1 ib).trans ix.le).not_gt)]; exact (hf.ind x hx).absorb (hf.mono ix)
      have hle : ∀ x, K x → hat tm g' x ≤ f x := fun x hx => by
        rw [← hf.sum x]; exact hat_le_hat fun t ht => gle t (tK x hx t ht)
      refine ⟨hab', fun x hx => ⟨(hle x hx).trans_lt (Kt x hx), ?_⟩⟩
      rintro i ⟨hi, pi, ix⟩ k r'
      have ei : g' i = f i := hi.elim (g3 i) (g2 i)
      have kn : k.val + 1 ≤ n := by omega
      change R (k.val + 1) (g' i) (hat tm g' x)
      rcases Nat.eq_zero_or_pos k.val with k0 | k0
      · rw [k0] at r' ⊢
        have lt := s.F.hat_lt (fun _ h => h.2) hab' (i := i) (x := x)
          (by simpa [s.F.tm_ind pi] using ⟨hi.imp_left fun h => h.trans_le ar, pi⟩) (fun t ht => ⟨tK x hx t ht, s.F.ind x t ht⟩) ix
        rw [s.F.hat_ind pi, ei] at lt
        rw [ei]
        exact s.bet lt.le (hle x hx) (hf.row _ _ 1 le_rfl n1 r')
      · rw [s.F.hat_ind (s.trg (by omega) kn r' (s.F.inc ix)), g2 x hx, ei]; exact hf.row _ _ _ (by omega) kn r'
    have hi := (Pg.transfer s.pres one_le_two n2 (Cx.pg_slide (R := R) (η := η) (tm := tm) a r K) z0 (hg.row _ _ 2 one_le_two n2 zr2) vlt).1 low
    have ej : ∀ i, i < r → jn a (old f a) (old H r) i = H i := fun i h => by
      by_cases h' : i < a
      · simp [jn, old, h', Hl i ((ha i).1 h').1]
      · simp [jn, old, h, h']
    obtain ⟨w, hw, w2⟩ := hi (old H r) (fun i => by
      unfold old; split
      · exact (Hg i).trans_lt (hg.mono ‹_›)
      · exact pos_iff_ne_zero.2 (hg.ind r ir).1) ((Hab.mono fun i hi => hi.2).congr fun i hi => (ej i hi.1).symm)
    refine ⟨z, a, w, ⟨n3, Er, zv, vr, zz, zr, nr⟩, ha, hw, ?_⟩
    have : jn r (jn a (old f a) (old H r)) w = jn r H w := by
      funext i; unfold jn; split
      · exact ej i ‹_›
      · rfl
    rwa [← this]
  choose! Z A W hZ hA W1 W2 using copies
  let mv : ι → Prop := fun j => ∃ r, (∃ z, Bad z r) ∧ R 1 (η r) (η j)
  have root : ∀ j, mv j → ∃ r, (∃ z, Bad z r) ∧ R 1 (η r) (η j) ∧ ∀ r', (∃ z, Bad z r') → R 1 (η r') (η j) → r ≤ r' := by
    intro j hj
    obtain ⟨y, hy, hmin⟩ := exmin (p := fun r => (∃ z, Bad z r) ∧ R 1 (η r) (η j)) hj
    exact ⟨y, hy.1, hy.2, fun y' a b => le_of_not_gt fun h => hmin y' h ⟨a, b⟩⟩
  choose! ρ r1 r2 r3 using root
  let G : ι → O := fun j => if mv j then W (ρ j) j else H j
  have Gm : ∀ j, mv j → G j = W (ρ j) j := fun j hj => if_pos hj
  have Gs : ∀ j, ¬ mv j → G j = H j := fun j hj => if_neg hj
  have rle : ∀ j, mv j → ρ j ≤ j := fun j hj => s.le' n1 (r2 j hj)
  have vr : ∀ j, mv j → v ≤ ρ j := fun j hj => (hZ _ (r1 j hj)).2.2.2.1
  have GH : ∀ j, G j ≤ H j := fun j => by
    by_cases hj : mv j
    · rw [Gm j hj, Hr j ((vr j hj).trans (rle j hj))]; exact (W1 _ (r1 j hj) j).le.trans (hg.mono.monotone (rle j hj))
    · exact (Gs j hj).le
  have Gl : ∀ i, i < v → G i = f i := fun i hi => by
    rw [Gs i fun hm => ((vr i hm).trans (rle i hm)).not_gt hi, Hl i hi]
  -- the points from the root on, below a moved point, have the same root
  have same : ∀ i j, mv j → ρ j ≤ i → i ≤ j → R 1 (η (ρ j)) (η i) ∧ mv i ∧ ρ i = ρ j := by
    intro i j hj hi ij
    have ri : R 1 (η (ρ j)) (η i) := s.bet (lη hi) (lη ij) (r2 j hj)
    have mi : mv i := ⟨_, r1 j hj, ri⟩
    have le := r3 i mi _ (r1 j hj) ri
    exact ⟨ri, mi, le_antisymm le (r3 j hj _ (r1 i mi) (s.tr n1 (s.bet (lη le) (lη hi) (r2 i mi)) (r2 j hj)))⟩
  have Gval : ∀ i j, mv j → i ≤ j → G i ≤ jn (ρ j) H (W (ρ j)) i := by
    intro i j hj ij
    unfold jn; split
    · exact GH i
    · obtain ⟨-, mi, e⟩ := same i j hj (not_lt.1 ‹_›) ij
      rw [Gm i mi, e]
  have hatval : ∀ j, mv j → hat tm G j ≤ hat tm (jn (ρ j) H (W (ρ j))) j := fun j hj => hat_le_hat fun t ht => Gval t j hj (s.F.tm_le ht)
  have hG : Ab (fun i => Ind (η i)) G := by
    intro i hi
    constructor
    · by_cases mi : mv i
      · have := ((W2 _ (r1 i mi)).1 i ⟨.inr (r2 i mi), hi⟩).1
        rwa [show jn (ρ i) H (W (ρ i)) i = W (ρ i) i by simp [jn, (rle i mi).not_gt], ← Gm i mi] at this
      · rw [Gs i mi]; exact (Hab i hi).1
    intro j hj ij
    by_cases mj : mv j
    · have zi : i < ρ j ∨ R 1 (η (ρ j)) (η i) := by
        rcases lt_or_ge i (ρ j) with h | h
        · exact .inl h
        · exact .inr (same i j mj h ij.le).1
      have := ((W2 _ (r1 j mj)).1 i ⟨zi, hi⟩).2 j ⟨.inr (r2 j mj), hj⟩ ij
      rw [show jn (ρ j) H (W (ρ j)) j = G j by rw [Gm j mj]; simp [jn, (rle j mj).not_gt]] at this
      refine le_antisymm ?_ le_add_self
      calc G i + G j ≤ _ + G j := by gcongr; exact Gval i j mj ij.le
        _ = G j := this
    · rw [Gs j mj]; exact (Hi j hj).absorb ((GH i).trans_lt (Hm i j ij))
  have hatGH : ∀ x, hat tm G x ≤ H x := fun x => (hat_le_hat fun t _ => GH t).trans (hatH x)
  obtain ⟨e, ce, le, eq⟩ := s.tidy (E := E) hG fun i j Ej hi ij lt k k1 kn r => by
    by_cases hj : mv j
    · obtain ⟨n3, Eρ, zv, vρ, zz, zρ, nρ⟩ := hZ _ (r1 j hj)
      have gd := W2 _ (r1 j hj)
      have aa := hA _ (r1 j hj)
      set z := Z (ρ j)
      have val : ∀ x, ρ j ≤ x → jn (ρ j) H (W (ρ j)) x = W (ρ j) x := fun x hx => by simp [jn, hx.not_gt]
      -- a relation in the copy passes to the final places
      have pass : (i < A (ρ j) ∨ R 1 (η (ρ j)) (η i)) → G i = jn (ρ j) H (W (ρ j)) i → R k (G i) (hat tm G j) := fun hs e => by
        have := (gd.2 j (r2 j hj)).2 i ⟨hs, hi, ij⟩ ⟨k - 1, by omega⟩
        simp only [show k - 1 + 1 = k by omega] at this
        have := this r
        rw [← e] at this
        rcases k1.lt_or_eq with k2 | rfl
        · have ij' : Ind (η j) := s.trg k2 kn r (s.F.inc ij)
          rw [s.F.hat_ind ij', val j (rle j hj), ← Gm j hj] at this
          rwa [s.F.hat_ind ij']
        · exact s.bet lt.le (hatval j hj) this
      by_cases hiρ : ρ j ≤ i
      · obtain ⟨ri, mi, e⟩ := same i j hj hiρ ij.le
        exact pass (.inr ri) (by rw [val i hiρ, Gm i mi, e])
      have iρ : i < ρ j := lt_of_not_ge hiρ
      have k1ρ : R 1 (η i) (η (ρ j)) := s.bet (lη iρ.le) (lη (rle j hj)) (s.dn k1 kn r)
      have ni : ¬ mv i := fun mi => ((rle i mi).trans_lt iρ).not_ge
        (r3 j hj _ (r1 i mi) (s.tr n1 (s.tr n1 (r2 i mi) k1ρ) (r2 j hj)))
      have ei := Gs i ni
      have H1ρ : R 1 (H i) (g (ρ j)) := by have := H1 _ _ Eρ k1ρ; rwa [Hr _ vρ] at this
      rcases k1.eq_or_lt with rfl | k2
      · rw [ei] at lt ⊢
        exact s.bet lt.le ((hatval j hj).trans (gd.2 j (r2 j hj)).1.le) H1ρ
      have k2ρ : R 2 (η i) (η (ρ j)) := s.resp le_rfl n2 (lη iρ.le) (s.dn k2 kn r) (r2 j hj)
      have nz : g z ≤ f i → ¬ R 2 (g z) (f i) := fun _ c => nρ (s.tr n2 c (hf.row _ _ 2 one_le_two n2 k2ρ))
      have iv : i < v := by
        by_contra hv
        have vi := le_of_not_gt hv
        have zi : R 3 (η z) (η i) := s.resp one_le_two n3 (lη (zv.le.trans vi)) zρ k2ρ
        exact iρ.not_ge (r3 j hj i ⟨z, n3, Ed _ _ ij.le Ej, zv, vi, zz, zi, nz ((h3 n3 z zv zz i vi (Ed _ _ ij.le Ej) zi).trans (hf.mono.monotone vi))⟩ (s.dn k1 kn r))
      have ia : f i < g z := by
        by_contra hz
        have hz := le_of_not_gt hz
        have zi : z < i := hf.mono.lt_iff_lt.1 (zz.trans_le hz)
        have zi3 : R 3 (η z) (η i) := s.resp one_le_two n3 (lη zi.le) zρ k2ρ
        rw [Hl i iv] at H1ρ
        exact nz hz (s.resp le_rfl n2 hz (hg.row _ _ 2 one_le_two n2 (s.dn (by decide) n3 zi3))
          (s.bet (fg i iv) (hg.mono iρ).le H1ρ))
      exact pass (.inl ((aa i).2 ⟨iv, ia⟩)) (by rw [ei]; simp [jn, iρ])
    · have ni : ¬ mv i := fun mi => hj ⟨_, r1 i mi, s.tr n1 (r2 i mi) (s.dn k1 kn r)⟩
      rw [Gs i ni] at lt ⊢
      rcases k1.eq_or_lt with rfl | k2
      · exact s.bet lt.le (hatGH j) (H1 i j Ej r)
      rw [s.F.hat_ind (s.trg k2 kn r (s.F.inc ij)), Gs j hj]
      rcases lt_or_ge j v with jv | vj
      · rw [Hl i (ij.trans jv), Hl j jv]; exact hf.row _ _ k k1 kn r
      rcases lt_or_ge i v with iv | vi
      swap
      · rw [Hr i vi, Hr j vj]; exact hg.row _ _ k k1 kn r
      rw [Hl i iv, Hr j vj]
      have := s.three
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exact mix2 i iv j vj Ej r
      rcases (fg i iv).eq_or_lt with e | lt
      · rw [e]; exact hg.row _ _ 3 (by decide) kn r
      have nb : R 2 (g i) (f j) := by
        by_contra nb
        exact hj ⟨j, ⟨i, kn, Ej, iv, vj, lt, r, nb⟩, s.rf _ le_rfl n1⟩
      exact s.tr kn (s.resp one_le_two kn lt.le (hf.row _ _ 3 (by decide) kn r) nb) (hg.row _ _ 3 (by decide) kn r)
  refine ⟨e, ce, fun i hi => ?_, fun i => (le i).trans ((hatGH i).trans (Hg i))⟩
  have := fun t (ht : t ∈ tm i) => Gl t ((s.F.tm_le ht).trans_lt hi)
  rw [eq i fun t ht => by rw [this t ht]; exact hf.ind t (s.F.ind i t ht), ← hf.sum i]
  unfold hat; congr 1
  exact List.map_congr_left this

end Fr

/-! ### The lexicographically least covering -/

/-- `f` is the lexicographically least covering. -/
def LexMin (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (f : ι → O) : Prop :=
  Cv R n η tm f ∧ ∀ F, Cv R n η tm F → ∀ a, (∀ i < a, F i = f i) → ¬ F a < f a

lemma exists_lexMin {g : ι → O} (hg : Cv R n η tm g) : ∃ f, LexMin R n η tm f := by
  obtain ⟨f, hf, hmin⟩ := (wellFounded_lt (α := Lex (ι → O))).has_min {f | Cv R n η tm (ofLex f)} ⟨toLex g, hg⟩
  exact ⟨ofLex f, hf, fun F hF a e l => hmin (toLex F) hF ⟨a, e, l⟩⟩

namespace Fr
variable (s : Fr R n U η tm) {f g : ι → O} {v : ι}
include s

/-- Below `v` the last points of `g` are not below those of `f`. -/
theorem reach (m : LexMin R n η tm f) (hg : Cv R n η tm g) (fg : ∀ i < v, f i ≤ g i) (gf : g v < f v) :
    ∀ a, a < v → f a < g a → (∀ c, Top R η 1 a c → v ≤ c → f c ≤ g c) ∧ ∀ c, Top R η 2 a c → v ≤ c → f c ≤ g c := by
  have hf := m.1
  have n1 := s.one
  have n2 := s.two
  have lη : ∀ {x y : ι}, x ≤ y → η x ≤ η y := fun h => s.F.inc.monotone h
  have T1 : ∀ {a c y}, Top R η 1 a c → R 1 (f a) y → y ≤ f c := fun {a c y} hc r => le_of_not_gt fun lt => by
    obtain ⟨F, h1, h2, h3⟩ := s.lower_one hf hf (fun _ _ => rfl) (fun _ _ => trivial) hc r ((hf.mono.monotone (s.le' n1 hc.1)).trans_lt lt) lt
    exact m.2 F h1 a h2 h3
  have T2 : ∀ {a c y}, Top R η 2 a c → R 2 (f a) y → y ≤ f c := fun {a c y} hc r => le_of_not_gt fun lt => by
    obtain ⟨F, h1, h2, h3⟩ := s.lower_two hf hf (fun _ _ => rfl) (fun _ _ => trivial) hc r ((hf.mono.monotone (s.le' n2 hc.1)).trans_lt lt) lt
    exact m.2 F h1 a h2 h3
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro av aa
  by_contra con
  -- `d` is a last point where it fails
  have low : ∃ d, v ≤ d ∧ g d < f d ∧ (Top R η 1 a d ∨ Top R η 2 a d) := by
    rw [not_and_or] at con
    rcases con with con | con <;> push Not at con <;> obtain ⟨c, h1, h2, h3⟩ := con
    exacts [⟨c, h2, h3, .inl h1⟩, ⟨c, h2, h3, .inr h1⟩]
  obtain ⟨d, vd, dd, td⟩ := low
  have sd : R 1 (η a) (η d) := td.elim (·.1) fun t => s.dn one_le_two n2 t.1
  have up : ∀ z < v, ∀ c, v ≤ c → g z ≤ f c := fun z zv c vc => ((hg.mono zv).trans gf).le.trans (hf.mono.monotone vc)
  have key : ∀ z < a, f z < g z → R 2 (η z) (η a) → f a < g z → False := by
    intro z za zz za2 lt
    have za1 : R 1 (η z) (η a) := s.dn one_le_two n2 za2
    have zd : R 1 (η z) (η d) := s.tr n1 za1 sd
    obtain ⟨c, hc⟩ := s.exists_top le_rfl n1 z
    have dc := hc.2 d zd
    have cc := (ih z za (za.trans av) zz).1 c hc (vd.trans dc)
    have zc : R 1 (g z) (f c) := s.bet (up z (za.trans av) c (vd.trans dc)) cc (hg.row _ _ 1 le_rfl n1 hc.1)
    have zd' : g z ≤ f d := up z (za.trans av) d vd
    rcases td with td | td
    · have h1 : R 1 (f a) (g z) := s.bet lt.le zd' (hf.row _ _ 1 le_rfl n1 sd)
      have h2 := T1 td (s.tr n1 h1 zc)
      have e : c = d := le_antisymm (hf.mono.le_iff_le.1 h2) dc
      subst e
      exact dd.not_ge cc
    · obtain ⟨t, ht⟩ := s.exists_top one_le_two n2 z
      have dt := ht.2 d (s.tr n2 za2 td.1)
      have tt := (ih z za (za.trans av) zz).2 t ht (vd.trans dt)
      have h1 : R 2 (f a) (g z) := s.resp le_rfl n2 lt.le (hf.row _ _ 2 one_le_two n2 td.1) (s.bet zd' (hf.mono.monotone dc) zc)
      have h2 := T2 td (s.tr n2 h1 (hg.row _ _ 2 one_le_two n2 ht.1))
      have e : t = d := le_antisymm (hf.mono.le_iff_le.1 (tt.trans h2)) dt
      subst e
      exact dd.not_ge tt
  -- the repair below `a`, for the rows up to the last point of `a`
  obtain ⟨m1, hm1⟩ := s.exists_top le_rfl n1 a
  have rep := s.repair (v := a) (E := (· ≤ m1)) (fun _ _ h h' => h.trans h') hf hg fun i hi => fg i (hi.trans av)
  obtain ⟨G, G1, G2, G3⟩ := rep (by
    intro z za zz r ar _ zr c hc
    have vc : v ≤ c := vd.trans (hc.2 d (s.tr n1 (s.bet (lη za.le) (lη ar) zr) sd))
    exact ⟨up z (za.trans av) c vc, (ih z za (za.trans av) zz).1 c hc vc⟩) (by
    intro z za zz r ar _ zr c hc
    rcases le_or_gt v c with vc | cv
    · exact ⟨up z (za.trans av) c vc, (ih z za (za.trans av) zz).2 c hc vc⟩
    refine ⟨le_of_not_gt fun lt => ?_, fg c cv⟩
    have ac : a ≤ c := ar.trans (hc.2 r zr)
    exact key z za zz (s.resp le_rfl n2 (lη za.le) hc.1 (s.bet (lη ac) (lη (cv.le.trans vd)) sd)) ((hf.mono.monotone ac).trans_lt lt)) (by
    intro n3 z za zz r ar rm zr
    exact le_of_not_gt fun lt => key z za zz (s.resp le_rfl n2 (lη za.le) (s.dn (by decide) n3 zr) (s.bet (lη ar) (lη rm) hm1.1)) lt)
  have Gd : G d < f d := (G3 d).trans_lt dd
  have lt : f a < f d := hf.mono (av.trans_le vd)
  rcases td with td | td
  · obtain ⟨F, h1, h2, h3⟩ := s.lower_one hf G1 G2 (fun j hj => hj.trans (hm1.2 d sd)) td (hf.row _ _ 1 le_rfl n1 td.1) lt Gd
    exact m.2 F h1 a h2 h3
  · obtain ⟨F, h1, h2, h3⟩ := s.lower_two hf G1 G2 (fun j hj => hj.elim (fun h => h.trans (hm1.2 d sd)) (hm1.2 j)) td
      (hf.row _ _ 2 one_le_two n2 td.1) lt Gd
    exact m.2 F h1 a h2 h3

/-- **The lexicographically least covering is pointwise least.** -/
theorem lexMin_le (m : LexMin R n η tm f) (hg : Cv R n η tm g) : ∀ i, f i ≤ g i := by
  by_contra con
  push Not at con
  obtain ⟨v, gf, first⟩ := exmin con
  have fg : ∀ i < v, f i ≤ g i := fun i hi => not_lt.1 (first i hi)
  have up : ∀ z < v, ∀ c, v ≤ c → g z ≤ f c := fun z zv c vc => ((hg.mono zv).trans gf).le.trans (m.1.mono.monotone vc)
  have re := s.reach m hg fg gf
  obtain ⟨G, G1, G2, G3⟩ := s.repair (E := fun _ => True) (fun _ _ _ _ => trivial) m.1 hg fg
    (fun z zv zz r vr _ zr c hc => ⟨up z zv c (vr.trans (hc.2 r zr)), (re z zv zz).1 c hc (vr.trans (hc.2 r zr))⟩)
    (fun z zv zz r vr _ zr c hc => ⟨up z zv c (vr.trans (hc.2 r zr)), (re z zv zz).2 c hc (vr.trans (hc.2 r zr))⟩)
    (fun _ z zv _ _ _ _ _ => up z zv v le_rfl)
  exact m.2 G G1 v G2 ((G3 v).trans_lt gf)

omit s [Fintype ι] in
lemma cv_of_cov (F : Frame U η tm) {f : O → O} (c : ACov R n U f) : Cv R n η tm fun i => f (η i) :=
  ⟨fun i j ij => c.mono _ (F.mem i) _ (F.mem j) (F.inc ij), fun i hi => c.ind _ (F.mem i) hi, fun i => (F.cov_eq c i).symm,
    fun i j k _ k1 kn r => c.row _ (F.mem i) _ (F.mem j) k k1 kn r⟩

lemma cov_of_cv {e : ι → O} (c : Cv R n η tm e) : ∃ f : O → O, ACov R n U f ∧ ∀ i, f (η i) = e i := by
  have F := s.F
  let f : O → O := fun x => if h : ∃ i, η i = x then e h.choose else x
  have ef : ∀ i, f (η i) = e i := fun i => by
    have h : ∃ j, η j = η i := ⟨i, rfl⟩
    simp only [f, h, dif_pos]
    exact congrArg e (F.inc.injective h.choose_spec)
  refine ⟨f, ⟨?_, fun h0 => ?_, ?_, ?_, ?_⟩, ef⟩
  · intro x hx y hy xy
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [ef, ef]; exact c.mono (F.inc.lt_iff_lt.1 xy)
  · obtain ⟨i, hi⟩ := (F.rng 0).1 h0
    rw [← hi, ef, ← c.sum i, hat, tm_nil F hi]; simp [hi]
  · intro x hx y hy z hz h
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    obtain ⟨l, rfl⟩ := (F.rng z).1 hz
    rw [ef, ef, ef, ← c.sum i, ← c.sum j, ← c.sum l]; exact F.hat_add (s.ab c) h
  · intro x hx hi
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    rw [ef]; exact c.ind i hi
  · intro x hx y hy k k1 kn r
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [ef, ef]; exact c.row _ _ k k1 kn r

end Fr

/-! ### The theorems -/

theorem exists_fr (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (hU : AddClosed (U : Set O)) :
    ∃ (η : Fin U.card → O) (tm : Fin U.card → List (Fin U.card)), Fr R n U η tm := by
  have rng : ∀ x, x ∈ U ↔ ∃ i, (U.orderEmbOfFin rfl) i = x := fun x => by
    have e : x ∈ Set.range (U.orderEmbOfFin rfl) ↔ x ∈ U := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨tm, F⟩ := exists_frame hU (U.orderEmbOfFin rfl).strictMono rng
  exact ⟨_, tm, F, hR, n2, n3⟩

/-- **With addition, orders 2 and 3: every finite set closed under summands has a pointwise least covering.** -/
theorem least_add (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (hU : AddClosed (U : Set O)) :
    ∃ f, ACov R n U f ∧ ∀ g, ACov R n U g → ∀ x ∈ U, f x ≤ g x := by
  obtain ⟨η, tm, s⟩ := exists_fr hR n2 n3 hU
  obtain ⟨e, m⟩ := exists_lexMin (Fr.cv_of_cov s.F (f := id) ⟨fun _ _ _ _ h => h, fun _ => rfl, fun _ _ _ _ _ _ h => h, fun _ _ h => h,
    fun _ _ _ _ _ _ _ h => h⟩)
  obtain ⟨f, hf, ef⟩ := s.cov_of_cv m.1
  refine ⟨f, hf, fun g hg x hx => ?_⟩
  obtain ⟨i, rfl⟩ := (s.F.rng x).1 hx
  rw [ef]; exact s.lexMin_le m (Fr.cv_of_cov s.F hg) i

/-- **Minimal coverings are unique.** -/
theorem unique_add (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (hU : AddClosed (U : Set O)) {f g : O → O}
    (mf : AMin R n U f) (mg : AMin R n U g) : ∀ x ∈ U, f x = g x := by
  obtain ⟨e, he, le⟩ := least_add hR n2 n3 hU
  exact fun x hx => ((mf.2 e he (le f mf.1) x hx).antisymm (le f mf.1 x hx)).trans ((le g mg.1 x hx).antisymm (mg.2 e he (le g mg.1) x hx))

#print axioms least_add
#print axioms unique_add

end LogicUnity.CrossRepo.RoadWallsAddUnique
