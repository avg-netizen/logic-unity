import LogicUnity.CrossRepo.RoadWalls3Patterns
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Order 3: minimal coverings are unique

`least`: a pattern of order 3 that has a covering in pure R₃ has one that lies pointwise below all others. Together with exactness
(`RoadWalls3Patterns.min_exact`) this is Carlson's theorem on isominimal copies for order 3 (`isoCopy_three`).

Let `f` be the covering that is least in the lexicographic order, `g` any covering, `v` the first point with `g v < f v`. Below `v`
we have `f ≤ g`. We look for a covering `G ≤ g` that is `f` below `v` (`repair`); it contradicts the choice of `f`.
Take `f` below `v` and `g` from `v` on. Only the third row can fail: `z ≤₃ r`, `f z < g z`, and not `g z ≤₂ f r`. Then the points
`f s`, `r ≤₁ s`, have copies cofinal below `g z`, by `≤₂` also cofinal below `g r`, and `r` and all `s` go there.
This needs that `f c ≤ g c` for the last `c` with `z ≤ₖ c`, `k = 1, 2` (`reach`). If this fails, take the first such `z`: then `repair` works
below `z`, and the new covering has a copy below `f z`, so `f` was not least (`lower_one`, `lower_two`).

Only the rows one to three are used, so the proof is stated for them in pure Rₙ, `n ≥ 3`. Nothing is said on the rows from four on.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Unique

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsDef RoadWalls3Patterns

abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {ι : Type} [LinearOrder ι] [Fintype ι] {P : Rel ι} {R : Rows} {n : ℕ}

section Copies

/-- `e` on the parameters `A`, `w` elsewhere. -/
noncomputable def glue (A : ι → Prop) (e w : ι → O) (i : ι) : O := if A i then e i else w i

/-- A copy of the points of `B` over the parameters `A`; those in `Q` lie above the last parameter; those in `L` are `≤₁` all later points. -/
def Copy (P : Rel ι) (R : Rows) (A B Q L : ι → Prop) : Stmt (ι ⊕ Unit) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ ((∀ j, Q j → v (.inr ()) < w j) ∧ Good P R (fun j => A j ∨ B j) (glue A (fun i => v (.inl i)) w)) ∧
    ∀ j, L j → ∀ z : Unit → O, (∀ j, z j < β) → w j < z () → R 1 (w j) (z ())

lemma sg_good_n (n3 : 3 ≤ n) {n' : Type} (S : ι → Prop) (g : ι → n') : Sg R n 0 n' fun _ v => Good P R S (fun i => v (g i)) := by
  refine Sg.all fun i => Sg.all fun j => Sg.imp _ fun _ => (Sg.lt _ _).and (Sg.all fun k => Sg.imp _ fun _ => ?_)
  exact Sg.row (by omega) _ _

lemma sg_body (n3 : 3 ≤ n) (A B Q : ι → Prop) : Sg R n 0 ((ι ⊕ Unit) ⊕ ι) fun _ v =>
    (∀ j, Q j → v (.inl (.inr ())) < v (.inr j)) ∧ Good P R (fun j => A j ∨ B j) (glue A (fun i => v (.inl (.inl i))) fun j => v (.inr j)) := by
  refine (Sg.all fun j => Sg.imp _ fun _ => Sg.lt _ _).and ?_
  refine (sg_good_n n3 _ fun i => if A i then Sum.inl (Sum.inl i) else Sum.inr i).congr fun _ v _ _ => iff_of_eq (congrArg _ ?_)
  funext i; unfold glue; split <;> rfl

lemma sg_copy1 (n3 : 3 ≤ n) (A B Q : ι → Prop) : Sg R n 1 (ι ⊕ Unit) (Copy P R A B Q fun _ => False) :=
  Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Q j → v (.inl (.inr ())) < v (.inr j)) ∧
      Good P R (fun j => A j ∨ B j) (glue A (fun i => v (.inl (.inl i))) fun j => v (.inr j))) (sg_body n3 A B Q).zero_not)
    fun β v _ _ => by simp only [Copy, false_imp_iff, implies_true, and_true]; rfl

lemma sg_copy2 (n3 : 3 ≤ n) (A B Q L : ι → Prop) : Sg R n 2 (ι ⊕ Unit) (Copy P R A B Q L) := by
  refine Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun β v => ((∀ j, Q j → v (.inl (.inr ())) < v (.inr j)) ∧
      Good P R (fun j => A j ∨ B j) (glue A (fun i => v (.inl (.inl i))) fun j => v (.inr j))) ∧
      ∀ j, L j → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr j) < z () → R 1 (v (.inr j)) (z ())) ?_)
    fun β v _ _ => by simp only [Copy]; rfl
  refine Pg.and (Pg.of_sg (sg_body n3 A B Q)) (Pg.all fun j => Pg.imp _ fun _ => ?_)
  refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr j)) < v (Sum.inr ()) →
      R 1 (v (Sum.inl (Sum.inr j))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl
  refine Sg.congr (Sg.or (Sg.lt (.inl (.inr j)) (.inr ())).zero_not
      (Sg.row (R := R) (n := n) (k := 1) (by omega) (.inl (.inr j)) (.inr ()))) fun _ _ _ _ => ?_
  tauto

/-- The parameters, zero elsewhere. -/
noncomputable def par (A : ι → Prop) (e : ι → O) (q : O) : ι ⊕ Unit → O := Sum.elim (fun i => if A i then e i else 0) fun _ => q

lemma par_lt {A : ι → Prop} {e : ι → O} {q a : O} (hA : ∀ i, A i → e i < a) (hq : q < a) : ∀ i, par A e q i < a := by
  rintro (i | _)
  · simp only [par, Sum.elim_inl]; split
    · exact hA _ ‹_›
    · exact (zero_le).trans_lt hq
  · exact hq

lemma glue_par (A : ι → Prop) (e w : ι → O) (q : O) : glue A (fun i => par A e q (.inl i)) w = glue A e w := by
  funext i; unfold glue; split
  · simp [par, *]
  · rfl

/-- The points themselves are a copy below `y`. -/
lemma copy_self (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) {A B Q L : ι → Prop} {e : ι → O} {q y : O} (hq : q < y) (hB : ∀ i, B i → e i < y)
    (hQ : ∀ i, Q i → B i ∧ q < e i) (hL : ∀ i, L i → B i ∧ R 1 (e i) y) (hg : Good P R (fun j => A j ∨ B j) e) :
    Copy P R A B Q L y (par A e q) := by
  refine ⟨fun i => if B i then e i else 0, fun j => ?_, ⟨fun j hj => ?_, ?_⟩, fun j hj z hz hjz => ?_⟩
  · dsimp only; split
    · exact hB _ ‹_›
    · exact (zero_le).trans_lt hq
  · simpa [(hQ j hj).1, par] using (hQ j hj).2
  · rw [glue_par]
    have e' : ∀ i, (A i ∨ B i) → glue A e (fun i => if B i then e i else 0) i = e i := fun i hi => by
      unfold glue; split
      · rfl
      · simp [hi.resolve_left ‹_›]
    rintro i j ⟨hi, hj, ij⟩
    rw [e' i hi, e' j hj]
    exact hg i j ⟨hi, hj, ij⟩
  · simp only [(hL j hj).1, if_true] at hjz ⊢
    exact rowOne_between h (by omega) hjz.le (hz ()).le (hL j hj).2

/-- Copies below `a ≤₁ y`. -/
lemma copy_one (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) {A B Q : ι → Prop} {e : ι → O} {q a y : O} (ay : R 1 a y) (hq : q < a)
    (hA : ∀ i, A i → e i < a) (hB : ∀ i, B i → e i < y) (hQ : ∀ i, Q i → B i ∧ q < e i) (hg : Good P R (fun j => A j ∨ B j) e) :
    Copy P R A B Q (fun _ => False) a (par A e q) :=
  (Sg.transfer h le_rfl (by omega) (sg_copy1 n3 A B Q) ((zero_le).trans_lt hq) ay (par_lt hA hq)).mpr
    (copy_self h n3 (hq.trans_le (presented_row_le h (by omega) ay)) hB hQ (fun _ => False.elim) hg)

/-- Copies below `a ≤₂ y`, with links. -/
lemma copy_two (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) {A B L : ι → Prop} {e : ι → O} {a y : O} (ay : R 2 a y) (lt : a < y)
    (hA : ∀ i, A i → e i < a) (hB : ∀ i, B i → e i < y) (hL : ∀ i, L i → B i ∧ R 1 (e i) y) (hg : Good P R (fun j => A j ∨ B j) e) :
    ∃ w : ι → O, (∀ j, w j < a) ∧ Good P R (fun j => A j ∨ B j) (glue A e w) ∧ ∀ j, L j → R 1 (w j) a := by
  have lim : Order.IsSuccLimit a := strict_row_source_isLimit h (by omega) (show 2 ≤ n by omega) lt ay
  have h0 : 0 < a := lim.bot_lt
  obtain ⟨w, w1, ⟨-, w2⟩, w3⟩ := (Sg.transfer h (by omega) (by omega) (sg_copy2 n3 A B (fun _ => False) L) h0 ay (par_lt hA h0)).mpr
    (copy_self h n3 (h0.trans lt) hB (fun _ => False.elim) hL hg)
  rw [glue_par] at w2
  refine ⟨w, w1, w2, fun j hj => ?_⟩
  refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne h (by omega) (w1 j) fun y hy => ?_
  have hz := lim.succ_lt (max_lt hy (w1 j))
  have lz := Order.lt_succ (max y (w j))
  exact ⟨_, (le_max_left _ _).trans_lt lz, hz, w3 j hj (fun _ => _) (fun _ => hz) ((le_max_right _ _).trans_lt lz)⟩

/-- Copies of points above `a ≤₁ y` are cofinal below every `b` with `a ≤₂ b`. -/
lemma copy_up (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) {A B : ι → Prop} {e : ι → O} {a b y : O} (ay : R 1 a y) (ab : R 2 a b) (h0 : 0 < a)
    (hA : ∀ i, A i → e i < a) (hB : ∀ i, B i → a ≤ e i ∧ e i < y) (hg : Good P R (fun j => A j ∨ B j) e) {q : O} (hq : q < b) :
    ∃ w : ι → O, (∀ j, w j < b) ∧ (∀ j, B j → q < w j) ∧ Good P R (fun j => A j ∨ B j) (glue A e w) := by
  have st : Pg R n 2 (ι ⊕ Unit) fun β v => ∀ q : Unit → O, (∀ j, q j < β) →
      Copy P R A B B (fun _ => False) β (Sum.elim (fun i => v (.inl i)) q) := by
    refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun β v => Copy P R A B B (fun _ => False) β
      (v ∘ Sum.elim (fun i => .inl (.inl i)) .inr)) (Sg.reindex _ (sg_copy1 n3 A B B))) fun β v _ _ => ?_
    refine forall_congr' fun q => forall_congr' fun _ => iff_of_eq (congrArg _ ?_)
    funext i; rcases i with i | i <;> rfl
  have e0 : ∀ q : Unit → O, Sum.elim (fun i => par A e 0 (.inl i)) q = par A e (q ()) := fun q => by
    funext i; rcases i with i | i <;> rfl
  have := (Pg.transfer h (by omega) (by omega) st h0 ab (par_lt hA h0)).mp (fun q hq => by
    rw [e0]
    exact copy_one h n3 ay (hq ()) hA (fun i hi => (hB i hi).2) (fun i hi => ⟨hi, (hq ()).trans_le (hB i hi).1⟩) hg) (fun _ => q) fun _ => hq
  rw [e0] at this
  obtain ⟨w, w1, ⟨w2, w3⟩, -⟩ := this
  exact ⟨w, w1, w2, by rwa [glue_par] at w3⟩

end Copies

/-- `c` is the last point with `z ≤ₖ c`. -/
def Top (P : Rel ι) (k : ℕ) (z c : ι) : Prop := P k z c ∧ ∀ i, P k z i → i ≤ c

variable [Row3 P] [Row3 R]

lemma exists_top {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3) (z : ι) : ∃ c, Top P k z c := by
  have ne : (Finset.univ.filter fun i : ι => P k z i).Nonempty := ⟨z, by simpa using Row3.refl k1 k3 z⟩
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  exact ⟨c, by simpa using hc, fun i hi => hm i (by simpa using hi)⟩

/-- A covering, from its strict part. -/
lemma cov_of (L : Laws P) {G : ι → O} (hG : ∀ i j : ι, i < j → G i < G j ∧ ∀ k, 1 ≤ k → k ≤ 3 → P k i j → R k (G i) (G j)) : Cov P R G := by
  refine ⟨fun i j ij => (hG i j ij).1, fun i j k k1 k3 r => ?_⟩
  rcases (L.le (Row3.dn le_rfl k1 k3 r)).eq_or_lt with rfl | xy
  · exact Row3.refl k1 k3 _
  · exact (hG i j xy).2 k k1 k3 r

lemma good_of {f : ι → O} (hf : Cov P R f) (S : ι → Prop) : Good P R S f :=
  fun i j h => ⟨hf.1 h.2.2, fun k hk => hf.2 i j _ (by omega) (by omega) hk⟩

lemma good_row {S : ι → Prop} {g : ι → O} (h : Good P R S g) {i j : ι} (hi : S i) (hj : S j) (ij : i < j) {k : ℕ}
    (k1 : 1 ≤ k) (k3 : k ≤ 3) (r : P k i j) : R k (g i) (g j) := by
  have := (h i j ⟨hi, hj, ij⟩).2 ⟨k - 1, by omega⟩
  simp only [show k - 1 + 1 = k by omega] at this
  exact this r

section Repair
variable {f g : ι → O} {v : ι}

/-- **The repair.** A covering that is `f` below `v` and nowhere above `g`. -/
theorem repair (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (hf : Cov P R f) (hg : Cov P R g) (fg : ∀ i < v, f i ≤ g i)
    (h1 : ∀ z < v, f z < g z → ∀ r, v ≤ r → P 1 z r → ∀ c, Top P 1 z c → g z ≤ f c ∧ f c ≤ g c)
    (h2 : ∀ z < v, f z < g z → ∀ r, v ≤ r → P 2 z r → ∀ c, Top P 2 z c → g z ≤ f c ∧ f c ≤ g c)
    (h3 : ∀ z < v, f z < g z → ∀ r, v ≤ r → P 3 z r → g z ≤ f r) :
    ∃ G : ι → O, Cov P R G ∧ (∀ i < v, G i = f i) ∧ ∀ i, G i ≤ g i := by
  have tr1 : ∀ {x y z : O}, R 1 x y → R 1 y z → R 1 x z := fun a b => Row3.tr le_rfl (by omega) a b
  have tr2 : ∀ {x y z : O}, R 2 x y → R 2 y z → R 2 x z := fun a b => Row3.tr (by omega) (by omega) a b
  have tr3 : ∀ {x y z : O}, R 3 x y → R 3 y z → R 3 x z := fun a b => Row3.tr (by omega) (by omega) a b
  have bet : ∀ {x y z : O}, x ≤ y → y ≤ z → R 1 x z → R 1 x y := fun a b => rowOne_between h (by omega) a b
  have res2 : ∀ {x y z : O}, x ≤ y → R 2 x z → R 1 y z → R 2 x y := fun a b c =>
    R3FirstLaws.row_succ_respects h (show 1 ≤ 1 by omega) (show 1 ≤ n by omega) (by omega) a b c
  have res3 : ∀ {x y z : O}, x ≤ y → R 3 x z → R 2 y z → R 3 x y := fun a b c =>
    R3FirstLaws.row_succ_respects h (show 1 ≤ 2 by omega) (show 2 ≤ n by omega) (by omega) a b c
  -- the old place of `z` is `≤₁`, `≤₂` the new one
  have gz1 : ∀ z < v, f z < g z → ∀ r, v ≤ r → P 1 z r → ∀ i, P 1 z i → g z ≤ f i → R 1 (g z) (f i) := by
    intro z zv zz r vr zr i zi le
    obtain ⟨c, hc⟩ := exists_top (P := P) le_rfl (by omega) z
    obtain ⟨-, b⟩ := h1 z zv zz r vr zr c hc
    exact bet le ((hf.1.monotone (hc.2 i zi)).trans b) (hg.2 _ _ 1 le_rfl (by omega) hc.1)
  have mix1 : ∀ i < v, ∀ j, v ≤ j → P 1 i j → R 1 (f i) (g j) := by
    intro i iv j vj r
    rcases (fg i iv).eq_or_lt with e | lt
    · rw [e]; exact hg.2 _ _ 1 le_rfl (by omega) r
    obtain ⟨c, hc⟩ := exists_top (P := P) le_rfl (by omega) i
    exact tr1 (bet lt.le (h1 i iv lt j vj r c hc).1 (hf.2 _ _ 1 le_rfl (by omega) hc.1)) (hg.2 _ _ 1 le_rfl (by omega) r)
  have mix2 : ∀ i < v, ∀ j, v ≤ j → P 2 i j → R 2 (f i) (g j) := by
    intro i iv j vj r
    rcases (fg i iv).eq_or_lt with e | lt
    · rw [e]; exact hg.2 _ _ 2 (by omega) (by omega) r
    obtain ⟨c, hc⟩ := exists_top (P := P) (k := 2) (by omega) (by omega) i
    have a := (h2 i iv lt j vj r c hc).1
    refine tr2 (res2 lt.le (hf.2 _ _ 2 (by omega) (by omega) hc.1) ?_) (hg.2 _ _ 2 (by omega) (by omega) r)
    exact gz1 i iv lt j vj (Row3.dn le_rfl (by omega) (by omega) r) c (Row3.dn le_rfl (by omega) (by omega) hc.1) a
  let H : ι → O := fun i => if i < v then f i else g i
  have Hl : ∀ i, i < v → H i = f i := fun i hi => if_pos hi
  have Hr : ∀ i, v ≤ i → H i = g i := fun i hi => if_neg hi.not_gt
  have Hg : ∀ i, H i ≤ g i := fun i => by
    rcases lt_or_ge i v with hi | hi
    · rw [Hl i hi]; exact fg i hi
    · exact (Hr i hi).le
  have Hm : ∀ i j, i < j → H i < H j := fun i j ij => by
    rcases lt_or_ge j v with hj | hj
    · rw [Hl i (ij.trans hj), Hl j hj]; exact hf.1 ij
    · rw [Hr j hj]; exact (Hg i).trans_lt (hg.1 ij)
  have H1 : ∀ i j, P 1 i j → R 1 (H i) (H j) := fun i j r => by
    have ij := L.le r
    rcases lt_or_ge j v with hj | hj
    · rw [Hl i (ij.trans_lt hj), Hl j hj]; exact hf.2 _ _ 1 le_rfl (by omega) r
    · rcases lt_or_ge i v with hi | hi
      · rw [Hl i hi, Hr j hj]; exact mix1 i hi j hj r
      · rw [Hr i hi, Hr j hj]; exact hg.2 _ _ 1 le_rfl (by omega) r
  -- the points where row three fails
  let Bad : ι → ι → Prop := fun z r => z < v ∧ v ≤ r ∧ f z < g z ∧ P 3 z r ∧ ¬ R 2 (g z) (f r)
  have copies : ∀ r, (∃ z, Bad z r) → ∃ (z : ι) (w : ι → O), Bad z r ∧ (∀ j, w j < g r) ∧ (∀ j, P 1 r j → ∀ i < r, H i < w j) ∧
      Good P R (fun j => (j < v ∧ f j < g z) ∨ P 1 r j) (glue (fun j => j < v ∧ f j < g z) f w) := by
    rintro r ⟨z, zv, vr, zz, zr, nr⟩
    have zr2 : P 2 z r := Row3.dn (by omega) (by omega) (by omega) zr
    obtain ⟨t, ht⟩ := exists_top (P := P) (k := 2) (by omega) (by omega) z
    obtain ⟨-, b2⟩ := h2 z zv zz r vr zr2 t ht
    have b3 := h3 z zv zz r vr zr
    have gt2 : R 2 (g z) (g t) := hg.2 _ _ 2 (by omega) (by omega) ht.1
    have rt : f r ≤ g t := (hf.1.monotone (ht.2 r zr2)).trans b2
    have ne : (Finset.univ.filter fun i : ι => i < r).Nonempty := ⟨z, by simpa using zv.trans_le vr⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ H ne
    have cr : c < r := by simpa using hc
    obtain ⟨w, w1, w2, w3⟩ := copy_up (P := P) h n3 (A := fun j => j < v ∧ f j < g z) (B := fun j => P 1 r j) (e := f)
      (Row3.dn le_rfl (by omega) (by omega) gt2) (hg.2 _ _ 2 (by omega) (by omega) zr2) ((zero_le).trans_lt zz) (fun i hi => hi.2)
      (fun i hi => ⟨b3.trans (hf.1.monotone (L.le hi)), lt_of_not_ge fun le =>
        nr (res2 b3 gt2 (bet rt le (hf.2 _ _ 1 le_rfl (by omega) hi)))⟩) (good_of hf _) (q := H c) ((Hg c).trans_lt (hg.1 cr))
    exact ⟨z, w, ⟨zv, vr, zz, zr, nr⟩, w1, fun j hj i ir => (hmax i (by simpa using ir)).trans_lt (w2 j hj), w3⟩
  choose! Z W hZ W1 W2 W3 using copies
  let mv : ι → Prop := fun j => ∃ r, (∃ z, Bad z r) ∧ P 1 r j
  have root : ∀ j, mv j → ∃ r, (∃ z, Bad z r) ∧ P 1 r j ∧ ∀ r', (∃ z, Bad z r') → P 1 r' j → r ≤ r' := by
    intro j hj
    have ne : (Finset.univ.filter fun r : ι => (∃ z, Bad z r) ∧ P 1 r j).Nonempty := by
      obtain ⟨y, hy⟩ := hj; exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
    have hy' : (∃ z, Bad z y) ∧ P 1 y j := by simpa using hy
    exact ⟨y, hy'.1, hy'.2, fun y' a b => hmin y' (by simpa using And.intro a b)⟩
  choose! ρ r1 r2 r3 using root
  let G : ι → O := fun j => if mv j then W (ρ j) j else H j
  have Gm : ∀ j, mv j → G j = W (ρ j) j := fun j hj => if_pos hj
  have Gs : ∀ j, ¬ mv j → G j = H j := fun j hj => if_neg hj
  have rle : ∀ j, mv j → ρ j ≤ j := fun j hj => L.le (r2 j hj)
  have vr : ∀ j, mv j → v ≤ ρ j := fun j hj => (hZ _ (r1 j hj)).2.1
  have GH : ∀ j, G j ≤ H j := fun j => by
    by_cases hj : mv j
    · rw [Gm j hj, Hr j ((vr j hj).trans (rle j hj))]; exact (W1 _ (r1 j hj) j).le.trans (hg.1.monotone (rle j hj))
    · exact (Gs j hj).le
  refine ⟨G, cov_of L fun i j ij => ?_, fun i hi => ?_, fun i => (GH i).trans (Hg i)⟩
  swap
  · rw [Gs i fun hm => ((vr i hm).trans (rle i hm)).not_gt hi, Hl i hi]
  by_cases hj : mv j
  · obtain ⟨zv, vρ, zz, zρ, nρ⟩ := hZ _ (r1 j hj)
    set z := Z (ρ j)
    have good := W3 _ (r1 j hj)
    have val : ∀ x, ρ j ≤ x → glue (fun j => j < v ∧ f j < g z) f (W (ρ j)) x = W (ρ j) x := fun x hx =>
      if_neg fun c => (vρ.trans hx).not_gt c.1
    rw [Gm j hj]
    by_cases hi : ρ j ≤ i
    · have ri : P 1 (ρ j) i := L.bet hi ij.le (r2 j hj)
      have mi : mv i := ⟨_, r1 j hj, ri⟩
      have le := r3 i mi _ (r1 j hj) ri
      have e : ρ i = ρ j := le_antisymm le
        (r3 j hj _ (r1 i mi) (Row3.tr le_rfl (by omega) (L.bet le hi (r2 i mi)) (r2 j hj)))
      rw [Gm i mi, e]
      have a := (good i j ⟨.inr ri, .inr (r2 j hj), ij⟩).1
      rw [val i hi, val j (rle j hj)] at a
      refine ⟨a, fun k k1 k3 r => ?_⟩
      have b := good_row good (.inr ri) (.inr (r2 j hj)) ij k1 k3 r
      rwa [val i hi, val j (rle j hj)] at b
    · have iρ : i < ρ j := lt_of_not_ge hi
      have lt : H i < W (ρ j) j := W2 _ (r1 j hj) j (r2 j hj) i iρ
      refine ⟨(GH i).trans_lt lt, fun k k1 k3 r => ?_⟩
      have k1ρ : P 1 i (ρ j) := L.bet iρ.le (rle j hj) (Row3.dn le_rfl k1 k3 r)
      have ni : ¬ mv i := fun mi => ((rle i mi).trans_lt iρ).not_ge
        (r3 j hj _ (r1 i mi) (Row3.tr le_rfl (by omega) (Row3.tr le_rfl (by omega) (r2 i mi) k1ρ) (r2 j hj)))
      rw [Gs i ni]
      have H1ρ : R 1 (H i) (g (ρ j)) := by have := H1 _ _ k1ρ; rwa [Hr _ vρ] at this
      rcases k1.eq_or_lt with rfl | k2
      · exact bet lt.le (W1 _ (r1 j hj) j).le H1ρ
      have k2ρ : P 2 i (ρ j) := L.resp le_rfl (by omega) iρ.le (Row3.dn (by omega) k2 k3 r) (r2 j hj)
      have nz : z ≤ i → g z ≤ f i → ¬ R 2 (g z) (f i) := fun _ _ c => nρ (tr2 c (hf.2 _ _ 2 (by omega) (by omega) k2ρ))
      have iv : i < v := by
        by_contra hv
        have vi := le_of_not_gt hv
        have zi : P 3 z i := L.resp (by omega) (by omega) (zv.le.trans vi) zρ k2ρ
        exact iρ.not_ge (r3 j hj i ⟨z, zv, vi, zz, zi, nz (zv.le.trans vi) (h3 z zv zz i vi zi)⟩ (Row3.dn le_rfl k1 k3 r))
      have ia : f i < g z := by
        by_contra hz
        have hz := le_of_not_gt hz
        have zi : z < i := hf.1.lt_iff_lt.1 (zz.trans_le hz)
        have zi3 : P 3 z i := L.resp (by omega) (by omega) zi.le zρ k2ρ
        rw [Hl i iv] at H1ρ
        exact nz zi.le hz (res2 hz (hg.2 _ _ 2 (by omega) (by omega) (Row3.dn (by omega) (by omega) (by omega) zi3))
          (bet (fg i iv) (hg.1 iρ).le H1ρ))
      have b := good_row good (.inl ⟨iv, ia⟩) (.inr (r2 j hj)) ij k1 k3 r
      rw [val j (rle j hj)] at b
      rw [show glue (fun j => j < v ∧ f j < g z) f (W (ρ j)) i = f i from if_pos ⟨iv, ia⟩] at b
      rw [Hl i iv]; exact b
  · rw [Gs j hj]
    refine ⟨(GH i).trans_lt (Hm i j ij), fun k k1 k3 r => ?_⟩
    have ni : ¬ mv i := fun mi => hj ⟨_, r1 i mi, Row3.tr le_rfl (by omega) (r2 i mi) (Row3.dn le_rfl k1 k3 r)⟩
    rw [Gs i ni]
    rcases lt_or_ge j v with jv | vj
    · rw [Hl i (ij.trans jv), Hl j jv]; exact hf.2 _ _ k k1 k3 r
    rcases lt_or_ge i v with iv | vi
    swap
    · rw [Hr i vi, Hr j vj]; exact hg.2 _ _ k k1 k3 r
    rw [Hl i iv, Hr j vj]
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact mix1 i iv j vj r
    · exact mix2 i iv j vj r
    rcases (fg i iv).eq_or_lt with e | lt
    · rw [e]; exact hg.2 _ _ 3 (by omega) (by omega) r
    have nb : R 2 (g i) (f j) := by
      by_contra nb
      exact hj ⟨j, ⟨i, iv, vj, lt, r, nb⟩, Row3.refl le_rfl (by omega) j⟩
    exact tr3 (res3 lt.le (hf.2 _ _ 3 (by omega) (by omega) r) nb) (hg.2 _ _ 3 (by omega) (by omega) r)

end Repair

section Lower
variable {f G : ι → O} {s : ι}

/-- The points of `M` move below `f s`. -/
lemma lower (L : Laws P) (hf : Cov P R f) {M : ι → Prop} (Ms : M s) (M1 : ∀ j, M j → P 1 s j)
    (Md : ∀ i j, s ≤ i → i ≤ j → M j → M i) {w : ι → O} (w1 : ∀ j, w j < f s)
    (w2 : Good P R (fun j => j < s ∨ M j) (glue (· < s) f w))
    (out : ∀ i j, M i → ¬ M j → i < j → ∀ k, 1 ≤ k → k ≤ 3 → P k i j → k = 1 ∧ R 1 (w i) (f s)) :
    ∃ F, Cov P R F ∧ (∀ i < s, F i = f i) ∧ F s < f s := by
  let F : ι → O := fun i => if M i then w i else f i
  have Fm : ∀ i, M i → F i = w i := fun i hi => if_pos hi
  have Fn : ∀ i, ¬ M i → F i = f i := fun i hi => if_neg hi
  have low : ∀ i < s, ¬ M i := fun i hi hm => (L.le (M1 i hm)).not_gt hi
  have e : ∀ j, (j < s ∨ M j) → glue (· < s) f w j = F j := fun j hj => by
    unfold glue
    rcases lt_or_ge j s with h | h
    · rw [if_pos h, Fn j (low j h)]
    · rw [if_neg h.not_gt, Fm j (hj.resolve_left h.not_gt)]
  refine ⟨F, cov_of L fun i j ij => ?_, fun i hi => Fn i (low i hi), by rw [Fm s Ms]; exact w1 s⟩
  by_cases hj : j < s ∨ M j
  · have hi : i < s ∨ M i := by
      rcases lt_or_ge i s with h | h
      · exact .inl h
      · exact .inr (Md i j h ij.le (hj.resolve_left (h.trans ij.le).not_gt))
    rw [← e i hi, ← e j hj]
    exact ⟨(w2 i j ⟨hi, hj, ij⟩).1, fun k k1 k3 r => good_row w2 hi hj ij k1 k3 r⟩
  obtain ⟨sj, nj⟩ := not_or.1 hj
  rw [Fn j nj]
  by_cases hi : M i
  · rw [Fm i hi]
    refine ⟨(w1 i).trans_le (hf.1.monotone (le_of_not_gt sj)), fun k k1 k3 r => ?_⟩
    obtain ⟨rfl, a⟩ := out i j hi nj ij k k1 k3 r
    exact Row3.tr le_rfl (by omega) a (hf.2 _ _ 1 le_rfl (by omega) (Row3.tr le_rfl (by omega) (M1 i hi) r))
  · rw [Fn i hi]
    exact ⟨hf.1 ij, fun k k1 k3 r => hf.2 _ _ k k1 k3 r⟩

variable (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (hf : Cov P R f) (hG : Cov P R G) (eq : ∀ i < s, G i = f i)
include L h n3 hf hG eq

lemma good_glue {M : ι → Prop} {w : ι → O} (hw : Good P R (fun j => j < s ∨ M j) (glue (· < s) G w)) :
    Good P R (fun j => j < s ∨ M j) (glue (· < s) f w) := by
  have : glue (· < s) G w = glue (· < s) f w := by
    funext i; unfold glue; split
    · exact eq i ‹_›
    · rfl
  rwa [← this]

theorem lower_one {c : ι} (hc : Top P 1 s c) {y : O} (sy : R 1 (f s) y) (lt : f s < y) (cy : G c < y) :
    ∃ F, Cov P R F ∧ (∀ i < s, F i = f i) ∧ F s < f s := by
  have lim : Order.IsSuccLimit (f s) := strict_row_source_isLimit h (show 1 ≤ 1 by omega) (show 1 ≤ n by omega) lt sy
  obtain ⟨w, w1, ⟨-, w2⟩, -⟩ := copy_one (P := P) h n3 (A := (· < s)) (B := fun j => P 1 s j) (Q := fun _ => False) (e := G) sy lim.bot_lt
    (fun i hi => by rw [eq i hi]; exact hf.1 hi) (fun i hi => (hG.1.monotone (hc.2 i hi)).trans_lt cy) (fun _ => False.elim) (good_of hG _)
  rw [glue_par] at w2
  refine lower L hf (M := fun j => P 1 s j) hc'.1 (fun _ => id) (fun i j si ij hj => L.bet si ij hj) w1 (good_glue L h n3 hf hG eq w2)
    fun i j hi hj ij k k1 k3 r => (hj (Row3.tr le_rfl (by omega) hi (Row3.dn le_rfl k1 k3 r))).elim
  where hc' : P 1 s s ∧ True := ⟨Row3.refl le_rfl (by omega) s, trivial⟩

theorem lower_two {t : ι} (ht : Top P 2 s t) {y : O} (sy : R 2 (f s) y) (lt : f s < y) (ty : G t < y) :
    ∃ F, Cov P R F ∧ (∀ i < s, F i = f i) ∧ F s < f s := by
  let M : ι → Prop := fun j => P 1 s j ∧ (j ≤ t ∨ ∃ i, i ≤ t ∧ ¬ R 1 (G i) y ∧ P 1 i j)
  have st : s ≤ t := L.le (Row3.dn le_rfl (by omega) (by omega) ht.1)
  have My : ∀ j, M j → G j < y := by
    rintro j ⟨-, hj | ⟨i, it, ni, ij⟩⟩
    · exact (hG.1.monotone hj).trans_lt ty
    · exact lt_of_not_ge fun le => ni (rowOne_between h (by omega) ((hG.1.monotone it).trans ty.le) le (hG.2 _ _ 1 le_rfl (by omega) ij))
  obtain ⟨w, w1, w2, w3⟩ := copy_two (P := P) h n3 (A := (· < s)) (B := M) (L := fun j => M j ∧ R 1 (G j) y) (e := G) sy lt
    (fun i hi => by rw [eq i hi]; exact hf.1 hi) My (fun _ => id) (good_of hG _)
  refine lower L hf (M := M) ⟨Row3.refl le_rfl (by omega) s, .inl st⟩ (fun _ hj => hj.1) (fun i j si ij hj => ⟨L.bet si ij hj.1, ?_⟩) w1
    (good_glue L h n3 hf hG eq w2) fun i j hi hj ij k k1 k3 r => ?_
  · rcases le_or_gt i t with it | ti
    · exact .inl it
    · obtain ⟨x, xt, nx, xj⟩ := hj.2.resolve_left (ti.trans_le ij).not_ge
      exact .inr ⟨x, xt, nx, L.bet (xt.trans ti.le) ij xj⟩
  · have r' : P 1 i j := Row3.dn le_rfl k1 k3 r
    have sj : P 1 s j := Row3.tr le_rfl (by omega) hi.1 r'
    have it : i ≤ t := by
      by_contra ti
      obtain ⟨x, xt, nx, xi⟩ := hi.2.resolve_left ti
      exact hj ⟨sj, .inr ⟨x, xt, nx, Row3.tr le_rfl (by omega) xi r'⟩⟩
    have li : R 1 (G i) y := by
      by_contra ni
      exact hj ⟨sj, .inr ⟨i, it, ni, r'⟩⟩
    refine ⟨?_, w3 i ⟨hi, li⟩⟩
    by_contra kne
    have tj : t < j := lt_of_not_ge fun le => hj ⟨sj, .inl le⟩
    have si : P 2 s i := L.resp le_rfl (by omega) (L.le hi.1) ht.1 (L.bet it tj.le r')
    exact tj.not_ge (ht.2 j (Row3.tr (by omega) (by omega) si (Row3.dn (by omega) (by omega) k3 r)))

end Lower

/-- `f` is the lexicographically least covering. -/
def LexMin (P : Rel ι) (R : Rows) (f : ι → O) : Prop := Cov P R f ∧ ∀ F, Cov P R F → ∀ s, (∀ i < s, F i = f i) → ¬ F s < f s

lemma exists_lexMin {g : ι → O} (hg : Cov P R g) : ∃ f, LexMin P R f := by
  obtain ⟨f, hf, hmin⟩ := (wellFounded_lt (α := Lex (ι → O))).has_min {f | Cov P R (ofLex f)} ⟨toLex g, hg⟩
  exact ⟨ofLex f, hf, fun F hF s e l => hmin (toLex F) hF ⟨s, e, l⟩⟩

section Main
variable {f g : ι → O} {v : ι}

/-- Below `v` the last points of `g` are not below those of `f`. -/
theorem reach (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (m : LexMin P R f) (hg : Cov P R g) (fg : ∀ i < v, f i ≤ g i) (gf : g v < f v) :
    ∀ s, s < v → f s < g s → (∀ c, Top P 1 s c → v ≤ c → f c ≤ g c) ∧ ∀ c, Top P 2 s c → v ≤ c → f c ≤ g c := by
  have hf := m.1
  have bet : ∀ {x y z : O}, x ≤ y → y ≤ z → R 1 x z → R 1 x y := fun a b => rowOne_between h (by omega) a b
  have res2 : ∀ {x y z : O}, x ≤ y → R 2 x z → R 1 y z → R 2 x y := fun a b c =>
    R3FirstLaws.row_succ_respects h (show 1 ≤ 1 by omega) (show 1 ≤ n by omega) (by omega) a b c
  have T1 : ∀ {s c y}, Top P 1 s c → R 1 (f s) y → y ≤ f c := fun {s c y} hc r => le_of_not_gt fun lt => by
    obtain ⟨F, a, b, d⟩ := lower_one L h n3 hf hf (fun _ _ => rfl) hc r ((hf.1.monotone (L.le hc.1)).trans_lt lt) lt
    exact m.2 F a s b d
  have T2 : ∀ {s c y}, Top P 2 s c → R 2 (f s) y → y ≤ f c := fun {s c y} hc r => le_of_not_gt fun lt => by
    obtain ⟨F, a, b, d⟩ := lower_two L h n3 hf hf (fun _ _ => rfl) hc r
      ((hf.1.monotone (L.le (Row3.dn le_rfl (by omega) (by omega) hc.1))).trans_lt lt) lt
    exact m.2 F a s b d
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
  intro sv ss
  by_contra con
  -- `d` is the last point where it fails
  have low : ∃ d, v ≤ d ∧ g d < f d ∧ (Top P 1 s d ∨ Top P 2 s d) := by
    rw [not_and_or] at con
    rcases con with con | con <;> push Not at con <;> obtain ⟨c, a, b, d⟩ := con
    exacts [⟨c, b, d, .inl a⟩, ⟨c, b, d, .inr a⟩]
  obtain ⟨d, vd, dd, td⟩ := low
  have sd : P 1 s d := td.elim (·.1) fun t => Row3.dn le_rfl (by omega) (by omega) t.1
  have up : ∀ z < v, ∀ c, v ≤ c → g z ≤ f c := fun z zv c vc => ((hg.1 zv).trans gf).le.trans (hf.1.monotone vc)
  have key : ∀ z < s, f z < g z → P 2 z s → f s < g z → False := by
    intro z zs zz zs2 lt
    have zs1 : P 1 z s := Row3.dn le_rfl (by omega) (by omega) zs2
    have zd : P 1 z d := Row3.tr le_rfl (by omega) zs1 sd
    obtain ⟨c, hc⟩ := exists_top (P := P) le_rfl (by omega) z
    have dc := hc.2 d zd
    have cc := (ih z zs (zs.trans sv) zz).1 c hc (vd.trans dc)
    have zc : R 1 (g z) (f c) := bet (up z (zs.trans sv) c (vd.trans dc)) cc (hg.2 _ _ 1 le_rfl (by omega) hc.1)
    have zd' : g z ≤ f d := up z (zs.trans sv) d vd
    rcases td with td | td
    · have a : R 1 (f s) (g z) := bet lt.le zd' (hf.2 _ _ 1 le_rfl (by omega) sd)
      have b := T1 td (Row3.tr le_rfl (by omega) a zc)
      have e : c = d := le_antisymm (hf.1.le_iff_le.1 b) dc
      subst e
      exact dd.not_ge cc
    · obtain ⟨t, ht⟩ := exists_top (P := P) (k := 2) (by omega) (by omega) z
      have dt := ht.2 d (Row3.tr (by omega) (by omega) zs2 td.1)
      have tt := (ih z zs (zs.trans sv) zz).2 t ht (vd.trans dt)
      have a : R 2 (f s) (g z) := res2 lt.le (hf.2 _ _ 2 (by omega) (by omega) td.1) (bet zd' (hf.1.monotone dc) zc)
      have b := T2 td (Row3.tr (by omega) (by omega) a (hg.2 _ _ 2 (by omega) (by omega) ht.1))
      have e : t = d := le_antisymm (hf.1.le_iff_le.1 (tt.trans b)) dt
      subst e
      exact dd.not_ge tt
  have rep := repair (v := s) L h n3 hf hg fun i hi => fg i (hi.trans sv)
  obtain ⟨G, G1, G2, G3⟩ := rep (by
    intro z zs zz r sr zr c hc
    have vc : v ≤ c := vd.trans (hc.2 d (Row3.tr le_rfl (by omega) (L.bet zs.le sr zr) sd))
    exact ⟨up z (zs.trans sv) c vc, (ih z zs (zs.trans sv) zz).1 c hc vc⟩) (by
    intro z zs zz r sr zr c hc
    rcases le_or_gt v c with vc | cv
    · exact ⟨up z (zs.trans sv) c vc, (ih z zs (zs.trans sv) zz).2 c hc vc⟩
    refine ⟨le_of_not_gt fun lt => ?_, fg c cv⟩
    have sc : s ≤ c := sr.trans (hc.2 r zr)
    exact key z zs zz (L.resp le_rfl (by omega) zs.le hc.1 (L.bet sc (cv.le.trans vd) sd)) ((hf.1.monotone sc).trans_lt lt)) (by
    intro z zs zz r sr zr
    rcases le_or_gt v r with vr | rv
    · exact up z (zs.trans sv) r vr
    refine le_of_not_gt fun lt => ?_
    exact key z zs zz (L.resp le_rfl (by omega) zs.le (Row3.dn (by omega) (by omega) (by omega) zr) (L.bet sr (rv.le.trans vd) sd))
      ((hf.1.monotone sr).trans_lt lt))
  have Gd : G d < f d := (G3 d).trans_lt dd
  have lt : f s < f d := hf.1 (sv.trans_le vd)
  rcases td with td | td
  · obtain ⟨F, a, b, e⟩ := lower_one L h n3 hf G1 G2 td (hf.2 _ _ 1 le_rfl (by omega) td.1) lt Gd
    exact m.2 F a s b e
  · obtain ⟨F, a, b, e⟩ := lower_two L h n3 hf G1 G2 td (hf.2 _ _ 2 (by omega) (by omega) td.1) lt Gd
    exact m.2 F a s b e

/-- **The lexicographically least covering is pointwise least.** -/
theorem lexMin_le (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (m : LexMin P R f) (hg : Cov P R g) : ∀ i, f i ≤ g i := by
  by_contra con
  push Not at con
  have ne : (Finset.univ.filter fun i : ι => g i < f i).Nonempty := by
    obtain ⟨i, hi⟩ := con; exact ⟨i, by simpa using hi⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
  have gf : g v < f v := by simpa using hv
  have fg : ∀ i < v, f i ≤ g i := fun i hi => le_of_not_gt fun lt => (hmin i (by simpa using lt)).not_gt hi
  have up : ∀ z < v, ∀ c, v ≤ c → g z ≤ f c := fun z zv c vc => ((hg.1 zv).trans gf).le.trans (m.1.1.monotone vc)
  have re := reach L h n3 m hg fg gf
  obtain ⟨G, G1, G2, G3⟩ := repair L h n3 m.1 hg fg
    (fun z zv zz r vr zr c hc => ⟨up z zv c (vr.trans (hc.2 r zr)), (re z zv zz).1 c hc (vr.trans (hc.2 r zr))⟩)
    (fun z zv zz r vr zr c hc => ⟨up z zv c (vr.trans (hc.2 r zr)), (re z zv zz).2 c hc (vr.trans (hc.2 r zr))⟩)
    (fun z zv _ r vr _ => up z zv r vr)
  exact m.2 G G1 v G2 ((G3 v).trans_lt gf)

/-- **A pattern of order 3 that has a covering has a pointwise least one.** -/
theorem least (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (hg : Cov P R g) : ∃ f, Cov P R f ∧ ∀ e, Cov P R e → ∀ i, f i ≤ e i := by
  obtain ⟨f, m⟩ := exists_lexMin hg
  exact ⟨f, m.1, fun e he => lexMin_le L h n3 m he⟩

/-- **Minimal coverings are unique.** -/
theorem min_unique (L : Laws P) (h : presents (· ≤ n) false R) (n3 : 3 ≤ n) (mf : Min P R f) (mg : Min P R g) : f = g := by
  obtain ⟨e, he, le⟩ := least L h n3 mf.1
  exact funext fun i => ((mf.2 e he (le f mf.1) i).antisymm (le f mf.1 i)).trans ((le g mg.1 i).antisymm (mg.2 e he (le g mg.1) i))

end Main

#print axioms least

end LogicUnity.CrossRepo.RoadWalls3Unique
