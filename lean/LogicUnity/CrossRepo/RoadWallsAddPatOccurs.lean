import LogicUnity.CrossRepo.RoadWallsAddPat
import LogicUnity.CrossRepo.RoadWallsAddUniqueCore

/-!
# Every pattern of order 2 or 3 with addition occurs

A pattern (`Pattern n tm P`) is given without ordinals: a finite linear order `ι`, for each point `i` the list `tm i` of its terms, and rows `P`.
* `Arith tm`: the laws for sums. The terms are indecomposable (`tm s = [s]`) and do not increase, the order of the points is the lexicographic order
  of the lists, and a point with at least two terms is a sum of two smaller points. `frame_iff`: these are exactly the term lists of the finite
  sets of ordinals that are closed under summands.
* The laws for rows are those of Carlson 2009, Definition 5.6, there for order 2.

`occurs`: for `n = 2, 3` every pattern is the pattern of a finite closed set of ordinals; there is one inside the core that lies pointwise below
all coverings of the pattern. `occurs_iff`: the laws are necessary and sufficient. For order 2 and Carlson's variant of the relations this is
Carlson 2009 (Lemma 15.11 and section 14); a covering is found as there, on points that reflect everything later.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddPat

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat
open PatMat.Add (principal_of_row target_principal)

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {ι : Type} [LinearOrder ι] {η f : ι → O} {tm : ι → List ι} {P : Rel ι} {R : Rows} {n : ℕ} {U : Finset O}

/-- The laws for sums. `tm i` is the list of the terms of the point `i`; `tm i = [i]` says that `i` is indecomposable. -/
structure Arith (tm : ι → List ι) : Prop where
  ent : ∀ i, ∀ s ∈ tm i, tm s = [s]
  srt : ∀ i, (tm i).Pairwise (· ≥ ·)
  lex : ∀ i j, i < j → tm i < tm j
  cl : ∀ i, 2 ≤ (tm i).length → ∃ j l, j < i ∧ l < i ∧ tm i = (tm j).filter (fun t => ∀ u ∈ tm l, u ≤ t) ++ tm l

/-- **A pattern of order `n` with addition.** -/
structure Pattern (n : ℕ) (tm : ι → List ι) (P : Rel ι) : Prop extends Arith tm where
  refl : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ x, P k x x
  tr : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ {x y z}, P k x y → P k y z → P k x z
  dn : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n → ∀ {x y}, P (k + 1) x y → P k x y
  le : ∀ {x y : ι}, P 1 x y → x ≤ y
  bet : ∀ {x y z : ι}, x ≤ y → y ≤ z → P 1 x z → P 1 x y
  resp : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n → ∀ {x y z : ι}, x ≤ y → P (k + 1) x z → P k y z → P (k + 1) x y
  src : ∀ {x y : ι}, P 1 x y → x < y → tm x = [x]
  trg : ∀ {x y : ι}, P 2 x y → x < y → tm y = [y]

/-! ### Sums -/

/-- The order of sums is the lexicographic order. -/
lemma lex_sum {D : ι → Prop} {g : ι → O} (h : Ab D g) : ∀ L M : List ι, L.Pairwise (· ≥ ·) → (∀ s ∈ L, D s) → (∀ s ∈ M, D s) →
    L < M → (L.map g).sum < (M.map g).sum
  | L, [], _, _, _, l => absurd l (List.not_lt_nil L)
  | [], t :: M, _, _, hM, _ => by simpa using h.pos hM (by simp)
  | s :: L, t :: M, sL, hL, hM, l => by
    rcases List.cons_lt_cons_iff.1 l with st | ⟨rfl, l⟩
    · refine (h.lt (hM t (by simp)) fun u hu => ⟨hL u hu, ?_⟩).trans_le (by simp)
      rcases List.mem_cons.1 hu with rfl | hu
      · exact st
      · exact ((List.pairwise_cons.1 sL).1 u hu).trans_lt st
    · have := lex_sum h L M (List.pairwise_cons.1 sL).2 (fun u hu => hL u (by simp [hu])) (fun u hu => hM u (by simp [hu])) (by simpa using l)
      simpa using this

/-- A value is absorbed by a sum with a later point among the terms. -/
lemma absorb_sum {D : ι → Prop} {g : ι → O} (h : Ab D g) {u : ι} : ∀ N : List ι, (∀ t ∈ N, D t) → u ∈ N → ∀ v, D v → v < u →
    g v + (N.map g).sum = (N.map g).sum
  | w :: N, hN, huN, v, hv, vu => by
    rw [List.map_cons, List.sum_cons]
    rcases lt_or_ge v w with vw | wv
    · rw [← add_assoc, (h v hv).2 w (hN w (by simp)) vw]
    have hu : u ∈ N := (List.mem_cons.1 huN).resolve_left fun e => (e ▸ vu).not_ge wv
    have ih := absorb_sum h N (fun t ht => hN t (by simp [ht])) hu
    rw [ih w (hN w (by simp)) (wv.trans_lt vu), ih v hv vu]

/-- The list of the terms of a sum. -/
lemma filter_sum {D : ι → Prop} {g : ι → O} (h : Ab D g) (M : List ι) (hM : ∀ s ∈ M, D s) : ∀ L : List ι, L.Pairwise (· ≥ ·) →
    (∀ s ∈ L, D s) → (L.map g).sum + (M.map g).sum = ((L.filter (fun t => ∀ u ∈ M, u ≤ t) ++ M).map g).sum
  | [], _, _ => by simp
  | s :: L, sL, hL => by
    have sL' := List.pairwise_cons.1 sL
    have ih := filter_sum h M hM L sL'.2 fun u hu => hL u (by simp [hu])
    by_cases c : ∀ u ∈ M, u ≤ s
    · rw [List.filter_cons_of_pos (by simpa using c), List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← ih, add_assoc]
    push Not at c
    obtain ⟨u, hu, su⟩ := c
    have none : L.filter (fun t => ∀ u ∈ M, u ≤ t) = [] := List.filter_eq_nil_iff.2 fun t ht k =>
      (((by simpa using k : ∀ u ∈ M, u ≤ t) u hu).trans (sL'.1 t ht)).not_gt su
    rw [none, List.nil_append] at ih
    rw [List.filter_cons_of_neg (by simpa using ⟨u, hu, su⟩), none, List.nil_append, List.map_cons, List.sum_cons, add_assoc, ih, absorb_sum h M hM hu s (hL s (by simp)) su]

lemma ind_iff (F : Frame U η tm) (i : ι) : Ind (η i) ↔ tm i = [i] :=
  ⟨F.tm_ind, fun h => F.ind i i (by simp [h])⟩

lemma Ind.sum_lt {a : O} (ha : Ind a) {L : List ι} {g : ι → O} (h : ∀ s ∈ L, g s < a) : (L.map g).sum < a := by
  induction L with
  | nil => simpa using pos_iff_ne_zero.2 ha.1
  | cons s L ih =>
    rw [List.map_cons, List.sum_cons]
    exact ha.2 (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

/-- The term lists of a finite closed set of ordinals satisfy the laws for sums. -/
theorem arith_of_frame (F : Frame U η tm) : Arith tm where
  ent i s hs := F.tm_ind (F.ind i s hs)
  srt := F.srt
  lex i j ij := by
    by_contra no
    rcases (not_lt.1 no).lt_or_eq with l | e
    · have := lex_sum F.ab _ _ (F.srt j) (F.ind j) (F.ind i) l
      rw [F.sum, F.sum] at this; exact this.not_gt (F.inc ij)
    · have := F.inc ij
      rw [← F.sum i, ← F.sum j, e] at this; exact this.false
  cl i hi := by
    have h0 : η i ≠ 0 := fun h => by
      by_cases e : tm i = []
      · simp [e] at hi
      · have := F.ab.pos (F.ind i) e; rw [F.sum, h] at this; exact this.false
    have hn : ¬ Ind (η i) := fun h => by simp [F.tm_ind h] at hi
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := F.cl _ (F.mem i) (RoadWallsAddCore.split h0 hn)
    obtain ⟨j, rfl⟩ := (F.rng a).1 ha
    obtain ⟨l, rfl⟩ := (F.rng b).1 hb
    refine ⟨j, l, F.inc.lt_iff_lt.1 l1, F.inc.lt_iff_lt.1 l2, ?_⟩
    have s := filter_sum F.ab (tm l) (F.ind l) (tm j) (F.srt j) (F.ind j)
    rw [F.sum, F.sum, e, ← F.sum i] at s
    have srt : ((tm j).filter (fun t => ∀ u ∈ tm l, u ≤ t) ++ tm l).Pairwise (· ≥ ·) :=
      List.pairwise_append.2 ⟨(F.srt j).filter _, F.srt l, fun t ht u hu => (by simpa using (List.mem_filter.1 ht).2 : ∀ u ∈ tm l, u ≤ t) u hu⟩
    have ent : ∀ s ∈ (tm j).filter (fun t => ∀ u ∈ tm l, u ≤ t) ++ tm l, Ind (η s) := fun s hs =>
      (List.mem_append.1 hs).elim (fun h => F.ind j s (List.mem_filter.1 h).1) (F.ind l s)
    rcases tri (fun i => Ind (η i)) (tm i) _ (F.srt i) srt (F.ind i) ent with h | h | h
    · exact h
    · exact absurd s (h η F.ab).ne
    · exact absurd s (h η F.ab).ne'

variable [Fintype ι]

/-- The number of points below `t`. -/
noncomputable def rk (t : ι) : ℕ := (Finset.univ.filter (· < t)).card

lemma rk_lt {s t : ι} (h : s < t) : rk s < rk t :=
  Finset.card_lt_card ⟨fun u hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.trans h,
    fun k => by simpa using k (by simpa using h : s ∈ Finset.univ.filter (· < t))⟩

/-- Term lists that satisfy the laws are those of a finite closed set of ordinals. -/
theorem frame_of_arith (A : Arith tm) : ∃ (U : Finset O) (η : ι → O), Frame U η tm := by
  let g : ι → O := fun t => ω ^ (rk t : O)
  have gi : ∀ t, Ind (g t) := fun t => ⟨(opow_pos _ omega0_pos).ne', isPrincipal_add_omega0_opow _⟩
  have ab : Ab (fun _ => True) g := fun i _ => ⟨opow_pos _ omega0_pos, fun j _ ij =>
    (gi j).absorb ((opow_lt_opow_iff_right one_lt_omega0).2 (Nat.cast_lt.2 (rk_lt ij)))⟩
  let η : ι → O := hat tm g
  have e1 : ∀ s, tm s = [s] → η s = g s := fun s h => by simp [η, hat, h]
  have inc : StrictMono η := fun i j ij => lex_sum ab _ _ (A.srt i) (fun _ _ => trivial) (fun _ _ => trivial) (A.lex i j ij)
  have rng : ∀ x, x ∈ Finset.univ.image η ↔ ∃ i, η i = x := fun x => by simp
  refine ⟨Finset.univ.image η, η, inc, rng, ?_, fun i s hs => by rw [e1 s (A.ent i s hs)]; exact gi s, A.srt, fun i => ?_⟩
  · rintro x hx ⟨a, b, l1, l2, e⟩
    obtain ⟨i, rfl⟩ := (rng x).1 hx
    have len : 2 ≤ (tm i).length := by
      by_contra no
      match h : tm i with
      | [] => exact zero_le.not_gt (l1.trans_eq (show η i = 0 by simp [η, hat, h]))
      | [t] =>
        have : η i = g t := by simp [η, hat, h]
        rw [this] at l1 l2 e
        exact RoadWallsAddCore.Ind.not_split (gi t) l1 l2 e
      | _ :: _ :: _ => simp [h] at no
    obtain ⟨j, l, ji, li, h⟩ := A.cl i len
    refine ⟨η j, (rng _).2 ⟨j, rfl⟩, η l, (rng _).2 ⟨l, rfl⟩, inc ji, inc li, ?_⟩
    simp only [η, hat]
    rw [filter_sum ab (tm l) (fun _ _ => trivial) (tm j) (A.srt j) (fun _ _ => trivial), ← h]
  · change _ = hat tm g i
    unfold hat; congr 1
    exact List.map_congr_left fun s hs => e1 s (A.ent i s hs)

/-- **The laws for sums are necessary and sufficient.** -/
theorem frame_iff : Arith tm ↔ ∃ (U : Finset O) (η : ι → O), Frame U η tm :=
  ⟨frame_of_arith, fun ⟨_, _, F⟩ => arith_of_frame F⟩

/-! ### Coverings -/

lemma Pattern.isPat (h : Pattern n tm P) (F : Frame U η tm) : IsPat n η P :=
  ⟨h.refl, h.tr, h.dn, h.le, h.bet, h.resp, fun r l => (ind_iff F _).2 (h.src r l), fun r l => (ind_iff F _).2 (h.trg r l)⟩

/-- Every pattern is covered: put the indecomposable points on ordinals that reflect everything later. -/
theorem exists_cov (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (F : Frame U η tm) (L : IsPat n η P) : ∃ e, Cv P R n η tm e := by
  have := L.rowN
  have := rowN_of_presents hR
  have s : Fr P R n U η tm := ⟨F, hR, n2, L⟩
  choose u u1 u2 using exists_reflecting_above R (· ≤ n) true
  let c : ℕ → O := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono c := strictMono_nat_of_lt_succ fun i => u1 (c i)
  have cl : ∀ i, WitnessClosed R (· ≤ n) true (c i) := fun i => by cases i <;> exact u2 _
  have row : ∀ k, 1 ≤ k → k ≤ n → ∀ i j, i < j → R k (c i) (c j) := fun k hk hA i j h =>
    presenting_row_of_closed hR (lt h).le (cl i) (cl j) hk hA
  have ci : ∀ i, Ind (c i) := fun i => s.src le_rfl s.one (row 1 le_rfl s.one i (i + 1) (Nat.lt_succ_self i)) (lt (Nat.lt_succ_self i))
  let G : ι → O := fun t => c (rk t)
  have ab' : Ab (fun i => Ind (η i)) G := fun i _ => ⟨pos_iff_ne_zero.2 (ci _).1, fun j _ ij => (ci _).absorb (lt (rk_lt ij))⟩
  obtain ⟨e, h, -, -⟩ := s.tidy (E := fun _ => True) ab' fun i x _ hi ix l k k1 kn r => by
    rcases k1.lt_or_eq with k2 | rfl
    · rw [F.hat_ind (s.trgP k2 kn r ix)]; exact row k k1 kn _ _ (rk_lt ix)
    · let N := (Finset.univ : Finset ι).card + 1
      have rN : ∀ t : ι, rk t < N := fun t => Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
      exact s.betO l.le (Ind.sum_lt (ci N) fun t _ => lt (rN t)).le (row 1 le_rfl kn _ _ (rN i))
  exact ⟨e, h⟩

lemma exists_min {g : ι → O} (hg : Cv P R n η tm g) : ∃ f, CMin P R n η tm f ∧ ∀ i, f i ≤ g i := by
  haveI : WellFoundedLT (ι → O) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨f, ⟨hf, le⟩, hmin⟩ := wellFounded_lt.has_min {f | Cv P R n η tm f ∧ ∀ i, f i ≤ g i} ⟨g, hg, fun _ => le_rfl⟩
  refine ⟨f, ⟨hf, fun h hh hl i => ?_⟩, le⟩
  by_contra no
  exact hmin h ⟨hh, fun i => (hl i).trans (le i)⟩ (Pi.lt_def.2 ⟨hl, i, not_le.1 no⟩)

/-- The places of a covering form a closed set with the same term lists. -/
lemma frame_of_cv (F : Frame U η tm) {f : ι → O} (c : Cv P R n η tm f) (ab : Ab (fun i => Ind (η i)) f) :
    Frame (Finset.univ.image f) f tm := by
  have rng : ∀ x, x ∈ Finset.univ.image f ↔ ∃ i, f i = x := fun x => by simp
  refine ⟨c.mono, rng, ?_, fun i s hs => c.ind s (F.ind i s hs), F.srt, c.sum⟩
  rintro x hx ⟨a, b, l1, l2, e⟩
  obtain ⟨i, rfl⟩ := (rng x).1 hx
  have hn : ¬ Ind (η i) := fun h => RoadWallsAddCore.Ind.not_split (c.ind i h) l1 l2 e
  have h0 : η i ≠ 0 := fun h => by
    have := c.sum i
    rw [hat, Fr.tm_nil F h] at this
    exact zero_le.not_gt (l1.trans_eq (by simpa using this.symm))
  obtain ⟨a, ha, b, hb, l1, l2, e⟩ := F.cl _ (F.mem i) (RoadWallsAddCore.split h0 hn)
  obtain ⟨j, rfl⟩ := (F.rng a).1 ha
  obtain ⟨l, rfl⟩ := (F.rng b).1 hb
  refine ⟨f j, (rng _).2 ⟨j, rfl⟩, f l, (rng _).2 ⟨l, rfl⟩, c.mono (F.inc.lt_iff_lt.1 l1), c.mono (F.inc.lt_iff_lt.1 l2), ?_⟩
  have := F.hat_add ab e
  rwa [c.sum, c.sum, c.sum] at this

/-- The places `e` form a covering of the pattern, stated without ordinals for the pattern. -/
structure Covers (n : ℕ) (tm : ι → List ι) (P : Rel ι) (R : Rows) (e : ι → O) : Prop where
  mono : StrictMono e
  ind : ∀ i, tm i = [i] → Ind (e i)
  sum : ∀ i, ((tm i).map e).sum = e i
  row : ∀ i j k, 1 ≤ k → k ≤ n → P k i j → R k (e i) (e j)

lemma covers_iff (F : Frame U η tm) {e : ι → O} : Covers n tm P R e ↔ Cv P R n η tm e :=
  ⟨fun c => ⟨c.mono, fun i h => c.ind i ((ind_iff F i).1 h), c.sum, fun i j k _ => c.row i j k⟩,
    fun c => ⟨c.mono, fun i h => c.ind i ((ind_iff F i).2 h), c.sum, c.row⟩⟩

/-- **Every pattern of order 2 or 3 with addition occurs.** There is a finite set of ordinals, closed under summands, with exactly the given
order, sums and rows; it lies in the core, and pointwise below every covering of the pattern. -/
theorem occurs (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (h : Pattern n tm P) :
    ∃ f : ι → O, Frame (Finset.univ.image f) f tm ∧ (∀ i j k, 1 ≤ k → k ≤ n → (R k (f i) (f j) ↔ P k i j)) ∧
      (∀ i, f i ∈ sourceCore n true R) ∧ ∀ g, Covers n tm P R g → ∀ i, f i ≤ g i := by
  obtain ⟨U, η, F⟩ := frame_of_arith h.toArith
  have L := h.isPat F
  have := L.rowN
  have := rowN_of_presents hR
  have s : Fr P R n U η tm := ⟨F, hR, n2, L⟩
  obtain ⟨g, hg⟩ := exists_cov hR n2 F L
  obtain ⟨f, m, -⟩ := exists_min hg
  have ex := min_exact hR n2 n3 F L m
  have Ff := frame_of_cv F m.1 (s.ab m.1)
  have s' : RoadWallsAddUnique.Fr R n (Finset.univ.image f) f tm := ⟨Ff, hR, n2, n3⟩
  obtain ⟨u, cu, lu, core, -, -⟩ := RoadWallsAddUnique.isoCopy_add hR n2 n3 Ff.cl
  have fu : ∀ i, f i = u (f i) := fun i => by
    have c := RoadWallsAddUnique.Fr.cv_of_cov Ff cu
    refine le_antisymm (m.2 (fun i => u (f i)) ⟨c.mono, fun j hj => c.ind j (m.1.ind j hj), c.sum, fun a b k _ k1 kn r =>
      c.row a b k k1 kn ((ex a b k k1 kn).2 r)⟩ (fun j => lu id (RoadWallsAddCore.cov_id _) _ (Ff.mem j)) i) ?_
    exact lu id (RoadWallsAddCore.cov_id _) _ (Ff.mem i)
  refine ⟨f, Ff, ex, fun i => by rw [fu i]; exact core _ (Ff.mem i), fun g cg i => ?_⟩
  obtain ⟨g', cg', eg⟩ := s'.cov_of_cv (e := g) ⟨cg.mono, fun j hj => cg.ind j ((ind_iff Ff j).1 hj), cg.sum, fun a b k _ k1 kn r =>
    cg.row a b k k1 kn ((ex a b k k1 kn).1 r)⟩
  rw [fu i, ← eg i]; exact lu g' cg' _ (Ff.mem i)

/-- The rows and sums of a finite closed set of ordinals form a pattern. -/
theorem pattern_of_frame (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (F : Frame U f tm)
    (row : ∀ i j k, 1 ≤ k → k ≤ n → (R k (f i) (f j) ↔ P k i j)) : Pattern n tm P := by
  have n1 : 1 ≤ n := one_le_two.trans n2
  have le1 : ∀ {x y : ι}, x < y → f x < f y := fun h => F.inc h
  refine { toArith := arith_of_frame F, refl := ?_, tr := ?_, dn := ?_, le := ?_, bet := ?_, resp := ?_, src := ?_, trg := ?_ }
  · exact fun {k} k1 kn x => (row x x k k1 kn).1 (RnHardWall.rows_refl_of_allowed hR k1 kn _)
  · exact fun {k} k1 kn {x y z} a b => (row x z k k1 kn).1 (presented_row_trans hR kn ((row x y k k1 kn).2 a) ((row y z k k1 kn).2 b))
  · exact fun {k} k1 kn {x y} a => (row x y k k1 (by omega)).1
      (presented_row_down hR (by omega) kn (Nat.le_succ k) ((row x y (k + 1) (by omega) kn).2 a))
  · exact fun {x y} a => F.inc.le_iff_le.1 (presented_row_le hR n1 ((row x y 1 le_rfl n1).2 a))
  · exact fun {x y z} a b r => (row x y 1 le_rfl n1).1
      (rowOne_between hR n1 (F.inc.monotone a) (F.inc.monotone b) ((row x z 1 le_rfl n1).2 r))
  · exact fun {k} k1 kn {x y z} a r r' => (row x y (k + 1) (by omega) kn).1 (R3FirstLaws.row_succ_respects hR k1 (show k ≤ n by omega) kn
      (F.inc.monotone a) ((row x z (k + 1) (by omega) kn).2 r) ((row y z k k1 (by omega)).2 r'))
  · exact fun {x y} r l => (ind_iff F x).1 (principal_of_row hR n1 ((row x y 1 le_rfl n1).2 r) (F.inc l))
  · exact fun {x y} r l => (ind_iff F y).1 ⟨(zero_le.trans_lt (F.inc l)).ne', target_principal hR n1 le_rfl n2 ((row x y 2 (by omega) n2).2 r) (F.inc l)⟩

/-- **The laws of a pattern are necessary and sufficient** (orders 2 and 3, with addition). -/
theorem occurs_iff (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) : Pattern n tm P ↔
    ∃ (U : Finset O) (f : ι → O), Frame U f tm ∧ ∀ i j k, 1 ≤ k → k ≤ n → (R k (f i) (f j) ↔ P k i j) :=
  ⟨fun h => let ⟨f, F, r, _⟩ := occurs hR n2 n3 h; ⟨_, f, F, r⟩, fun ⟨_, _, F, r⟩ => pattern_of_frame hR n2 F r⟩

#print axioms frame_iff
#print axioms occurs
#print axioms occurs_iff

end LogicUnity.CrossRepo.RoadWallsAddPat
