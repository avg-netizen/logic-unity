import LogicUnity.CrossRepo.RoadIblpRuleM

/-! The limit rule of raw tapes is `callE`, and the end: from the outside facts, every valid, settled,
covered raw tape has a rank. -/
namespace LogicUnity.CrossRepo.RoadIblpRuleE

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD RoadIblpRaw RoadIblpOrder
  RoadIblpRuleM
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder CheckedRawCallOrder OmegaLinedSeeds RawNumericLeaves RawMacroLeaves

theorem ext_rows {X Y : Diagram} (l : X.length = Y.length) (h : ∀ v, 0 < v → v ≤ X.length → row X v = row Y v) : X = Y := by
  apply List.ext_getElem l
  intro i a b
  have := h (i + 1) (by omega) a
  unfold row at this
  rwa [List.getD_eq_getElem _ _ (by simpa using a), List.getD_eq_getElem _ _ (by simpa using b)] at this

/-- points from a on move up by c -/
def sh (a c x : ℕ) : ℕ := if x < a then x else x + c

theorem sh_mono (a c : ℕ) : StrictMono (sh a c) := by
  intro x y l; unfold sh; split <;> split <;> omega

theorem sh_zero (a : ℕ) (r : DRow) : mapR (sh a 0) r = r :=
  mapR_id (fun x _ => by unfold sh; split <;> rfl) (fun x _ => by unfold sh; split <;> rfl)

theorem sh_sh (a c e : ℕ) (r : DRow) : mapR (sh a e) (mapR (sh a c) r) = mapR (sh a (c + e)) r := by
  rw [mapR_mapR]; congr 1; funext x
  unfold sh; simp only [Function.comp]
  by_cases h : x < a
  · simp [h]
  · simp only [if_neg h, if_neg (show ¬ x + c < a by omega)]; omega

/-- X consists of the rows below n of T and k further copies of the rows a, …, n-1 -/
structure Blocks (T : Diagram) (a k : ℕ) (X : Diagram) : Prop where
  len : X.length + 1 = T.length + k * (T.length - a)
  low : ∀ v, 0 < v → v < a → row X v = row T v
  high : ∀ i ≤ k, ∀ y, a ≤ y → y < T.length → row X (y + i * (T.length - a)) = mapR (sh a (i * (T.length - a))) (row T y)

theorem place_split {a n k v : ℕ} (l : a < n) (h : a ≤ v) (b : v < n + k * (n - a)) :
    ∃ i ≤ k, ∃ y, a ≤ y ∧ y < n ∧ v = y + i * (n - a) := by
  have d : 0 < n - a := by omega
  refine ⟨(v - a) / (n - a), ?_, a + (v - a) % (n - a), by omega, ?_, ?_⟩
  · have : v - a < (k + 1) * (n - a) := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul d).mpr this)
  · have := Nat.mod_lt (v - a) d; omega
  · have := Nat.div_add_mod (v - a) (n - a)
    rw [Nat.mul_comm] at this; omega

theorem Blocks.uniq {T X Y : Diagram} {a k : ℕ} (l : a < T.length) (h : Blocks T a k X) (g : Blocks T a k Y) : X = Y := by
  refine ext_rows (by have := h.len; have := g.len; omega) fun v p q => ?_
  by_cases o : v < a
  · rw [h.low v p o, g.low v p o]
  · obtain ⟨i, hi, y, h1, h2, rfl⟩ := place_split (k := k) l (by omega) (show v < _ by rw [← h.len]; omega)
    rw [h.high i hi y h1 h2, g.high i hi y h1 h2]

/-- a copy by a control row that only shifts -/
theorem transfer_shift {X : Diagram} {lo : ℕ} (e : Ends X lo) {r : DRow} (m : r.marks = ∅) :
    transfer X (last X) r = mapR (sh lo (X.length - lo)) r := by
  unfold transfer mapR
  rw [m]
  congr 1
  refine image_congr fun x _ => ?_
  unfold sh
  split
  · next h => exact ren_low e.shape (by rw [e.low]; exact h)
  · next h => exact e.shift (by omega)

theorem mapR_marks {f : ℕ → ℕ} {r : DRow} (m : r.marks = ∅) : (mapR f r).marks = ∅ := by
  change r.marks.image f = ∅; rw [m]; rfl

/-- one more block by a copy whose control row begins at the last block -/
theorem blocks_step {T X : Diagram} {a k : ℕ} (mT : ∀ v, (row T v).marks = ∅) (a0 : 0 < a) (l : a < T.length)
    (e : Ends X (a + k * (T.length - a))) (lX : X.length = T.length + k * (T.length - a)) (h : Blocks T a k X.dropLast) :
    Blocks T a (k + 1) (copy X).dropLast ∧ Ends (copy X) (a + (k + 1) * (T.length - a)) ∧
      (copy X).length = T.length + (k + 1) * (T.length - a) := by
  have m1 : (k + 1) * (T.length - a) = k * (T.length - a) + (T.length - a) := by rw [Nat.add_mul, Nat.one_mul]
  have L := e.copy_len
  have sd : X.length - (a + k * (T.length - a)) = (T.length - a) := by omega
  have nx := e.next
  rw [lX, show T.length + k * (T.length - a) = a + (k + 1) * (T.length - a) by omega] at nx
  refine ⟨⟨by rw [List.length_dropLast]; omega, fun v p q => ?_, fun i hi y h1 h2 => ?_⟩, nx, by omega⟩
  · rw [row_dropLast p (by omega), e.row_old p (by omega), bare_old p (by omega), ← row_dropLast p (by omega)]; exact h.low v p q
  · have m2 : i * (T.length - a) ≤ (k + 1) * (T.length - a) := Nat.mul_le_mul_right _ hi
    rw [row_dropLast (by omega) (by omega), e.row_old (by omega) (by omega)]
    rcases Nat.lt_or_ge k i with o | o
    · have ei : i = k + 1 := by omega
      subst ei
      have := bare_new (X := X) (k := X.length - (a + k * (T.length - a))) (by omega) (by rw [e.pivot]; omega) (i := y - a) (by omega) (by rw [e.pivot]; omega)
      rw [e.pivot, show X.length + (y - a) = y + (k + 1) * (T.length - a) by omega, show a + k * (T.length - a) + (y - a) = y + k * (T.length - a) by omega] at this
      rw [this, ← row_dropLast (X := X) (by omega) (by omega), h.high k le_rfl y h1 h2, transfer_shift e (mapR_marks (mT y)), sd, mapR_mapR]
      unfold mapR
      congr 1
      · refine image_congr fun x _ => ?_
        unfold sh; simp only [Function.comp]; (split <;> split) <;> omega
      · rw [mT y]; rfl
    · have m3 : i * (T.length - a) ≤ k * (T.length - a) := Nat.mul_le_mul_right _ o
      rw [bare_old (by omega) (by omega), ← row_dropLast (by omega) (by omega)]; exact h.high i o y h1 h2

theorem blocks_copies {T : Diagram} {a : ℕ} (mT : ∀ v, (row T v).marks = ∅) (a0 : 0 < a) (l : a < T.length) : ∀ k,
    Blocks T a k (copies (withEnd T a) k).dropLast ∧ Ends (copies (withEnd T a) k) (a + k * (T.length - a)) ∧
      (copies (withEnd T a) k).length = T.length + k * (T.length - a) := by
  intro k
  induction k with
  | zero =>
    have lw : (withEnd T a).length = T.length := by simp [withEnd]; omega
    have dw : (withEnd T a).dropLast = T.dropLast := List.dropLast_concat
    change Blocks T a 0 (withEnd T a).dropLast ∧ Ends (withEnd T a) _ ∧ (withEnd T a).length = _
    rw [dw]
    refine ⟨⟨by rw [List.length_dropLast]; omega, fun v p q => row_dropLast p (by omega), fun i hi y h1 h2 => ?_⟩, ?_, by omega⟩
    · have : i = 0 := by omega
      subst this
      rw [Nat.zero_mul, Nat.add_zero, sh_zero]; exact row_dropLast (by omega) h2
    · rw [Nat.zero_mul, Nat.add_zero]; exact Ends.withEnd_ends (by omega) a0 l
  | succ k ih => exact blocks_step mT a0 l ih.2.1 ih.2.2 ih.1

/-- one round of the limit rule doubles the blocks -/
theorem blocks_double {T X : Diagram} {a k : ℕ} (mT : ∀ v, (row T v).marks = ∅) (a0 : 0 < a) (l : a < T.length)
    (h : Blocks T a k X) (e : Ends (X ++ [⟨{a, X.length + 1}, 1, ∅⟩]) a) :
    Blocks T a (2 * k + 1) (bareCopy (X ++ [⟨{a, X.length + 1}, 1, ∅⟩]) (X.length + 1 - a)) := by
  set Y : Diagram := X ++ [⟨{a, X.length + 1}, 1, ∅⟩] with hY
  have lY : Y.length = X.length + 1 := by simp [hY]
  have dY : Y.dropLast = X := List.dropLast_concat
  have m1 : (2 * k + 1) * (T.length - a) = k * (T.length - a) + (k * (T.length - a) + (T.length - a)) := by ring
  have m0 : (k + 1) * (T.length - a) = k * (T.length - a) + (T.length - a) := by ring
  have hl := h.len
  have L : (bareCopy Y (X.length + 1 - a)).length = Y.length - 1 + (X.length + 1 - a) :=
    bare_length (by rw [e.pivot]; omega) (by rw [e.pivot]; exact a0)
  have old : ∀ v, 0 < v → v < Y.length → row (bareCopy Y (X.length + 1 - a)) v = row X v := fun v p q => by
    rw [bare_old p q, ← row_dropLast p q, dY]
  refine ⟨by omega, fun v p q => by rw [old v p (by omega)]; exact h.low v p q, fun i hi y h1 h2 => ?_⟩
  rcases Nat.lt_or_ge k i with o | o
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + (k + 1) := ⟨i - (k + 1), by omega⟩
    have m3 : (j + (k + 1)) * (T.length - a) = j * (T.length - a) + (k * (T.length - a) + (T.length - a)) := by ring
    have m4 : j * (T.length - a) ≤ k * (T.length - a) := Nat.mul_le_mul_right _ (by omega)
    have := bare_new (X := Y) (k := X.length + 1 - a) (by omega) (by rw [e.pivot]; omega) (i := y - a + j * (T.length - a)) (by omega) (by rw [e.pivot]; omega)
    rw [e.pivot, show Y.length + (y - a + j * (T.length - a)) = y + (j + (k + 1)) * (T.length - a) by omega, show a + (y - a + j * (T.length - a)) = y + j * (T.length - a) by omega] at this
    rw [this, ← row_dropLast (X := Y) (by omega) (by omega), dY, h.high j (by omega) y h1 h2, transfer_shift e (mapR_marks (mT y)), sh_sh]
    congr 2; omega
  · have m3 : i * (T.length - a) ≤ k * (T.length - a) := Nat.mul_le_mul_right _ o
    rw [old _ (by omega) (by omega)]; exact h.high i o y h1 h2

theorem estep_dg {T : Diagram} {a k : ℕ} {q Q : Pat} (mT : ∀ v, (row T v).marks = ∅) (a0 : 0 < a) (l : a < T.length)
    (v : Valid q) (s : Slim q) (h : Blocks T a k (dg q)) (run : Estep a q = some Q) :
    Blocks T a (2 * k + 1) (dg Q) ∧ Valid Q ∧ Slim Q := by
  have hl := h.len
  rw [dg_length] at hl
  have b2 := v.base_len
  have vs := valid_snoc v (expansionTag_at (a := a) (n := q.length) (by omega))
  have run' : copied (q ++ [expansionTag a q.length]) = some Q := run
  have size : 2 < (q ++ [expansionTag a q.length]).length := by rw [List.length_append, List.length_singleton]; omega
  have ss : Slim (q ++ [expansionTag a q.length]) := by
    intro r hr
    rcases List.mem_append.mp hr with k | k
    · exact s r k
    · rw [List.mem_singleton.mp k]; intro _; rfl
  have c := copied_dg vs size run'
  have ed : dg (q ++ [expansionTag a q.length]) = dg q ++ [⟨{a, (dg q).length + 1}, 1, ∅⟩] := by
    rw [dg_length]; unfold dg; rw [List.map_append, List.map_singleton]
    congr 2
    change (⟨[a, q.length + 1].toFinset, 1, ∅⟩ : DRow) = _
    simp
  have en : Ends (dg q ++ [⟨{a, (dg q).length + 1}, 1, ∅⟩]) a := by
    have := Ends.withEnd_ends (T := dg q ++ [⟨∅, 0, ∅⟩]) (a := a) (by simp) a0 (by rw [List.length_append, dg_length, List.length_singleton]; omega)
    unfold withEnd at this
    rwa [List.dropLast_concat, List.length_append, List.length_singleton] at this
  refine ⟨?_, copied_valid vs run', slim_copied ss size run'⟩
  rw [c.2, ed]
  have es : span (dg q ++ [⟨{a, (dg q).length + 1}, 1, ∅⟩]) = (dg q).length + 1 - a := by
    unfold span; rw [en.lim, en.pivot, List.length_append, List.length_singleton]
  rw [es]
  exact blocks_double mT a0 l h en

theorem eiter_dg {T : Diagram} {a : ℕ} (mT : ∀ v, (row T v).marks = ∅) (a0 : 0 < a) (l : a < T.length) :
    ∀ (m k : ℕ) (q Q : Pat), Valid q → Slim q → Blocks T a k (dg q) → Eiter a m q = some Q →
      Blocks T a ((k + 1) * 2 ^ m - 1) (dg Q) ∧ Valid Q ∧ Slim Q := by
  intro m
  induction m with
  | zero =>
    intro k q Q v s h run
    have : q = Q := Option.some.inj run
    subst this
    rw [pow_zero, Nat.mul_one, Nat.add_sub_cancel]; exact ⟨h, v, s⟩
  | succ m ih =>
    intro k q Q v s h run
    obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b, vU, sU⟩ := estep_dg mT a0 l v s h h1
    have := ih (2 * k + 1) U Q vU sU b h2
    rwa [show (2 * k + 1 + 1) * 2 ^ m = (k + 1) * 2 ^ (m + 1) by ring] at this

/-- shifted blocks of a settled tape are settled -/
theorem blocks_settled {T X : Diagram} {a k : ℕ} (tT : Tape T) (a0 : 0 < a) (l : a < T.length) (st : Settled T)
    (h : Blocks T a k X) (tX : Tape X) : Settled X := by
  have hl := h.len
  have lowEq : ∀ y, 0 < y → y < T.length → row X y = row T y := fun y p q => by
    by_cases o : y < a
    · exact h.low y p o
    · have := h.high 0 (Nat.zero_le _) y (by omega) q
      rwa [Nat.zero_mul, Nat.add_zero, sh_zero] at this
  -- a row of T, read in the rows before it
  have base : ∀ y, 0 < y → y ≤ T.length → nativeT (T.take (y - 1)) (row T y) = ∅ := by
    intro y p q
    have lk : (T.take (y - 1)).length + 1 = y := by rw [List.length_take]; omega
    have f := tT.fine y p q
    rw [← native_prefix (tape_prefix tT (List.take_prefix (y - 1) T)) (List.take_prefix _ _) (by rwa [lk])]
    exact st y p q
  intro v p q
  have key : ∃ y g, 0 < y ∧ y < T.length ∧ row X v = mapR g (row T y) ∧ Sim g (T.take (y - 1)) (X.take (v - 1)) := by
    have rk : ∀ {Z : Diagram} {c w : ℕ}, 0 < w → w < c → c ≤ Z.length → row (Z.take (c - 1)) w = row Z w := by
      intro Z c w p q r
      have : row (Z.take (c - 1) ++ Z.drop (c - 1)) w = row (Z.take (c - 1)) w := row_append_left p (by rw [List.length_take]; omega)
      rw [List.take_append_drop] at this; exact this.symm
    have go : ∀ i ≤ k, ∀ y, 0 < y → y < T.length → (i = 0 ∨ a ≤ y) → v = y + i * (T.length - a) →
        Sim (sh a (i * (T.length - a))) (T.take (y - 1)) (X.take (v - 1)) := by
      intro i hi y y0 yl c ev
      have m2 : i * (T.length - a) ≤ k * (T.length - a) := Nat.mul_le_mul_right _ hi
      have l1 : (T.take (y - 1)).length = y - 1 := by rw [List.length_take]; omega
      have l2 : (X.take (v - 1)).length = v - 1 := by rw [List.length_take]; omega
      have s0 : sh a (i * (T.length - a)) 0 = 0 := by unfold sh; rw [if_pos a0]
      refine ⟨sh_mono _ _, s0, fun j => ?_, fun w w0 wl => ?_, (fun w a b => ((tape_prefix tT (List.take_prefix (y - 1) T)).fine w a b).shape.top)⟩
      · rw [l1, l2]
        rcases c with c | c
        · subst c; unfold sh; simp only [Nat.zero_mul] at ev ⊢; split <;> omega
        · unfold sh; rw [if_neg (by omega)]; omega
      · rw [l1] at wl
        rw [rk w0 (by omega) (by omega)]
        by_cases o : w < a
        · have e : sh a (i * (T.length - a)) w = w := by unfold sh; rw [if_pos o]
          have fl := father_lt (fun v a b => (tT.fine v a b).shape.top) w0 (show w ≤ T.length by omega)
          rw [e, rk w0 (by omega) (by omega), h.low w w0 o]
          unfold sh; rw [if_pos (by omega)]
        · have e : sh a (i * (T.length - a)) w = w + i * (T.length - a) := by unfold sh; rw [if_neg o]
          rw [e, rk (by omega) (by omega) (by omega), h.high i hi w (by omega) (by omega)]
          exact nth_image (sh_mono _ _) s0 _ _
    by_cases o : v < a
    · refine ⟨v, sh a (0 * (T.length - a)), p, by omega, ?_, go 0 (Nat.zero_le _) v p (by omega) (.inl rfl) (by omega)⟩
      rw [Nat.zero_mul, sh_zero]; exact h.low v p o
    · obtain ⟨i, hi, y, h1, h2, e⟩ := place_split (k := k) l (by omega) (show v < _ by rw [← h.len]; omega)
      exact ⟨y, _, by omega, h2, by rw [e]; exact h.high i hi y h1 h2, go i hi y (by omega) h2 (.inr h1) e⟩
  obtain ⟨y, g, y0, yl, er, sim⟩ := key
  have lk : (T.take (y - 1)).length + 1 = y := by rw [List.length_take]; omega
  have lx : (X.take (v - 1)).length + 1 = v := by rw [List.length_take]; omega
  rw [native_prefix (tape_prefix tX (List.take_prefix (v - 1) X)) (List.take_prefix _ _) (by rw [lx]; exact tX.fine v p q), er,
    sim.native (by rw [lk]; exact (tT.fine y y0 yl.le).shape), base y y0 yl.le]
  rfl

theorem limit_shape {P : Pat} (v : Valid P) (c : Raw.case P = .limit) :
    ∃ r : Raw.Row × ℕ, P.getLast? = some r ∧ LimitRow (dg P) (fromEnd r.1 3) := by
  have size := case_nonzero_size v (by rw [c]; decide)
  have L : P.length - 1 < P.length := by omega
  set t := P[P.length - 1] with ht
  have T : RowAt P.length t := by have := v.rows _ L; rwa [show P.length - 1 + 1 = P.length by omega] at this
  have e : P.getLast? = some t := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem L]
  have la : last (dg P) = ent t := by
    unfold last; rw [dg_length]
    have := row_dg L; rwa [show P.length - 1 + 1 = P.length by omega] at this
  have shape : t.1.take 3 = [0,1,2] ∧ t.1.length = 6 ∧ t.2 = 3 := by
    unfold Raw.case at c
    rw [if_neg (by omega)] at c
    split at c
    · contradiction
    unfold kind at c
    rw [if_neg (by omega), e] at c
    change (if t.1.take 3 = [0,1,2] ∧ t.1.length = 6 ∧ t.2 = 3 then Case.limit
      else if t.1.take 3 = [0,1,2] ∧ t.1.length = 5 then Case.successor else Case.M) = Case.limit at c
    split at c
    · assumption
    · split at c <;> contradiction
  obtain ⟨s1, s2, s3⟩ := shape
  have g : ∀ j, (h : j < 3) → t.1[j]'(by omega) = [0,1,2][j]'(by simpa using h) := fun j h => by
    have : (t.1.take 3)[j]'(by rw [s1]; simpa using h) = [0,1,2][j]'(by simpa using h) := by simp only [s1]
    rwa [List.getElem_take] at this
  have g0 : t.1[0]'(by omega) = 0 := g 0 (by omega)
  have g1 : t.1[1]'(by omega) = 1 := g 1 (by omega)
  have g2 : t.1[2]'(by omega) = 2 := g 2 (by omega)
  have ord := List.pairwise_iff_getElem.mp T.increasing
  have e3 : fromEnd t.1 3 = t.1[3]'(by omega) := by
    unfold fromEnd; rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
  have p3 := ent_end T (k := 3) (by omega) (by omega)
  have p2 := ent_end T (k := 2) (by omega) (by omega)
  rw [T.own] at p2
  have c0 := ent_cnt T (j := 0) (by omega)
  have c1 := ent_cnt T (j := 1) (by omega)
  rw [g0] at c0; rw [g1] at c1
  have m0 : 0 ∈ (ent t).pts := mem_ent.mpr ⟨0, by omega, g0⟩
  have m1 : 1 ∈ (ent t).pts := mem_ent.mpr ⟨1, by omega, g1⟩
  have st : (ent t).step = 3 := s3
  refine ⟨t, e, ⟨by rw [la]; exact ⟨m0, fun _ _ => Nat.zero_le _⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [la]; exact ⟨m0, p3.1, by rw [c0, p3.2, st]; omega⟩
  · rw [la, dg_length]; exact ⟨m1, p2.1, by rw [c1, p2.2, st]; omega⟩
  · rw [e3]; have := ord 2 3 (by omega) (by omega) (by omega); omega
  · rw [dg_length]; refine lt_of_cnt (A := (ent t).pts) ?_; rw [p3.2, p2.2]; omega

/-- a tape with nothing left to complete is not changed by the scan -/
theorem callE_eq {T Z : Diagram} {a k : ℕ} (tT : Tape T) (a0 : 0 < a) (l : a < T.length) (st : Settled T)
    (h : Blocks T a k Z) (tZ : Tape Z) : callE T a k = Z := by
  have B := (blocks_copies tT.marks a0 l k).1
  have e := B.uniq l h
  have sZ := blocks_settled tT a0 l st h tZ
  have hl := h.len
  unfold callE
  simp only
  rw [e]
  set L := T.dropLast with hL
  set src := Z.drop (T.length - 1) with hs
  have low : ∀ y, 0 < y → y < T.length → row Z y = row T y := fun y p q => by
    by_cases o : y < a
    · exact h.low y p o
    · have := h.high 0 (Nat.zero_le _) y (by omega) q
      rwa [Nat.zero_mul, Nat.add_zero, sh_zero] at this
  have tk : Z.take (T.length - 1) = L := by
    have lk : (Z.take (T.length - 1)).length = T.length - 1 := by rw [List.length_take]; omega
    refine ext_rows (by rw [lk, hL, List.length_dropLast]) fun v p q => ?_
    rw [lk] at q
    rw [hL, row_dropLast p (by omega), ← low v p (by omega)]
    have : row (Z.take (T.length - 1) ++ Z.drop (T.length - 1)) v = row (Z.take (T.length - 1)) v := row_append_left p (by omega)
    rw [List.take_append_drop] at this; exact this.symm
  have sp : L ++ src = Z := by rw [← tk]; exact List.take_append_drop _ _
  have tL : Tape L := tape_prefix (sp ▸ tZ) (List.prefix_append _ _)
  have neL : L ≠ [] := by
    intro q; have := congrArg List.length q; rw [hL, List.length_dropLast, List.length_nil] at this; omega
  have rS : Rows (L.length + 1) src := rows_of (sp.symm ▸ tZ)
  rw [scan_Gw _ src rfl, strip_tape tL, ← Fd_eq src L neL tL rS]
  · have := Fd_skip [] src L (sp.symm ▸ tZ) (fun k hk => by simp at hk) (sp.symm ▸ sZ)
    rw [List.append_nil] at this
    rw [this]; exact sp
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have := (rS j hj).1
    unfold src_ at this; rwa [List.getD_eq_getElem _ _ hj] at this

/-! ### Together -/

/-- a valid raw tape without long rows of step > 1, and settled, condition (a) -/
structure Good' (P : Pat) : Prop where
  valid : Valid P
  slim : Slim P
  settled : Settled (dg P)

theorem slim_of_tape {P : Pat} (v : Valid P) (t : Tape (dg P)) : Slim P := by
  intro r hr l
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have f := (t.fine (i + 1) (by omega) (by rw [dg_length]; exact hi)).shape.kind
  rw [row_dg hi, ent_card (v.rows i hi)] at f
  have e : (ent P[i]).step = P[i].2 := rfl
  rw [e] at f; omega

/-- **Every call of a raw tape is a call of the diagram form, and keeps the conditions.** -/
theorem raw_call {P Q : Pat} (g : Good' P) {j : ℕ} (h : rawStep P j = some Q) : Call (dg Q) (dg P) ∧ Good' Q := by
  have vQ := raw_call_valid g.valid h
  have tP := dg_tape g.valid g.slim
  have dropCase : 2 < P.length → Q = P.dropLast → Call (dg Q) (dg P) ∧ Good' Q := by
    rintro size rfl
    have e : dg P.dropLast = (dg P).dropLast := by simp [dg, List.map_dropLast]
    refine ⟨e ▸ .drop (by rw [dg_length]; exact size), vQ, fun r hr => g.slim r (List.mem_of_mem_dropLast hr), ?_⟩
    rw [e]; exact settled_prefix tP (List.dropLast_prefix _) g.settled
  have size : Raw.case P ≠ .zero → 2 < P.length := case_nonzero_size g.valid
  unfold rawStep at h
  split at h
  · contradiction
  · next c =>
    split at h
    · exact dropCase (size (by rw [c]; decide)) (Option.some.inj h).symm
    · contradiction
  · next c =>
    split at h
    · exact dropCase (size (by rw [c]; decide)) (Option.some.inj h).symm
    · contradiction
  · next c =>
    split at h
    · have s := size (by rw [c]; decide)
      obtain ⟨cp, e, t, st⟩ := M_dg g.valid g.slim s g.settled h
      exact ⟨e ▸ .copy (by rw [dg_length]; exact s) cp, vQ, slim_of_tape vQ t, st⟩
    · contradiction
  · next c =>
    have s := size (by rw [c]; decide)
    obtain ⟨r, er, lr⟩ := limit_shape g.valid c
    have run : Eiter (fromEnd r.1 3) (j + 1) P.dropLast = some Q := by
      unfold E at h; rw [er] at h; exact h
    set a := fromEnd r.1 3 with ha
    have e : dg P.dropLast = (dg P).dropLast := by simp [dg, List.map_dropLast]
    have b0 : Blocks (dg P) a 0 (dg P.dropLast) := by
      have := (blocks_copies tP.marks lr.pos lr.lt 0).1
      have dw : (copies (withEnd (dg P) a) 0).dropLast = (dg P).dropLast := List.dropLast_concat
      rw [dw] at this; rw [e]; exact this
    obtain ⟨b, vq, sq⟩ := eiter_dg tP.marks lr.pos lr.lt (j + 1) 0 _ Q (g.valid.dropLast s)
      (fun r hr => g.slim r (List.mem_of_mem_dropLast hr)) b0 run
    have tQ := dg_tape vq sq
    have k0 : 0 < (0 + 1) * 2 ^ (j + 1) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ce := callE_eq tP lr.pos lr.lt g.settled b tQ
    exact ⟨ce ▸ .limit (by rw [dg_length]; exact s) lr k0, vQ, sq, blocks_settled tP lr.pos lr.lt g.settled b tQ⟩

/-- **From the outside facts for D: every good raw tape that is covered from D has a rank.** -/
theorem covered_ranked {D : Diagram} (F : Facts D) {P : Pat} (g : Good' P) (c : Covered D (dg P)) : Ranked P := by
  rw [ranked_iff_acc g.valid]
  have acc := covered_acc F (dg_tape g.valid g.slim) c
  suffices H : ∀ T, Acc Call T → ∀ P, dg P = T → Good' P → Acc (StepR rawStep) P from H _ acc P rfl g
  intro T acc
  induction acc with
  | intro T _ ih =>
    rintro P rfl g
    refine .intro _ ?_
    rintro Q ⟨j, h⟩
    obtain ⟨k, gQ⟩ := raw_call g h
    exact ih _ k Q rfl gQ

/-- the raw tape D -/
def rawD : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([2,3,4,5],1), ([2,3,4,5,6],2), ([4,5,6,7],1)]

theorem rawD_dg : dg rawD = RoadIblpD.D := by simp [dg, rawD, RoadIblpD.D, ent]

theorem rawD_good : Good' rawD := by
  refine ⟨valid_iff_syntax.mpr (by decide), by unfold Slim; decide, fun v a b => ?_⟩
  rw [dg_length] at b
  have b : v ≤ 6 := b
  rw [rawD_dg]
  interval_cases v <;> decide

/-- **D has a rank**, from the four outside facts. -/
theorem rawD_ranked (F : Facts RoadIblpD.D) : Ranked rawD :=
  covered_ranked F rawD_good (by rw [rawD_dg]; exact ⟨id, RoadIblpD.D, .here, cov_self D_tape⟩)

/-- and so has every tape reached from D by calls -/
theorem below_D_ranked (F : Facts RoadIblpD.D) {P : Pat} (h : Relation.ReflTransGen (StepR rawStep) P rawD) : Ranked P := by
  have acc := (ranked_iff_acc rawD_good.valid).mp (rawD_ranked F)
  have key : Acc (StepR rawStep) P ∧ Good' P := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨acc, rawD_good⟩
    | head s _ ih => obtain ⟨j, e⟩ := s; exact ⟨ih.1.inv ⟨j, e⟩, (raw_call ih.2 e).2⟩
  exact (ranked_iff_acc key.2.valid).mpr key.1

end LogicUnity.CrossRepo.RoadIblpRuleE
