import RoadMixedCostChain
import LogicUnity.CrossRepo.PointerCoverParseBound

/-!
# MIXED, COST 2: the canonical tape is never longer

`rl c p` is the number of rows of the source `p` over a stage with steps of `c` rows (`rows_len`), `el c u` the number of rows that the sorted expression `u` needs.

* `el_expr`: the expression of a legal source needs at most the rows of the source.
* `el_tidy`: tidying does not enlarge.
* `rl_realize`: the printed source of a printable expression has exactly the rows of the expression.
* `canonical_rows`, `canonical_tape`, `rewrite_len`: **the canonical tape has at most as many rows as the given tape**.
* `src_size`, `expr_size`: the numbers of symbols of the source and of its expression, with the notations written out, are at most the number of rows.
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse (large_length const_length)
open BOPath.Above BOPath.Above.Words BOPath.Above.Product

/-- Number of rows of a source over steps of `c` rows. -/
def rl : ℕ → Mixed → ℕ
  | _, .seed => 5
  | c, .raise t => rl (c + 6) t
  | c, .move p q d kids u =>
    rl c p + (c + 4 + rl c p + rl c q) +
      (u.map fun i => if h : i < d then (c + 4 + rl c p + rl c q) + rl c (kids ⟨i, h⟩) else 1).sum

theorem rows_len {T : ℕ → Pat} (g : Product.Segment T) (p : Mixed) : (p.rows T).length = rl (T 5).length p := by
  induction p generalizing T with
  | seed => exact Mixed.Parse.factor_size
  | raise p ih => rw [Mixed.rows, ih (T := largeRows T) g.movePosition.cap, large_length]; rfl
  | move p q d kids u a b k =>
    have hp := Mixed.Parse.rows_bound T p
    have st : ∀ o, 4 < o → (Diagram.baseStep T (p.rows T) (q.rows T) o).length = (T 5).length + 4 + (p.rows T).length + (q.rows T).length := by
      intro o h
      rw [← const_length g h]
      simp [Diagram.baseStep, inscribe, Product.attach, writeAt, placed, relabel, atBlock, extendBy, pairAt, arityPair]
      omega
    rw [Mixed.rows, Diagram.following, indexed, PointerCover.Stack.build, List.length_append, List.length_append, body_len, st _ (slot_gt (by omega)), rl, ← a g, ← b g]
    have hs : 4 < slot (p.rows T ++ Diagram.baseStep T (p.rows T) (q.rows T) (slot (p.rows T))) :=
      slot_gt (by rw [List.length_append]; omega)
    have e : ∀ i, PointerCover.Stack.cost (fun j => placed (Diagram.baseStep T (p.rows T) (q.rows T)) (Diagram.fill [] (fun i => (kids i).rows T) j)
          (slot (p.rows T ++ Diagram.baseStep T (p.rows T) (q.rows T) (slot (p.rows T))))) d i =
        if h : i < d then ((T 5).length + 4 + (p.rows T).length + (q.rows T).length) + rl (T 5).length (kids ⟨i, h⟩) else 1 := by
      intro i
      unfold PointerCover.Stack.cost
      split
      · next h => change (placed _ _ _).length = _; rw [placed, List.length_append, st _ hs, ← k _ g, Diagram.fill, dif_pos h]; simp [relabel]
      · rfl
    rw [PointerCover.Stack.width, List.map_congr_left (fun i _ => e i)]

/-! ### The rows that an expression needs -/

mutual
/-- Rows of an expression. -/
def el (c : ℕ) : Expr → ℕ
  | .seed => 5
  | .move j a b s => el c a + (c + 6 * j + 4 + el c a + el c b) + eS c (c + 6 * j + 4 + el c a + el c b) s
/-- Rows of a sum with a step of `L` rows. -/
def eS (c L : ℕ) : Cnf → ℕ
  | [] => 0
  | (none, e) :: t => 1 + pl e.1 + eS c L t
  | (some u, e) :: t => L + el c u + pl e.1 + eS c L t
end

/-- The price of a leaf. -/
def dl (c L : ℕ) (o : Option Expr) : ℕ := (o.map fun u => L + el c u).getD 1

theorem eS_cS (c L : ℕ) : ∀ s, eS c L s = cS (dl c L) s
  | [] => by rw [eS, cS]
  | (none, e) :: t => by rw [eS, cS, eS_cS c L t]; rfl
  | (some u, e) :: t => by rw [eS, cS, eS_cS c L t]; rfl

theorem cS_mono {δ ε : Option Expr → ℕ} (h : ∀ o, δ o ≤ ε o) : ∀ s, cS δ s ≤ cS ε s
  | [] => le_rfl
  | (o, e) :: t => by have := h o; have := cS_mono h t; rw [cS, cS]; omega

theorem eS_mono (c : ℕ) {L M : ℕ} (h : L ≤ M) (s : Cnf) : eS c L s ≤ eS c M s := by
  rw [eS_cS, eS_cS]
  refine cS_mono (fun o => ?_) s
  cases o with
  | none => exact le_rfl
  | some u => exact Nat.add_le_add_right h _

theorem el_five (c : ℕ) (u : Expr) : 5 ≤ el c u := by
  induction u using el.induct (c := c) (motive_2 := fun _ _ => True) with
  | case1 => rw [el]
  | case2 => rw [el]; omega
  | case3 => trivial
  | case4 => trivial
  | case5 => trivial

/-- **The sorted expression of a legal source needs at most the rows of the source.** -/
theorem el_expr (c : ℕ) {p : Mixed} (l : p.legal) : ∀ n, el c (p.toExpr n) ≤ rl (c + 6 * n) p := by
  induction p with
  | seed => intro n; rw [Mixed.toExpr, el, rl]
  | raise p ih => intro n; have := ih l (n + 1); rw [Mixed.toExpr, rl]; rwa [show c + 6 * n + 6 = c + 6 * (n + 1) by ring]
  | move p q d kids u a b k =>
    obtain ⟨lp, lq, lk, lu⟩ := l
    intro n
    have A := a lp n
    have B := b lq n
    set L := c + 6 * n + 4 + rl (c + 6 * n) p + rl (c + 6 * n) q with hL
    set wt : ℕ → ℕ := fun i => if h : i < d then L + rl (c + 6 * n) (kids ⟨i, h⟩) else 1 with hw
    have sc := scoped_iff.mpr lu
    have pay := (Pay.read (w := wt) (d := d) (fun p h => by simp only [hw]; exact dif_neg (not_lt.mpr h)) u d le_rfl sc).1
    have cst := pay.cost (δ := dl c L) (fun i => (kids i).toExpr n) (fun i => by
      by_cases h : i < d
      · have := k ⟨i, h⟩ (lk _) n
        simp only [hw, lf, h, ↓reduceDIte]; change L + _ ≤ _; omega
      · simp only [hw, lf, h, ↓reduceDIte]; exact le_rfl)
    rw [Mixed.toExpr, el, rl]
    have m := eS_mono c (show c + 6 * n + 4 + el c (p.toExpr n) + el c (q.toExpr n) ≤ L by omega)
      (scriptToCnf d (fun i => (kids i).toExpr n) (Script.read d u))
    rw [eS_cS c L] at m
    have := m.trans cst
    change _ ≤ rl (c + 6 * n) p + L + (u.map wt).sum
    omega

theorem el_leading (c L : ℕ) (s : Cnf) : el c (leading s) ≤ 5 + eS c L s := by
  rcases s with _ | ⟨⟨_ | u, e⟩, t⟩
  · change el c .seed ≤ _; rw [el]; exact Nat.le_add_right _ _
  · change el c .seed ≤ _; rw [el]; exact Nat.le_add_right _ _
  · rw [leading, eS]; omega

/-- **Tidying does not enlarge.** -/
theorem el_tidy (c : ℕ) (u : Expr) : el c (tidy u) ≤ el c u := by
  induction u using el.induct (c := c) (motive_2 := fun L s => eS c L (tidySum s) ≤ eS c L s) with
  | case1 => exact le_rfl
  | case2 j a b s ha hb hs =>
    rw [tidy]
    have m := eS_mono c (show c + 6 * j + 4 + el c (tidy a) + el c (tidy b) ≤ c + 6 * j + 4 + el c a + el c b by omega) (tidySum s)
    have f := el_leading c (c + 6 * j + 4 + el c a + el c b) (tidySum s)
    have k := el_five c a
    unfold collapse
    dsimp only
    split
    · rw [el]; omega
    · split
      · rw [el]; omega
      · rw [el, el]; omega
  | case3 => exact le_rfl
  | case4 L e t h => rw [tidySum, eS, eS]; omega
  | case5 L u e t hu ht => rw [tidySum, eS, eS]; omega

/-! ### Printing -/

theorem rl_raises (p : Mixed) : ∀ n c, rl c (raises p n) = rl (c + 6 * n) p
  | 0, c => rfl
  | n+1, c => by rw [raises, rl, rl_raises p n]; congr 1; ring

theorem digits_sum (wt : ℕ → ℕ) (d : ℕ) (hw : ∀ i, d ≤ i → wt i = 1) : ∀ (s : Cnf) (i : ℕ), i + s.length ≤ d →
    ((digits d i s).map wt).sum = (s.zipIdx i).foldr (fun x n => wt x.2 + pl x.1.2.1 + n) 0
  | [], _, _ => rfl
  | (o, f) :: s, i, h => by
    have q := digits_sum wt d hw s (i + 1) (by simp only [List.length_cons] at h; omega)
    have one : ∀ u : Word, ((u.map (target d)).map wt).sum = u.length := by
      intro u
      induction u with
      | nil => rfl
      | cons p u ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, hw _ (by unfold target; split <;> omega), List.length_cons, Nat.add_comm]
    have sh : ∀ (u : Word) (m : ℕ), ((u.map (Raw.sh d m)).map wt).sum = (u.map wt).sum := by
      intro u m
      induction u with
      | nil => rfl
      | cons p u ih =>
        have : wt (Raw.sh d m p) = wt p := by
          unfold Raw.sh; split
          · rfl
          · rw [hw _ (by omega), hw _ (by omega)]
        rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, this]
    rw [digits, plus, List.map_append, List.sum_append, sh, q, digit, term, List.map_cons, List.sum_cons, one, List.zipIdx_cons, List.foldr_cons]
    rfl

/-- **A printed expression has exactly its rows.** -/
theorem rl_realize (c : ℕ) (u : Expr) : ∀ i, Printable i u → rl (c + 6 * i) (realize i u) = el c u := by
  induction u using el.induct (c := c) (motive_2 := fun L s => ∀ j, PrintableSum j s → ∀ (d i : ℕ) (f : ℕ → Mixed), i + s.length ≤ d →
      (∀ k, k < s.length → f (i + k) = realizeKid j s k) →
      (s.zipIdx i).foldr (fun x n => (if x.2 < d then L + rl (c + 6 * j) (f x.2) else 1) + pl x.1.2.1 + n) 0 = eS c L s) with
  | case1 => intro i _; rw [realize, rl, el]
  | case2 j a b s ha hb hs =>
    rintro i ⟨h, pa, pb, ps⟩
    rw [realize, rl_raises, show c + 6 * i + 6 * (j - i) = c + 6 * j by omega, rl, ha j pa, hb j pb, el]
    congr 1
    have := hs j ps s.length 0 (realizeKid j s) (by omega) (fun k _ => by rw [Nat.zero_add])
    rw [← this]
    have e : (fun i => if h : i < s.length then (c + 6 * j + 4 + el c a + el c b) + rl (c + 6 * j) (realizeKid j s (⟨i, h⟩ : Fin s.length).val) else 1) =
        fun i => if i < s.length then (c + 6 * j + 4 + el c a + el c b) + rl (c + 6 * j) (realizeKid j s i) else 1 := by
      funext i; split <;> rfl
    rw [e]
    exact digits_sum _ s.length (fun i h => if_neg (not_lt.mpr h)) s 0 (by omega)
  | case3 => rw [eS]; rfl
  | case4 => rename_i h _ _ _ _ _; exact h.elim
  | case5 L u e t hu ht =>
    rename_i j pj d i f hd hf
    obtain ⟨p1, p2⟩ := pj
    have h0 := hf 0 (Nat.succ_pos _)
    rw [Nat.add_zero, realizeKid] at h0
    simp only [List.length_cons] at hd hf
    have r := ht j p2 d (i + 1) f (by omega) (fun k hk => by
      have := hf (k + 1) (by omega)
      rw [realizeKid] at this
      rwa [show i + 1 + k = i + (k + 1) by omega])
    rw [List.zipIdx_cons, List.foldr_cons, r, eS]
    dsimp only
    rw [if_pos (by omega), h0, hu j p1]

/-! ### The canonical tape -/

variable {T : ℕ → Pat} {p : Mixed} {U V : Pat}

/-- **The canonical source has at most as many rows as the source.** -/
theorem canonical_rl (c : ℕ) (l : p.legal) : rl c (canonical p) ≤ rl c p := by
  have a := rl_realize c (form p) 0 (form_printable l)
  have b := el_tidy c (p.toExpr 0)
  have d := el_expr c l 0
  rw [Nat.mul_zero, Nat.add_zero] at a d
  rw [canonical, a]
  exact b.trans d

theorem canonical_rows (g : Product.Segment T) (l : p.legal) : ((canonical p).rows T).length ≤ (p.rows T).length := by
  rw [rows_len g, rows_len g]; exact canonical_rl _ l

/-- **The canonical tape is not longer than the tape.** -/
theorem canonical_tape (g : Product.Segment T) (l : p.legal) : ((canonical p).tape T).length ≤ (p.tape T).length := by
  rw [Mixed.tape, Mixed.tape, List.length_append, List.length_append]; exact Nat.add_le_add_left (canonical_rows g l) _

/-- The same for the program on tapes: if it accepts `U`, its output is not longer than `U`. -/
theorem rewrite_len (g : Product.Segment T) (h : rewriteTape (T 5) (T 5) U = some V) : V.length ≤ U.length := by
  obtain ⟨p, a, b⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l, e⟩ := Mixed.Parse.decoded g a
  rw [← b, ← e, emit_out g]
  exact canonical_tape g l

/-- **The canonical tape is a shortest one**: no legal source with the same rank has fewer rows. -/
theorem canonical_shortest {F : K → K} {q : Mixed} (g : Product.Jumps T F) (l : p.legal) (m : q.legal) (e : p.rank F = q.rank F) :
    ((canonical p).tape T).length ≤ (q.tape T).length := by
  rw [(canonical_iff g l m).mpr e]; exact canonical_tape g.toSegment m

/-- The concrete case: the step of the epsilon numbers. No hypothesis is left except that the program accepts. -/
theorem rewrite_len_eps (h : rewriteTape (epsStep 5) (epsStep 5) U = some V) : V.length ≤ U.length :=
  rewrite_len (T := epsStep) epsilon_jump.toSegment h

/-! ### Sizes of source and expression -/

/-- Number of symbols of a source, written as a term with a child at every letter that names it. If every child is named, as in the sources that the
parser returns, this is at least the number of constructors and letters. -/
def ssz : Mixed → ℕ
  | .seed => 1
  | .raise t => 1 + ssz t
  | .move p q d kids u => 1 + ssz p + ssz q + (u.map fun i => if h : i < d then 1 + ssz (kids ⟨i, h⟩) else 1).sum

/-- No raise stands above a seed only: such a raise would not be seen in the tape. -/
def Tr : Mixed → Prop
  | .seed => True
  | .raise t => t ≠ .seed ∧ Tr t
  | .move p q _ kids _ => Tr p ∧ Tr q ∧ ∀ i, Tr (kids i)

/-- **The source has at most as many symbols as rows**, if no raise is invisible. -/
theorem ssz_le : ∀ p, Tr p → ∀ c, ssz p ≤ rl c p ∧ (p ≠ .seed → ssz p + c ≤ rl c p) := by
  intro p
  induction p with
  | seed => intro _ c; exact ⟨by rw [ssz, rl]; omega, fun h => (h rfl).elim⟩
  | raise t ih =>
    rintro ⟨n, h⟩ c
    have := (ih h (c + 6)).2 n
    rw [ssz, rl]; exact ⟨by omega, fun _ => by omega⟩
  | move p q d kids u a b k =>
    rintro ⟨hp, hq, hk⟩ c
    have A := (a hp c).1
    have B := (b hq c).1
    have C : (u.map fun i => if h : i < d then 1 + ssz (kids ⟨i, h⟩) else 1).sum ≤
        (u.map fun i => if h : i < d then (c + 4 + rl c p + rl c q) + rl c (kids ⟨i, h⟩) else 1).sum := by
      refine List.sum_le_sum fun i _ => ?_
      split
      · next h => have := (k ⟨i, h⟩ (hk _) c).1; omega
      · exact le_rfl
    rw [ssz, rl]; exact ⟨by omega, fun _ => by omega⟩

section
open Mixed.Parse
variable {R : Reader} {L : ℕ → Pat} {o n : ℕ} {xs : List ℕ} {s : Events} {q : Mixed}

/-- Every source that the reader returns has only visible raises. -/
def Good (R : Reader) : Prop := ∀ ⦃P p⦄, R P = some p → Tr p

theorem placement_good {α : Type} (a : Placement) (u : Good R) {c : Mixed → Pat → Option α} {x : α} (h : a.read R U c = some x) :
    ∃ p V, Tr p ∧ c p V = some x := by
  unfold Placement.read at h
  split at h
  · obtain ⟨i, _, m⟩ := found h
    dsimp only at m
    split at m
    · obtain ⟨p, l, r⟩ := Option.bind_eq_some_iff.mp m
      exact ⟨p, _, u l, r⟩
    · contradiction
  · contradiction

theorem stream_good (u : Good R) : ∀ (n : ℕ) (xs : List ℕ) (U : Pat) (s : Events), readStream R L o n xs U = some s → ∀ e ∈ s, Tr e.child := by
  intro n
  induction n with
  | zero => intro xs U s h; rw [readStream] at h; split at h <;> simp_all
  | succ n ih =>
    intro xs U s h
    rw [readStream] at h
    split at h
    · simp_all
    · rw [readLine, Option.orElse_eq_some] at h
      have cont : ∀ e V, Tr e.child → (readStream R L o n (xs ++ [U.length - V.length]) V).map (e :: ·) = some s → ∀ e ∈ s, Tr e.child := by
        intro e V he h
        obtain ⟨t, a, b⟩ := Option.map_eq_some_iff.mp h
        subst b
        rintro f (_ | ⟨_, k⟩); exacts [he, ih _ _ _ a f k]
      rcases h with d | ⟨_, d⟩
      · obtain ⟨i, _, m⟩ := found d
        split at m
        · exact cont (.link i) _ trivial m
        · contradiction
      · obtain ⟨p, V, g, r⟩ := placement_good _ u d
        exact cont (.kid p) V g r

theorem move_good (u : Good R) : Good (readMove T R) := by
  intro U t h
  obtain ⟨i, _, y⟩ := found h
  dsimp only at y
  split at y
  · obtain ⟨p, b, c⟩ := Option.bind_eq_some_iff.mp y
    obtain ⟨q, V, f, a⟩ := placement_good _ u c
    obtain ⟨s, r, d⟩ := Option.map_eq_some_iff.mp a
    subst d
    exact ⟨u b, f, fun i => stream_good u _ _ _ _ r _ (List.getElem_mem _)⟩
  · contradiction

theorem descend_good (n : ℕ) (T : ℕ → Pat) : Good (descend n T) := by
  induction n generalizing T with
  | zero => intro P p h; rw [descend] at h; split at h
            · cases h; trivial
            · contradiction
  | succ n ih =>
    intro P p h
    rw [descend] at h
    split at h
    · cases h; trivial
    · next ne =>
      split at h
      · rw [Option.orElse_eq_some] at h
        rcases h with a | ⟨_, a⟩
        · exact move_good (ih T) a
        · obtain ⟨q, v, rfl⟩ := Option.map_eq_some_iff.mp a
          refine ⟨?_, ih _ v⟩
          rintro rfl
          exact ne (descend_sound n _ v).2.symm
      · contradiction

/-- **The source that the parser returns has at most as many symbols as the tape has rows.** -/
theorem src_size (g : Product.Segment T) (h : Mixed.Parse.decode (T 5) U = some p) : ssz p ≤ U.length := by
  obtain ⟨_, e⟩ := decoded g h
  unfold Mixed.Parse.decode at h
  split at h
  · have := (ssz_le p (descend_good _ _ h) (T 5).length).1
    rw [← e, Mixed.tape, List.length_append, rows_len g]; omega
  · contradiction
end

/-- Number of terms of a notation, all levels. -/
def nsz : ONote → ℕ
  | .zero => 0
  | .oadd g _ r => 1 + nsz g + nsz r

mutual
/-- Number of symbols of an expression, with the terms of its notations. -/
def esz : Expr → ℕ
  | .seed => 1
  | .move _ a b s => 1 + esz a + esz b + esS s
def esS : Cnf → ℕ
  | [] => 0
  | (none, e) :: t => 1 + nsz e.1 + esS t
  | (some u, e) :: t => esz u + nsz e.1 + esS t
end

theorem nsz_le : ∀ e, nsz e ≤ pl e
  | .zero => Nat.zero_le _
  | .oadd g m r => by
    have := nsz_le g; have := nsz_le r
    have := Nat.le_mul_of_pos_left (1 + pl g) m.pos
    rw [nsz, pl_oadd]; omega

/-- **The expression has at most as many symbols as rows.** -/
theorem esz_le (c : ℕ) (u : Expr) : esz u ≤ el c u := by
  induction u using el.induct (c := c) (motive_2 := fun L s => esS s ≤ eS c L s) with
  | case1 => rw [esz, el]; omega
  | case2 => rw [esz, el]; omega
  | case3 => rw [esS]; exact Nat.zero_le _
  | case4 L e t h => have := nsz_le e.1; rw [esS, eS]; omega
  | case5 L u e t hu ht => have := nsz_le e.1; rw [esS, eS]; omega

theorem expr_size (g : Product.Segment T) (l : p.legal) : esz (p.toExpr 0) ≤ (p.rows T).length := by
  have := el_expr (T 5).length l 0
  rw [Nat.mul_zero, Nat.add_zero] at this
  rw [rows_len g]; exact (esz_le _ _).trans this

theorem form_size (g : Product.Segment T) (l : p.legal) : esz (form p) ≤ (p.rows T).length := by
  have := (el_tidy (T 5).length (p.toExpr 0)).trans (by simpa using el_expr (T 5).length l 0)
  rw [rows_len g]; exact (esz_le _ _).trans this

#print axioms rows_len
#print axioms canonical_tape
#print axioms rewrite_len
#print axioms src_size
#print axioms canonical_shortest
#print axioms rewrite_len_eps
#print axioms expr_size
#print axioms form_size

end LogicUnity.CrossRepo.RoadMixedCost
