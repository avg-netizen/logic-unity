import LogicUnity.CrossRepo.RoadWalls3CoverExact

/-!
# The first new relation of a minimal covering, in every pure `Rₙ`

Let `f` be a minimal covering of the finite set `U` in pure `Rₙ` that adds no relation of the rows below `k`, and let
`a ≤ₖ b` be new, `b` the first such point for `a`. Then (`crossing_row`) there are a point `y > b` of `U` and `1 ≤ s ≤ k - 2`
with `b ≤ₛ y`, not `b ≤ₛ₊₁ y`, and `a ≤ₛ₊₂ y`. For `k = 2` there is no such `s`, so row two is always exact; for `k = 3`
this is the crossing of `Walls3CoverRepair`.

`Top R m β p` says `p ≤ₘ β` in the ordinals below `β`, with `m` blocks of quantifiers. It is correct as soon as `β` is a
limit of points `≤ₘ₋₁ β` (`top_iff`); both ends of a strict relation of row `k` are such limits for `m < k` (`top_ends`).
-/

namespace LogicUnity.CrossRepo.RoadRowCrossing

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RnGeneralCoreHierarchy RoadWallsDef Walls3IsominimalCore Walls3IsoCoreDownwardCofinal
open Walls3CoverRepair RoadWalls3CoverExact

private abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ}

/-- Row `m`, with row zero always true. -/
def Q (R : Rows) (m : ℕ) (x y : O) : Prop := m = 0 ∨ R m x y

/-- `p ≤ₘ β`, said below `β`. -/
def Top (R : Rows) : ℕ → O → O → Prop
  | 0, _, _ => True
  | m + 1, β, p => ∀ y < β, p < y → Top R m β y → R (m + 1) p y

/-- `β` is a limit of points `≤ₘ β`. -/
def Cof (R : Rows) (m : ℕ) (β : O) : Prop := ∀ q < β, ∃ y, q < y ∧ y < β ∧ Q R m y β

lemma sg_mono {k l : ℕ} (h : k ≤ l) {ι : Type} {F : Stmt ι} (hF : Sg R n k ι F) : Sg R n l ι F := by
  induction h with
  | refl => exact hF
  | step _ ih => exact ih.up

lemma pg_mono {k l : ℕ} (h : k ≤ l) {ι : Type} {F : Stmt ι} (hF : Pg R n k ι F) : Pg R n l ι F := sg_mono h hF

lemma pg_top {m : ℕ} (hm : m ≤ n) {ι : Type} (i : ι) : Pg R n m ι fun β v => Top R m β (v i) := by
  induction m generalizing ι with
  | zero => exact (Sg.tt (R := R) (n := n) (k := 0)).zero_not
  | succ m ih =>
    refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun β v => (¬ v (Sum.inl i) < v (Sum.inr ()) ∨ R (m + 1) (v (Sum.inl i)) (v (Sum.inr ()))) ∨
      ¬ Top R m β (v (Sum.inr ()))) ?_) fun β v _ _ => ?_
    · refine Sg.or ?_ (ih (by omega) (Sum.inr ()))
      have h0 : Sg R n 0 (ι ⊕ Unit) fun _ v => ¬ v (Sum.inl i) < v (Sum.inr ()) ∨ R (m + 1) (v (Sum.inl i)) (v (Sum.inr ())) :=
        (Sg.lt _ _).zero_not.or (Sg.row hm _ _)
      exact sg_mono (Nat.zero_le m) h0
    · constructor
      · intro h w hw
        by_cases h1 : v i < w ()
        · by_cases h2 : Top R m β (w ())
          · exact .inl (.inr (h _ (hw _) h1 h2))
          · exact .inr h2
        · exact .inl (.inl h1)
      · intro h y hy iy ty
        rcases h (fun _ => y) (fun _ => hy) with (h | h) | h
        · exact absurd iy h
        · exact h
        · exact absurd ty h

section Ends
variable (h : presents (· ≤ n) false R)
include h

lemma row_of_cof {m : ℕ} (hm : m + 1 ≤ n) {p β : O} (pb : p < β)
    (hc : ∀ q < β, ∃ y, q < y ∧ y < β ∧ R (m + 1) p y ∧ Q R m y β) : R (m + 1) p β := by
  rcases m with _ | _ | m
  · exact Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne h hm pb fun q hq =>
      let ⟨y, h1, h2, h3, _⟩ := hc q hq; ⟨y, h1, h2, h3⟩
  · exact Walls3GeneralCofinalReflection.rowTwo_of_cofinal_rowTwo_N h hm pb fun q hq =>
      let ⟨y, h1, h2, h3, _⟩ := hc q hq; ⟨y, h1, h2, h3⟩
  · refine Walls3GeneralCofinalReflection.rowsK_of_cofinal_rowsK_and_tail h (by omega) hm pb fun q hq => ?_
    obtain ⟨y, h1, h2, h3, h4⟩ := hc q hq
    exact ⟨y, h1, h2, h3, presented_row_down h (show m + 1 ≤ n by omega) (show m + 1 + 1 ≤ n by omega) (by omega)
      (h4.resolve_left (by omega))⟩

/-- `a ≤ₘ₊₁ c`, `b ≤ₘ c`, `a ≤ b ≤ c` give `a ≤ₘ₊₁ b`, also for `m = 0`. -/
lemma respects {m : ℕ} (hm : m + 1 ≤ n) {a b c : O} (ab : a ≤ b) (bc : b ≤ c) (h1 : R (m + 1) a c) (h2 : Q R m b c) :
    R (m + 1) a b := by
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · exact rowOne_between h hm ab bc h1
  · exact R3FirstLaws.row_succ_respects h m0 (show m ≤ n by omega) hm ab h1 (h2.resolve_left (by omega))

lemma top_iff {m : ℕ} (hm : m ≤ n) {β : O} (hc : ∀ j < m, Cof R j β) : ∀ p < β, (Top R m β p ↔ Q R m p β) := by
  induction m with
  | zero => exact fun p _ => by simp [Top, Q]
  | succ m ih =>
    have ih := ih (by omega) fun j hj => hc j (by omega)
    intro p pb
    constructor
    · intro ht
      refine .inr (row_of_cof h hm pb fun q hq => ?_)
      obtain ⟨y, h1, h2, h3⟩ := hc m (by omega) (max q p) (max_lt hq pb)
      exact ⟨y, (le_max_left _ _).trans_lt h1, h2, ht y h2 ((le_max_right _ _).trans_lt h1) ((ih y h2).mpr h3), h3⟩
    · intro hr y yb py ty
      exact respects h hm py.le yb.le (hr.resolve_left (by omega)) ((ih y yb).mp ty)

/-- Both ends of a strict relation of row `k` are limits of points of the lower rows. -/
lemma top_ends {k : ℕ} (k1 : 1 ≤ k) (hk : k ≤ n) {a b : O} (ab : a < b) (r : R k a b) (j : ℕ) :
    (j + 1 ≤ k → Cof R j a) ∧ (j + 2 ≤ k → Cof R j b) := by
  have la := strict_row_source_isLimit h k1 hk ab r
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have a0 : 0 < a := la.bot_lt
  have cb : ∀ i < j, j + 1 ≤ k → Cof R i b := fun i hi hj => (ih i hi).2 (by omega)
  have first : j + 1 ≤ k → Cof R j a := by
    intro hj q hq
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact ⟨_, Order.lt_succ q, la.succ_lt hq, .inl rfl⟩
    have st : Sg R n (j + 1) Unit fun β v => ∃ w : Unit → O, (∀ i, w i < β) ∧ (v () < w () ∧ Top R j β (w ())) :=
      Sg.ex_of_pg (κ := Unit) (F := fun β v => v (Sum.inl ()) < v (Sum.inr ()) ∧ Top R j β (v (Sum.inr ())))
        ((pg_mono (Nat.zero_le j) (Sg.lt _ _).zero_not).and (pg_top (by omega) _))
    have r' : R (j + 1) a b := presented_row_down h (show j + 1 ≤ n by omega) hk hj r
    obtain ⟨w, w1, w2, w3⟩ := (Sg.transfer h (by omega) (by omega) st a0 r' (v := fun _ => q) fun _ => hq).mpr
      ⟨fun _ => a, fun _ => ab, hq, (top_iff h (by omega) (fun i hi => cb i hi hj) a ab).mpr
        (.inr (presented_row_down h (show j ≤ n by omega) hk (by omega) r))⟩
    exact ⟨w (), w2, w1 _, (top_iff h (by omega) (fun i hi => (ih i hi).1 (by omega)) _ (w1 _)).mp w3⟩
  refine ⟨first, fun hj q hq => ?_⟩
  have st : Pg R n (j + 2) Empty fun β _ => ∀ q : Unit → O, (∀ i, q i < β) → ∃ w : Unit → O, (∀ i, w i < β) ∧
      (q () < w () ∧ Top R j β (w ())) :=
    Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : Unit → O, (∀ i, w i < β) ∧ (v (Sum.inr ()) < w () ∧ Top R j β (w ())))
      (Sg.ex_of_pg (κ := Unit) (F := fun β v => v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧ Top R j β (v (Sum.inr ())))
        ((pg_mono (Nat.zero_le j) (Sg.lt _ _).zero_not).and (pg_top (by omega) _)))
  have r' : R (j + 2) a b := presented_row_down h (show j + 2 ≤ n by omega) hk hj r
  obtain ⟨w, w1, w2, w3⟩ := (Pg.transfer h (by omega) (by omega) st a0 r' (v := Empty.elim) fun i => i.elim).mp (by
    intro q hq
    obtain ⟨y, h1, h2, h3⟩ := first (by omega) (q ()) (hq ())
    exact ⟨fun _ => y, fun _ => h2, h1, (top_iff h (by omega) (fun i hi => (ih i hi).1 (by omega)) _ h2).mpr h3⟩)
    (fun _ => q) fun _ => hq
  exact ⟨w (), w2, w1 _, (top_iff h (by omega) (fun i hi => cb i hi (by omega)) _ (w1 _)).mp w3⟩

end Ends

section Main
variable {U : Finset O} {f : O → O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {k : ℕ} {a b : ι}

/-- `f` adds nothing below row `k`; `a ≤ₖ b` is new and `b` is the first such point for `a`. -/
structure New (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) (η : ι → O) (k : ℕ) (a b : ι) : Prop where
  inc : StrictMono η
  rng : ∀ x, x ∈ U ↔ ∃ i, η i = x
  pres : presents (· ≤ n) false R
  k2 : 2 ≤ k
  kn : k ≤ n
  mono : ∀ i j : ι, i < j → f (η i) < f (η j)
  cov : ∀ i j : ι, ∀ m, 1 ≤ m → m ≤ n → R m (η i) (η j) → R m (f (η i)) (f (η j))
  ab : a < b
  low : R (k - 1) (η a) (η b)
  nab : ¬ R k (η a) (η b)
  up : R k (f (η a)) (f (η b))
  first : ∀ i : ι, i < b → R k (f (η a)) (f (η i)) → R k (η a) (η i)

/-- `y` is above `b` in row `s` only, and above `a` in row `s + 2`. -/
def Cross (R : Rows) (η : ι → O) (k : ℕ) (a b y : ι) (s : ℕ) : Prop :=
  s + 2 ≤ k ∧ Q R s (η b) (η y) ∧ ¬ R (s + 1) (η b) (η y) ∧ R (s + 2) (η a) (η y)

namespace New
variable (s : New R n U f η k a b)
include s

lemma dn {m l : ℕ} (hml : m ≤ l) (hl : l ≤ n) {x y : O} (r : R l x y) : R m x y :=
  presented_row_down s.pres (hml.trans hl) hl hml r

lemma tr {m : ℕ} (hm : m ≤ n) {x y z : O} (h1 : R m x y) (h2 : R m y z) : R m x z := presented_row_trans s.pres hm h1 h2

lemma flt : f (η a) < f (η b) := s.mono _ _ s.ab

lemma pos : 0 < f (η a) := (strict_row_source_isLimit s.pres (by have := s.k2; omega) s.kn s.flt s.up).bot_lt

lemma top_a {m : ℕ} (hm : m < k) : ∀ p < f (η a), (Top R m (f (η a)) p ↔ Q R m p (f (η a))) :=
  top_iff s.pres (by have := s.kn; omega) fun j hj =>
    (top_ends s.pres (by have := s.k2; omega) s.kn s.flt s.up j).1 (by omega)

lemma top_b {m : ℕ} (hm : m < k) : ∀ p < f (η b), (Top R m (f (η b)) p ↔ Q R m p (f (η b))) :=
  top_iff s.pres (by have := s.kn; omega) fun j hj =>
    (top_ends s.pres (by have := s.k2; omega) s.kn s.flt s.up j).2 (by omega)

/-- No point of `[a, b)` is `≤ₖ b`. -/
lemma no_row {i : ι} (ai : a ≤ i) (ib : i < b) : ¬ R k (η i) (η b) := fun r => by
  have k2 := s.k2
  have kn := s.kn
  have h1 := s.cov i b k (by omega) kn r
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have le : f (η a) ≤ f (η i) := by
    rcases ai.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (s.mono _ _ h).le
  have h2 := respects s.pres kn le (s.mono _ _ ib).le s.up (.inr (s.dn (by omega) kn h1))
  exact s.nab (s.tr kn (s.first i ib h2) r)

/-- The rows from `[a, b)` to a point `j ≥ b` that is not a crossing. -/
lemma edge {i j : ι} (ai : a ≤ i) (ib : i < b) (bj : b ≤ j) (nc : ∀ t, ¬ Cross R η k a b j t) {m : ℕ} (m1 : 1 ≤ m) (mn : m ≤ n)
    (r : R m (η i) (η j)) : m < k ∧ R m (η i) (η b) ∧ R m (η a) (η j) := by
  have k2 := s.k2
  have kn := s.kn
  have ei := s.inc.monotone ai
  have eb := (s.inc ib).le
  have ej := s.inc.monotone bj
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  by_cases hq : Q R l (η b) (η j)
  · have ib' : R (l + 1) (η i) (η b) := respects s.pres mn eb ej r hq
    have lk : l + 1 < k := by
      by_contra hh
      exact s.no_row ai ib (s.dn (by omega) mn ib')
    have ai' : R (l + 1) (η a) (η i) := respects s.pres mn ei eb (s.dn (by omega) (by omega) s.low) (by
      rcases Nat.eq_zero_or_pos l with h | h
      · exact .inl h
      · exact .inr (s.dn (by omega) mn ib'))
    exact ⟨lk, ib', s.tr mn ai' r⟩
  · exfalso
    -- the last row of `b` to `j`
    let t := Nat.findGreatest (fun t => Q R t (η b) (η j)) l
    have ht : Q R t (η b) (η j) := Nat.findGreatest_spec (P := fun t => Q R t (η b) (η j)) (Nat.zero_le l) (.inl rfl)
    have tl : t < l := lt_of_le_of_ne (Nat.findGreatest_le l) fun e => hq (e ▸ ht)
    have nt : ¬ R (t + 1) (η b) (η j) := fun h =>
      Nat.findGreatest_is_greatest (P := fun t => Q R t (η b) (η j)) (Nat.lt_succ_self t) (by omega) (.inr h)
    have ib' : R (t + 1) (η i) (η b) := respects s.pres (by omega) eb ej (s.dn (by omega) mn r) ht
    have tk : t + 1 < k := by
      by_contra hh
      exact s.no_row ai ib (s.dn (by omega) (by omega) ib')
    have ai' : R (t + 2) (η a) (η i) := by
      by_cases h : t + 2 < k
      · exact respects s.pres (by omega) ei eb (s.dn (by omega) (by omega) s.low) (.inr ib')
      · obtain rfl : k = t + 2 := by omega
        refine s.first i ib (respects s.pres kn ?_ (s.mono _ _ ib).le s.up (.inr (s.cov i b _ (by omega) (by omega) ib')))
        rcases ai.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (s.mono _ _ h).le
    exact nc t ⟨by omega, ht, nt, s.tr (by omega) ai' (s.dn (by omega) mn r)⟩

/-- A covering below `f`, lower at one point, contradicts minimality. -/
lemma glue (m : Minimal R n U f) (G : ι → O)
    (hG : ∀ i j : ι, i < j → G i < G j ∧ ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η j) → R k (G i) (G j))
    (le : ∀ i, G i ≤ f (η i)) (c : ι) (lt : G c < f (η c)) : False := by
  let g : O → O := fun x => if h : ∃ i, η i = x then G h.choose else x
  have eg : ∀ i, g (η i) = G i := fun i => by
    have h : ∃ j, η j = η i := ⟨i, rfl⟩
    simp only [g, h, dif_pos]
    exact congrArg G (s.inc.injective h.choose_spec)
  have cg : IsCoveringN R n U g := by
    refine ⟨fun x hx y hy xy => ?_, fun x hx y hy k k1 k3 r => ?_⟩
    · obtain ⟨i, rfl⟩ := (s.rng x).mp hx
      obtain ⟨j, rfl⟩ := (s.rng y).mp hy
      rw [eg, eg]; exact (hG i j (s.inc.lt_iff_lt.mp xy)).1
    · obtain ⟨i, rfl⟩ := (s.rng x).mp hx
      obtain ⟨j, rfl⟩ := (s.rng y).mp hy
      rw [eg, eg]
      rcases (s.inc.le_iff_le.mp (presented_row_le s.pres k3 r)).eq_or_lt with rfl | xy
      · exact RnHardWall.rows_refl_of_allowed s.pres k1 k3 _
      · exact (hG i j xy).2 k k1 k3 r
  have := m.2 g cg (fun x hx => by
    obtain ⟨i, rfl⟩ := (s.rng x).mp hx
    rw [eg]; exact le i) _ ((s.rng _).mpr ⟨c, rfl⟩)
  rw [eg] at this
  exact this.not_gt lt

/-- The old places of the points below `a`. -/
noncomputable def old (η : ι → O) (a : ι) (f : O → O) (i : ι) : O := if i < a then f (η i) else 0

omit s in
lemma good0 {n' : Type} (S : ι → Prop) (g : ι → n') : Sg R n 0 n' fun _ v => Good R n η S (fun i => v (g i)) := by
  refine Sg.all fun i => Sg.all fun j => Sg.imp _ fun _ => (Sg.lt _ _).and (Sg.all fun k => Sg.imp _ fun _ => ?_)
  exact Sg.row (by omega) _ _

omit s in
lemma join_eq (a b : ι) {n' : Type} (g : ι ⊕ ι → n') (h : ι → n') (v : n' → O) :
    join a b (fun i => v (g i)) (fun j => v (h j)) = fun i => v (if i < b then g (mg a i) else h i) := by
  funext i; unfold join; split <;> rfl

/-- The places `v` (old below `a`, new from `a` on) for the points below `b`; `v i ≤ₘ β` if `i ≤ₘ b`, for `m < k`. -/
def Pl (R : Rows) (n : ℕ) (η : ι → O) (k : ℕ) (a b : ι) : Stmt (ι ⊕ ι) := fun β v =>
  Good R n η (· < b) (fun i => v (mg a i)) ∧
    ∀ i : ι, ∀ m : Fin k, (a ≤ i ∧ i < b ∧ 1 ≤ m.val ∧ R m.val (η i) (η b)) → Top R m.val β (v (mg a i))

omit s in
lemma pg_pl (k1 : 1 ≤ k) (kn : k ≤ n) : Pg R n (k - 1) (ι ⊕ ι) (Pl R n η k a b) := by
  refine Pg.and (pg_mono (Nat.zero_le _) (good0 _ _).zero_not) (Pg.all fun i => Pg.all fun m => Pg.imp _ fun _ => ?_)
  exact pg_mono (by omega) (pg_top (by omega) _)

/-- The old places. -/
noncomputable def pr (f : O → O) (η : ι → O) (a b : ι) : ι ⊕ ι → O := Sum.elim (old η a f) (old η b f)

lemma pr_eq {i : ι} (hi : i < b) : pr f η a b (mg a i) = f (η i) := by
  by_cases h : i < a <;> simp [pr, mg, old, h, hi]

lemma pl_b : Pl R n η k a b (f (η b)) (pr f η a b) := by
  have kn := s.kn
  refine ⟨?_, fun i m ⟨ai, ib, m1, r⟩ => ?_⟩
  · rintro i j ⟨hi, hj, ij⟩
    simp only [s.pr_eq hi, s.pr_eq hj]
    exact ⟨s.mono _ _ ij, fun k hk => s.cov _ _ _ (by omega) (by omega) hk⟩
  · rw [s.pr_eq ib]
    exact (s.top_b m.isLt _ (s.mono _ _ ib)).mpr (.inr (s.cov _ _ _ m1 (by omega) r))

omit s in
/-- The points of `K` have a place over `v`. -/
def Copy (R : Rows) (n : ℕ) (η : ι → O) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ Good R n η (fun j => j < b ∨ K j) (join a b v w)

omit s in
lemma sg_copy (K : ι → Prop) : Sg R n 1 (ι ⊕ ι) (Copy R n η a b K) := by
  refine Sg.ex_of_pg (κ := ι) (F := fun _ v => Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl i)) fun j => v (Sum.inr j))) (Sg.zero_not ?_)
  exact (good0 _ fun i => if i < b then Sum.inl (mg a i) else Sum.inr i).congr fun _ v _ _ => by
    rw [join_eq (g := Sum.inl) (h := Sum.inr)]

/-- **The first new relation of a minimal covering has a crossing.** -/
theorem crossing (m : Minimal R n U f) : ∃ y : ι, b < y ∧ ∃ t, 1 ≤ t ∧ Cross R η k a b y t := by
  by_contra no
  simp only [not_exists, not_and] at no
  have k2 := s.k2
  have kn := s.kn
  have refl (x : O) {l : ℕ} (l1 : 1 ≤ l) (ln : l ≤ n) : R l x x := RnHardWall.rows_refl_of_allowed s.pres l1 ln x
  have xlt : ∀ i, old η a f i < f (η a) := fun i => by
    unfold old; split
    · exact s.mono _ _ ‹_›
    · exact s.pos
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  have ylt : ∀ i, old η b f i < f (η b) := fun i => by
    unfold old; split
    · exact s.mono _ _ ‹_›
    · exact bpos
  have low1 : R 1 (η a) (η b) := s.dn (by omega) (by omega) s.low
  -- places below `f a` keep the relations to every point without crossing
  have keep : ∀ v : ι ⊕ ι → O, (∀ i, v i < f (η a)) → (∀ i, i < a → v (mg a i) = f (η i)) → Pl R n η k a b (f (η a)) v →
      ∀ j, b ≤ j → (∀ t, ¬ Cross R η k a b j t) → ∀ i, i < b → ∀ l, 1 ≤ l → l ≤ n → R l (η i) (η j) →
        R l (v (mg a i)) (f (η j)) := by
    intro v hv hv' hp j bj nc i ib l l1 ln r
    by_cases ia : i < a
    · rw [hv' i ia]; exact s.cov _ _ _ l1 ln r
    have ai := le_of_not_gt ia
    obtain ⟨lk, e1, e2⟩ := s.edge ai ib bj nc l1 ln r
    have := (s.top_a lk _ (hv _)).mp (hp.2 i ⟨l, lk⟩ ⟨ai, ib, l1, e1⟩)
    exact s.tr ln (this.resolve_left (by omega)) (s.cov _ _ _ l1 ln e2)
  by_cases far : ∃ y, b < y ∧ ¬ R 1 (η b) (η y) ∧ R 1 (η a) (η y)
  · -- the points above `b` for the first row move below `f b`
    obtain ⟨y, by', nby, ay⟩ := far
    let K : ι → Prop := fun j => R 1 (η b) (η j)
    have Kge : ∀ j, K j → b ≤ j := fun j hj => s.inc.le_iff_le.mp (presented_row_le s.pres (by omega) hj)
    have Klt : ∀ j, K j → j < y := fun j hj => lt_of_not_ge fun h =>
      nby (rowOne_between s.pres (by omega) (s.inc by').le (s.inc.monotone h) hj)
    have Kd : ∀ i j, b ≤ i → i ≤ j → K j → K i := fun i j h1 h2 hj =>
      rowOne_between s.pres (by omega) (s.inc.monotone h1) (s.inc.monotone h2) hj
    have st : Pg R n k ι fun β x => ∀ p : ι → O, (∀ i, p i < β) → Pl R n η k a b β (Sum.elim x p) → Copy R n η a b K β (Sum.elim x p) := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      refine Pg.congr (Pg.all_of_sg (κ := ι) (F := fun β v => ¬ Pl R n η (l + 1) a b β v ∨ Copy R n η a b K β v)
        (Sg.or (pg_pl (by omega) kn) (sg_mono (by omega) (sg_copy K)))) fun β x _ _ => ?_
      exact forall_congr' fun p => forall_congr' fun _ => by tauto
    have lowS := fun (p : ι → O) (hp : ∀ i, p i < f (η a)) (h : Pl R n η k a b (f (η a)) (Sum.elim (old η a f) p)) => by
      have vlt : ∀ i, (Sum.elim (old η a f) p : ι ⊕ ι → O) i < f (η a) := by
        rintro (i | i); exacts [xlt i, hp i]
      refine (Sg.transfer s.pres le_rfl (by omega) (sg_copy (η := η) (a := a) (b := b) K) s.pos (s.cov _ _ 1 le_rfl (by omega) ay) vlt).mpr ?_
      refine ⟨old η y f, fun j => ?_, ?_⟩
      · unfold old; split
        · exact s.mono _ _ ‹_›
        · exact s.pos.trans (s.mono _ _ (s.ab.trans by'))
      · rintro i j ⟨hi, hj, ij⟩
        by_cases jb : j < b
        · simp only [join, jb, ij.trans jb, if_true]
          exact h.1 i j ⟨ij.trans jb, jb, ij⟩
        have hj' := hj.resolve_left jb
        by_cases ib : i < b
        · simp only [join, jb, ib, if_true, if_false, old, Klt j hj']
          refine ⟨(vlt _).trans (s.mono _ _ (s.ab.trans_le (Kge j hj'))), fun l r => ?_⟩
          refine keep _ vlt (fun i ia => by simp [mg, old, ia]) h j (Kge j hj') (fun t ht => ?_) i ib _ (by omega) (by omega) r
          rcases Nat.eq_zero_or_pos t with rfl | t1
          · exact ht.2.2.1 hj'
          · exact no j (lt_of_le_of_ne (Kge j hj') fun e => by
              subst e; exact ht.2.2.1 (refl _ (by omega) (by have := ht.1; omega))) t t1 ht
        · have hi' := hi.resolve_left ib
          simp only [join, jb, ib, if_false, old, Klt j hj', Klt i hi', if_true]
          exact ⟨s.mono _ _ ij, fun l r => s.cov _ _ _ (by omega) (by omega) r⟩
    obtain ⟨w, w1, w2⟩ := (Pg.transfer s.pres (by omega) kn st s.pos s.up xlt).mp lowS (old η b f) ylt s.pl_b
    let G : ι → O := fun i => if K i then w i else f (η i)
    have Gs : ∀ i, (i < b ∨ K i) → G i = join a b (pr f η a b) w i := by
      intro i hi
      by_cases ib : i < b
      · have : ¬ K i := fun h => (Kge i h).not_gt ib
        simp only [G, this, join, ib, if_true, if_false, s.pr_eq ib]
      · simp only [G, hi.resolve_left ib, join, ib, if_true, if_false]
    have Gn : ∀ i, ¬ K i → G i = f (η i) := fun i h => if_neg h
    have Gl : ∀ i, K i → G i < f (η b) := fun i h => by simp only [G, h, if_true]; exact w1 i
    have Kb : K b := refl _ le_rfl (by omega)
    have Gle : ∀ i, G i ≤ f (η i) := by
      intro i
      by_cases hi : K i
      · refine (Gl i hi).le.trans ?_
        rcases (Kge i hi).eq_or_lt with rfl | h
        exacts [le_rfl, (s.mono _ _ h).le]
      · exact (Gn i hi).le
    refine s.glue m G (fun i j ij => ?_) Gle b (Gl b Kb)
    by_cases hj : j < b ∨ K j
    · have hi : i < b ∨ K i := by
        by_cases ib : i < b
        · exact .inl ib
        · have := le_of_not_gt ib
          exact .inr (Kd i j this ij.le (hj.resolve_left (this.trans ij.le).not_gt))
      rw [Gs i hi, Gs j hj]
      obtain ⟨h1, h2⟩ := w2 i j ⟨hi, hj, ij⟩
      refine ⟨h1, fun l l1 ln r => ?_⟩
      have := h2 ⟨l - 1, by omega⟩
      simp only [show l - 1 + 1 = l by omega] at this
      exact this r
    · simp only [not_or] at hj
      rw [Gn j hj.2]
      refine ⟨(Gle i).trans_lt (s.mono _ _ ij), fun l l1 ln r => ?_⟩
      by_cases hi : K i
      · exact absurd (s.tr (by omega) hi (s.dn l1 ln r)) hj.2
      · rw [Gn i hi]; exact s.cov _ _ _ l1 ln r
  · -- `[a, b)` moves below `f a`
    have nc : ∀ j, b ≤ j → ∀ t, ¬ Cross R η k a b j t := by
      intro j bj t ht
      have jb : b < j := lt_of_le_of_ne bj fun e => by
        subst e; exact ht.2.2.1 (refl _ (by omega) (by have := ht.1; omega))
      rcases Nat.eq_zero_or_pos t with rfl | t1
      · exact far ⟨j, jb, ht.2.2.1, s.dn (by omega) (by have := ht.1; omega) ht.2.2.2⟩
      · exact no j jb t t1 ht
    have st : Sg R n k ι fun β x => ∃ p : ι → O, (∀ i, p i < β) ∧ Pl R n η k a b β (Sum.elim x p) := by
      have := Sg.ex_of_pg (κ := ι) (pg_pl (R := R) (n := n) (η := η) (a := a) (b := b) (by omega : 1 ≤ k) kn)
      rwa [show k - 1 + 1 = k by omega] at this
    obtain ⟨p, hp, hpl⟩ := (Sg.transfer s.pres (by omega) kn st s.pos s.up xlt).mpr ⟨old η b f, ylt, s.pl_b⟩
    let v : ι ⊕ ι → O := Sum.elim (old η a f) p
    have vlt : ∀ i, v i < f (η a) := by
      rintro (i | i); exacts [xlt i, hp i]
    have vlow : ∀ i, i < a → v (mg a i) = f (η i) := fun i ia => by simp [v, mg, old, ia]
    let G : ι → O := fun i => if i < b then v (mg a i) else f (η i)
    have Gl : ∀ i, i < b → G i = v (mg a i) := fun i h => if_pos h
    have Gh : ∀ i, ¬ i < b → G i = f (η i) := fun i h => if_neg h
    refine s.glue m G (fun i j ij => ?_) (fun i => ?_) a (by rw [Gl a s.ab]; exact vlt _)
    · by_cases jb : j < b
      · rw [Gl i (ij.trans jb), Gl j jb]
        obtain ⟨h1, h2⟩ := hpl.1 i j ⟨ij.trans jb, jb, ij⟩
        refine ⟨h1, fun l l1 ln r => ?_⟩
        have := h2 ⟨l - 1, by omega⟩
        simp only [show l - 1 + 1 = l by omega] at this
        exact this r
      · rw [Gh j jb]
        have bj := le_of_not_gt jb
        by_cases ib : i < b
        · rw [Gl i ib]
          exact ⟨(vlt _).trans (s.mono _ _ (s.ab.trans_le bj)), keep v vlt vlow hpl j bj (nc j bj) i ib⟩
        · rw [Gh i ib]
          exact ⟨s.mono _ _ ij, fun l l1 ln r => s.cov _ _ _ l1 ln r⟩
    · by_cases ib : i < b
      · rw [Gl i ib]
        by_cases ia : i < a
        · exact (vlow i ia).le
        · refine (vlt _).le.trans ?_
          rcases (le_of_not_gt ia).eq_or_lt with rfl | h
          exacts [le_rfl, (s.mono _ _ h).le]
      · exact (Gh i ib).le

end New

/-- **The first new relation of a minimal covering, every row.** If a minimal covering adds no relation below row `k`, but one
of row `k`, then there are points `a < b < y` with `a ≤ₖ₋₁ b` and `f a ≤ₖ f b` new, and a row `1 ≤ s ≤ k - 2` such that `b ≤ₛ y`
but not `b ≤ₛ₊₁ y`, and `a ≤ₛ₊₂ y`. -/
theorem crossing_row (h : presents (· ≤ n) false R) {k : ℕ} (k2 : 2 ≤ k) (kn : k ≤ n) (m : Minimal R n U f)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y) {a t : O} (ha : a ∈ U) (ht : t ∈ U)
    (nt : ¬ R k a t) (rt : R k (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, a < b ∧ b < y ∧ R (k - 1) a b ∧ ¬ R k a b ∧ R k (f a) (f b) ∧
      ∃ s, 1 ≤ s ∧ s + 2 ≤ k ∧ R s b y ∧ ¬ R (s + 1) b y ∧ R (s + 2) a y := by
  have ne : (U.filter fun j => ¬ R k a j ∧ R k (f a) (f j)).Nonempty := ⟨t, by simp [ht, nt, rt]⟩
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image _ (fun x : O => x) ne
  simp only [Finset.mem_filter] at hb hm
  obtain ⟨hb, nb, rb⟩ := hb
  have ab1 : R (k - 1) a b := low a ha b hb (k - 1) (by omega) (by omega)
    (presented_row_down h (show k - 1 ≤ n by omega) kn (by omega) rb)
  have ab : a < b := lt_of_le_of_ne (presented_row_le h (by omega) ab1) (by
    rintro rfl; exact nb (RnHardWall.rows_refl_of_allowed h (by omega) kn _))
  let η : Fin U.card → O := U.orderEmbOfFin rfl
  have mem : ∀ i, η i ∈ U := U.orderEmbOfFin_mem rfl
  have rng : ∀ x, x ∈ U ↔ ∃ i, η i = x := fun x => by
    have e : x ∈ Set.range (U.orderEmbOfFin rfl) ↔ x ∈ U := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨i, rfl⟩ := (rng a).mp ha
  obtain ⟨j, rfl⟩ := (rng b).mp hb
  have s : New R n U f η k i j :=
    { inc := (U.orderEmbOfFin rfl).strictMono, rng := rng, pres := h, k2 := k2, kn := kn
      mono := fun i j ij => m.1.1 _ (mem i) _ (mem j) ((U.orderEmbOfFin rfl).strictMono ij)
      cov := fun i j k k1 k3 r => m.1.2 _ (mem i) _ (mem j) k k1 k3 r
      ab := (U.orderEmbOfFin rfl).lt_iff_lt.mp ab, low := ab1, nab := nb, up := rb
      first := fun i hi r => by_contra fun no => (hm _ ⟨mem i, no, r⟩).not_gt ((U.orderEmbOfFin rfl).strictMono hi) }
  obtain ⟨y, by', t, t1, tk, h1, h2, h3⟩ := s.crossing m
  exact ⟨_, hb, _, mem y, ab, (U.orderEmbOfFin rfl).strictMono by', ab1, nb, rb, t, t1, tk, h1.resolve_left (by omega), h2, h3⟩

end Main

#print axioms crossing_row

end LogicUnity.CrossRepo.RoadRowCrossing
