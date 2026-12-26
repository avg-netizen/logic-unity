import LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo

/-!
# An arch over the first `s = 2` crossing for row-4 exactness in pure `Rₙ` (`n ≥ 4`)

`GeminiWallsCrossingGeTwo.crossing_row_ge_two` proves that if a minimal covering `f` of a finite
set `U` in pure `Rₙ` (`3 ≤ k ≤ n`) adds no relation below row `k` and adds `f a ≤ₖ f t`
(`¬ a ≤ₖ t`), then there exist `b, y ∈ U` (`a < b < y`, `a ≤ₖ₋₁ b`, `¬ a ≤ₖ b`, `f a ≤ₖ f b`)
and `2 ≤ s ≤ k - 2` with `b ≤ₛ y`, `¬ b ≤ₛ₊₁ y`, and `a ≤ₛ₊₂ y`. At `k = 4` (`crossing_row_four`),
this forces `s = 2`: `b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y`.

Here we prove that an `s = 2` crossing alone is not enough when `4 ≤ k ≤ n`: if there is no
crossing of row `s ≥ 3` (which is automatic at `k = 4`), then the minimal `s = 2` crossing `y`
above `b` must be straddled by an **arch** `i, j ∈ U` with `b ≤ i < y < j`, `b ≤₂ i`, `b ≤₂ j`,
and either:
- `b < i ∧ i ≤₂ j ∧ ¬ i ≤₂ y ∧ ¬ y ≤₁ j`, or
- `i ≤₃ j ∧ ¬ i ≤₃ y ∧ ¬ y ≤₂ j`.

The proof upgrades `Psi` to `Σ₃` by including both `Top R 1` (`Π₁`) and `Top R 2` (`Π₂`) links on
`K = [b, y)` and transfers `SenK₂` (`Πₖ`) via `f a ≤ₖ f b`, using `a ≤₄ y` (`f a ≤₃ f y`) to
reflect `Psi₂` from `E = f y` down to `f a`.

As immediate consequences (in every pure `Rₙ`, `4 ≤ n`):
- `crossing_row_ge_three_or_arch`: for any `4 ≤ k ≤ n`, a first new row-`k` relation has either a
  crossing with `3 ≤ s ≤ k - 2`, or a minimal `s = 2` crossing with an arch over it;
- `crossing_row_four_arch`: every first new row-4 relation has a minimal `s = 2` crossing with an
  arch over it;
- `row_four_exact_of_no_arch`: if `U` contains no such arch configuration, every minimal covering
  of `U` is exact through row 4;
- `row_four_exact_of_card_le_three`: every minimal covering of a set `U` with `U.card ≤ 3` is
  exact through row 4.
-/

namespace LogicUnity.CrossRepo.GeminiWallsFourArch

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RnGeneralCoreHierarchy RoadWallsDef
open Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3CoverExact
open RoadRowCrossing GeminiWallsCrossingGeTwo

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

section Setting
variable {R : Rows} {n : ℕ} {U : Finset O} {f : O → O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O}
variable {k : ℕ} {a b : ι}

/-- A copy of `K` above `q` inside `β`, with `Top R 1` links on `link₁` and `Top R 2` links on
`link₂`. Complexity: `Σ₃` for `3 ≤ n`. -/
def Psi₂ (R : Rows) (n : ℕ) (η : ι → O) (a b : ι) (K link₁ link₂ : ι → Prop) : Stmt ((ι ⊕ ι) ⊕ Unit) :=
  fun β v =>
    ∃ w : ι → O, (∀ j, w j < β) ∧
      (∀ j, K j → v (Sum.inr ()) < w j) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl i)) w) ∧
      (∀ j, link₁ j → Top R 1 β (w j)) ∧
      (∀ j, link₂ j → Top R 2 β (w j))

/-- `PhiK` implies `Psi₂`. Complexity: `Πₖ` for `4 ≤ k ≤ n`. -/
def SenK₂ (R : Rows) (n : ℕ) (η : ι → O) (k : ℕ) (a b : ι) (K link₁ link₂ : ι → Prop) : Stmt ι :=
  fun β x =>
    ∀ w : ι ⊕ Unit → O, (∀ j, w j < β) → PhiK R n η k a b K β (Sum.elim x fun i => w (.inl i)) →
      Psi₂ R n η a b K link₁ link₂ β (Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u))

lemma sg_psi₂ (hn : 3 ≤ n) (K link₁ link₂ : ι → Prop) :
    Sg R n 3 ((ι ⊕ ι) ⊕ Unit) (Psi₂ R n η a b K link₁ link₂) := by
  haveI : Fact (3 ≤ n) := ⟨hn⟩
  refine Sg.ex_of_pg (κ := ι) (F := fun β v =>
    ((∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j))) ∧
    ((∀ j, link₁ j → Top R 1 β (v (Sum.inr j))) ∧
     (∀ j, link₂ j → Top R 2 β (v (Sum.inr j))))) ?_ |>.congr fun β v _ _ => ?_
  · refine Pg.and (pg_mono (Nat.zero_le 2) (RoadWalls3CoverExact.sg_copy a b K).zero_not) ?_
    refine Pg.and ?_ ?_
    · exact Pg.all fun j => Pg.imp _ fun _ => pg_mono (by omega) (pg_top (by omega) (Sum.inr j))
    · exact Pg.all fun j => Pg.imp _ fun _ => pg_top (by omega) (Sum.inr j)
  · constructor
    · rintro ⟨w, hw, h1, h2, h3, h4⟩; exact ⟨w, hw, ⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨w, hw, ⟨h1, h2⟩, h3, h4⟩; exact ⟨w, hw, h1, h2, h3, h4⟩

lemma pg_senK₂ (k4 : 4 ≤ k) (kn : k ≤ n) (K link₁ link₂ : ι → Prop) :
    Pg R n k ι (SenK₂ R n η k a b K link₁ link₂) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  let e : (ι ⊕ ι) ⊕ Unit → ι ⊕ (ι ⊕ Unit) :=
    Sum.elim (Sum.elim .inl fun i => .inr (.inl i)) fun u => .inr (.inr u)
  have h1 : Sg R n (k - 1) (ι ⊕ (ι ⊕ Unit)) fun β v => ¬ PhiK R n η k a b K β (v ∘ e ∘ Sum.inl) :=
    Sg.reindex (e ∘ Sum.inl) (pg_phiK (by omega) kn K)
  have h2 : Sg R n (k - 1) (ι ⊕ (ι ⊕ Unit)) fun β v => Psi₂ R n η a b K link₁ link₂ β (v ∘ e) :=
    sg_mono (show 3 ≤ k - 1 by omega) (Sg.reindex e (sg_psi₂ (by omega) K link₁ link₂))
  have hall : Pg R n (k - 1 + 1) ι (SenK₂ R n η k a b K link₁ link₂) := by
    refine Pg.congr (Pg.all_of_sg (h1.or h2)) fun β x _ _ => forall_congr' fun w => forall_congr' fun _ => ?_
    have e1 : Sum.elim x w ∘ e ∘ Sum.inl = Sum.elim x fun i => w (.inl i) := by
      funext i; rcases i with i | i <;> rfl
    have e2 : Sum.elim x w ∘ e = Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u) := by
      funext i; rcases i with (i | i) | i <;> rfl
    rw [e1, e2]; tauto
  rwa [show k - 1 + 1 = k by omega] at hall

section Proof
variable (s : New R n U f η k a b) (k4 : 4 ≤ k)
include s k4

private lemma refl' (x : O) {l : ℕ} (h1 : 1 ≤ l) (h3 : l ≤ n) : R l x x :=
  RnHardWall.rows_refl_of_allowed s.pres h1 h3 x

private lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y :=
  rowOne_between s.pres (by have := s.kn; omega) h1 h2 h

private lemma respO {l : ℕ} (hl : 1 ≤ l) (hl3 : l + 1 ≤ n) {x y z : O} (h1 : x ≤ y)
    (h : R (l + 1) x z) (h2 : R l y z) : R (l + 1) x y :=
  R3FirstLaws.row_succ_respects s.pres hl (by omega) hl3 h1 h h2

private lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 (η x) (η z)) : R 1 (η x) (η y) :=
  betO s k4 (s.inc.monotone h1) (s.inc.monotone h2) h

private lemma resp {l : ℕ} (hl : 1 ≤ l) (hl3 : l + 1 ≤ n) {x y z : ι} (h1 : x ≤ y)
    (h : R (l + 1) (η x) (η z)) (h2 : R l (η y) (η z)) : R (l + 1) (η x) (η y) :=
  respO s k4 hl hl3 (s.inc.monotone h1) h h2

private lemma le' {l : ℕ} (hl : l ≤ n) {x y : ι} (h : R l (η x) (η y)) : x ≤ y :=
  s.inc.le_iff_le.mp (presented_row_le s.pres hl h)

private lemma mono' {i j : ι} (h : i ≤ j) : f (η i) ≤ f (η j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (s.mono _ _ h).le

private lemma good_iff' {S : ι → Prop} {g : ι → O} (h : Good R n η S g) {i j : ι} (hi : S i) (hj : S j)
    (ij : i < j) {l : ℕ} (l1 : 1 ≤ l) (ln : l ≤ n) (r : R l (η i) (η j)) : R l (g i) (g j) := by
  have := (h i j ⟨hi, hj, ij⟩).2 ⟨l - 1, by omega⟩
  simp only [show l - 1 + 1 = l by omega] at this
  exact this r

/-- Local version of `GeminiWallsCrossingGeTwo.fillK`: only requires no crossing of row `≥ 2`
inside `K`. -/
lemma fillK_on {K : ι → Prop}
    (no2 : ∀ j : ι, K j → b < j → ∀ t, 2 ≤ t → ¬ Cross R η k a b j t)
    (hK : Init R η b K) {p : ι → O} (hp : ∀ i, p i < f (η a))
    (h : PhiK R n η k a b K (f (η a)) (Sum.elim (New.old η a f) p)) :
    ∃ w : ι → O, (∀ j, K j → f (η a) < w j ∧ w j ≤ f (η j)) ∧
      (∀ j, K j → (∀ y, Bound₁ R η a b K y → ¬ R 1 (η y) (η j)) → w j = f (η j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (Sum.elim (New.old η a f) p) w) := by
  have kn := s.kn
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  set v : ι ⊕ ι → O := Sum.elim (New.old η a f) p with hv
  have hvlt : ∀ i, v i < f (η a) := by
    rintro (i | i)
    · simp only [hv, Sum.elim_inl, New.old]
      split
      · exact s.mono _ _ ‹_›
      · exact s.pos
    · exact hp i
  have vlow : ∀ i, i < a → v (mg a i) = f (η i) := fun i hi => by simp [hv, mg, New.old, hi]
  obtain ⟨hpl, g3⟩ := h
  have copies : ∀ y, Bound₁ R η a b K y → ∃ w : ι → O, (∀ j, w j < f (η y)) ∧
      (∀ j, Blk R η K y j → (∀ i : ι, i < y → f (η i) < w j)) ∧
      Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w) := by
    intro y hy
    have by' : b < y := lt_of_le_of_ne (le' s k4 (by omega) (hK.one y hy.1)) fun e =>
      hy.2.1 (by rw [e]; exact refl' s k4 _ (by omega) (by omega))
    have st : Pg R n 2 (ι ⊕ ι) fun β v => ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk R η K y j → q () < w j) ∧ Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w) := by
      refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
      exact Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
        (RoadWalls3CoverExact.sg_copy a b (Blk R η K y)).zero_not
    have ay2 : R 2 (f (η a)) (f (η y)) := s.cov _ _ 2 (by omega) (by omega) (s.dn (by omega) (by omega) hy.2.2)
    have h' := (Pg.transfer s.pres (by omega) (by omega) st s.pos ay2 hvlt).mp (g3 y hy)
    have ne : (Finset.univ.filter fun i : ι => i < y).Nonempty := ⟨b, by simpa using by'⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
    obtain ⟨w, hw, hq, hg⟩ := h' (fun _ => f (η c)) fun _ => s.mono _ _ (by simpa using hc)
    exact ⟨w, hw, fun j hj i hi => (mono' s k4 (hmax i (by simpa using hi))).trans_lt (hq j hj), hg⟩
  choose! W W1 W2 W3 using copies
  have root : ∀ j, (∃ y, Bound₁ R η a b K y ∧ R 1 (η y) (η j)) →
      ∃ y, Bound₁ R η a b K y ∧ R 1 (η y) (η j) ∧ ∀ y', Bound₁ R η a b K y' → R 1 (η y') (η j) → y ≤ y' := by
    intro j hj
    have ne : (Finset.univ.filter fun y : ι => Bound₁ R η a b K y ∧ R 1 (η y) (η j)).Nonempty := by
      obtain ⟨y, hy⟩ := hj; exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
    have hy' : Bound₁ R η a b K y ∧ R 1 (η y) (η j) := by simpa using hy
    exact ⟨y, hy'.1, hy'.2, fun y' h1 h2 => hmin y' (by simpa using And.intro h1 h2)⟩
  choose! r r1 r2 r3 using root
  let mv : ι → Prop := fun j => ∃ y, Bound₁ R η a b K y ∧ R 1 (η y) (η j)
  let w : ι → O := fun j => if mv j then W (r j) j else f (η j)
  have wmv : ∀ j, mv j → w j = W (r j) j := fun j h => if_pos h
  have wst : ∀ j, ¬ mv j → w j = f (η j) := fun j h => if_neg h
  have bge : ∀ j, K j → b ≤ j := fun j hj => le' s k4 (by omega) (hK.one j hj)
  have rle : ∀ j, mv j → r j ≤ j := fun j h => le' s k4 (by omega) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => lt_of_le_of_ne (bge _ (r1 j h).1)
    fun e => (r1 j h).2.1 (by rw [e]; exact refl' s k4 _ (by omega) (by omega))
  have wlt : ∀ j, mv j → w j < f (η (r j)) := fun j h => by rw [wmv j h]; exact W1 _ (r1 j h) j
  have wgt : ∀ j, K j → mv j → ∀ i, i < r j → f (η i) < w j := fun j hj h i hi => by
    rw [wmv j h]; exact W2 _ (r1 j h) j ⟨hj, r2 j h⟩ i hi
  have wle : ∀ j, w j ≤ f (η j) := fun j => by
    by_cases h : mv j
    · exact (wlt j h).le.trans (mono' s k4 (rle j h))
    · exact (wst j h).le
  refine ⟨w, fun j hj => ⟨?_, wle j⟩, fun j hj h => wst j fun ⟨y, h1, h2⟩ => h y h1 h2, ?_⟩
  · by_cases h : mv j
    · exact s.flt.trans (wgt j hj h b (blt j h))
    · rw [wst j h]; exact s.mono _ _ (s.ab.trans_le (bge j hj))
  · rintro i j ⟨hi, hj, ij⟩
    by_cases hjb : j < b
    · have hib := ij.trans hjb
      simp only [join, hjb, hib, if_true]
      exact hpl.1 i j ⟨hib, hjb, ij⟩
    have hjK : K j := hj.resolve_left hjb
    have low : ∀ i, i < b → join a b v w i = v (mg a i) := fun i h => if_pos h
    have hig : ∀ i, ¬ i < b → join a b v w i = w i := fun i h => if_neg h
    rw [hig j hjb]
    by_cases hmj : mv j
    · by_cases hib : i < b
      · rw [low i hib]
        have := W3 _ (r1 j hmj) i j ⟨.inl hib, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_true, if_false, wmv j hmj] using this
      rw [hig i hib]
      have hiK : K i := hi.resolve_left hib
      by_cases hsame : r j ≤ i
      · have ri : R 1 (η (r j)) (η i) := bet s k4 hsame ij.le (r2 j hmj)
        have hmi : mv i := ⟨_, r1 j hmj, ri⟩
        have hle := r3 i hmi _ (r1 j hmj) ri
        have e : r i = r j := le_antisymm hle
          (r3 j hmj _ (r1 i hmi) (s.tr (by omega) (bet s k4 hle hsame (r2 i hmi)) (r2 j hmj)))
        have := W3 _ (r1 j hmj) i j ⟨.inr ⟨hiK, ri⟩, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_false, wmv j hmj, wmv i hmi, e] using this
      · have hir : i < r j := lt_of_not_ge hsame
        refine ⟨(wle i).trans_lt (wgt j hjK hmj i hir), fun l hl => ?_⟩
        have k1 : R 1 (η i) (η (r j)) := bet s k4 hir.le (rle j hmj) (s.dn (by omega) (by omega) hl)
        have hi' : ¬ mv i := fun h => by
          have h' : R 1 (η (r i)) (η (r j)) := s.tr (by omega) (r2 i h) k1
          exact absurd (r3 j hmj _ (r1 i h) (s.tr (by omega) h' (r2 j hmj))) (not_le.mpr ((rle i h).trans_lt hir))
        have k0 : l.val = 0 := by
          by_contra hne
          have i2 : R 2 (η i) (η (r j)) := resp s k4 le_rfl (by omega) hir.le (s.dn (by omega) (by omega) hl) (r2 j hmj)
          have i3 : R 3 (η a) (η i) := resp s k4 (by omega) (by omega) (s.ab.le.trans (bge i hiK)) (r1 j hmj).2.2 i2
          have nb2 : ¬ R 2 (η b) (η i) := fun hbi => (r1 j hmj).2.1 (s.tr (by omega) hbi i2)
          exact hi' ⟨i, ⟨hiK, nb2, i3⟩, refl' s k4 _ le_rfl (by omega)⟩
        rw [k0, wst i hi']
        exact betO s k4 (wgt j hjK hmj i hir).le (wlt j hmj).le (s.cov _ _ 1 le_rfl (by omega) k1)
    · rw [wst j hmj]
      by_cases hib : i < b
      · rw [low i hib]
        have hja : f (η a) < f (η j) := s.mono _ _ (s.ab.trans_le (bge j hjK))
        refine ⟨(hvlt _).trans hja, fun l hl => ?_⟩
        by_cases hia : i < a
        · rw [vlow i hia]; exact s.cov _ _ _ (by omega) (by omega) hl
        have hai := le_of_not_gt hia
        have nc : ∀ t, ¬ Cross R η k a b j t := by
          intro t ht
          rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | t2
          · exact ht.2.2.1 (hK.one j hjK)
          · exact hmj ⟨j, ⟨hjK, ht.2.2.1, ht.2.2.2⟩, refl' s k4 _ le_rfl (by omega)⟩
          · have bj : b < j := lt_of_le_of_ne (bge j hjK) fun e => by
              subst e; exact ht.2.2.1 (refl' s k4 _ (by omega) (by have := ht.1; omega))
            exact no2 j hjK bj t t2 ht
        obtain ⟨lk, e1, e2⟩ := s.edge hai hib (bge j hjK) nc (Nat.succ_pos _) l.isLt hl
        have ht := (s.top_a lk _ (hvlt _)).mp (hpl.2 i ⟨l.val + 1, lk⟩ ⟨hai, hib, Nat.succ_pos _, e1⟩)
        exact s.tr l.isLt (ht.resolve_left (Nat.succ_ne_zero _)) (s.cov a j (l.val + 1) (Nat.succ_pos _) l.isLt e2)
      · rw [hig i hib]
        have nmi : ∀ l : Fin n, R (l.val + 1) (η i) (η j) → ¬ mv i := fun l hl h => hmj
          ⟨_, r1 i h, s.tr (by omega) (r2 i h) (s.dn (by omega) (by omega) hl)⟩
        refine ⟨(wle i).trans_lt (s.mono _ _ ij), fun l hl => ?_⟩
        rw [wst i (nmi l hl)]
        exact s.cov _ _ _ (by omega) (by omega) hl

/-- **Moving `K` down with `Top R 1` and `Top R 2` links.** Requires `4 ≤ k ≤ n` and `f a ≤₄ E`. -/
lemma move_downK₂ (m : Minimal R n U f)
    {K link₁ link₂ : ι → Prop}
    (no2 : ∀ j : ι, K j → b < j → ∀ t, 2 ≤ t → ¬ Cross R η k a b j t)
    (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound₁ R η a b K y → K j → R 1 (η y) (η j) → j < t)
    {E : O} (hE : ∀ j, K j → f (η j) < E) (aE4 : R 4 (f (η a)) E)
    (hl₁ : ∀ j, link₁ j → K j ∧ (∀ y, Bound₁ R η a b K y → ¬ R 1 (η y) (η j)) ∧ R 1 (f (η j)) E)
    (hl₂ : ∀ j, link₂ j → K j ∧ (∀ y, Bound₁ R η a b K y → ¬ R 1 (η y) (η j)) ∧ R 2 (f (η j)) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ l, 1 ≤ l → l ≤ n → R l (η i) (η j) →
      (l = 1 ∧ link₁ i ∧ R 1 (η b) (η j)) ∨ (l = 2 ∧ link₂ i ∧ R 2 (η b) (η j))) : False := by
  have kn := s.kn
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have aE_lt : f (η a) < E := s.flt.trans (hE b hK.self)
  have E0 : 0 < E := s.pos.trans aE_lt
  have aE3 : R 3 (f (η a)) E := presented_row_down s.pres (by omega) (by omega) (by omega) aE4
  have cofE : ∀ j < 2, Cof R j E := fun j hj => (top_ends s.pres (by omega) (by omega) aE_lt aE4 j).2 (by omega)
  have cofB : ∀ j < 2, Cof R j (f (η b)) := fun j hj => (top_ends s.pres (by omega) kn s.flt s.up j).2 (by omega)
  have xlt : ∀ i, New.old η a f i < f (η a) := fun i => by
    unfold New.old; split
    · exact s.mono _ _ ‹_›
    · exact s.pos
  have low : SenK₂ R n η k a b K link₁ link₂ (f (η a)) (New.old η a f) := by
    intro w hw hphi
    obtain ⟨w', h1, h2, h3⟩ := fillK_on s k4 no2 hK (p := fun i => w (.inl i)) (fun i => hw _) hphi
    have big : Psi₂ R n η a b K link₁ link₂ E
        (Sum.elim (Sum.elim (New.old η a f) fun i => w (.inl i)) fun u => w (.inr u)) := by
      refine ⟨fun j => if K j then w' j else 0, fun j => ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · dsimp only; split
        · exact (h1 j ‹_›).2.trans_lt (hE j ‹_›)
        · exact E0
      · simp only [hj, if_true, Sum.elim_inr]
        exact (hw _).trans (h1 j hj).1
      · exact Spur.join_congr (fun j hj hjb => by simp [hj.resolve_left hjb]) h3
      · obtain ⟨kj, nb, r⟩ := hl₁ j hj
        simp only [kj, if_true, h2 j kj nb]
        exact (top_iff s.pres (by omega) (fun i hi => cofE i (by omega)) (f (η j)) (hE j kj)).mpr (.inr r)
      · obtain ⟨kj, nb, r⟩ := hl₂ j hj
        simp only [kj, if_true, h2 j kj nb]
        exact (top_iff s.pres (by omega) cofE (f (η j)) (hE j kj)).mpr (.inr r)
    have vlt : ∀ i, (Sum.elim (Sum.elim (New.old η a f) fun i => w (.inl i)) fun u => w (.inr u) : (ι ⊕ ι) ⊕ Unit → O) i < f (η a) := by
      rintro ((i | i) | i)
      exacts [xlt i, hw _, hw _]
    exact (Sg.transfer s.pres (by omega) (by omega) (sg_psi₂ (by omega) K link₁ link₂) s.pos aE3 vlt).mpr big
  have high := (Pg.transfer s.pres (by omega) kn (pg_senK₂ k4 kn K link₁ link₂) s.pos s.up xlt).mp low
  have ne : (Finset.univ.filter fun i : ι => i < b).Nonempty := ⟨a, by simpa using s.ab⟩
  obtain ⟨c, hc, _⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  obtain ⟨w, w1, w2, w3, w4₁, w4₂⟩ := high (Sum.elim (New.old η b f) fun _ => f (η c)) (by
    rintro (i | i)
    · simp only [Sum.elim_inl, New.old]; split
      · exact s.mono _ _ ‹_›
      · exact bpos
    · exact s.mono _ _ (by simpa using hc)) (phiK_up s (by omega) hK bt cut)
  have ej : ∀ i, i < b → join a b (fun i => (Sum.elim (Sum.elim (New.old η a f) fun i =>
      (Sum.elim (New.old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inl i)) fun u =>
      (Sum.elim (New.old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = f (η i) := by
    intro i hi
    by_cases h : i < a <;> simp [join, mg, New.old, h, hi]
  have ew : ∀ i, ¬ i < b → join a b (fun i => (Sum.elim (Sum.elim (New.old η a f) fun i =>
      (Sum.elim (New.old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inl i)) fun u =>
      (Sum.elim (New.old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = w i := by
    intro i hi
    simp only [join, hi, if_false]
  have bge : ∀ j, K j → b ≤ j := fun j hj => le' s k4 (by omega) (hK.one j hj)
  let G : ι → O := fun i => if K i then w i else f (η i)
  have GK : ∀ i, K i → G i = w i := fun i h => if_pos h
  have GN : ∀ i, ¬ K i → G i = f (η i) := fun i h => if_neg h
  have Glt : ∀ i, K i → G i < f (η b) := fun i h => by rw [GK i h]; exact w1 i
  refine s.glue m G (fun i j ij => ?_) (fun i => ?_) b (Glt b hK.self)
  · by_cases hj : K j
    · by_cases hi : i < b
      · have ni : ¬ K i := fun h => (bge i h).not_gt hi
        rw [GN i ni, GK j hj]
        have nj : ¬ j < b := (bge j hj).not_gt
        have h1 := (w3 i j ⟨.inl hi, .inr hj, ij⟩).1
        have h2 := fun l l1 ln r => good_iff' s k4 w3 (.inl hi) (.inr hj) ij (l := l) l1 ln r
        simp only [ej i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
      · have hi' := le_of_not_gt hi
        have ki := hK.down i j hi' ij.le hj
        have nj : ¬ j < b := (bge j hj).not_gt
        rw [GK i ki, GK j hj]
        have h1 := (w3 i j ⟨.inr ki, .inr hj, ij⟩).1
        have h2 := fun l l1 ln r => good_iff' s k4 w3 (.inr ki) (.inr hj) ij (l := l) l1 ln r
        simp only [ew i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
    · rw [GN j hj]
      by_cases hi : K i
      · have bj : b ≤ j := (bge i hi).trans ij.le
        refine ⟨(Glt i hi).trans_le (mono' s k4 bj), fun l l1 ln r => ?_⟩
        rcases out i j hi hj ij l l1 ln r with ⟨rfl, li, r1⟩ | ⟨rfl, li, r2⟩
        · have wi1 : R 1 (w i) (f (η b)) :=
            ((top_iff s.pres (by omega) (fun j hj => cofB j (by omega)) (w i) (w1 i)).mp (w4₁ i li)).resolve_left (by omega)
          rw [GK i hi]
          exact s.tr (by omega) wi1 (s.cov _ _ 1 le_rfl (by omega) r1)
        · have wi2 : R 2 (w i) (f (η b)) :=
            ((top_iff s.pres (by omega) cofB (w i) (w1 i)).mp (w4₂ i li)).resolve_left (by omega)
          rw [GK i hi]
          exact s.tr (by omega) wi2 (s.cov _ _ 2 (by omega) (by omega) r2)
      · rw [GN i hi]
        exact ⟨s.mono _ _ ij, fun l l1 ln r => s.cov _ _ _ l1 ln r⟩
  · by_cases hi : K i
    · exact (Glt i hi).le.trans (mono' s k4 (bge i hi))
    · exact (GN i hi).le

/-- **Core structural theorem (`4 ≤ k ≤ n`).** If a first new relation `f a ≤ₖ f b` has no crossing
of row `≥ 3`, then the minimal `s = 2` crossing `y` above `b` must be straddled by an arch
`b ≤ i < y < j` (`b ≤₂ i`, `b ≤₂ j`) with either `b < i ∧ i ≤₂ j ∧ ¬ i ≤₂ y ∧ ¬ y ≤₁ j` or
`i ≤₃ j ∧ ¬ i ≤₃ y ∧ ¬ y ≤₂ j`. -/
theorem arch_of_no_three (m : Minimal R n U f)
    (no3 : ∀ y : ι, b < y → ∀ t, 3 ≤ t → ¬ Cross R η k a b y t) :
    ∃ y i j : ι, b < y ∧ R 2 (η b) (η y) ∧ ¬ R 3 (η b) (η y) ∧ R 4 (η a) (η y) ∧
      (∀ z : ι, b < z → z < y → ¬ (R 2 (η b) (η z) ∧ ¬ R 3 (η b) (η z) ∧ R 4 (η a) (η z))) ∧
      b ≤ i ∧ i < y ∧ y < j ∧ R 2 (η b) (η i) ∧ R 2 (η b) (η j) ∧
      ((b < i ∧ R 2 (η i) (η j) ∧ ¬ R 2 (η i) (η y) ∧ ¬ R 1 (η y) (η j)) ∨
       (R 3 (η i) (η j) ∧ ¬ R 3 (η i) (η y) ∧ ¬ R 2 (η y) (η j))) := by
  have kn := s.kn
  obtain ⟨y₀, hy₀, t₀, ht₀, hcr₀⟩ := crossing_ge_two s (by omega) m
  have ht₂ : t₀ = 2 := by
    by_contra hne
    exact no3 y₀ hy₀ t₀ (by omega) hcr₀
  subst ht₂
  have neS : (Finset.univ.filter fun z : ι =>
      b < z ∧ R 2 (η b) (η z) ∧ ¬ R 3 (η b) (η z) ∧ R 4 (η a) (η z)).Nonempty :=
    ⟨y₀, by simpa using And.intro hy₀ (And.intro (hcr₀.2.1.resolve_left (by omega)) (And.intro hcr₀.2.2.1 hcr₀.2.2.2))⟩
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image _ (fun z : ι => z) neS
  obtain ⟨by', b2y, nb3y, a4y⟩ : b < y ∧ R 2 (η b) (η y) ∧ ¬ R 3 (η b) (η y) ∧ R 4 (η a) (η y) := by simpa using hy
  have ymin : ∀ z : ι, b < z → z < y → ¬ (R 2 (η b) (η z) ∧ ¬ R 3 (η b) (η z) ∧ R 4 (η a) (η z)) :=
    fun z bz zy hz => (hymin z (by simpa using And.intro bz hz)).not_gt zy
  by_contra noarch
  let K : ι → Prop := fun z => b ≤ z ∧ z < y
  let link₁ : ι → Prop := fun z => K z ∧ R 1 (η z) (η y)
  let link₂ : ι → Prop := fun z => K z ∧ R 2 (η z) (η y)
  have b1y : R 1 (η b) (η y) := s.dn (by omega) (by omega) b2y
  have hK : Init R η b K :=
    ⟨⟨le_rfl, by'⟩, fun j hj => bet s k4 hj.1 hj.2.le b1y, fun i j h1 h2 hj => ⟨h1, h2.trans_lt hj.2⟩⟩
  have no2_K : ∀ j : ι, K j → b < j → ∀ t, 2 ≤ t → ¬ Cross R η k a b j t := by
    intro j hj bj t ht hcr
    by_cases t3 : 3 ≤ t
    · exact no3 j bj t t3 hcr
    · have ht' : t = 2 := by omega
      subst ht'
      exact ymin j bj hj.2 ⟨hcr.2.1.resolve_left (by omega), hcr.2.2.1, hcr.2.2.2⟩
  have no_bnd₁ : ∀ j : ι, K j → R 1 (η j) (η y) → ∀ x, Bound₁ R η a b K x → ¬ R 1 (η x) (η j) := by
    intro j _ jy x hx xj
    have xy : R 1 (η x) (η y) := s.tr (by omega) xj jy
    exact hx.2.1 (resp s k4 le_rfl (by omega) hx.1.1 b2y xy)
  refine move_downK₂ s k4 m (K := K) (link₁ := link₁) (link₂ := link₂) no2_K hK b1y (fun _ j _ hj _ => hj.2)
    (E := f (η y)) (fun j hj => s.mono _ _ hj.2) (s.cov _ _ 4 (by omega) (by omega) a4y)
    (fun j hj => ⟨hj.1, no_bnd₁ j hj.1 hj.2, s.cov _ _ 1 le_rfl (by omega) hj.2⟩)
    (fun j hj => ⟨hj.1, no_bnd₁ j hj.1 (s.dn (by omega) (by omega) hj.2), s.cov _ _ 2 (by omega) (by omega) hj.2⟩) ?_
  intro i j hi hj ij l l1 ln r
  have yj : y ≤ j := le_of_not_gt fun h => hj ⟨hi.1.trans ij.le, h⟩
  have ij1 : R 1 (η i) (η j) := s.dn l1 ln r
  have iy1 : R 1 (η i) (η y) := bet s k4 hi.2.le yj ij1
  have b2i : R 2 (η b) (η i) := resp s k4 le_rfl (by omega) hi.1 b2y iy1
  have b1j : R 1 (η b) (η j) := s.tr (by omega) (hK.one i hi) ij1
  rcases (show l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | l3
  · exact .inl ⟨rfl, ⟨hi, iy1⟩, b1j⟩
  · have b2j : R 2 (η b) (η j) := s.tr (by omega) b2i r
    by_cases iy2 : R 2 (η i) (η y)
    · exact .inr ⟨rfl, ⟨hi, iy2⟩, b2j⟩
    · have bi : b < i := lt_of_le_of_ne hi.1 fun e => iy2 (by rw [← e]; exact b2y)
      have yltj : y < j := lt_of_le_of_ne yj fun e => iy2 (by rw [e]; exact r)
      have ny1j : ¬ R 1 (η y) (η j) := fun hyj => iy2 (resp s k4 le_rfl (by omega) hi.2.le r hyj)
      exact (noarch ⟨y, i, j, by', b2y, nb3y, a4y, ymin, hi.1, hi.2, yltj, b2i, b2j,
        .inl ⟨bi, r, iy2, ny1j⟩⟩).elim
  · have ij3 : R 3 (η i) (η j) := s.dn (by omega) ln r
    have b2j : R 2 (η b) (η j) := s.tr (by omega) b2i (s.dn (by omega) (by omega) ij3)
    have niy3 : ¬ R 3 (η i) (η y) := by
      intro iy3
      have bi : b < i := lt_of_le_of_ne hi.1 fun e => nb3y (by rw [e]; exact iy3)
      have nb3i : ¬ R 3 (η b) (η i) := fun hb3i => nb3y (s.tr (by omega) hb3i iy3)
      have a4i : R 4 (η a) (η i) := resp s k4 (by omega) (by omega) (s.ab.le.trans hi.1) a4y iy3
      exact ymin i bi hi.2 ⟨b2i, nb3i, a4i⟩
    have yltj : y < j := lt_of_le_of_ne yj fun e => niy3 (by rw [e]; exact ij3)
    have ny2j : ¬ R 2 (η y) (η j) := fun hyj => niy3 (resp s k4 (by omega) (by omega) hi.2.le ij3 hyj)
    exact (noarch ⟨y, i, j, by', b2y, nb3y, a4y, ymin, hi.1, hi.2, yltj, b2i, b2j,
      .inr ⟨ij3, niy3, ny2j⟩⟩).elim

end Proof
end Setting

/-- **General theorem (`4 ≤ k ≤ n`).** If a minimal covering `f` of a finite set `U` in pure `Rₙ`
adds no relation below row `k` (`4 ≤ k ≤ n`) and adds `R k (f a) (f t)` (`¬ R k a t`), then there
is a first new target `b ∈ U` (`a < b`, `R (k - 1) a b`, `¬ R k a b`, `R k (f a) (f b)`) such that
either:
1. there is a crossing with `3 ≤ s ≤ k - 2`, or
2. the minimal `s = 2` crossing `y ∈ U` above `b` has an arch `i, j ∈ U` (`b ≤ i < y < j`,
   `R 2 b i`, `R 2 b j`) with either `b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j` or
   `R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j`. -/
theorem crossing_row_ge_three_or_arch {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) {k : ℕ} (k4 : 4 ≤ k) (kn : k ≤ n) (m : Minimal R n U f)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (nt : ¬ R k a t) (rt : R k (f a) (f t)) :
    ∃ b ∈ U, a < b ∧ R (k - 1) a b ∧ ¬ R k a b ∧ R k (f a) (f b) ∧
      ((∃ y ∈ U, b < y ∧ ∃ s, 3 ≤ s ∧ s + 2 ≤ k ∧ R s b y ∧ ¬ R (s + 1) b y ∧ R (s + 2) a y) ∨
       (∃ y ∈ U, ∃ i ∈ U, ∃ j ∈ U, b < y ∧ R 2 b y ∧ ¬ R 3 b y ∧ R 4 a y ∧
         (∀ z ∈ U, b < z → z < y → ¬ (R 2 b z ∧ ¬ R 3 b z ∧ R 4 a z)) ∧
         b ≤ i ∧ i < y ∧ y < j ∧ R 2 b i ∧ R 2 b j ∧
         ((b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j) ∨
          (R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j)))) := by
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
  obtain ⟨ia, rfl⟩ := (rng a).mp ha
  obtain ⟨ib, rfl⟩ := (rng b).mp hb
  have s : New R n U f η k ia ib :=
    { inc := (U.orderEmbOfFin rfl).strictMono, rng := rng, pres := h, k2 := by omega, kn := kn
      mono := fun i j ij => m.1.1 _ (mem i) _ (mem j) ((U.orderEmbOfFin rfl).strictMono ij)
      cov := fun i j l l1 ln r => m.1.2 _ (mem i) _ (mem j) l l1 ln r
      ab := (U.orderEmbOfFin rfl).lt_iff_lt.mp ab, low := ab1, nab := nb, up := rb
      first := fun i hi r => by_contra fun no => (hm _ ⟨mem i, no, r⟩).not_gt ((U.orderEmbOfFin rfl).strictMono hi) }
  refine ⟨η ib, hb, ab, ab1, nb, rb, ?_⟩
  by_cases h3 : ∃ y, ib < y ∧ ∃ t, 3 ≤ t ∧ Cross R η k ia ib y t
  · obtain ⟨y, by', r, r3, hcr⟩ := h3
    exact .inl ⟨η y, mem y, (U.orderEmbOfFin rfl).strictMono by', r, r3, hcr.1,
      hcr.2.1.resolve_left (by omega), hcr.2.2.1, hcr.2.2.2⟩
  · push Not at h3
    obtain ⟨y, i, j, by', b2y, nb3y, a4y, ymin, bi, iy, yj, b2i, b2j, harch⟩ :=
      arch_of_no_three s k4 m h3
    refine .inr ⟨η y, mem y, η i, mem i, η j, mem j, (U.orderEmbOfFin rfl).strictMono by', b2y, nb3y, a4y, ?_,
      (U.orderEmbOfFin rfl).monotone bi, (U.orderEmbOfFin rfl).strictMono iy, (U.orderEmbOfFin rfl).strictMono yj,
      b2i, b2j, ?_⟩
    · intro z hz bz zy
      obtain ⟨iz, rfl⟩ := (rng z).mp hz
      exact ymin iz ((U.orderEmbOfFin rfl).lt_iff_lt.mp bz) ((U.orderEmbOfFin rfl).lt_iff_lt.mp zy)
    · rcases harch with ⟨hbi, h1, h2, h3'⟩ | h
      · exact .inl ⟨(U.orderEmbOfFin rfl).strictMono hbi, h1, h2, h3'⟩
      · exact .inr h

/-- **Row-4 arch theorem (`4 ≤ n`).** In every pure `Rₙ` (`n ≥ 4`), if a minimal covering `f` of a
finite set `U` adds a row-4 relation (`¬ R 4 a t`, `R 4 (f a) (f t)`), then there exist
`b, y, i, j ∈ U` with `a < b ≤ i < y < j`, `R 3 a b`, `¬ R 4 a b`, `R 4 (f a) (f b)`, a minimal
`s = 2` crossing `y` (`R 2 b y`, `¬ R 3 b y`, `R 4 a y`), `R 2 b i`, `R 2 b j`, and an arch over
`y`: either `b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j` or `R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j`. -/
theorem crossing_row_four_arch {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (nt : ¬ R 4 a t) (rt : R 4 (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, ∃ i ∈ U, ∃ j ∈ U,
      a < b ∧ b ≤ i ∧ i < y ∧ y < j ∧
      R 3 a b ∧ ¬ R 4 a b ∧ R 4 (f a) (f b) ∧
      R 2 b y ∧ ¬ R 3 b y ∧ R 4 a y ∧
      (∀ z ∈ U, b < z → z < y → ¬ (R 2 b z ∧ ¬ R 3 b z ∧ R 4 a z)) ∧
      R 2 b i ∧ R 2 b j ∧
      ((b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j) ∨
       (R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j)) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  obtain ⟨b, hb, ab, ab3, nab4, fab4, hcase⟩ :=
    crossing_row_ge_three_or_arch h le_rfl hn m
      (fun x hx y hy l l1 l4 => (three.2 x hx y hy l l1 (by omega)).mp) ha ht nt rt
  rcases hcase with ⟨_, _, _, s, s3, s4, _⟩ | ⟨y, hy, i, hi, j, hj, by', b2y, nb3y, a4y, ymin, bi, iy, yj, b2i, b2j, harch⟩
  · omega
  · exact ⟨b, hb, y, hy, i, hi, j, hj, ab, bi, iy, yj, ab3, nab4, fab4, b2y, nb3y, a4y, ymin, b2i, b2j, harch⟩

/-- **Corollary 1 (arch-free sets are row-4 exact).** In every pure `Rₙ` (`n ≥ 4`), if `U` contains
no arch over an `s = 2` crossing, then every minimal covering `f` of `U` is exact through row 4. -/
theorem row_four_exact_of_no_arch {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    (no_arch : ∀ a ∈ U, ∀ b ∈ U, ∀ y ∈ U, ∀ i ∈ U, ∀ j ∈ U,
      a < b → b ≤ i → i < y → y < j →
      R 3 a b → ¬ R 4 a b → R 2 b y → ¬ R 3 b y → R 4 a y →
      ¬ ((b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j) ∨
         (R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j))) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ 4 → (R l (f x) (f y) ↔ R l x y) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  intro x hx y hy l l1 l4
  by_cases l3 : l ≤ 3
  · exact three.2 x hx y hy l l1 l3
  · have hl : l = 4 := by omega
    subst hl
    refine ⟨fun r => ?_, fun r => m.1.2 x hx y hy 4 (by omega) hn r⟩
    by_contra nr
    obtain ⟨b, hb, c, hc, i, hi, j, hj, xb, bi, ic, cj, xb3, nxb4, _, b2c, nb3c, x4c, _, _, _, harch⟩ :=
      crossing_row_four_arch h hn m hx hy nr r
    exact no_arch x hx b hb c hc i hi j hj xb bi ic cj xb3 nxb4 b2c nb3c x4c harch

/-- **Corollary 2 (`|U| ≤ 3` is row-4 exact).** In every pure `Rₙ` (`n ≥ 4`), every minimal covering
of a finite set `U` with at most 3 elements is exact through row 4. -/
theorem row_four_exact_of_card_le_three {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f) (hcard : U.card ≤ 3) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ 4 → (R l (f x) (f y) ↔ R l x y) := by
  refine row_four_exact_of_no_arch h hn m ?_
  intro a ha b hb y hy i _ j hj ab bi iy yj _ _ _ _ _ _
  have by' : b < y := lt_of_le_of_lt bi iy
  have hsub : ({a, b, y, j} : Finset O) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({a, b, y, j} : Finset O).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [yj.ne]
    · simp [by'.ne, (by'.trans yj).ne]
    · simp [ab.ne, (ab.trans by').ne, (ab.trans (by'.trans yj)).ne]
  have hle := Finset.card_le_card hsub
  omega

#print axioms crossing_row_ge_three_or_arch
#print axioms crossing_row_four_arch
#print axioms row_four_exact_of_no_arch
#print axioms row_four_exact_of_card_le_three

end LogicUnity.CrossRepo.GeminiWallsFourArch
