import LogicUnity.CrossRepo.RoadRowCrossing

/-!
# A crossing with `s ≥ 2` for the first new relation of a minimal covering, in every pure `Rₙ`

(By Gemini. Header corrected when filed, N:integrate-gemini-10: the theorems say that a crossing with `s ≥ 2` exists, not that
there is none with `s = 1` besides it, and not that it is unique.)

`RoadRowCrossing.crossing_row` proves that if a minimal covering `f` of a finite set `U` in pure `Rₙ`
adds no relation below row `k` (`2 ≤ k ≤ n`), and adds `f a ≤ₖ f t` (`¬ a ≤ₖ t`), then there are
`b, y ∈ U` with `a < b < y`, `a ≤ₖ₋₁ b`, `¬ a ≤ₖ b`, `f a ≤ₖ f b`, and a row `1 ≤ s ≤ k - 2` such that
`b ≤ₛ y`, `¬ b ≤ₛ₊₁ y`, and `a ≤ₛ₊₂ y`.

Here `b, y` can be found with `2 ≤ s ≤ k - 2`, for every `3 ≤ k ≤ n` (`crossing_row_ge_two`): crossings with `s = 1`
alone are not enough for a new relation. In particular:
- for `k = 3`, no such `s` exists (this gives row three of `minimal_exact_three` again);
- for `k = 4` (in every pure `Rₙ`, `n ≥ 4`), any first new row-4 relation has a crossing with
  `s = 2`, that is `b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y` (`crossing_row_four`). Whether this can happen is open.
-/

namespace LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RnGeneralCoreHierarchy RoadWallsDef
open Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3CoverExact RoadRowCrossing

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

section Setting
variable {R : Rows} {n : ℕ} {U : Finset O} {f : O → O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O}
variable {k : ℕ} {a b : ι}

/-- A `s = 1` crossing point in `K`: `b ≤₁ y`, `¬ b ≤₂ y`, and `a ≤₃ y`. -/
def Bound₁ (R : Rows) (η : ι → O) (a b : ι) (K : ι → Prop) (y : ι) : Prop :=
  K y ∧ ¬ R 2 (η b) (η y) ∧ R 3 (η a) (η y)

/-- Places `v` for `< b` satisfying `Pl` (all `Top R m` for `m < k`), plus cofinal copies of `Blk y`
for every `s = 1` crossing `y` in `K`. Complexity: `Π_{k-1}` for `3 ≤ k ≤ n`. -/
def PhiK (R : Rows) (n : ℕ) (η : ι → O) (k : ℕ) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  New.Pl R n η k a b β v ∧
  ∀ y : ι, Bound₁ R η a b K y → ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
    (∀ j, Blk R η K y j → q () < w j) ∧ Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w)

/-- `PhiK` implies a copy of `K` above each `q` with `link` points `≤₁` all later points.
Complexity: `Π_k` for `3 ≤ k ≤ n`. -/
def SenK (R : Rows) (n : ℕ) (η : ι → O) (k : ℕ) (a b : ι) (K link : ι → Prop) : Stmt ι := fun β x =>
  ∀ w : ι ⊕ Unit → O, (∀ j, w j < β) → PhiK R n η k a b K β (Sum.elim x fun i => w (.inl i)) →
    Psi R n η a b K link β (Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u))

lemma pg_phiK (k3 : 3 ≤ k) (kn : k ≤ n) (K : ι → Prop) : Pg R n (k - 1) (ι ⊕ ι) (PhiK R n η k a b K) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  refine Pg.and (New.pg_pl (by omega) kn) ?_
  refine pg_mono (show 2 ≤ k - 1 by omega) ?_
  refine Pg.all fun y => Pg.imp _ fun _ => ?_
  refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    (∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
    Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
  exact Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
    Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
    (RoadWalls3CoverExact.sg_copy a b (Blk R η K y)).zero_not

lemma pg_senK (k3 : 3 ≤ k) (kn : k ≤ n) (K link : ι → Prop) : Pg R n k ι (SenK R n η k a b K link) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  let e : (ι ⊕ ι) ⊕ Unit → ι ⊕ (ι ⊕ Unit) :=
    Sum.elim (Sum.elim .inl fun i => .inr (.inl i)) fun u => .inr (.inr u)
  have h1 : Sg R n (k - 1) (ι ⊕ (ι ⊕ Unit)) fun β v => ¬ PhiK R n η k a b K β (v ∘ e ∘ Sum.inl) :=
    Sg.reindex (e ∘ Sum.inl) (pg_phiK k3 kn K)
  have h2 : Sg R n (k - 1) (ι ⊕ (ι ⊕ Unit)) fun β v => Psi R n η a b K link β (v ∘ e) :=
    sg_mono (show 2 ≤ k - 1 by omega) (Sg.reindex e (sg_psi (R := R) (n := n) (η := η) a b K link))
  have hall : Pg R n (k - 1 + 1) ι (SenK R n η k a b K link) := by
    refine Pg.congr (Pg.all_of_sg (h1.or h2)) fun β x _ _ => forall_congr' fun w => forall_congr' fun _ => ?_
    have e1 : Sum.elim x w ∘ e ∘ Sum.inl = Sum.elim x fun i => w (.inl i) := by
      funext i; rcases i with i | i <;> rfl
    have e2 : Sum.elim x w ∘ e = Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u) := by
      funext i; rcases i with (i | i) | i <;> rfl
    rw [e1, e2]; tauto
  rwa [show k - 1 + 1 = k by omega] at hall

section Proof
variable (s : New R n U f η k a b) (k3 : 3 ≤ k)
include s k3

private lemma refl' (x : O) {l : ℕ} (h1 : 1 ≤ l) (h3 : l ≤ n) : R l x x :=
  RnHardWall.rows_refl_of_allowed s.pres h1 h3 x

private lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y :=
  rowOne_between s.pres (by have := s.kn; omega) h1 h2 h

private lemma respO {l : ℕ} (hl : 1 ≤ l) (hl3 : l + 1 ≤ n) {x y z : O} (h1 : x ≤ y)
    (h : R (l + 1) x z) (h2 : R l y z) : R (l + 1) x y :=
  R3FirstLaws.row_succ_respects s.pres hl (by omega) hl3 h1 h h2

private lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 (η x) (η z)) : R 1 (η x) (η y) :=
  betO s k3 (s.inc.monotone h1) (s.inc.monotone h2) h

private lemma resp {l : ℕ} (hl : 1 ≤ l) (hl3 : l + 1 ≤ n) {x y z : ι} (h1 : x ≤ y)
    (h : R (l + 1) (η x) (η z)) (h2 : R l (η y) (η z)) : R (l + 1) (η x) (η y) :=
  respO s k3 hl hl3 (s.inc.monotone h1) h h2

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

/-- **The filling.** Assuming no crossing of row `≥ 2`, if `PhiK` holds for new places `p` of `[a, b)`
below `f a`, then all of `K` finds a place at or below its old place; only points in the `≤₁`-block
of an `s = 1` crossing move. -/
lemma fillK (no2 : ∀ y : ι, b < y → ∀ t, 2 ≤ t → ¬ Cross R η k a b y t)
    {K : ι → Prop} (hK : Init R η b K) {p : ι → O} (hp : ∀ i, p i < f (η a))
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
    have by' : b < y := lt_of_le_of_ne (le' s k3 (by omega) (hK.one y hy.1)) fun e =>
      hy.2.1 (by rw [e]; exact refl' s k3 _ (by omega) (by omega))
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
    exact ⟨w, hw, fun j hj i hi => (mono' s k3 (hmax i (by simpa using hi))).trans_lt (hq j hj), hg⟩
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
  have bge : ∀ j, K j → b ≤ j := fun j hj => le' s k3 (by omega) (hK.one j hj)
  have rle : ∀ j, mv j → r j ≤ j := fun j h => le' s k3 (by omega) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => lt_of_le_of_ne (bge _ (r1 j h).1)
    fun e => (r1 j h).2.1 (by rw [e]; exact refl' s k3 _ (by omega) (by omega))
  have wlt : ∀ j, mv j → w j < f (η (r j)) := fun j h => by rw [wmv j h]; exact W1 _ (r1 j h) j
  have wgt : ∀ j, K j → mv j → ∀ i, i < r j → f (η i) < w j := fun j hj h i hi => by
    rw [wmv j h]; exact W2 _ (r1 j h) j ⟨hj, r2 j h⟩ i hi
  have wle : ∀ j, w j ≤ f (η j) := fun j => by
    by_cases h : mv j
    · exact (wlt j h).le.trans (mono' s k3 (rle j h))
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
    · -- `j` goes with an `s = 1` crossing point
      by_cases hib : i < b
      · rw [low i hib]
        have := W3 _ (r1 j hmj) i j ⟨.inl hib, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_true, if_false, wmv j hmj] using this
      rw [hig i hib]
      have hiK : K i := hi.resolve_left hib
      by_cases hsame : r j ≤ i
      · have ri : R 1 (η (r j)) (η i) := bet s k3 hsame ij.le (r2 j hmj)
        have hmi : mv i := ⟨_, r1 j hmj, ri⟩
        have hle := r3 i hmi _ (r1 j hmj) ri
        have e : r i = r j := le_antisymm hle
          (r3 j hmj _ (r1 i hmi) (s.tr (by omega) (bet s k3 hle hsame (r2 i hmi)) (r2 j hmj)))
        have := W3 _ (r1 j hmj) i j ⟨.inr ⟨hiK, ri⟩, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_false, wmv j hmj, wmv i hmi, e] using this
      · have hir : i < r j := lt_of_not_ge hsame
        refine ⟨(wle i).trans_lt (wgt j hjK hmj i hir), fun l hl => ?_⟩
        have k1 : R 1 (η i) (η (r j)) := bet s k3 hir.le (rle j hmj) (s.dn (by omega) (by omega) hl)
        have hi' : ¬ mv i := fun h => by
          have h' : R 1 (η (r i)) (η (r j)) := s.tr (by omega) (r2 i h) k1
          exact absurd (r3 j hmj _ (r1 i h) (s.tr (by omega) h' (r2 j hmj))) (not_le.mpr ((rle i h).trans_lt hir))
        have k0 : l.val = 0 := by
          by_contra hne
          have i2 : R 2 (η i) (η (r j)) := resp s k3 le_rfl (by omega) hir.le (s.dn (by omega) (by omega) hl) (r2 j hmj)
          have i3 : R 3 (η a) (η i) := resp s k3 (by omega) (by omega) (s.ab.le.trans (bge i hiK)) (r1 j hmj).2.2 i2
          have nb2 : ¬ R 2 (η b) (η i) := fun hbi => (r1 j hmj).2.1 (s.tr (by omega) hbi i2)
          exact hi' ⟨i, ⟨hiK, nb2, i3⟩, refl' s k3 _ le_rfl (by omega)⟩
        rw [k0, wst i hi']
        exact betO s k3 (wgt j hjK hmj i hir).le (wlt j hmj).le (s.cov _ _ 1 le_rfl (by omega) k1)
    · -- `j` keeps its place
      rw [wst j hmj]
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
          · exact hmj ⟨j, ⟨hjK, ht.2.2.1, ht.2.2.2⟩, refl' s k3 _ le_rfl (by omega)⟩
          · have bj : b < j := lt_of_le_of_ne (bge j hjK) fun e => by
              subst e; exact ht.2.2.1 (refl' s k3 _ (by omega) (by have := ht.1; omega))
            exact no2 j bj t t2 ht
        obtain ⟨lk, e1, e2⟩ := s.edge hai hib (bge j hjK) nc (Nat.succ_pos _) l.isLt hl
        have ht := (s.top_a lk _ (hvlt _)).mp (hpl.2 i ⟨l.val + 1, lk⟩ ⟨hai, hib, Nat.succ_pos _, e1⟩)
        exact s.tr l.isLt (ht.resolve_left (Nat.succ_ne_zero _)) (s.cov a j (l.val + 1) (Nat.succ_pos _) l.isLt e2)
      · rw [hig i hib]
        have nmi : ∀ l : Fin n, R (l.val + 1) (η i) (η j) → ¬ mv i := fun l hl h => hmj
          ⟨_, r1 i h, s.tr (by omega) (r2 i h) (s.dn (by omega) (by omega) hl)⟩
        refine ⟨(wle i).trans_lt (s.mono _ _ ij), fun l hl => ?_⟩
        rw [wst i (nmi l hl)]
        exact s.cov _ _ _ (by omega) (by omega) hl

/-- `PhiK` holds for the old places in the ordinals below `f b`. -/
lemma phiK_up {K : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound₁ R η a b K y → K j → R 1 (η y) (η j) → j < t) :
    PhiK R n η k a b K (f (η b)) (New.pr f η a b) := by
  have kn := s.kn
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  refine ⟨s.pl_b, fun y hy q hq => ?_⟩
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  have vlt : ∀ i, New.pr f η a b i < f (η b) := by
    rintro (i | i)
    · simp only [New.pr, Sum.elim_inl, New.old]
      split
      · exact s.mono _ _ (lt_trans ‹_› s.ab)
      · exact bpos
    · simp only [New.pr, Sum.elim_inr, New.old]
      split
      · exact s.mono _ _ ‹_›
      · exact bpos
  have st : Sg R n 1 ((ι ⊕ ι) ⊕ Unit) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
      ((∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) :=
    Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
      (RoadWalls3CoverExact.sg_copy a b (Blk R η K y)).zero_not
  refine (Sg.transfer s.pres le_rfl (by omega) st bpos (s.cov _ _ 1 le_rfl (by omega) bt) (v := Sum.elim (New.pr f η a b) q) (by
    rintro (i | i); exacts [vlt i, hq i])).mpr ?_
  have ble : f (η b) ≤ f (η t) := mono' s k3 (le' s k3 (by omega) bt)
  refine ⟨New.old η t f, fun j => ?_, fun j hj => ?_, ?_⟩
  · unfold New.old; split
    · exact s.mono _ _ ‹_›
    · exact bpos.trans_le ble
  · have := cut y j hy hj.1 hj.2
    simp only [Sum.elim_inr, New.old, this, if_true]
    exact (hq ()).trans_le (mono' s k3 (le' s k3 (by omega) (hK.one j hj.1)))
  · have e : ∀ j, (j < b ∨ Blk R η K y j) →
        join a b (fun i => Sum.elim (New.pr f η a b) q (.inl i)) (New.old η t f) j = f (η j) := by
      intro j hj
      by_cases h : j < b
      · simp only [join, h, if_true, Sum.elim_inl, s.pr_eq h]
      · have h' := hj.resolve_left h
        simp only [join, h, if_false, New.old, cut y j hy h'.1 h'.2, if_true]
    rintro i j ⟨hi, hj, ij⟩
    rw [e i hi, e j hj]
    exact ⟨s.mono _ _ ij, fun l hl => s.cov _ _ _ (by omega) (by omega) hl⟩

/-- **Moving `K` down.** Above `f a` there is a world `E` containing `K`; `SenK` transfers via `f a ≤ₖ f b`. -/
lemma move_downK (m : Minimal R n U f) (no2 : ∀ y : ι, b < y → ∀ t, 2 ≤ t → ¬ Cross R η k a b y t)
    {K link : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound₁ R η a b K y → K j → R 1 (η y) (η j) → j < t) {E : O} (hE : ∀ j, K j → f (η j) < E)
    (hl : ∀ j, link j → K j ∧ (∀ y, Bound₁ R η a b K y → ¬ R 1 (η y) (η j)) ∧ R 1 (f (η j)) E)
    (row : R 2 (f (η a)) E ∨ (∀ j, ¬ link j) ∧ R 1 (f (η a)) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ l, 1 ≤ l → l ≤ n → R l (η i) (η j) → l = 1 ∧ link i ∧ R 1 (η b) (η j)) : False := by
  have kn := s.kn
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have E0 : 0 < E := (zero_le).trans_lt (hE b hK.self)
  have xlt : ∀ i, New.old η a f i < f (η a) := fun i => by
    unfold New.old; split
    · exact s.mono _ _ ‹_›
    · exact s.pos
  have low : SenK R n η k a b K link (f (η a)) (New.old η a f) := by
    intro w hw hphi
    obtain ⟨w', h1, h2, h3⟩ := fillK s k3 no2 hK (p := fun i => w (.inl i)) (fun i => hw _) hphi
    have big : Psi R n η a b K link E (Sum.elim (Sum.elim (New.old η a f) fun i => w (.inl i)) fun u => w (.inr u)) := by
      refine ⟨fun j => if K j then w' j else 0, fun j => ?_, fun j hj => ?_, ?_, fun j hj z hz hjz => ?_⟩
      · dsimp only; split
        · exact (h1 j ‹_›).2.trans_lt (hE j ‹_›)
        · exact E0
      · simp only [hj, if_true, Sum.elim_inr]
        exact (hw _).trans (h1 j hj).1
      · exact Spur.join_congr (fun j hj hjb => by simp [hj.resolve_left hjb]) h3
      · obtain ⟨kj, nb, r⟩ := hl j hj
        simp only [kj, if_true, h2 j kj nb] at hjz ⊢
        exact betO s k3 hjz.le (hz ()).le r
    have vlt : ∀ i, (Sum.elim (Sum.elim (New.old η a f) fun i => w (.inl i)) fun u => w (.inr u) : (ι ⊕ ι) ⊕ Unit → O) i < f (η a) := by
      rintro ((i | i) | i)
      exacts [xlt i, hw _, hw _]
    rcases row with r | ⟨nl, r⟩
    · exact (Sg.transfer s.pres (by omega) (by omega) (sg_psi a b K link) s.pos r vlt).mpr big
    · exact (Sg.transfer s.pres le_rfl (by omega) (sg_psi_one a b K link nl) s.pos r vlt).mpr big
  have high := (Pg.transfer s.pres (by omega) kn (pg_senK k3 kn K link) s.pos s.up xlt).mp low
  have ne : (Finset.univ.filter fun i : ι => i < b).Nonempty := ⟨a, by simpa using s.ab⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  obtain ⟨w, w1, w2, w3, w4⟩ := high (Sum.elim (New.old η b f) fun _ => f (η c)) (by
    rintro (i | i)
    · simp only [Sum.elim_inl, New.old]; split
      · exact s.mono _ _ ‹_›
      · exact bpos
    · exact s.mono _ _ (by simpa using hc)) (phiK_up s k3 hK bt cut)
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
  have blim : Order.IsSuccLimit (f (η b)) :=
    strict_higher_row_target_isLimit s.pres (by omega) kn s.flt s.up
  have bge : ∀ j, K j → b ≤ j := fun j hj => le' s k3 (by omega) (hK.one j hj)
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
        have h2 := fun l l1 ln r => good_iff' s k3 w3 (.inl hi) (.inr hj) ij (l := l) l1 ln r
        simp only [ej i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
      · have hi' := le_of_not_gt hi
        have ki := hK.down i j hi' ij.le hj
        have nj : ¬ j < b := (bge j hj).not_gt
        rw [GK i ki, GK j hj]
        have h1 := (w3 i j ⟨.inr ki, .inr hj, ij⟩).1
        have h2 := fun l l1 ln r => good_iff' s k3 w3 (.inr ki) (.inr hj) ij (l := l) l1 ln r
        simp only [ew i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
    · rw [GN j hj]
      by_cases hi : K i
      · have bj : b ≤ j := (bge i hi).trans ij.le
        refine ⟨(Glt i hi).trans_le (mono' s k3 bj), fun l l1 ln r => ?_⟩
        obtain ⟨rfl, li, r1⟩ := out i j hi hj ij l l1 ln r
        refine s.tr (by omega) (y := f (η b)) ?_ (s.cov _ _ 1 le_rfl (by omega) r1)
        refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne s.pres (by omega) (Glt i hi) fun y hy => ?_
        have hz' := blim.succ_lt (max_lt hy (Glt i hi))
        have hz := Order.lt_succ (max y (G i))
        refine ⟨_, (le_max_left _ _).trans_lt hz, hz', ?_⟩
        rw [GK i hi] at hz hz' ⊢
        exact w4 i li (fun _ => _) (fun _ => hz') ((le_max_right _ _).trans_lt hz)
      · rw [GN i hi]
        exact ⟨s.mono _ _ ij, fun l l1 ln r => s.cov _ _ _ l1 ln r⟩
  · by_cases hi : K i
    · exact (Glt i hi).le.trans (mono' s k3 (bge i hi))
    · exact (GN i hi).le

/-- **Every first new relation of row `k ≥ 3` has a crossing of row `t ≥ 2`.** -/
theorem crossing_ge_two (m : Minimal R n U f) : ∃ y : ι, b < y ∧ ∃ t, 2 ≤ t ∧ Cross R η k a b y t := by
  by_contra no2
  simp only [not_exists, not_and] at no2
  have kn := s.kn
  have ab2 : R 2 (η a) (η b) := s.dn (by omega) (by omega) s.low
  have ne : (Finset.univ.filter fun i : ι => R 1 (η b) (η i)).Nonempty := ⟨b, by simpa using refl' s k3 _ le_rfl (by omega)⟩
  obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bt : R 1 (η b) (η t) := by simpa using ht
  have tmax : ∀ i : ι, R 1 (η b) (η i) → i ≤ t := fun i hi => htm i (by simpa using hi)
  by_cases hc : ∃ y : ι, R 1 (η b) (η y) ∧ ¬ R 2 (η b) (η y) ∧ R 3 (η a) (η y) ∧ R 1 (η y) (η t)
  · have ne' : (Finset.univ.filter fun y : ι => R 1 (η b) (η y) ∧ ¬ R 2 (η b) (η y) ∧ R 3 (η a) (η y) ∧ R 1 (η y) (η t)).Nonempty := by
      obtain ⟨y, hy⟩ := hc; exact ⟨y, by simpa using hy⟩
    obtain ⟨c, hc, hcm⟩ := Finset.exists_min_image _ (fun i : ι => i) ne'
    obtain ⟨bc, nbc2, ac3, ct⟩ : R 1 (η b) (η c) ∧ ¬ R 2 (η b) (η c) ∧ R 3 (η a) (η c) ∧ R 1 (η c) (η t) := by simpa using hc
    have cmin : ∀ y : ι, R 1 (η b) (η y) → ¬ R 2 (η b) (η y) → R 3 (η a) (η y) → R 1 (η y) (η t) → c ≤ y :=
      fun y h1 h2 h3 h4 => hcm y (by simpa using And.intro h1 (And.intro h2 (And.intro h3 h4)))
    have hbc : b < c := lt_of_le_of_ne (le' s k3 (by omega) bc) fun e =>
      nbc2 (by rw [e]; exact refl' s k3 _ (by omega) (by omega))
    refine move_downK s k3 m no2 (K := fun j => R 1 (η b) (η j) ∧ j < c)
      (link := fun j => (R 1 (η b) (η j) ∧ j < c) ∧ R 1 (η j) (η c))
      ⟨⟨refl' s k3 _ le_rfl (by omega), hbc⟩, fun j hj => hj.1, fun i j h1 h2 hj => ⟨bet s k3 h1 h2 hj.1, h2.trans_lt hj.2⟩⟩
      bc (fun y j _ hj _ => hj.2) (E := f (η c)) (fun j hj => s.mono _ _ hj.2) ?_
      (.inl (s.cov _ _ 2 (by omega) (by omega) (s.dn (by omega) (by omega) ac3))) ?_
    · rintro j ⟨hj, jc⟩
      refine ⟨hj, fun y hy yj => ?_, s.cov _ _ 1 le_rfl (by omega) jc⟩
      exact (cmin y hy.1.1 hy.2.1 hy.2.2 (s.tr (by omega) (s.tr (by omega) yj jc) ct)).not_gt hy.1.2
    · intro i j hi hj ij l l1 ln r
      have ij1 := s.dn l1 ln r
      have bj1 := s.tr (by omega) hi.1 ij1
      have cj : c ≤ j := le_of_not_gt fun h => hj ⟨bj1, h⟩
      have cj1 : R 1 (η c) (η j) := bet s k3 cj (tmax j bj1) ct
      have ic1 : R 1 (η i) (η c) := bet s k3 hi.2.le cj ij1
      refine ⟨?_, ⟨hi, ic1⟩, bj1⟩
      by_contra hne
      have i2 : R 2 (η i) (η c) := resp s k3 le_rfl (by omega) hi.2.le (s.dn (by omega) ln r) cj1
      have i3 : R 3 (η a) (η i) := resp s k3 (by omega) (by omega) (s.ab.le.trans (le' s k3 (by omega) hi.1)) ac3 i2
      have nb2 : ¬ R 2 (η b) (η i) := fun hbi => nbc2 (s.tr (by omega) hbi i2)
      exact (cmin i hi.1 nb2 i3 (s.tr (by omega) ic1 ct)).not_gt hi.2
  · have hK : Init R η b fun j : ι => R 1 (η b) (η j) :=
      ⟨refl' s k3 _ le_rfl (by omega), fun j hj => hj, fun i j h1 h2 hj => bet s k3 h1 h2 hj⟩
    have cut : ∀ y j : ι, Bound₁ R η a b (fun j : ι => R 1 (η b) (η j)) y → R 1 (η b) (η j) → R 1 (η y) (η j) → j < t := by
      intro y j hy hj yj
      refine lt_of_le_of_ne (tmax j hj) ?_
      rintro rfl
      exact hc ⟨y, hy.1, hy.2.1, hy.2.2, yj⟩
    by_cases he : ∃ e, f (η t) < e ∧ R 1 (f (η a)) e
    · obtain ⟨e, te, ae⟩ := he
      refine move_downK s k3 m no2 hK (link := fun _ => False) bt cut (E := e)
        (fun j hj => (mono' s k3 (tmax j hj)).trans_lt te) (fun _ h => h.elim) (.inr ⟨fun _ h => h, ae⟩) ?_
      intro i j hi hj _ l l1 ln r
      exact (hj (s.tr (by omega) hi (s.dn l1 ln r))).elim
    · have xlt : ∀ i, New.old η a f i < f (η a) := fun i => by
        unfold New.old; split
        · exact s.mono _ _ ‹_›
        · exact s.pos
      have bpos : 0 < f (η b) := s.pos.trans s.flt
      have st : Sg R n k ι fun β x => ∃ p : ι → O, (∀ i, p i < β) ∧ PhiK R n η k a b (fun j : ι => R 1 (η b) (η j)) β (Sum.elim x p) := by
        have := Sg.ex_of_pg (κ := ι) (pg_phiK (R := R) (n := n) (η := η) (k := k) (a := a) (b := b) k3 kn fun j : ι => R 1 (η b) (η j))
        rwa [show k - 1 + 1 = k by omega] at this
      obtain ⟨p, hp, hphi⟩ := (Sg.transfer s.pres (by omega) kn st s.pos s.up xlt).mpr
        ⟨New.old η b f, fun i => by unfold New.old; split; exacts [s.mono _ _ ‹_›, bpos], phiK_up s k3 hK bt cut⟩
      obtain ⟨w, w1, w2, w3⟩ := fillK s k3 no2 hK hp hphi
      let v : ι ⊕ ι → O := Sum.elim (New.old η a f) p
      let G : ι → O := fun i => if i < b then v (mg a i) else if R 1 (η b) (η i) then w i else f (η i)
      have Gs : ∀ i : ι, (i < b ∨ R 1 (η b) (η i)) → G i = join a b v w i := by
        intro i hi
        by_cases h : i < b
        · simp only [G, join, h, if_true]
        · simp only [G, join, h, if_false, hi.resolve_left h, if_true]
      have GN : ∀ i : ι, ¬ (i < b ∨ R 1 (η b) (η i)) → G i = f (η i) := by
        intro i hi
        simp only [not_or] at hi
        simp only [G, hi.1, hi.2, if_false]
      have va : ∀ i, i < b → v (mg a i) ≤ f (η i) ∧ v (mg a i) < f (η a) := by
        intro i _
        by_cases h : i < a
        · have : v (mg a i) = f (η i) := by simp [v, mg, New.old, h]
          rw [this]; exact ⟨le_rfl, s.mono _ _ h⟩
        · have : v (mg a i) = p i := by simp [v, mg, h]
          rw [this]; exact ⟨(hp i).le.trans (mono' s k3 (le_of_not_gt h)), hp i⟩
      have Gle : ∀ i, G i ≤ f (η i) := by
        intro i
        by_cases h : i < b
        · rw [Gs i (.inl h)]; simp only [join, h, if_true]; exact (va i h).1
        · by_cases h' : R 1 (η b) (η i)
          · rw [Gs i (.inr h')]; simp only [join, h, if_false]; exact (w1 i h').2
          · exact (GN i (by tauto)).le
      refine s.glue m G (fun i j ij => ?_) Gle a ?_
      · by_cases hj : j < b ∨ R 1 (η b) (η j)
        · have hi : i < b ∨ R 1 (η b) (η i) := by
            by_cases h : i < b
            · exact .inl h
            · have h' := le_of_not_gt h
              exact .inr (bet s k3 h' ij.le (hj.resolve_left (h'.trans ij.le).not_gt))
          rw [Gs i hi, Gs j hj]
          exact ⟨(w3 i j ⟨hi, hj, ij⟩).1, fun l l1 ln r => good_iff' s k3 w3 hi hj ij l1 ln r⟩
        · rw [GN j hj]
          simp only [not_or] at hj
          refine ⟨(Gle i).trans_lt (s.mono _ _ ij), fun l l1 ln r => ?_⟩
          have r1 := s.dn l1 ln r
          have bj : b ≤ j := le_of_not_gt hj.1
          by_cases hia : i < a
          · have : G i = f (η i) := by
              rw [Gs i (.inl (hia.trans s.ab))]; simp [join, v, mg, New.old, hia, hia.trans s.ab]
            rw [this]; exact s.cov _ _ _ l1 ln r
          have hai := le_of_not_gt hia
          by_cases hib : i < b
          · have ib : R 1 (η i) (η b) := bet s k3 hib.le bj r1
            have ai : R 2 (η a) (η i) := resp s k3 le_rfl (by omega) hai ab2 ib
            have aj : R 1 (η a) (η j) := s.tr (by omega) (s.dn (by omega) (by omega) ai) r1
            have tj : t < j := lt_of_not_ge fun h => hj.2 (bet s k3 bj h bt)
            exact (he ⟨_, s.mono _ _ tj, s.cov _ _ 1 le_rfl (by omega) aj⟩).elim
          · by_cases h' : R 1 (η b) (η i)
            · exact (hj.2 (s.tr (by omega) h' r1)).elim
            · rw [GN i (by tauto)]; exact s.cov _ _ _ l1 ln r
      · rw [Gs a (.inl s.ab)]; simp only [join, s.ab, if_true]; exact (va a s.ab).2

end Proof
end Setting

/-- **Strengthened crossing theorem (`2 ≤ s ≤ k - 2`).** If a minimal covering `f` of a finite set `U`
in pure `Rₙ` adds no relation below row `k` (`3 ≤ k ≤ n`), but adds `f a ≤ₖ f t` (`¬ a ≤ₖ t`), then
there are `b, y ∈ U` with `a < b < y`, `a ≤ₖ₋₁ b`, `¬ a ≤ₖ b`, `f a ≤ₖ f b`, and a row `2 ≤ s ≤ k - 2`
such that `b ≤ₛ y`, `¬ b ≤ₛ₊₁ y`, and `a ≤ₛ₊₂ y`. -/
theorem crossing_row_ge_two {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) {k : ℕ} (k3 : 3 ≤ k) (kn : k ≤ n) (m : Minimal R n U f)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y) {a t : O} (ha : a ∈ U) (ht : t ∈ U)
    (nt : ¬ R k a t) (rt : R k (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, a < b ∧ b < y ∧ R (k - 1) a b ∧ ¬ R k a b ∧ R k (f a) (f b) ∧
      ∃ s, 2 ≤ s ∧ s + 2 ≤ k ∧ R s b y ∧ ¬ R (s + 1) b y ∧ R (s + 2) a y := by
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
    { inc := (U.orderEmbOfFin rfl).strictMono, rng := rng, pres := h, k2 := by omega, kn := kn
      mono := fun i j ij => m.1.1 _ (mem i) _ (mem j) ((U.orderEmbOfFin rfl).strictMono ij)
      cov := fun i j l l1 ln r => m.1.2 _ (mem i) _ (mem j) l l1 ln r
      ab := (U.orderEmbOfFin rfl).lt_iff_lt.mp ab, low := ab1, nab := nb, up := rb
      first := fun i hi r => by_contra fun no => (hm _ ⟨mem i, no, r⟩).not_gt ((U.orderEmbOfFin rfl).strictMono hi) }
  obtain ⟨y, by', r, r2, rk, h1, h2, h3⟩ := crossing_ge_two s k3 m
  exact ⟨_, hb, _, mem y, ab, (U.orderEmbOfFin rfl).strictMono by', ab1, nb, rb, r, r2, rk, h1.resolve_left (by omega), h2, h3⟩

/-- **Corollary 1 (row 3 exactness).** Immediate from `crossing_row_ge_two` since `2 ≤ s` and `s + 2 ≤ 3`
has no solution. -/
theorem row_three_exact_of_crossing {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 3 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (rt : R 3 (f a) (f t)) : R 3 a t := by
  by_contra nt
  have two := exact_through_two h (by omega) m
  obtain ⟨_, _, _, _, _, _, _, _, _, s, s2, s3, _, _, _⟩ :=
    crossing_row_ge_two h le_rfl hn m (fun x hx y hy l l1 l3 => (two.2 x hx y hy l l1 (by omega)).mp) ha ht nt rt
  omega

/-- **Corollary 2 (row 4).** In every pure `Rₙ` (`n ≥ 4`), if a minimal covering `f`
of `U` adds a relation of row 4 (`¬ a ≤₄ t`, `f a ≤₄ f t`), then there exist `b, y ∈ U` with
`a < b < y`, `a ≤₃ b`, `¬ a ≤₄ b`, `f a ≤₄ f b`, and a crossing with `s = 2`:
`b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y`. -/
theorem crossing_row_four {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (nt : ¬ R 4 a t) (rt : R 4 (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, a < b ∧ b < y ∧ R 3 a b ∧ ¬ R 4 a b ∧ R 4 (f a) (f b) ∧
      R 2 b y ∧ ¬ R 3 b y ∧ R 4 a y := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  obtain ⟨b, hb, y, hy, ab, by', ab3, nab4, fab4, s, s2, s4, h1, h2, h3⟩ :=
    crossing_row_ge_two h (by omega : 3 ≤ 4) hn m
      (fun x hx y hy l l1 l4 => (three.2 x hx y hy l l1 (by omega)).mp) ha ht nt rt
  have hs : s = 2 := by omega
  subst hs
  exact ⟨b, hb, y, hy, ab, by', ab3, nab4, fab4, h1, h2, h3⟩

#print axioms crossing_row_ge_two
#print axioms row_three_exact_of_crossing
#print axioms crossing_row_four

end LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo
