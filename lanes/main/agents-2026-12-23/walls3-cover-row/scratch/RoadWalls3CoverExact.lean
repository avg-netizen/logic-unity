import LogicUnity.CrossRepo.RoadWallsDef

/-!
# In pure R₃ a minimal covering adds no relation, and every hard wall below the core is a value

`Walls3CoverRepair` proves this for the rows one and two (every height), and for row three except for one crossing.
Here the case of row three is closed (`row_three_exact`, `minimal_exact`), so `HardWallConverseN 3` holds (`walls3`).

Let `f` be a minimal covering of the finite set `U`, `a ≤₂ b`, not `a ≤₃ b`, but `f a ≤₃ f b`, `b` least for `a`.
Write `I = U ∩ [a, b)`, and call `y > b` *bound* if `b ≤₁ y` and `a ≤₃ y`. The bound points are the only ones that cannot
stay where they are when `I` moves below `f a`: `fill` puts them, with all points above them for `≤₁`, just below their
old place. For that a statement `Phi` with two blocks must hold for the new places of `I` in the ordinals below `f a`.
It holds for `f I` in the ordinals below `f b`, as long as `b ≤₁` some point above the moved ones. So either `I` moves
down, or (if `f a` or a bound point reaches further) a statement with three blocks goes up from `f a` to `f b` and moves
the points from `b` on below `f b`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3CoverExact

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Walls3AbsorptionIsoReflection Walls3PureBlockReduction Walls3PointwiseLeastIso
open Proofs.N27 RnGeneralKappaRecursion RnGeneralCoreHierarchy RoadWallsDef Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {R : Rows} {n : ℕ} [Fact (3 ≤ n)]

/-- `omega`, with `3 ≤ n`. -/
local macro "nn" : tactic => `(tactic| (first | omega | (obtain ⟨_⟩ := ‹Fact (3 ≤ _)›; omega)))

section Setting
variable {U : Finset O} {ι : Type} [LinearOrder ι]

/-- The values `g` on the points in `S` keep the order and the rows. -/
def Good (R : Rows) (n : ℕ) (η : ι → O) (S : ι → Prop) (g : ι → O) : Prop :=
  ∀ i j : ι, (S i ∧ S j ∧ i < j) → g i < g j ∧ ∀ k : Fin n, R (k.val + 1) (η i) (η j) → R (k.val + 1) (g i) (g j)

variable [Fintype ι] {η : ι → O}

/-- Parameters: `inl i` the old place of `i < a`, `inr i` the new place of `i ≥ a`. -/
noncomputable def mg (a : ι) (i : ι) : ι ⊕ ι := if i < a then .inl i else .inr i

/-- `v` below `b`, and `w` from `b` on. -/
noncomputable def join (a b : ι) (v : ι ⊕ ι → O) (w : ι → O) (i : ι) : O := if i < b then v (mg a i) else w i

/-- The points moved with the bound point `y`. -/
def Blk (R : Rows) (η : ι → O) (K : ι → Prop) (y j : ι) : Prop := K j ∧ R 1 (η y) (η j)

def Bound (R : Rows) (η : ι → O) (a : ι) (K : ι → Prop) (y : ι) : Prop := K y ∧ R 3 (η a) (η y)

/-- The statement on the new places of `[a, b)`; two blocks, the first one universal. -/
def Phi (R : Rows) (n : ℕ) (η : ι → O) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  Good R n η (· < b) (fun i => v (mg a i)) ∧
  (∀ i : ι, (a ≤ i ∧ i < b ∧ R 1 (η i) (η b)) → ∀ z : Unit → O, (∀ j, z j < β) → v (mg a i) < z () → R 1 (v (mg a i)) (z ())) ∧
  (∀ i : ι, (a ≤ i ∧ i < b ∧ R 2 (η i) (η b)) → ∀ q : Unit → O, (∀ j, q j < β) →
    ∃ z : Unit → O, (∀ j, z j < β) ∧ q () < z () ∧ R 2 (v (mg a i)) (z ())) ∧
  (∀ y : ι, Bound R η a K y → ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
    (∀ j, Blk R η K y j → q () < w j) ∧ Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w))

/-- The points of `K` have a copy above `q` over the new places; those in `link` are `≤₁` all later points. -/
def Psi (R : Rows) (n : ℕ) (η : ι → O) (a b : ι) (K link : ι → Prop) : Stmt ((ι ⊕ ι) ⊕ Unit) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (∀ j, K j → v (Sum.inr ()) < w j) ∧
    Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl i)) w) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → w j < z () → R 1 (w j) (z ())

section Def

lemma sg_good {n' : Type} (S : ι → Prop) (g : ι → n') :
    Sg R n 0 n' fun _ v => Good R n η S (fun i => v (g i)) := by
  refine Sg.all fun i => Sg.all fun j => Sg.imp _ fun _ => (Sg.lt _ _).and (Sg.all fun k => Sg.imp _ fun _ => ?_)
  exact Sg.row (by nn) _ _

lemma join_eq (a b : ι) {n' : Type} (g : ι ⊕ ι → n') (h : ι → n') (v : n' → O) :
    join a b (fun i => v (g i)) (fun j => v (h j)) = fun i => v (if i < b then g (mg a i) else h i) := by
  funext i; unfold join; split <;> rfl

lemma pg_phi (a b : ι) (K : ι → Prop) : Pg R n 2 (ι ⊕ ι) (Phi R n η a b K) := by
  refine Pg.and (Pg.of_sg (sg_good _ _).up) (Pg.and ?_ (Pg.and ?_ ?_))
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine Pg.up (Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (mg a i)) < v (Sum.inr ()) →
      R 1 (v (Sum.inl (mg a i))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl)
    refine Sg.congr (Sg.or (Sg.lt (.inl (mg a i)) (.inr ())).zero_not
      (Sg.row (R := R) (n := n) (k := 1) (by nn) (.inl (mg a i)) (.inr ()))) fun _ _ _ _ => ?_
    tauto
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ z : Unit → O, (∀ j, z j < β) ∧ v (Sum.inr ()) < z () ∧
      R 2 (v (Sum.inl (mg a i))) (z ())) ?_
    exact Sg.ex_of_pg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧
      R 2 (v (Sum.inl (Sum.inl (mg a i)))) (v (Sum.inr ()))) (Sg.zero_not ((Sg.lt _ _).and (Sg.row (by nn) _ _)))
  · refine Pg.all fun y => Pg.imp _ fun _ => ?_
    refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
      (∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
      Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
    refine Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j))) (Sg.zero_not ?_)
    refine (Sg.all fun j => Sg.imp _ fun _ => Sg.lt _ _).and ?_
    exact (sg_good _ fun i => if i < b then Sum.inl (Sum.inl (mg a i)) else Sum.inr i).congr fun _ v _ _ => by
      rw [join_eq (g := fun i => Sum.inl (Sum.inl i)) (h := Sum.inr)]

lemma sg_copy (a b : ι) (K : ι → Prop) : Sg R n 0 (((ι ⊕ ι) ⊕ Unit) ⊕ ι) fun _ v =>
    (∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)) := by
  refine (Sg.all fun j => Sg.imp _ fun _ => Sg.lt _ _).and ?_
  exact (sg_good _ fun i => if i < b then Sum.inl (Sum.inl (mg a i)) else Sum.inr i).congr fun _ v _ _ => by
    rw [join_eq (g := fun i => Sum.inl (Sum.inl i)) (h := Sum.inr)]

lemma sg_psi (a b : ι) (K link : ι → Prop) : Sg R n 2 ((ι ⊕ ι) ⊕ Unit) (Psi R n η a b K link) := by
  refine Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun β v => ((∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j))) ∧
      ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → v (Sum.inr j) < z () → R 1 (v (Sum.inr j)) (z ())) ?_)
    fun β v _ _ => by simp only [Psi, and_assoc]; rfl
  refine Pg.and (Pg.of_sg (sg_copy a b K)) (Pg.all fun j => Pg.imp _ fun _ => ?_)
  refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr j)) < v (Sum.inr ()) →
      R 1 (v (Sum.inl (Sum.inr j))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl
  refine Sg.congr (Sg.or (Sg.lt (.inl (.inr j)) (.inr ())).zero_not
      (Sg.row (R := R) (n := n) (k := 1) (by nn) (.inl (.inr j)) (.inr ()))) fun _ _ _ _ => ?_
  tauto

/-- Without links one block is enough. -/
lemma sg_psi_one (a b : ι) (K link : ι → Prop) (hl : ∀ j, ¬ link j) :
    Sg R n 1 ((ι ⊕ ι) ⊕ Unit) (Psi R n η a b K link) :=
  Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
      (sg_copy a b K).zero_not)
    fun β v _ _ => by simp only [Psi, hl, false_imp_iff, implies_true, and_true]; rfl

/-- `Phi` implies a copy above each `q`; three blocks. -/
def Sen (R : Rows) (n : ℕ) (η : ι → O) (a b : ι) (K link : ι → Prop) : Stmt ι := fun β x =>
  ∀ w : ι ⊕ Unit → O, (∀ j, w j < β) → Phi R n η a b K β (Sum.elim x fun i => w (.inl i)) →
    Psi R n η a b K link β (Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u))

lemma pg_sen (a b : ι) (K link : ι → Prop) : Pg R n 3 ι (Sen R n η a b K link) := by
  let e : (ι ⊕ ι) ⊕ Unit → ι ⊕ (ι ⊕ Unit) := Sum.elim (Sum.elim .inl fun i => .inr (.inl i)) fun u => .inr (.inr u)
  have h1 : Sg R n 2 (ι ⊕ (ι ⊕ Unit)) fun β v => ¬ Phi R n η a b K β (v ∘ e ∘ Sum.inl) :=
    Sg.reindex (e ∘ Sum.inl) (pg_phi a b K)
  have h2 := Sg.reindex e (sg_psi (R := R) (n := n) (η := η) a b K link)
  refine Pg.congr (Pg.all_of_sg (h1.or h2)) fun β x _ _ => forall_congr' fun w => forall_congr' fun _ => ?_
  have e1 : Sum.elim x w ∘ e ∘ Sum.inl = Sum.elim x fun i => w (.inl i) := by
    funext i; rcases i with i | i <;> rfl
  have e2 : Sum.elim x w ∘ e = Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u) := by
    funext i; rcases i with (i | i) | i <;> rfl
  rw [e1, e2]; tauto

end Def

variable {f : O → O}

/-- The common hypotheses: `f` a covering of `U`; `a ≤₂ b` in `U`, not `≤₃`, and `f a ≤₃ f b`; `b` is the first such point. -/
structure Spur (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) (η : ι → O) (a b : ι) : Prop where
  inc : StrictMono η
  rng : ∀ x, x ∈ U ↔ ∃ i, η i = x
  pres : presents (· ≤ n) false R
  mono : ∀ i j : ι, i < j → f (η i) < f (η j)
  cov : ∀ i j : ι, ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η j) → R k (f (η i)) (f (η j))
  ab : a < b
  ab2 : R 2 (η a) (η b)
  nab : ¬ R 3 (η a) (η b)
  up : R 3 (f (η a)) (f (η b))
  first : ∀ i : ι, i < b → R 3 (f (η a)) (f (η i)) → R 3 (η a) (η i)

/-- `K` is an initial part of the points from `b` on that are above `b` for `≤₁`. -/
structure Init (R : Rows) (η : ι → O) (b : ι) (K : ι → Prop) : Prop where
  self : K b
  one : ∀ j, K j → R 1 (η b) (η j)
  down : ∀ i j : ι, b ≤ i → i ≤ j → K j → K i

variable {a b : ι}

namespace Spur
variable (s : Spur R n U f η a b)
include s

lemma refl' (x : O) {k : ℕ} (h1 : 1 ≤ k) (h3 : k ≤ n) : R k x x := RnHardWall.rows_refl_of_allowed s.pres h1 h3 x

lemma dn {k l : ℕ} (_ : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ n) {x y : O} (h : R l x y) : R k x y :=
  presented_row_down s.pres (hkl.trans hl) hl hkl h

lemma tr {k : ℕ} (hk : k ≤ n) {x y z : O} (h1 : R k x y) (h2 : R k y z) : R k x z :=
  presented_row_trans s.pres hk h1 h2

lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y := rowOne_between s.pres (by nn) h1 h2 h

lemma respO {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : O} (h1 : x ≤ y) (h : R (k + 1) x z) (h2 : R k y z) :
    R (k + 1) x y := R3FirstLaws.row_succ_respects s.pres hk (show k ≤ n by nn) hk3 h1 h h2

lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 (η x) (η z)) : R 1 (η x) (η y) :=
  s.betO (s.inc.monotone h1) (s.inc.monotone h2) h

lemma resp {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : ι} (h1 : x ≤ y) (h : R (k + 1) (η x) (η z))
    (h2 : R k (η y) (η z)) : R (k + 1) (η x) (η y) := s.respO hk hk3 (s.inc.monotone h1) h h2

lemma le' {k : ℕ} (hk : k ≤ n) {x y : ι} (h : R k (η x) (η y)) : x ≤ y :=
  s.inc.le_iff_le.mp (presented_row_le s.pres hk h)

lemma mono' {i j : ι} (h : i ≤ j) : f (η i) ≤ f (η j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (s.mono _ _ h).le

lemma flt : f (η a) < f (η b) := s.mono _ _ s.ab

lemma lim : Order.IsSuccLimit (f (η a)) := strict_row_source_isLimit s.pres (by nn) (by nn) s.flt s.up

lemma pos : 0 < f (η a) := s.lim.bot_lt

/-- An edge from `[a, b)` to a point of `K`. -/
lemma edge {K : ι → Prop} (hK : Init R η b K) {i j : ι} (hai : a ≤ i) (hib : i < b) (hj : K j) {k : ℕ} (h1 : 1 ≤ k)
    (h3 : k ≤ n) (h : R k (η i) (η j)) : R 1 (η i) (η b) ∧ R 2 (η a) (η i) ∧ (2 ≤ k → R 2 (η i) (η b)) ∧ (3 ≤ k → Bound R η a K j) := by
  have bj := hK.one j hj
  have hbj := s.le' (by nn) bj
  have r1 : R 1 (η i) (η b) := s.bet hib.le hbj (s.dn le_rfl h1 h3 h)
  have r2 : 2 ≤ k → R 2 (η i) (η b) := fun hk => s.resp le_rfl (by nn) hib.le (s.dn (by nn) hk h3 h) bj
  refine ⟨r1, s.resp le_rfl (by nn) hai s.ab2 r1, r2, ?_⟩
  intro k3
  have r3 : R 3 (η a) (η i) := s.first i hib (s.respO (by nn) (by nn) (s.mono' hai) s.up (s.cov _ _ 2 (by nn) (by nn) (r2 (by nn))))
  exact ⟨hj, s.tr (by nn) r3 (s.dn (by nn) k3 h3 h)⟩

/-- **The filling.** If `Phi` holds for new places `p` of `[a, b)` below `f a`, all of `K` finds a place at or below the
old one; only the points that go with a bound point move. -/
lemma fill {K : ι → Prop} (hK : Init R η b K) {p : ι → O} (hp : ∀ i, p i < f (η a))
    (h : Phi R n η a b K (f (η a)) (Sum.elim (fun i => if i < a then f (η i) else 0) p)) :
    ∃ w : ι → O, (∀ j, K j → f (η a) < w j ∧ w j ≤ f (η j)) ∧
      (∀ j, K j → (∀ y, Bound R η a K y → ¬ R 1 (η y) (η j)) → w j = f (η j)) ∧
      Good R n η (fun j => j < b ∨ K j) (join a b (Sum.elim (fun i => if i < a then f (η i) else 0) p) w) := by
  set v : ι ⊕ ι → O := Sum.elim (fun i => if i < a then f (η i) else 0) p with hv
  have hvlt : ∀ i, v i < f (η a) := by
    rintro (i | i)
    · simp only [hv, Sum.elim_inl]
      split
      · exact s.mono _ _ ‹_›
      · exact s.pos
    · exact hp i
  have vlow : ∀ i, i < a → v (mg a i) = f (η i) := fun i hi => by simp [hv, mg, hi]
  obtain ⟨g0, g1, g2, g3⟩ := h
  -- the copies below a bound point
  have copies : ∀ y, Bound R η a K y → ∃ w : ι → O, (∀ j, w j < f (η y)) ∧
      (∀ j, Blk R η K y j → (∀ i : ι, i < y → f (η i) < w j)) ∧ Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w) := by
    intro y hy
    have by' : b < y := lt_of_le_of_ne (s.le' (by nn) (hK.one y hy.1)) fun e => s.nab (by rw [e]; exact hy.2)
    have st : Pg R n 2 (ι ⊕ ι) fun β v => ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk R η K y j → q () < w j) ∧ Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b v w) := by
      refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
      exact Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
        (sg_copy a b (Blk R η K y)).zero_not
    have ay2 : R 2 (f (η a)) (f (η y)) := s.cov _ _ 2 (by nn) (by nn) (s.dn (by nn) (by nn) (by nn) hy.2)
    have h' := (Pg.transfer s.pres (by nn) (by nn) st s.pos ay2 hvlt).mp (g3 y hy)
    have ne : (Finset.univ.filter fun i : ι => i < y).Nonempty := ⟨b, by simpa using by'⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
    obtain ⟨w, hw, hq, hg⟩ := h' (fun _ => f (η c)) fun _ => s.mono _ _ (by simpa using hc)
    exact ⟨w, hw, fun j hj i hi => (s.mono' (hmax i (by simpa using hi))).trans_lt (hq j hj), hg⟩
  choose! W W1 W2 W3 using copies
  -- the least bound point below j for the first row
  have root : ∀ j, (∃ y, Bound R η a K y ∧ R 1 (η y) (η j)) →
      ∃ y, Bound R η a K y ∧ R 1 (η y) (η j) ∧ ∀ y', Bound R η a K y' → R 1 (η y') (η j) → y ≤ y' := by
    intro j hj
    have ne : (Finset.univ.filter fun y : ι => Bound R η a K y ∧ R 1 (η y) (η j)).Nonempty := by
      obtain ⟨y, hy⟩ := hj; exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
    have hy' : Bound R η a K y ∧ R 1 (η y) (η j) := by simpa using hy
    exact ⟨y, hy'.1, hy'.2, fun y' h1 h2 => hmin y' (by simpa using And.intro h1 h2)⟩
  choose! r r1 r2 r3 using root
  let mv : ι → Prop := fun j => ∃ y, Bound R η a K y ∧ R 1 (η y) (η j)
  let w : ι → O := fun j => if mv j then W (r j) j else f (η j)
  have wmv : ∀ j, mv j → w j = W (r j) j := fun j h => if_pos h
  have wst : ∀ j, ¬ mv j → w j = f (η j) := fun j h => if_neg h
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' (by nn) (hK.one j hj)
  have rle : ∀ j, mv j → r j ≤ j := fun j h => s.le' (by nn) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => lt_of_le_of_ne (bge _ (r1 j h).1)
    fun e => s.nab (by rw [e]; exact (r1 j h).2)
  have wlt : ∀ j, mv j → w j < f (η (r j)) := fun j h => by rw [wmv j h]; exact W1 _ (r1 j h) j
  have wgt : ∀ j, K j → mv j → ∀ i, i < r j → f (η i) < w j := fun j hj h i hi => by
    rw [wmv j h]; exact W2 _ (r1 j h) j ⟨hj, r2 j h⟩ i hi
  have wle : ∀ j, w j ≤ f (η j) := fun j => by
    by_cases h : mv j
    · exact (wlt j h).le.trans (s.mono' (rle j h))
    · exact (wst j h).le
  refine ⟨w, fun j hj => ⟨?_, wle j⟩, fun j hj h => wst j fun ⟨y, h1, h2⟩ => h y h1 h2, ?_⟩
  · by_cases h : mv j
    · exact s.flt.trans (wgt j hj h b (blt j h))
    · rw [wst j h]; exact s.mono _ _ (s.ab.trans_le (bge j hj))
  · rintro i j ⟨hi, hj, ij⟩
    by_cases hjb : j < b
    · have hib := ij.trans hjb
      simp only [join, hjb, hib, if_true]
      exact g0 i j ⟨hib, hjb, ij⟩
    have hjK : K j := hj.resolve_left hjb
    have low : ∀ i, i < b → join a b v w i = v (mg a i) := fun i h => if_pos h
    have hig : ∀ i, ¬ i < b → join a b v w i = w i := fun i h => if_neg h
    rw [hig j hjb]
    by_cases hmj : mv j
    · -- j goes with a bound point
      by_cases hib : i < b
      · rw [low i hib]
        have := W3 _ (r1 j hmj) i j ⟨.inl hib, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_true, if_false, wmv j hmj] using this
      rw [hig i hib]
      have hiK : K i := hi.resolve_left hib
      by_cases hsame : r j ≤ i
      · have ri : R 1 (η (r j)) (η i) := s.bet hsame ij.le (r2 j hmj)
        have hmi : mv i := ⟨_, r1 j hmj, ri⟩
        have hle := r3 i hmi _ (r1 j hmj) ri
        have e : r i = r j := le_antisymm hle
          (r3 j hmj _ (r1 i hmi) (s.tr (by nn) (s.bet hle hsame (r2 i hmi)) (r2 j hmj)))
        have := W3 _ (r1 j hmj) i j ⟨.inr ⟨hiK, ri⟩, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_false, wmv j hmj, wmv i hmi, e] using this
      · have hir : i < r j := lt_of_not_ge hsame
        refine ⟨(wle i).trans_lt (wgt j hjK hmj i hir), fun k hk => ?_⟩
        have k1 : R 1 (η i) (η (r j)) := s.bet hir.le (rle j hmj) (s.dn le_rfl (by nn) (by nn) hk)
        have hi' : ¬ mv i := fun h => by
          have h' : R 1 (η (r i)) (η (r j)) := s.tr (by nn) (r2 i h) k1
          exact absurd (r3 j hmj _ (r1 i h) (s.tr (by nn) h' (r2 j hmj))) (not_le.mpr ((rle i h).trans_lt hir))
        have k0 : k.val = 0 := by
          by_contra hne
          have i2 : R 2 (η i) (η (r j)) := s.resp le_rfl (by nn) hir.le (s.dn (by nn) (by nn) (by nn) hk) (r2 j hmj)
          have i3 : R 3 (η a) (η i) := s.resp (by nn) (by nn) (s.ab.le.trans (bge i hiK)) (r1 j hmj).2 i2
          exact hi' ⟨i, ⟨hiK, i3⟩, s.refl' _ le_rfl (by nn)⟩
        rw [k0, wst i hi']
        exact s.betO (wgt j hjK hmj i hir).le (wlt j hmj).le (s.cov _ _ 1 le_rfl (by nn) k1)
    · -- j keeps its place
      rw [wst j hmj]
      by_cases hib : i < b
      · rw [low i hib]
        have hja : f (η a) < f (η j) := s.mono _ _ (s.ab.trans_le (bge j hjK))
        refine ⟨(hvlt _).trans hja, fun k hk => ?_⟩
        by_cases hia : i < a
        · rw [vlow i hia]; exact s.cov _ _ _ (by nn) (by nn) hk
        have hai := le_of_not_gt hia
        obtain ⟨e1, e2, e3, e4⟩ := s.edge hK hai hib hjK (by nn : 1 ≤ k.val + 1) (by nn) hk
        have aj1 : R 1 (η a) (η j) := s.tr (by nn) (s.dn le_rfl (by nn) (by nn) s.ab2) (hK.one j hjK)
        have k2 : ¬ 2 ≤ k.val := fun h => hmj ⟨j, e4 (by nn), s.refl' _ le_rfl (by nn)⟩
        have lm : ∀ y < f (η a), ∃ z, y < z ∧ z < f (η a) := fun y hy => ⟨_, Order.lt_succ y, s.lim.succ_lt hy⟩
        rcases (show k.val = 0 ∨ k.val = 1 by nn) with h | h
        · rw [h]
          refine s.tr (by nn) (y := f (η a)) ?_ (s.cov _ _ 1 le_rfl (by nn) aj1)
          refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne s.pres (by nn) (hvlt _) fun y hy => ?_
          obtain ⟨z, hz, hz'⟩ := lm _ (max_lt hy (hvlt (mg a i)))
          exact ⟨z, (le_max_left _ _).trans_lt hz, hz',
            g1 i ⟨hai, hib, e1⟩ (fun _ => z) (fun _ => hz') ((le_max_right _ _).trans_lt hz)⟩
        · rw [h] at hk ⊢
          refine s.tr (by nn) (y := f (η a)) ?_ (s.cov _ _ 2 (by nn) (by nn) (s.tr (by nn) e2 hk))
          refine Walls3GeneralCofinalReflection.rowTwo_of_cofinal_rowTwo_N s.pres (by nn) (hvlt _) fun y hy => ?_
          obtain ⟨z, hz, h1, h2⟩ := g2 i ⟨hai, hib, e3 (by nn)⟩ (fun _ => y) fun _ => hy
          exact ⟨z (), h1, hz (), h2⟩
      · rw [hig i hib]
        have hiK : K i := hi.resolve_left hib
        have nmi : ∀ k : Fin n, R (k.val + 1) (η i) (η j) → ¬ mv i := fun k hk h => hmj
          ⟨_, r1 i h, s.tr (by nn) (r2 i h) (s.dn le_rfl (by nn) (by nn) hk)⟩
        refine ⟨(wle i).trans_lt (s.mono _ _ ij), fun k hk => ?_⟩
        rw [wst i (nmi k hk)]
        exact s.cov _ _ _ (by nn) (by nn) hk

/-- The old places of the points below `a`. -/
noncomputable def old (η : ι → O) (a : ι) (f : O → O) (i : ι) : O := if i < a then f (η i) else 0

omit s in
lemma join_congr {v : ι ⊕ ι → O} {w w' : ι → O} {S : ι → Prop} (h : ∀ j, S j → ¬ j < b → w j = w' j)
    (g : Good R n η S (join a b v w)) : Good R n η S (join a b v w') := by
  have e : ∀ j, S j → join a b v w j = join a b v w' j := fun j hj => by
    unfold join; split
    · rfl
    · exact h j hj ‹_›
  rintro i j ⟨hi, hj, ij⟩
  rw [← e i hi, ← e j hj]
  exact g i j ⟨hi, hj, ij⟩

/-- `Phi` holds for the old places in the ordinals below `f b`. -/
lemma phi_up {K : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound R η a K y → K j → R 1 (η y) (η j) → j < t) :
    Phi R n η a b K (f (η b)) (Sum.elim (old η a f) (old η b f)) := by
  set v : ι ⊕ ι → O := Sum.elim (old η a f) (old η b f) with hv
  have vm : ∀ i, i < b → v (mg a i) = f (η i) := fun i hi => by
    by_cases h : i < a <;> simp [hv, mg, old, h, hi]
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  have vlt : ∀ i, v i < f (η b) := by
    rintro (i | i)
    · simp only [hv, Sum.elim_inl, old]
      split
      · exact s.mono _ _ (lt_trans ‹_› s.ab)
      · exact bpos
    · simp only [hv, Sum.elim_inr, old]
      split
      · exact s.mono _ _ ‹_›
      · exact bpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i j ⟨hi, hj, ij⟩
    simp only [vm i hi, vm j hj]
    exact ⟨s.mono _ _ ij, fun k hk => s.cov _ _ _ (by nn) (by nn) hk⟩
  · rintro i ⟨-, hi, h1⟩ z hz hiz
    rw [vm i hi] at hiz ⊢
    exact s.betO hiz.le (hz ()).le (s.cov _ _ 1 le_rfl (by nn) h1)
  · rintro i ⟨-, hi, h2⟩ q hq
    obtain ⟨z, h1, h3, h4⟩ := R3FirstLaws.third_target_rowOne_cofinal s.pres (by nn) (by nn) (by nn) s.flt s.up
      (max (q ()) (f (η i))) (max_lt (hq ()) (s.mono _ _ hi))
    refine ⟨fun _ => z, fun _ => h3, (le_max_left _ _).trans_lt h1, ?_⟩
    rw [vm i hi]
    exact s.respO le_rfl (by nn) ((le_max_right _ _).trans h1.le) (s.cov _ _ 2 (by nn) (by nn) h2) h4
  · intro y hy q hq
    have st : Sg R n 1 ((ι ⊕ ι) ⊕ Unit) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        ((∀ j, Blk R η K y j → v (Sum.inr ()) < w j) ∧
          Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl i)) w)) :=
      Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk R η K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
        Good R n η (fun j => j < b ∨ Blk R η K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
        (sg_copy a b (Blk R η K y)).zero_not
    refine (Sg.transfer s.pres le_rfl (by nn) st bpos (s.cov _ _ 1 le_rfl (by nn) bt) (v := Sum.elim v q) (by
      rintro (i | i); exacts [vlt i, hq i])).mpr ?_
    have ble : f (η b) ≤ f (η t) := s.mono' (s.le' (by nn) bt)
    refine ⟨old η t f, fun j => ?_, fun j hj => ?_, ?_⟩
    · unfold old; split
      · exact s.mono _ _ ‹_›
      · exact bpos.trans_le ble
    · have := cut y j hy hj.1 hj.2
      simp only [Sum.elim_inr, old, this, if_true]
      exact (hq ()).trans_le (s.mono' (s.le' (by nn) (hK.one j hj.1)))
    · have e : ∀ j, (j < b ∨ Blk R η K y j) → join a b (fun i => Sum.elim v q (.inl i)) (old η t f) j = f (η j) := by
        intro j hj
        by_cases h : j < b
        · simp only [join, h, if_true, Sum.elim_inl, vm j h]
        · have h' := hj.resolve_left h
          simp only [join, h, if_false, old, cut y j hy h'.1 h'.2, if_true]
      rintro i j ⟨hi, hj, ij⟩
      rw [e i hi, e j hj]
      exact ⟨s.mono _ _ ij, fun k hk => s.cov _ _ _ (by nn) (by nn) hk⟩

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
      rcases (s.le' k3 r).eq_or_lt with rfl | xy
      · exact s.refl' _ k1 k3
      · exact (hG i j xy).2 k k1 k3 r
  have := m.2 g cg (fun x hx => by
    obtain ⟨i, rfl⟩ := (s.rng x).mp hx
    rw [eg]; exact le i) _ ((s.rng _).mpr ⟨c, rfl⟩)
  rw [eg] at this
  exact this.not_gt lt

omit s in
lemma good_iff {S : ι → Prop} {g : ι → O} (h : Good R n η S g) {i j : ι} (hi : S i) (hj : S j) (ij : i < j) {k : ℕ}
    (k1 : 1 ≤ k) (k3 : k ≤ n) (r : R k (η i) (η j)) : R k (g i) (g j) := by
  have := (h i j ⟨hi, hj, ij⟩).2 ⟨k - 1, by nn⟩
  simp only [show k - 1 + 1 = k by nn] at this
  exact this r

/-- **Moving `K` down.** Above `f a` there is a world `E` that contains the points of `K`. -/
lemma move_down (m : Minimal R n U f) {K link : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound R η a K y → K j → R 1 (η y) (η j) → j < t) {E : O} (hE : ∀ j, K j → f (η j) < E)
    (hl : ∀ j, link j → K j ∧ (∀ y, Bound R η a K y → ¬ R 1 (η y) (η j)) ∧ R 1 (f (η j)) E)
    (row : R 2 (f (η a)) E ∨ (∀ j, ¬ link j) ∧ R 1 (f (η a)) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η j) → k = 1 ∧ link i ∧ R 1 (η b) (η j)) : False := by
  have E0 : 0 < E := (zero_le).trans_lt (hE b hK.self)
  have xlt : ∀ i, old η a f i < f (η a) := fun i => by
    unfold old; split
    · exact s.mono _ _ ‹_›
    · exact s.pos
  have low : Sen R n η a b K link (f (η a)) (old η a f) := by
    intro w hw hphi
    obtain ⟨w', h1, h2, h3⟩ := s.fill hK (p := fun i => w (.inl i)) (fun i => hw _) hphi
    have big : Psi R n η a b K link E (Sum.elim (Sum.elim (old η a f) fun i => w (.inl i)) fun u => w (.inr u)) := by
      refine ⟨fun j => if K j then w' j else 0, fun j => ?_, fun j hj => ?_, ?_, fun j hj z hz hjz => ?_⟩
      · dsimp only; split
        · exact (h1 j ‹_›).2.trans_lt (hE j ‹_›)
        · exact E0
      · simp only [hj, if_true, Sum.elim_inr]
        exact (hw _).trans (h1 j hj).1
      · exact join_congr (fun j hj hjb => by simp [hj.resolve_left hjb]) h3
      · obtain ⟨kj, nb, r⟩ := hl j hj
        simp only [kj, if_true, h2 j kj nb] at hjz ⊢
        exact s.betO hjz.le (hz ()).le r
    have vlt : ∀ i, (Sum.elim (Sum.elim (old η a f) fun i => w (.inl i)) fun u => w (.inr u) : (ι ⊕ ι) ⊕ Unit → O) i < f (η a) := by
      rintro ((i | i) | i)
      exacts [xlt i, hw _, hw _]
    rcases row with r | ⟨nl, r⟩
    · exact (Sg.transfer s.pres (by nn) (by nn) (sg_psi a b K link) s.pos r vlt).mpr big
    · exact (Sg.transfer s.pres le_rfl (by nn) (sg_psi_one a b K link nl) s.pos r vlt).mpr big
  have high := (Pg.transfer s.pres (by nn) (by nn) (pg_sen a b K link) s.pos s.up xlt).mp low
  have ne : (Finset.univ.filter fun i : ι => i < b).Nonempty := ⟨a, by simpa using s.ab⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  obtain ⟨w, w1, w2, w3, w4⟩ := high (Sum.elim (old η b f) fun _ => f (η c)) (by
    rintro (i | i)
    · simp only [Sum.elim_inl, old]; split
      · exact s.mono _ _ ‹_›
      · exact bpos
    · exact s.mono _ _ (by simpa using hc)) (s.phi_up hK bt cut)
  have ej : ∀ i, i < b → join a b (fun i => (Sum.elim (Sum.elim (old η a f) fun i => (Sum.elim (old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O)
      (.inl i)) fun u => (Sum.elim (old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = f (η i) := by
    intro i hi
    by_cases h : i < a <;> simp [join, mg, old, h, hi]
  have ew : ∀ i, ¬ i < b → join a b (fun i => (Sum.elim (Sum.elim (old η a f) fun i => (Sum.elim (old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O)
      (.inl i)) fun u => (Sum.elim (old η b f) fun _ : Unit => f (η c) : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = w i := by
    intro i hi
    simp only [join, hi, if_false]
  have blim : Order.IsSuccLimit (f (η b)) :=
    strict_higher_row_target_isLimit s.pres (by omega : 2 ≤ 3) (by nn) s.flt s.up
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' (by nn) (hK.one j hj)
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
        have h2 := fun k k1 k3 r => good_iff w3 (.inl hi) (.inr hj) ij (k := k) k1 k3 r
        simp only [ej i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
      · have hi' := le_of_not_gt hi
        have ki := hK.down i j hi' ij.le hj
        have nj : ¬ j < b := (bge j hj).not_gt
        rw [GK i ki, GK j hj]
        have h1 := (w3 i j ⟨.inr ki, .inr hj, ij⟩).1
        have h2 := fun k k1 k3 r => good_iff w3 (.inr ki) (.inr hj) ij (k := k) k1 k3 r
        simp only [ew i hi, ew j nj] at h1 h2
        exact ⟨h1, h2⟩
    · rw [GN j hj]
      by_cases hi : K i
      · have bj : b ≤ j := (bge i hi).trans ij.le
        refine ⟨(Glt i hi).trans_le (s.mono' bj), fun k k1 k3 r => ?_⟩
        obtain ⟨rfl, li, r1⟩ := out i j hi hj ij k k1 k3 r
        refine s.tr (by nn) (y := f (η b)) ?_ (s.cov _ _ 1 le_rfl (by nn) r1)
        refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne s.pres (by nn) (Glt i hi) fun y hy => ?_
        have hz' := blim.succ_lt (max_lt hy (Glt i hi))
        have hz := Order.lt_succ (max y (G i))
        refine ⟨_, (le_max_left _ _).trans_lt hz, hz', ?_⟩
        rw [GK i hi] at hz hz' ⊢
        exact w4 i li (fun _ => _) (fun _ => hz') ((le_max_right _ _).trans_lt hz)
      · rw [GN i hi]
        exact ⟨s.mono _ _ ij, fun k k1 k3 r => s.cov _ _ _ k1 k3 r⟩
  · by_cases hi : K i
    · exact (Glt i hi).le.trans (s.mono' (bge i hi))
    · exact (GN i hi).le

/-- **There are no spurious row-three edges.** -/
theorem absurd' (m : Minimal R n U f) : False := by
  have ne : (Finset.univ.filter fun i : ι => R 1 (η b) (η i)).Nonempty := ⟨b, by simpa using s.refl' _ le_rfl (by nn)⟩
  obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bt : R 1 (η b) (η t) := by simpa using ht
  have tmax : ∀ i : ι, R 1 (η b) (η i) → i ≤ t := fun i hi => htm i (by simpa using hi)
  by_cases hc : ∃ y : ι, R 1 (η b) (η y) ∧ R 3 (η a) (η y) ∧ R 1 (η y) (η t)
  · -- a bound point that reaches the last point of the component of `b`
    have ne' : (Finset.univ.filter fun y : ι => R 1 (η b) (η y) ∧ R 3 (η a) (η y) ∧ R 1 (η y) (η t)).Nonempty := by
      obtain ⟨y, hy⟩ := hc; exact ⟨y, by simpa using hy⟩
    obtain ⟨c, hc, hcm⟩ := Finset.exists_min_image _ (fun i : ι => i) ne'
    obtain ⟨bc, ac3, ct⟩ : R 1 (η b) (η c) ∧ R 3 (η a) (η c) ∧ R 1 (η c) (η t) := by simpa using hc
    have cmin : ∀ y : ι, R 1 (η b) (η y) → R 3 (η a) (η y) → R 1 (η y) (η t) → c ≤ y := fun y h1 h2 h3 =>
      hcm y (by simpa using And.intro h1 (And.intro h2 h3))
    have hbc : b < c := lt_of_le_of_ne (s.le' (by nn) bc) fun e => s.nab (by rw [e]; exact ac3)
    refine s.move_down m (K := fun j => R 1 (η b) (η j) ∧ j < c) (link := fun j => (R 1 (η b) (η j) ∧ j < c) ∧ R 1 (η j) (η c))
      ⟨⟨s.refl' _ le_rfl (by nn), hbc⟩, fun j hj => hj.1, fun i j h1 h2 hj => ⟨s.bet h1 h2 hj.1, h2.trans_lt hj.2⟩⟩
      bc (fun y j _ hj _ => hj.2) (E := f (η c)) (fun j hj => s.mono _ _ hj.2) ?_
      (.inl (s.cov _ _ 2 (by nn) (by nn) (s.dn (by nn) (by nn) (by nn) ac3))) ?_
    · rintro j ⟨hj, jc⟩
      refine ⟨hj, fun y hy yj => ?_, s.cov _ _ 1 le_rfl (by nn) jc⟩
      exact (cmin y hy.1.1 hy.2 (s.tr (by nn) (s.tr (by nn) yj jc) ct)).not_gt hy.1.2
    · intro i j hi hj ij k k1 k3 r
      have ij1 := s.dn le_rfl k1 k3 r
      have bj1 := s.tr (by nn) hi.1 ij1
      have cj : c ≤ j := le_of_not_gt fun h => hj ⟨bj1, h⟩
      have cj1 : R 1 (η c) (η j) := s.bet cj (tmax j bj1) ct
      have ic1 : R 1 (η i) (η c) := s.bet hi.2.le cj ij1
      refine ⟨?_, ⟨hi, ic1⟩, bj1⟩
      by_contra hne
      have i2 : R 2 (η i) (η c) := s.resp le_rfl (by nn) hi.2.le (s.dn (by nn) (by nn) k3 r) cj1
      have i3 : R 3 (η a) (η i) := s.resp (by nn) (by nn) (s.ab.le.trans (s.le' (by nn) hi.1)) ac3 i2
      exact (cmin i hi.1 i3 (s.tr (by nn) ic1 ct)).not_gt hi.2
  · have hK : Init R η b fun j : ι => R 1 (η b) (η j) :=
      ⟨s.refl' _ le_rfl (by nn), fun j hj => hj, fun i j h1 h2 hj => s.bet h1 h2 hj⟩
    have cut : ∀ y j : ι, Bound R η a (fun j : ι => R 1 (η b) (η j)) y → R 1 (η b) (η j) → R 1 (η y) (η j) → j < t := by
      intro y j hy hj yj
      refine lt_of_le_of_ne (tmax j hj) ?_
      rintro rfl
      exact hc ⟨y, hy.1, hy.2, yj⟩
    by_cases he : ∃ e, f (η t) < e ∧ R 1 (f (η a)) e
    · -- `f a` reaches beyond the component of `b`
      obtain ⟨e, te, ae⟩ := he
      refine s.move_down m hK (link := fun _ => False) bt cut (E := e)
        (fun j hj => (s.mono' (tmax j hj)).trans_lt te) (fun _ h => h.elim) (.inr ⟨fun _ h => h, ae⟩) ?_
      intro i j hi hj _ k k1 k3 r
      exact (hj (s.tr (by nn) hi (s.dn le_rfl k1 k3 r))).elim
    · -- `[a, b)` moves below `f a`
      have xlt : ∀ i, old η a f i < f (η a) := fun i => by
        unfold old; split
        · exact s.mono _ _ ‹_›
        · exact s.pos
      have bpos : 0 < f (η b) := s.pos.trans s.flt
      obtain ⟨p, hp, hphi⟩ := (Sg.transfer s.pres (by nn) (by nn)
        (Sg.ex_of_pg (κ := ι) (pg_phi (R := R) a b fun j : ι => R 1 (η b) (η j))) s.pos s.up xlt).mpr
        ⟨old η b f, fun i => by unfold old; split; exacts [s.mono _ _ ‹_›, bpos], s.phi_up hK bt cut⟩
      obtain ⟨w, w1, w2, w3⟩ := s.fill hK hp hphi
      have bge : ∀ j : ι, R 1 (η b) (η j) → b ≤ j := fun j hj => s.le' (by nn) hj
      let v : ι ⊕ ι → O := Sum.elim (old η a f) p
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
        · have : v (mg a i) = f (η i) := by simp [v, mg, old, h]
          rw [this]; exact ⟨le_rfl, s.mono _ _ h⟩
        · have : v (mg a i) = p i := by simp [v, mg, h]
          rw [this]; exact ⟨(hp i).le.trans (s.mono' (le_of_not_gt h)), hp i⟩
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
              exact .inr (s.bet h' ij.le (hj.resolve_left (h'.trans ij.le).not_gt))
          rw [Gs i hi, Gs j hj]
          exact ⟨(w3 i j ⟨hi, hj, ij⟩).1, fun k k1 k3 r => good_iff w3 hi hj ij k1 k3 r⟩
        · rw [GN j hj]
          simp only [not_or] at hj
          refine ⟨(Gle i).trans_lt (s.mono _ _ ij), fun k k1 k3 r => ?_⟩
          have r1 := s.dn le_rfl k1 k3 r
          have bj : b ≤ j := le_of_not_gt hj.1
          by_cases hia : i < a
          · have : G i = f (η i) := by
              rw [Gs i (.inl (hia.trans s.ab))]; simp [join, v, mg, old, hia, hia.trans s.ab]
            rw [this]; exact s.cov _ _ _ k1 k3 r
          have hai := le_of_not_gt hia
          by_cases hib : i < b
          · have ib : R 1 (η i) (η b) := s.bet hib.le bj r1
            have ai : R 2 (η a) (η i) := s.resp le_rfl (by nn) hai s.ab2 ib
            have aj : R 1 (η a) (η j) := s.tr (by nn) (s.dn le_rfl (by nn) (by nn) ai) r1
            have tj : t < j := lt_of_not_ge fun h => hj.2 (s.bet bj h bt)
            exact (he ⟨_, s.mono _ _ tj, s.cov _ _ 1 le_rfl (by nn) aj⟩).elim
          · have hbi := le_of_not_gt hib
            by_cases h' : R 1 (η b) (η i)
            · exact (hj.2 (s.tr (by nn) h' r1)).elim
            · rw [GN i (by tauto)]; exact s.cov _ _ _ k1 k3 r
      · rw [Gs a (.inl s.ab)]; simp only [join, s.ab, if_true]; exact (va a s.ab).2

end Spur
end Setting

/-- The first new target: `f a ≤₃ f b` is new, and `a ≤₃ i` for every `i < b` with `f a ≤₃ f i`. -/
lemma first_new {U : Finset O} {f : O → O} {a t : O} (ht : t ∈ U) (nt : ¬ R 3 a t) (rt : R 3 (f a) (f t)) :
    ∃ b ∈ U, ¬ R 3 a b ∧ R 3 (f a) (f b) ∧ ∀ i ∈ U, i < b → R 3 (f a) (f i) → R 3 a i := by
  have ne : (U.filter fun j => ¬ R 3 a j ∧ R 3 (f a) (f j)).Nonempty := ⟨t, by simp [ht, nt, rt]⟩
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image _ (fun x : O => x) ne
  simp only [Finset.mem_filter] at hb hm
  exact ⟨b, hb.1, hb.2.1, hb.2.2, fun i hi ib r => by_contra fun no => (hm i ⟨hi, no, r⟩).not_gt ib⟩

/-- **In every pure Rₙ, `n ≥ 3`, a minimal covering adds no relation of the rows one to three.** -/
theorem minimal_exact_three (h : presents (· ≤ n) false R) {U : Finset O} {f : O → O} (m : Minimal R n U f) :
    IsIsoOnN R 3 U f := by
  have two := exact_through_two h (by nn) m
  refine ⟨two.1, fun x hx y hy k k1 k3 => ?_⟩
  rcases k3.lt_or_eq with l | rfl
  · exact two.2 x hx y hy k k1 (by omega)
  refine ⟨fun r => by_contra fun nr => ?_, fun r => m.1.2 x hx y hy 3 k1 (by nn) r⟩
  obtain ⟨b, hb, nb, rb, first⟩ := first_new hy nr r
  have ab2 : R 2 x b := (two.2 x hx b hb 2 (by omega) le_rfl).mp (presented_row_down h (by nn) (by nn) (by omega) rb)
  have ab : x < b := lt_of_le_of_ne (presented_row_le h (by nn) ab2) (by
    rintro rfl; exact nb (RnHardWall.rows_refl_of_allowed h (by omega) (by nn) _))
  let η : Fin U.card → O := U.orderEmbOfFin rfl
  have mem : ∀ i, η i ∈ U := U.orderEmbOfFin_mem rfl
  have rng : ∀ x, x ∈ U ↔ ∃ i, η i = x := fun x => by
    have e : x ∈ Set.range (U.orderEmbOfFin rfl) ↔ x ∈ U := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨i, rfl⟩ := (rng x).mp hx
  obtain ⟨j, rfl⟩ := (rng b).mp hb
  have s : Spur R n U f η i j :=
    { inc := (U.orderEmbOfFin rfl).strictMono
      rng := rng
      pres := h
      mono := fun i j ij => m.1.1 _ (mem i) _ (mem j) ((U.orderEmbOfFin rfl).strictMono ij)
      cov := fun i j k k1 k3 r => m.1.2 _ (mem i) _ (mem j) k k1 k3 r
      ab := (U.orderEmbOfFin rfl).lt_iff_lt.mp ab, ab2 := ab2, nab := nb, up := rb
      first := fun i hi r => first _ (mem i) ((U.orderEmbOfFin rfl).strictMono hi) r }
  exact s.absurd' m

omit [Fact (3 ≤ n)] in
/-- **A minimal covering in pure R₃ adds no relation.** -/
theorem minimal_exact (h : presents (· ≤ 3) false R) {U : Finset O} {f : O → O} (m : Minimal R 3 U f) :
    IsIsoOnN R 3 U f :=
  haveI : Fact (3 ≤ 3) := ⟨le_rfl⟩
  minimal_exact_three h m

omit [Fact (3 ≤ n)] in
/-- **Every hard wall of pure R₃ below the core is the value of a pattern.** -/
theorem walls3 : HardWallConverseN 3 := by
  by_contra no
  obtain ⟨_, _, bad⟩ := Walls3GlobalBoundBarrier.exists_leastNonPosWall_of_not_hardWallConverseN (by decide) no
  obtain ⟨_, _, _, _, m, _, _, niso⟩ := compressed_witness (presents_canon _ _) (by decide) bad
  exact niso (minimal_exact (presents_canon _ _) m)

#print axioms minimal_exact_three
#print axioms minimal_exact
#print axioms walls3

end LogicUnity.CrossRepo.RoadWalls3CoverExact
