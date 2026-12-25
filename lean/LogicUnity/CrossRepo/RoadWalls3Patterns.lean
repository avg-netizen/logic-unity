import LogicUnity.CrossRepo.RoadWalls3Values

/-!
# Order 3: a minimal covering of an abstract pattern is exact, and every pattern of order 3 occurs in pure R₃

`RoadWalls3CoverExact.minimal_exact` is about finite sets of ordinals. Its proof uses of the finite set only the laws of a
pattern (`Row3`, `Laws`: reflexive, transitive, each row contained in the one before, coherence). Here it is carried out for
any finite linear order `ι` with rows `P` that satisfy these laws (`min_exact`). Hence below every covering of a pattern of
order 3 there is an exact one (`exists_exact_below`), and every pattern of order 3 is the pattern of a finite set of ordinals
below the supremum of the core (`pattern_occurs`). Whether the exact minimal copy is unique is not decided here.
`hardWall_iff_top`: the ordinals that no `≤₁` passes are the largest points of the isominimal sets.
The part on row three (`Spur`) is the text of `RoadWalls3CoverExact` with `P k i j` for `R k (η i) (η j)`. The rows one and two
(`one`, `two`) are done with the same tools; the first new target `b` is the only choice, no crossing is needed.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Patterns

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsDef

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

/-- Rows on a set. -/
abbrev Rel (X : Type) := ℕ → X → X → Prop

/-- Rows 1 to 3 are reflexive and transitive, and each is contained in the one before. -/
class Row3 {X : Type*} (T : ℕ → X → X → Prop) : Prop where
  refl : ∀ {k : ℕ}, 1 ≤ k → k ≤ 3 → ∀ x, T k x x
  tr : ∀ {k : ℕ}, 1 ≤ k → k ≤ 3 → ∀ {x y z}, T k x y → T k y z → T k x z
  dn : ∀ {k l : ℕ}, 1 ≤ k → k ≤ l → l ≤ 3 → ∀ {x y}, T l x y → T k x y

section Setting
variable {ι : Type} [LinearOrder ι] {P : Rel ι} {R : Rows}

/-- The laws that join the rows with the order (coherence). -/
structure Laws (P : Rel ι) : Prop where
  le : ∀ {x y : ι}, P 1 x y → x ≤ y
  bet : ∀ {x y z : ι}, x ≤ y → y ≤ z → P 1 x z → P 1 x y
  resp : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ 3 → ∀ {x y z : ι}, x ≤ y → P (k + 1) x z → P k y z → P (k + 1) x y

/-- A covering of the pattern `P` by ordinals. -/
def Cov (P : Rel ι) (R : Rows) (f : ι → O) : Prop :=
  StrictMono f ∧ ∀ i j : ι, ∀ k, 1 ≤ k → k ≤ 3 → P k i j → R k (f i) (f j)

/-- A pointwise minimal covering. -/
def Min (P : Rel ι) (R : Rows) (f : ι → O) : Prop := Cov P R f ∧ ∀ g, Cov P R g → (∀ i, g i ≤ f i) → ∀ i, f i ≤ g i

/-- The values `g` on the points in `S` keep the order and the rows. -/
def Good (P : Rel ι) (R : Rows) (S : ι → Prop) (g : ι → O) : Prop :=
  ∀ i j : ι, (S i ∧ S j ∧ i < j) → g i < g j ∧ ∀ k : Fin 3, P (k.val + 1) i j → R (k.val + 1) (g i) (g j)

variable [Fintype ι]

/-- Parameters: `inl i` the old place of `i < a`, `inr i` the new place of `i ≥ a`. -/
noncomputable def mg (a : ι) (i : ι) : ι ⊕ ι := if i < a then .inl i else .inr i

/-- `v` below `b`, and `w` from `b` on. -/
noncomputable def join (a b : ι) (v : ι ⊕ ι → O) (w : ι → O) (i : ι) : O := if i < b then v (mg a i) else w i

/-- The points moved with the bound point `y`. -/
def Blk (P : Rel ι) (K : ι → Prop) (y j : ι) : Prop := K j ∧ P 1 y j

def Bound (P : Rel ι) (a : ι) (K : ι → Prop) (y : ι) : Prop := K y ∧ P 3 a y

/-- The statement on the new places of `[a, b)`; two blocks, the first one universal. -/
def Phi (P : Rel ι) (R : Rows) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  Good P R (· < b) (fun i => v (mg a i)) ∧
  (∀ i : ι, (a ≤ i ∧ i < b ∧ P 1 i b) → ∀ z : Unit → O, (∀ j, z j < β) → v (mg a i) < z () → R 1 (v (mg a i)) (z ())) ∧
  (∀ i : ι, (a ≤ i ∧ i < b ∧ P 2 i b) → ∀ q : Unit → O, (∀ j, q j < β) →
    ∃ z : Unit → O, (∀ j, z j < β) ∧ q () < z () ∧ R 2 (v (mg a i)) (z ())) ∧
  (∀ y : ι, Bound P a K y → ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
    (∀ j, Blk P K y j → q () < w j) ∧ Good P R (fun j => j < b ∨ Blk P K y j) (join a b v w))

/-- The points of `K` have a copy above `q` over the new places; those in `link` are `≤₁` all later points. -/
def Psi (P : Rel ι) (R : Rows) (a b : ι) (K link : ι → Prop) : Stmt ((ι ⊕ ι) ⊕ Unit) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (∀ j, K j → v (Sum.inr ()) < w j) ∧
    Good P R (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl i)) w) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → w j < z () → R 1 (w j) (z ())

section Def

lemma sg_good {n' : Type} (S : ι → Prop) (g : ι → n') :
    Sg R 3 0 n' fun _ v => Good P R S (fun i => v (g i)) := by
  refine Sg.all fun i => Sg.all fun j => Sg.imp _ fun _ => (Sg.lt _ _).and (Sg.all fun k => Sg.imp _ fun _ => ?_)
  exact Sg.row (by omega) _ _

lemma join_eq (a b : ι) {n' : Type} (g : ι ⊕ ι → n') (h : ι → n') (v : n' → O) :
    join a b (fun i => v (g i)) (fun j => v (h j)) = fun i => v (if i < b then g (mg a i) else h i) := by
  funext i; unfold join; split <;> rfl

lemma pg_phi (a b : ι) (K : ι → Prop) : Pg R 3 2 (ι ⊕ ι) (Phi P R a b K) := by
  refine Pg.and (Pg.of_sg (sg_good _ _).up) (Pg.and ?_ (Pg.and ?_ ?_))
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine Pg.up (Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (mg a i)) < v (Sum.inr ()) →
      R 1 (v (Sum.inl (mg a i))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl)
    refine Sg.congr (Sg.or (Sg.lt (.inl (mg a i)) (.inr ())).zero_not
      (Sg.row (R := R) (n := 3) (k := 1) (by omega) (.inl (mg a i)) (.inr ()))) fun _ _ _ _ => ?_
    tauto
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ z : Unit → O, (∀ j, z j < β) ∧ v (Sum.inr ()) < z () ∧
      R 2 (v (Sum.inl (mg a i))) (z ())) ?_
    exact Sg.ex_of_pg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧
      R 2 (v (Sum.inl (Sum.inl (mg a i)))) (v (Sum.inr ()))) (Sg.zero_not ((Sg.lt _ _).and (Sg.row (by omega) _ _)))
  · refine Pg.all fun y => Pg.imp _ fun _ => ?_
    refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
      (∀ j, Blk P K y j → v (Sum.inr ()) < w j) ∧
      Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
    refine Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk P K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j))) (Sg.zero_not ?_)
    refine (Sg.all fun j => Sg.imp _ fun _ => Sg.lt _ _).and ?_
    exact (sg_good _ fun i => if i < b then Sum.inl (Sum.inl (mg a i)) else Sum.inr i).congr fun _ v _ _ => by
      rw [join_eq (g := fun i => Sum.inl (Sum.inl i)) (h := Sum.inr)]

lemma sg_copy (a b : ι) (K : ι → Prop) : Sg R 3 0 (((ι ⊕ ι) ⊕ Unit) ⊕ ι) fun _ v =>
    (∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good P R (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)) := by
  refine (Sg.all fun j => Sg.imp _ fun _ => Sg.lt _ _).and ?_
  exact (sg_good _ fun i => if i < b then Sum.inl (Sum.inl (mg a i)) else Sum.inr i).congr fun _ v _ _ => by
    rw [join_eq (g := fun i => Sum.inl (Sum.inl i)) (h := Sum.inr)]

lemma sg_psi (a b : ι) (K link : ι → Prop) : Sg R 3 2 ((ι ⊕ ι) ⊕ Unit) (Psi P R a b K link) := by
  refine Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun β v => ((∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good P R (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j))) ∧
      ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → v (Sum.inr j) < z () → R 1 (v (Sum.inr j)) (z ())) ?_)
    fun β v _ _ => by simp only [Psi, and_assoc]; rfl
  refine Pg.and (Pg.of_sg (sg_copy a b K)) (Pg.all fun j => Pg.imp _ fun _ => ?_)
  refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr j)) < v (Sum.inr ()) →
      R 1 (v (Sum.inl (Sum.inr j))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl
  refine Sg.congr (Sg.or (Sg.lt (.inl (.inr j)) (.inr ())).zero_not
      (Sg.row (R := R) (n := 3) (k := 1) (by omega) (.inl (.inr j)) (.inr ()))) fun _ _ _ _ => ?_
  tauto

/-- Without links one block is enough. -/
lemma sg_psi_one (a b : ι) (K link : ι → Prop) (hl : ∀ j, ¬ link j) :
    Sg R 3 1 ((ι ⊕ ι) ⊕ Unit) (Psi P R a b K link) :=
  Sg.congr (Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, K j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
      Good P R (fun j => j < b ∨ K j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
      (sg_copy a b K).zero_not)
    fun β v _ _ => by simp only [Psi, hl, false_imp_iff, implies_true, and_true]; rfl

/-- `Phi` implies a copy above each `q`; three blocks. -/
def Sen (P : Rel ι) (R : Rows) (a b : ι) (K link : ι → Prop) : Stmt ι := fun β x =>
  ∀ w : ι ⊕ Unit → O, (∀ j, w j < β) → Phi P R a b K β (Sum.elim x fun i => w (.inl i)) →
    Psi P R a b K link β (Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u))

lemma pg_sen (a b : ι) (K link : ι → Prop) : Pg R 3 3 ι (Sen P R a b K link) := by
  let e : (ι ⊕ ι) ⊕ Unit → ι ⊕ (ι ⊕ Unit) := Sum.elim (Sum.elim .inl fun i => .inr (.inl i)) fun u => .inr (.inr u)
  have h1 : Sg R 3 2 (ι ⊕ (ι ⊕ Unit)) fun β v => ¬ Phi P R a b K β (v ∘ e ∘ Sum.inl) :=
    Sg.reindex (e ∘ Sum.inl) (pg_phi a b K)
  have h2 := Sg.reindex e (sg_psi (R := R) (P := P) a b K link)
  refine Pg.congr (Pg.all_of_sg (h1.or h2)) fun β x _ _ => forall_congr' fun w => forall_congr' fun _ => ?_
  have e1 : Sum.elim x w ∘ e ∘ Sum.inl = Sum.elim x fun i => w (.inl i) := by
    funext i; rcases i with i | i <;> rfl
  have e2 : Sum.elim x w ∘ e = Sum.elim (Sum.elim x fun i => w (.inl i)) fun u => w (.inr u) := by
    funext i; rcases i with (i | i) | i <;> rfl
  rw [e1, e2]; tauto

end Def

variable {f : ι → O}

/-- The common hypotheses: `f` a covering of `U`; `a ≤₂ b` in `U`, not `≤₃`, and `f a ≤₃ f b`; `b` is the first such point. -/
structure Spur (P : Rel ι) (R : Rows) (f : ι → O) (a b : ι) : Prop where
  laws : Laws P
  pres : presents (· ≤ 3) false R
  cov : Cov P R f
  ab : a < b
  ab2 : P 2 a b
  nab : ¬ P 3 a b
  up : R 3 (f a) (f b)
  first : ∀ i : ι, i < b → R 3 (f a) (f i) → P 3 a i

/-- `K` is an initial part of the points from `b` on that are above `b` for `≤₁`. -/
structure Init (P : Rel ι) (b : ι) (K : ι → Prop) : Prop where
  self : K b
  one : ∀ j, K j → P 1 b j
  down : ∀ i j : ι, b ≤ i → i ≤ j → K j → K i

variable {a b : ι}

namespace Spur
variable [Row3 P] [Row3 R] (s : Spur P R f a b)
include s

lemma refl' {X : Type*} {T : ℕ → X → X → Prop} [Row3 T] (x : X) {k : ℕ} (h1 : 1 ≤ k) (h3 : k ≤ 3) : T k x x := Row3.refl h1 h3 x

lemma dn {X : Type*} {T : ℕ → X → X → Prop} [Row3 T] {k l : ℕ} (h1 : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ 3) {x y : X} (h : T l x y) : T k x y :=
  Row3.dn h1 hkl hl h

lemma tr {X : Type*} {T : ℕ → X → X → Prop} [Row3 T] {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 3) {x y z : X} (h : T k x y) (h2 : T k y z) : T k x z :=
  Row3.tr h1 hk h h2

lemma mono (i j : ι) (h : i < j) : f i < f j := s.cov.1 h

lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y := rowOne_between s.pres (by decide) h1 h2 h

lemma respO {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ 3) {x y z : O} (h1 : x ≤ y) (h : R (k + 1) x z) (h2 : R k y z) :
    R (k + 1) x y := R3FirstLaws.row_succ_respects s.pres hk (show k ≤ 3 by omega) hk3 h1 h h2

lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : P 1 x z) : P 1 x y := s.laws.bet h1 h2 h

lemma resp {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ 3) {x y z : ι} (h1 : x ≤ y) (h : P (k + 1) x z)
    (h2 : P k y z) : P (k + 1) x y := s.laws.resp hk hk3 h1 h h2

lemma le' {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 3) {x y : ι} (h : P k x y) : x ≤ y := s.laws.le (s.dn le_rfl h1 hk h)

lemma mono' {i j : ι} (h : i ≤ j) : f i ≤ f j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (s.mono _ _ h).le

lemma flt : f a < f b := s.mono _ _ s.ab

lemma lim : Order.IsSuccLimit (f a) := strict_row_source_isLimit s.pres (by decide) (le_refl 3) s.flt s.up

lemma pos : 0 < f a := s.lim.bot_lt

/-- An edge from `[a, b)` to a point of `K`. -/
lemma edge {K : ι → Prop} (hK : Init P b K) {i j : ι} (hai : a ≤ i) (hib : i < b) (hj : K j) {k : ℕ} (h1 : 1 ≤ k)
    (h3 : k ≤ 3) (h : P k i j) : P 1 i b ∧ P 2 a i ∧ (2 ≤ k → P 2 i b) ∧ (k = 3 → Bound P a K j) := by
  have bj := hK.one j hj
  have hbj := s.le' le_rfl (by decide) bj
  have r1 : P 1 i b := s.bet hib.le hbj (s.dn le_rfl h1 h3 h)
  have r2 : 2 ≤ k → P 2 i b := fun hk => s.resp le_rfl (by decide) hib.le (s.dn (by decide) hk h3 h) bj
  refine ⟨r1, s.resp le_rfl (by decide) hai s.ab2 r1, r2, ?_⟩
  rintro rfl
  have r3 : P 3 a i := s.first i hib (s.respO (by decide) le_rfl (s.mono' hai) s.up (s.cov.2 _ _ 2 (by decide) (by decide) (r2 (by decide))))
  exact ⟨hj, s.tr (by decide) le_rfl r3 h⟩

/-- **The filling.** If `Phi` holds for new places `p` of `[a, b)` below `f a`, all of `K` finds a place at or below the
old one; only the points that go with a bound point move. -/
lemma fill {K : ι → Prop} (hK : Init P b K) {p : ι → O} (hp : ∀ i, p i < f a)
    (h : Phi P R a b K (f a) (Sum.elim (fun i => if i < a then f i else 0) p)) :
    ∃ w : ι → O, (∀ j, K j → f a < w j ∧ w j ≤ f j) ∧
      (∀ j, K j → (∀ y, Bound P a K y → ¬ P 1 y j) → w j = f j) ∧
      Good P R (fun j => j < b ∨ K j) (join a b (Sum.elim (fun i => if i < a then f i else 0) p) w) := by
  set v : ι ⊕ ι → O := Sum.elim (fun i => if i < a then f i else 0) p with hv
  have hvlt : ∀ i, v i < f a := by
    rintro (i | i)
    · simp only [hv, Sum.elim_inl]
      split
      · exact s.mono _ _ ‹_›
      · exact s.pos
    · exact hp i
  have vlow : ∀ i, i < a → v (mg a i) = f i := fun i hi => by simp [hv, mg, hi]
  obtain ⟨g0, g1, g2, g3⟩ := h
  -- the copies below a bound point
  have copies : ∀ y, Bound P a K y → ∃ w : ι → O, (∀ j, w j < f y) ∧
      (∀ j, Blk P K y j → (∀ i : ι, i < y → f i < w j)) ∧ Good P R (fun j => j < b ∨ Blk P K y j) (join a b v w) := by
    intro y hy
    have by' : b < y := lt_of_le_of_ne (s.le' le_rfl (by decide) (hK.one y hy.1)) fun e => s.nab (by rw [e]; exact hy.2)
    have st : Pg R 3 2 (ι ⊕ ι) fun β v => ∀ q : Unit → O, (∀ j, q j < β) → ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk P K y j → q () < w j) ∧ Good P R (fun j => j < b ∨ Blk P K y j) (join a b v w) := by
      refine Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        (∀ j, Blk P K y j → v (Sum.inr ()) < w j) ∧
        Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl i)) w)) ?_
      exact Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk P K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
        Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
        (sg_copy a b (Blk P K y)).zero_not
    have ay2 : R 2 (f a) (f y) := s.cov.2 _ _ 2 (by decide) (by decide) (s.dn (by decide) (by decide) le_rfl hy.2)
    have h' := (Pg.transfer s.pres (by decide) (by decide) st s.pos ay2 hvlt).mp (g3 y hy)
    have ne : (Finset.univ.filter fun i : ι => i < y).Nonempty := ⟨b, by simpa using by'⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
    obtain ⟨w, hw, hq, hg⟩ := h' (fun _ => f c) fun _ => s.mono _ _ (by simpa using hc)
    exact ⟨w, hw, fun j hj i hi => (s.mono' (hmax i (by simpa using hi))).trans_lt (hq j hj), hg⟩
  choose! W W1 W2 W3 using copies
  -- the least bound point below j for the first row
  have root : ∀ j, (∃ y, Bound P a K y ∧ P 1 y j) →
      ∃ y, Bound P a K y ∧ P 1 y j ∧ ∀ y', Bound P a K y' → P 1 y' j → y ≤ y' := by
    intro j hj
    have ne : (Finset.univ.filter fun y : ι => Bound P a K y ∧ P 1 y j).Nonempty := by
      obtain ⟨y, hy⟩ := hj; exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
    have hy' : Bound P a K y ∧ P 1 y j := by simpa using hy
    exact ⟨y, hy'.1, hy'.2, fun y' h1 h2 => hmin y' (by simpa using And.intro h1 h2)⟩
  choose! r r1 r2 r3 using root
  let mv : ι → Prop := fun j => ∃ y, Bound P a K y ∧ P 1 y j
  let w : ι → O := fun j => if mv j then W (r j) j else f j
  have wmv : ∀ j, mv j → w j = W (r j) j := fun j h => if_pos h
  have wst : ∀ j, ¬ mv j → w j = f j := fun j h => if_neg h
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' le_rfl (by decide) (hK.one j hj)
  have rle : ∀ j, mv j → r j ≤ j := fun j h => s.le' le_rfl (by decide) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => lt_of_le_of_ne (bge _ (r1 j h).1)
    fun e => s.nab (by rw [e]; exact (r1 j h).2)
  have wlt : ∀ j, mv j → w j < f (r j) := fun j h => by rw [wmv j h]; exact W1 _ (r1 j h) j
  have wgt : ∀ j, K j → mv j → ∀ i, i < r j → f i < w j := fun j hj h i hi => by
    rw [wmv j h]; exact W2 _ (r1 j h) j ⟨hj, r2 j h⟩ i hi
  have wle : ∀ j, w j ≤ f j := fun j => by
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
      · have ri : P 1 (r j) i := s.bet hsame ij.le (r2 j hmj)
        have hmi : mv i := ⟨_, r1 j hmj, ri⟩
        have hle := r3 i hmi _ (r1 j hmj) ri
        have e : r i = r j := le_antisymm hle
          (r3 j hmj _ (r1 i hmi) (s.tr (by decide) (by decide) (s.bet hle hsame (r2 i hmi)) (r2 j hmj)))
        have := W3 _ (r1 j hmj) i j ⟨.inr ⟨hiK, ri⟩, .inr ⟨hjK, r2 j hmj⟩, ij⟩
        simpa only [join, hib, hjb, if_false, wmv j hmj, wmv i hmi, e] using this
      · have hir : i < r j := lt_of_not_ge hsame
        refine ⟨(wle i).trans_lt (wgt j hjK hmj i hir), fun k hk => ?_⟩
        have k1 : P 1 i (r j) := s.bet hir.le (rle j hmj) (s.dn le_rfl (by omega) (by omega) hk)
        have hi' : ¬ mv i := fun h => by
          have h' : P 1 (r i) (r j) := s.tr (by decide) (by decide) (r2 i h) k1
          exact absurd (r3 j hmj _ (r1 i h) (s.tr (by decide) (by decide) h' (r2 j hmj))) (not_le.mpr ((rle i h).trans_lt hir))
        have k0 : k.val = 0 := by
          by_contra hne
          have i2 : P 2 i (r j) := s.resp le_rfl (by decide) hir.le (s.dn (by decide) (by omega) (by omega) hk) (r2 j hmj)
          have i3 : P 3 a i := s.resp (by decide) le_rfl (s.ab.le.trans (bge i hiK)) (r1 j hmj).2 i2
          exact hi' ⟨i, ⟨hiK, i3⟩, s.refl' _ le_rfl (by decide)⟩
        rw [k0, wst i hi']
        exact s.betO (wgt j hjK hmj i hir).le (wlt j hmj).le (s.cov.2 _ _ 1 le_rfl (by decide) k1)
    · -- j keeps its place
      rw [wst j hmj]
      by_cases hib : i < b
      · rw [low i hib]
        have hja : f a < f j := s.mono _ _ (s.ab.trans_le (bge j hjK))
        refine ⟨(hvlt _).trans hja, fun k hk => ?_⟩
        by_cases hia : i < a
        · rw [vlow i hia]; exact s.cov.2 _ _ _ (by omega) (by omega) hk
        have hai := le_of_not_gt hia
        obtain ⟨e1, e2, e3, e4⟩ := s.edge hK hai hib hjK (by omega : 1 ≤ k.val + 1) (by omega) hk
        have aj1 : P 1 a j := s.tr (by decide) (by decide) (s.dn le_rfl (by decide) (by decide) s.ab2) (hK.one j hjK)
        have k2 : k.val ≠ 2 := fun h => hmj ⟨j, e4 (by omega), s.refl' _ le_rfl (by decide)⟩
        have lm : ∀ y < f a, ∃ z, y < z ∧ z < f a := fun y hy => ⟨_, Order.lt_succ y, s.lim.succ_lt hy⟩
        rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h
        · rw [h]
          refine s.tr (by decide) (by decide) (y := f a) ?_ (s.cov.2 _ _ 1 le_rfl (by decide) aj1)
          refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne s.pres (by decide) (hvlt _) fun y hy => ?_
          obtain ⟨z, hz, hz'⟩ := lm _ (max_lt hy (hvlt (mg a i)))
          exact ⟨z, (le_max_left _ _).trans_lt hz, hz',
            g1 i ⟨hai, hib, e1⟩ (fun _ => z) (fun _ => hz') ((le_max_right _ _).trans_lt hz)⟩
        · rw [h] at hk ⊢
          refine s.tr (by decide) (by decide) (y := f a) ?_ (s.cov.2 _ _ 2 (by decide) (by decide) (s.tr (by decide) (by decide) e2 hk))
          refine Walls3GeneralCofinalReflection.rowTwo_of_cofinal_rowTwo_N s.pres (by decide) (hvlt _) fun y hy => ?_
          obtain ⟨z, hz, h1, h2⟩ := g2 i ⟨hai, hib, e3 (by omega)⟩ (fun _ => y) fun _ => hy
          exact ⟨z (), h1, hz (), h2⟩
      · rw [hig i hib]
        have hiK : K i := hi.resolve_left hib
        have nmi : ∀ k : Fin 3, P (k.val + 1) i j → ¬ mv i := fun k hk h => hmj
          ⟨_, r1 i h, s.tr (by decide) (by decide) (r2 i h) (s.dn le_rfl (by omega) (by omega) hk)⟩
        refine ⟨(wle i).trans_lt (s.mono _ _ ij), fun k hk => ?_⟩
        rw [wst i (nmi k hk)]
        exact s.cov.2 _ _ _ (by omega) (by omega) hk

/-- The old places of the points below `a`. -/
noncomputable def old (a : ι) (f : ι → O) (i : ι) : O := if i < a then f i else 0

omit s in
lemma join_congr {v : ι ⊕ ι → O} {w w' : ι → O} {S : ι → Prop} (h : ∀ j, S j → ¬ j < b → w j = w' j)
    (g : Good P R S (join a b v w)) : Good P R S (join a b v w') := by
  have e : ∀ j, S j → join a b v w j = join a b v w' j := fun j hj => by
    unfold join; split
    · rfl
    · exact h j hj ‹_›
  rintro i j ⟨hi, hj, ij⟩
  rw [← e i hi, ← e j hj]
  exact g i j ⟨hi, hj, ij⟩

/-- `Phi` holds for the old places in the ordinals below `f b`. -/
lemma phi_up {K : ι → Prop} (hK : Init P b K) {t : ι} (bt : P 1 b t)
    (cut : ∀ y j, Bound P a K y → K j → P 1 y j → j < t) :
    Phi P R a b K (f b) (Sum.elim (old a f) (old b f)) := by
  set v : ι ⊕ ι → O := Sum.elim (old a f) (old b f) with hv
  have vm : ∀ i, i < b → v (mg a i) = f i := fun i hi => by
    by_cases h : i < a <;> simp [hv, mg, old, h, hi]
  have bpos : 0 < f b := s.pos.trans s.flt
  have vlt : ∀ i, v i < f b := by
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
    exact ⟨s.mono _ _ ij, fun k hk => s.cov.2 _ _ _ (by omega) (by omega) hk⟩
  · rintro i ⟨-, hi, h1⟩ z hz hiz
    rw [vm i hi] at hiz ⊢
    exact s.betO hiz.le (hz ()).le (s.cov.2 _ _ 1 le_rfl (by decide) h1)
  · rintro i ⟨-, hi, h2⟩ q hq
    obtain ⟨z, h1, h3, h4⟩ := R3FirstLaws.third_target_rowOne_cofinal s.pres (by decide) (by decide) le_rfl s.flt s.up
      (max (q ()) (f i)) (max_lt (hq ()) (s.mono _ _ hi))
    refine ⟨fun _ => z, fun _ => h3, (le_max_left _ _).trans_lt h1, ?_⟩
    rw [vm i hi]
    exact s.respO le_rfl (by decide) ((le_max_right _ _).trans h1.le) (s.cov.2 _ _ 2 (by decide) (by decide) h2) h4
  · intro y hy q hq
    have st : Sg R 3 1 ((ι ⊕ ι) ⊕ Unit) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        ((∀ j, Blk P K y j → v (Sum.inr ()) < w j) ∧
          Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl i)) w)) :=
      Sg.ex_of_pg (κ := ι) (F := fun _ v => (∀ j, Blk P K y j → v (Sum.inl (Sum.inr ())) < v (Sum.inr j)) ∧
        Good P R (fun j => j < b ∨ Blk P K y j) (join a b (fun i => v (Sum.inl (Sum.inl i))) fun j => v (Sum.inr j)))
        (sg_copy a b (Blk P K y)).zero_not
    refine (Sg.transfer s.pres le_rfl (by decide) st bpos (s.cov.2 _ _ 1 le_rfl (by decide) bt) (v := Sum.elim v q) (by
      rintro (i | i); exacts [vlt i, hq i])).mpr ?_
    have ble : f b ≤ f t := s.mono' (s.le' le_rfl (by decide) bt)
    refine ⟨old t f, fun j => ?_, fun j hj => ?_, ?_⟩
    · unfold old; split
      · exact s.mono _ _ ‹_›
      · exact bpos.trans_le ble
    · have := cut y j hy hj.1 hj.2
      simp only [Sum.elim_inr, old, this, if_true]
      exact (hq ()).trans_le (s.mono' (s.le' le_rfl (by decide) (hK.one j hj.1)))
    · have e : ∀ j, (j < b ∨ Blk P K y j) → join a b (fun i => Sum.elim v q (.inl i)) (old t f) j = f j := by
        intro j hj
        by_cases h : j < b
        · simp only [join, h, if_true, Sum.elim_inl, vm j h]
        · have h' := hj.resolve_left h
          simp only [join, h, if_false, old, cut y j hy h'.1 h'.2, if_true]
      rintro i j ⟨hi, hj, ij⟩
      rw [e i hi, e j hj]
      exact ⟨s.mono _ _ ij, fun k hk => s.cov.2 _ _ _ (by omega) (by omega) hk⟩

/-- A covering below `f`, lower at one point, contradicts minimality. -/
lemma glue (m : Min P R f) (G : ι → O)
    (hG : ∀ i j : ι, i < j → G i < G j ∧ ∀ k, 1 ≤ k → k ≤ 3 → P k i j → R k (G i) (G j))
    (le : ∀ i, G i ≤ f i) (c : ι) (lt : G c < f c) : False := by
  refine (m.2 G ⟨fun i j ij => (hG i j ij).1, fun i j k k1 k3 r => ?_⟩ le c).not_gt lt
  rcases (s.le' k1 k3 r).eq_or_lt with rfl | xy
  · exact s.refl' _ k1 k3
  · exact (hG i j xy).2 k k1 k3 r

omit s in
lemma good_iff {S : ι → Prop} {g : ι → O} (h : Good P R S g) {i j : ι} (hi : S i) (hj : S j) (ij : i < j) {k : ℕ}
    (k1 : 1 ≤ k) (k3 : k ≤ 3) (r : P k i j) : R k (g i) (g j) := by
  have := (h i j ⟨hi, hj, ij⟩).2 ⟨k - 1, by omega⟩
  simp only [show k - 1 + 1 = k by omega] at this
  exact this r

/-- **Moving `K` down.** Above `f a` there is a world `E` that contains the points of `K`. -/
lemma move_down (m : Min P R f) {K link : ι → Prop} (hK : Init P b K) {t : ι} (bt : P 1 b t)
    (cut : ∀ y j, Bound P a K y → K j → P 1 y j → j < t) {E : O} (hE : ∀ j, K j → f j < E)
    (hl : ∀ j, link j → K j ∧ (∀ y, Bound P a K y → ¬ P 1 y j) ∧ R 1 (f j) E)
    (row : R 2 (f a) E ∨ (∀ j, ¬ link j) ∧ R 1 (f a) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ k, 1 ≤ k → k ≤ 3 → P k i j → k = 1 ∧ link i ∧ P 1 b j) : False := by
  have E0 : 0 < E := (zero_le).trans_lt (hE b hK.self)
  have xlt : ∀ i, old a f i < f a := fun i => by
    unfold old; split
    · exact s.mono _ _ ‹_›
    · exact s.pos
  have low : Sen P R a b K link (f a) (old a f) := by
    intro w hw hphi
    obtain ⟨w', h1, h2, h3⟩ := s.fill hK (p := fun i => w (.inl i)) (fun i => hw _) hphi
    have big : Psi P R a b K link E (Sum.elim (Sum.elim (old a f) fun i => w (.inl i)) fun u => w (.inr u)) := by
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
    have vlt : ∀ i, (Sum.elim (Sum.elim (old a f) fun i => w (.inl i)) fun u => w (.inr u) : (ι ⊕ ι) ⊕ Unit → O) i < f a := by
      rintro ((i | i) | i)
      exacts [xlt i, hw _, hw _]
    rcases row with r | ⟨nl, r⟩
    · exact (Sg.transfer s.pres (by decide) (by decide) (sg_psi a b K link) s.pos r vlt).mpr big
    · exact (Sg.transfer s.pres le_rfl (by decide) (sg_psi_one a b K link nl) s.pos r vlt).mpr big
  have high := (Pg.transfer s.pres (by decide) le_rfl (pg_sen a b K link) s.pos s.up xlt).mp low
  have ne : (Finset.univ.filter fun i : ι => i < b).Nonempty := ⟨a, by simpa using s.ab⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bpos : 0 < f b := s.pos.trans s.flt
  obtain ⟨w, w1, w2, w3, w4⟩ := high (Sum.elim (old b f) fun _ => f c) (by
    rintro (i | i)
    · simp only [Sum.elim_inl, old]; split
      · exact s.mono _ _ ‹_›
      · exact bpos
    · exact s.mono _ _ (by simpa using hc)) (s.phi_up hK bt cut)
  have ej : ∀ i, i < b → join a b (fun i => (Sum.elim (Sum.elim (old a f) fun i => (Sum.elim (old b f) fun _ : Unit => f c : ι ⊕ Unit → O)
      (.inl i)) fun u => (Sum.elim (old b f) fun _ : Unit => f c : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = f i := by
    intro i hi
    by_cases h : i < a <;> simp [join, mg, old, h, hi]
  have ew : ∀ i, ¬ i < b → join a b (fun i => (Sum.elim (Sum.elim (old a f) fun i => (Sum.elim (old b f) fun _ : Unit => f c : ι ⊕ Unit → O)
      (.inl i)) fun u => (Sum.elim (old b f) fun _ : Unit => f c : ι ⊕ Unit → O) (.inr u) : (ι ⊕ ι) ⊕ Unit → O) (.inl i)) w i = w i := by
    intro i hi
    simp only [join, hi, if_false]
  have blim : Order.IsSuccLimit (f b) :=
    strict_higher_row_target_isLimit s.pres (by decide : 2 ≤ 3) le_rfl s.flt s.up
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' le_rfl (by decide) (hK.one j hj)
  let G : ι → O := fun i => if K i then w i else f i
  have GK : ∀ i, K i → G i = w i := fun i h => if_pos h
  have GN : ∀ i, ¬ K i → G i = f i := fun i h => if_neg h
  have Glt : ∀ i, K i → G i < f b := fun i h => by rw [GK i h]; exact w1 i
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
        refine s.tr (by decide) (by decide) (y := f b) ?_ (s.cov.2 _ _ 1 le_rfl (by decide) r1)
        refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne s.pres (by decide) (Glt i hi) fun y hy => ?_
        have hz' := blim.succ_lt (max_lt hy (Glt i hi))
        have hz := Order.lt_succ (max y (G i))
        refine ⟨_, (le_max_left _ _).trans_lt hz, hz', ?_⟩
        rw [GK i hi] at hz hz' ⊢
        exact w4 i li (fun _ => _) (fun _ => hz') ((le_max_right _ _).trans_lt hz)
      · rw [GN i hi]
        exact ⟨s.mono _ _ ij, fun k k1 k3 r => s.cov.2 _ _ _ k1 k3 r⟩
  · by_cases hi : K i
    · exact (Glt i hi).le.trans (s.mono' (bge i hi))
    · exact (GN i hi).le

/-- **There are no spurious row-three edges.** -/
theorem absurd' (m : Min P R f) : False := by
  have ne : (Finset.univ.filter fun i : ι => P 1 b i).Nonempty := ⟨b, by simpa using s.refl' _ le_rfl (by decide)⟩
  obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  have bt : P 1 b t := by simpa using ht
  have tmax : ∀ i : ι, P 1 b i → i ≤ t := fun i hi => htm i (by simpa using hi)
  by_cases hc : ∃ y : ι, P 1 b y ∧ P 3 a y ∧ P 1 y t
  · -- a bound point that reaches the last point of the component of `b`
    have ne' : (Finset.univ.filter fun y : ι => P 1 b y ∧ P 3 a y ∧ P 1 y t).Nonempty := by
      obtain ⟨y, hy⟩ := hc; exact ⟨y, by simpa using hy⟩
    obtain ⟨c, hc, hcm⟩ := Finset.exists_min_image _ (fun i : ι => i) ne'
    obtain ⟨bc, ac3, ct⟩ : P 1 b c ∧ P 3 a c ∧ P 1 c t := by simpa using hc
    have cmin : ∀ y : ι, P 1 b y → P 3 a y → P 1 y t → c ≤ y := fun y h1 h2 h3 =>
      hcm y (by simpa using And.intro h1 (And.intro h2 h3))
    have hbc : b < c := lt_of_le_of_ne (s.le' le_rfl (by decide) bc) fun e => s.nab (by rw [e]; exact ac3)
    refine s.move_down m (K := fun j => P 1 b j ∧ j < c) (link := fun j => (P 1 b j ∧ j < c) ∧ P 1 j c)
      ⟨⟨s.refl' _ le_rfl (by decide), hbc⟩, fun j hj => hj.1, fun i j h1 h2 hj => ⟨s.bet h1 h2 hj.1, h2.trans_lt hj.2⟩⟩
      bc (fun y j _ hj _ => hj.2) (E := f c) (fun j hj => s.mono _ _ hj.2) ?_
      (.inl (s.cov.2 _ _ 2 (by decide) (by decide) (s.dn (by decide) (by decide) le_rfl ac3))) ?_
    · rintro j ⟨hj, jc⟩
      refine ⟨hj, fun y hy yj => ?_, s.cov.2 _ _ 1 le_rfl (by decide) jc⟩
      exact (cmin y hy.1.1 hy.2 (s.tr (by decide) (by decide) (s.tr (by decide) (by decide) yj jc) ct)).not_gt hy.1.2
    · intro i j hi hj ij k k1 k3 r
      have ij1 := s.dn le_rfl k1 k3 r
      have bj1 := s.tr (by decide) (by decide) hi.1 ij1
      have cj : c ≤ j := le_of_not_gt fun h => hj ⟨bj1, h⟩
      have cj1 : P 1 c j := s.bet cj (tmax j bj1) ct
      have ic1 : P 1 i c := s.bet hi.2.le cj ij1
      refine ⟨?_, ⟨hi, ic1⟩, bj1⟩
      by_contra hne
      have i2 : P 2 i c := s.resp le_rfl (by decide) hi.2.le (s.dn (by decide) (by omega) k3 r) cj1
      have i3 : P 3 a i := s.resp (by decide) le_rfl (s.ab.le.trans (s.le' le_rfl (by decide) hi.1)) ac3 i2
      exact (cmin i hi.1 i3 (s.tr (by decide) (by decide) ic1 ct)).not_gt hi.2
  · have hK : Init P b fun j : ι => P 1 b j :=
      ⟨s.refl' _ le_rfl (by decide), fun j hj => hj, fun i j h1 h2 hj => s.bet h1 h2 hj⟩
    have cut : ∀ y j : ι, Bound P a (fun j : ι => P 1 b j) y → P 1 b j → P 1 y j → j < t := by
      intro y j hy hj yj
      refine lt_of_le_of_ne (tmax j hj) ?_
      rintro rfl
      exact hc ⟨y, hy.1, hy.2, yj⟩
    by_cases he : ∃ e, f t < e ∧ R 1 (f a) e
    · -- `f a` reaches beyond the component of `b`
      obtain ⟨e, te, ae⟩ := he
      refine s.move_down m hK (link := fun _ => False) bt cut (E := e)
        (fun j hj => (s.mono' (tmax j hj)).trans_lt te) (fun _ h => h.elim) (.inr ⟨fun _ h => h, ae⟩) ?_
      intro i j hi hj _ k k1 k3 r
      exact (hj (s.tr (by decide) (by decide) hi (s.dn le_rfl k1 k3 r))).elim
    · -- `[a, b)` moves below `f a`
      have xlt : ∀ i, old a f i < f a := fun i => by
        unfold old; split
        · exact s.mono _ _ ‹_›
        · exact s.pos
      have bpos : 0 < f b := s.pos.trans s.flt
      obtain ⟨p, hp, hphi⟩ := (Sg.transfer s.pres (by decide) le_rfl
        (Sg.ex_of_pg (κ := ι) (pg_phi (R := R) a b fun j : ι => P 1 b j)) s.pos s.up xlt).mpr
        ⟨old b f, fun i => by unfold old; split; exacts [s.mono _ _ ‹_›, bpos], s.phi_up hK bt cut⟩
      obtain ⟨w, w1, w2, w3⟩ := s.fill hK hp hphi
      have bge : ∀ j : ι, P 1 b j → b ≤ j := fun j hj => s.le' le_rfl (by decide) hj
      let v : ι ⊕ ι → O := Sum.elim (old a f) p
      let G : ι → O := fun i => if i < b then v (mg a i) else if P 1 b i then w i else f i
      have Gs : ∀ i : ι, (i < b ∨ P 1 b i) → G i = join a b v w i := by
        intro i hi
        by_cases h : i < b
        · simp only [G, join, h, if_true]
        · simp only [G, join, h, if_false, hi.resolve_left h, if_true]
      have GN : ∀ i : ι, ¬ (i < b ∨ P 1 b i) → G i = f i := by
        intro i hi
        simp only [not_or] at hi
        simp only [G, hi.1, hi.2, if_false]
      have va : ∀ i, i < b → v (mg a i) ≤ f i ∧ v (mg a i) < f a := by
        intro i _
        by_cases h : i < a
        · have : v (mg a i) = f i := by simp [v, mg, old, h]
          rw [this]; exact ⟨le_rfl, s.mono _ _ h⟩
        · have : v (mg a i) = p i := by simp [v, mg, h]
          rw [this]; exact ⟨(hp i).le.trans (s.mono' (le_of_not_gt h)), hp i⟩
      have Gle : ∀ i, G i ≤ f i := by
        intro i
        by_cases h : i < b
        · rw [Gs i (.inl h)]; simp only [join, h, if_true]; exact (va i h).1
        · by_cases h' : P 1 b i
          · rw [Gs i (.inr h')]; simp only [join, h, if_false]; exact (w1 i h').2
          · exact (GN i (by tauto)).le
      refine s.glue m G (fun i j ij => ?_) Gle a ?_
      · by_cases hj : j < b ∨ P 1 b j
        · have hi : i < b ∨ P 1 b i := by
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
          · have : G i = f i := by
              rw [Gs i (.inl (hia.trans s.ab))]; simp [join, v, mg, old, hia, hia.trans s.ab]
            rw [this]; exact s.cov.2 _ _ _ k1 k3 r
          have hai := le_of_not_gt hia
          by_cases hib : i < b
          · have ib : P 1 i b := s.bet hib.le bj r1
            have ai : P 2 a i := s.resp le_rfl (by decide) hai s.ab2 ib
            have aj : P 1 a j := s.tr (by decide) (by decide) (s.dn le_rfl (by decide) (by decide) ai) r1
            have tj : t < j := lt_of_not_ge fun h => hj.2 (s.bet bj h bt)
            exact (he ⟨_, s.mono _ _ tj, s.cov.2 _ _ 1 le_rfl (by decide) aj⟩).elim
          · have hbi := le_of_not_gt hib
            by_cases h' : P 1 b i
            · exact (hj.2 (s.tr (by decide) (by decide) h' r1)).elim
            · rw [GN i (by tauto)]; exact s.cov.2 _ _ _ k1 k3 r
      · rw [Gs a (.inl s.ab)]; simp only [join, s.ab, if_true]; exact (va a s.ab).2

end Spur

/-! ### Rows one and two -/
section Low
open Spur
variable [Row3 P] [Row3 R] {f : ι → O} {a b : ι}

lemma glue0 (L : Laws P) (m : Min P R f) (G : ι → O)
    (hG : ∀ i j : ι, i < j → G i < G j ∧ ∀ k, 1 ≤ k → k ≤ 3 → P k i j → R k (G i) (G j))
    (le : ∀ i, G i ≤ f i) (c : ι) (lt : G c < f c) : False := by
  refine (m.2 G ⟨fun i j ij => (hG i j ij).1, fun i j k k1 k3 r => ?_⟩ le c).not_gt lt
  rcases (L.le (Row3.dn le_rfl k1 k3 r)).eq_or_lt with rfl | xy
  · exact Row3.refl k1 k3 _
  · exact (hG i j xy).2 k k1 k3 r

lemma old_lt (h0 : 0 < f a) (hf : StrictMono f) (i : ι) : old a f i < f a := by
  unfold old; split
  · exact hf ‹_›
  · exact h0

/-- The points of `[a, b)` move below `f a`, if only links of row one leave `[a, b)`, and none if the new relation is of row one. -/
lemma move_low (L : Laws P) (h : presents (· ≤ 3) false R) (m : Min P R f) (ab : a < b) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (r : R k (f a) (f b)) (out : ∀ i j, a ≤ i → i < b → b ≤ j → ∀ l, 1 ≤ l → l ≤ 3 → P l i j → l = 1 ∧ k = 2 ∧ P 1 a j) : False := by
  have hf := m.1.1
  have lim : Order.IsSuccLimit (f a) := strict_row_source_isLimit h k1 (show k ≤ 3 by omega) (hf ab) r
  have h0 : 0 < f a := lim.bot_lt
  let K : ι → Prop := fun j => a ≤ j ∧ j < b
  let link : ι → Prop := fun j => k = 2 ∧ K j ∧ P 1 j b
  let v : (ι ⊕ ι) ⊕ Unit → O := Sum.elim (Sum.elim (old a f) fun _ => 0) fun _ => 0
  have hv : ∀ i, v i < f a := by
    rintro ((i | i) | i)
    exacts [old_lt h0 hf i, h0, h0]
  have big : Psi P R a a K link (f b) v := by
    refine ⟨old b f, old_lt (h0.trans (hf ab)) hf, fun j hj => ?_, ?_, fun j hj z hz hjz => ?_⟩
    · simp only [v, Sum.elim_inr, old, hj.2, if_true]
      exact h0.trans_le (hf.monotone hj.1)
    · have e : ∀ j, (j < a ∨ K j) → join a a (fun i => v (.inl i)) (old b f) j = f j := by
        intro j hj
        by_cases hja : j < a
        · simp [join, mg, v, old, hja]
        · simp [join, old, hja, (hj.resolve_left hja).2]
      rintro i j ⟨hi, hj, ij⟩
      rw [e i hi, e j hj]
      exact ⟨hf ij, fun l hl => m.1.2 _ _ _ (by omega) (by omega) hl⟩
    · have e : old b f j = f j := by simp [old, hj.2.1.2]
      rw [e] at hjz ⊢
      exact rowOne_between h (by decide) hjz.le (hz ()).le (m.1.2 _ _ 1 le_rfl (by decide) hj.2.2)
  have small : Psi P R a a K link (f a) v := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact (Sg.transfer h le_rfl (by decide) (sg_psi_one a a K link fun j hj => by simp [link] at hj) h0 r hv).mpr big
    · exact (Sg.transfer h (by decide) (by decide) (sg_psi a a K link) h0 r hv).mpr big
  obtain ⟨w, w1, -, w3, w4⟩ := small
  let G : ι → O := fun i => if K i then w i else f i
  have GK : ∀ i, K i → G i = w i := fun i h => if_pos h
  have GN : ∀ i, ¬ K i → G i = f i := fun i h => if_neg h
  have le : ∀ i, G i ≤ f i := fun i => by
    by_cases hi : K i
    · rw [GK i hi]; exact (w1 i).le.trans (hf.monotone hi.1)
    · exact (GN i hi).le
  have e : ∀ j, (j < a ∨ K j) → join a a (fun i => v (.inl i)) w j = G j := by
    intro j hj
    by_cases hja : j < a
    · rw [GN j fun h => hja.not_ge h.1]; simp [join, mg, v, old, hja]
    · rw [GK j (hj.resolve_left hja)]; simp [join, hja]
  refine glue0 L m G (fun i j ij => ?_) le a (by rw [GK a ⟨le_rfl, ab⟩]; exact w1 a)
  by_cases hjb : j < b
  · have hS : ∀ x, x < b → (x < a ∨ K x) := fun x hx => (lt_or_ge x a).imp_right fun h => ⟨h, hx⟩
    have hi := hS i (ij.trans hjb)
    have hj := hS j hjb
    have := w3 i j ⟨hi, hj, ij⟩
    rw [e i hi, e j hj] at this
    exact ⟨this.1, fun l l1 l3 hl => by
      have := this.2 ⟨l - 1, by omega⟩
      simp only [show l - 1 + 1 = l by omega] at this
      exact this hl⟩
  · have bj := le_of_not_gt hjb
    rw [GN j fun h => hjb h.2]
    refine ⟨(le i).trans_lt (hf ij), fun l l1 l3 hl => ?_⟩
    by_cases hi : K i
    · obtain ⟨rfl, rfl, aj⟩ := out i j hi.1 hi.2 bj l l1 l3 hl
      rw [GK i hi]
      refine Row3.tr le_rfl (by decide) (y := f a) ?_ (m.1.2 _ _ 1 le_rfl (by decide) aj)
      refine Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne h (by decide) (w1 i) fun y hy => ?_
      have hz := lim.succ_lt (max_lt hy (w1 i))
      have lz := Order.lt_succ (max y (w i))
      exact ⟨_, (le_max_left _ _).trans_lt lz, hz,
        w4 i ⟨rfl, hi, L.bet hi.2.le bj hl⟩ (fun _ => _) (fun _ => hz) ((le_max_right _ _).trans_lt lz)⟩
    · rw [GN i hi]; exact m.1.2 _ _ _ l1 l3 hl

/-- The least new target. -/
lemma least_new {k : ℕ} {t : ι} (nt : ¬ P k a t) (rt : R k (f a) (f t)) :
    ∃ b ≤ t, ¬ P k a b ∧ R k (f a) (f b) ∧ ∀ i < b, R k (f a) (f i) → P k a i := by
  have ne : (Finset.univ.filter fun i : ι => ¬ P k a i ∧ R k (f a) (f i)).Nonempty := ⟨t, by simpa using ⟨nt, rt⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
  obtain ⟨b1, b2⟩ : ¬ P k a b ∧ R k (f a) (f b) := by simpa using hb
  exact ⟨b, hmin t (by simpa using ⟨nt, rt⟩), b1, b2, fun i hi r => by_contra fun ni => (hmin i (by simpa using ⟨ni, r⟩)).not_gt hi⟩

/-- Row one. -/
theorem one (L : Laws P) (h : presents (· ≤ 3) false R) (m : Min P R f) {t : ι} (rt : R 1 (f a) (f t)) : P 1 a t := by
  by_contra nt
  obtain ⟨b, -, nb, rb, first⟩ := least_new nt rt
  have ab : a < b := lt_of_le_of_ne (m.1.1.le_iff_le.mp (presented_row_le h (by decide) rb)) fun e => nb (e ▸ Row3.refl le_rfl (by decide) a)
  refine move_low L h m ab le_rfl (by decide) rb fun i j ai ib bj l l1 l3 hl => (nb ?_).elim
  have ib1 : P 1 i b := L.bet ib.le bj (Row3.dn le_rfl l1 l3 hl)
  exact Row3.tr le_rfl (by decide) (first i ib (rowOne_between h (by decide) (m.1.1.monotone ai) (m.1.1 ib).le rb)) ib1

/-- Row two. -/
theorem two (L : Laws P) (h : presents (· ≤ 3) false R) (m : Min P R f) {t : ι} (rt : R 2 (f a) (f t)) : P 2 a t := by
  by_contra nt
  have hf := m.1.1
  obtain ⟨b, -, nb, rb, first⟩ := least_new nt rt
  have ab : a < b := lt_of_le_of_ne (hf.le_iff_le.mp (presented_row_le h (by decide) rb)) fun e => nb (e ▸ Row3.refl (by decide) (by decide) a)
  have ab1 : P 1 a b := one L h m (Row3.dn le_rfl (by decide) (by decide) rb)
  -- a point of `[a, b)` that is `≤₁ b` is a target of `a`
  have ai2 : ∀ i, a ≤ i → i < b → P 1 i b → P 2 a i := fun i ai ib r => first i ib
    (R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide) (hf.monotone ai) rb (m.1.2 _ _ 1 le_rfl (by decide) r))
  have no : ∀ i j, a ≤ i → i < b → P 1 b j → ¬ P 2 i j := fun i j ai ib bj r => by
    have ib2 : P 2 i b := L.resp le_rfl (by decide) ib.le r bj
    exact nb (Row3.tr (by decide) (by decide) (ai2 i ai ib (Row3.dn le_rfl (by decide) (by decide) ib2)) ib2)
  by_cases hc : ∃ i j, a ≤ i ∧ i < b ∧ b ≤ j ∧ P 2 i j
  swap
  · refine move_low L h m ab (by decide) le_rfl rb fun i j ai ib bj l l1 l3 hl => ?_
    have l1' : l = 1 := by
      by_contra ne
      exact hc ⟨i, j, ai, ib, bj, Row3.dn (by decide) (by omega) l3 hl⟩
    subst l1'
    have ib1 := L.bet ib.le bj hl
    exact ⟨rfl, rfl, Row3.tr le_rfl (by decide) (Row3.dn le_rfl (by decide) (by decide) (ai2 i ai ib ib1)) hl⟩
  obtain ⟨i₀, c, ai₀, ib₀, bc, ic⟩ := hc
  have ib1 : P 1 i₀ b := L.bet ib₀.le bc (Row3.dn le_rfl (by decide) (by decide) ic)
  have ac1 : P 1 a c := Row3.dn le_rfl (by decide) (by decide) (Row3.tr (by decide) (by decide) (ai2 i₀ ai₀ ib₀ ib1) ic)
  have nbc : ¬ P 1 b c := fun r => no i₀ c ai₀ ib₀ r ic
  have Bc : ∀ j, P 1 b j → j < c := fun j hj => lt_of_not_ge fun h => nbc (L.bet bc h hj)
  have lim : Order.IsSuccLimit (f a) := strict_row_source_isLimit h (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (hf ab) rb
  have h0 : 0 < f a := lim.bot_lt
  let K : ι → Prop := fun j => P 1 b j
  have st : Pg R 3 2 (ι ⊕ ι) fun β v => ∀ q : Unit → O, (∀ j, q j < β) → Psi P R a a K (fun _ => False) β (Sum.elim v q) :=
    Pg.all_of_sg (κ := Unit) (sg_psi_one a a K _ fun _ h => h)
  let v : ι ⊕ ι → O := Sum.elim (old a f) fun _ => 0
  have hv : ∀ i, v i < f a := by
    rintro (i | i)
    exacts [old_lt h0 hf i, h0]
  have low : ∀ q : Unit → O, (∀ j, q j < f a) → Psi P R a a K (fun _ => False) (f a) (Sum.elim v q) := by
    intro q hq
    refine (Sg.transfer h le_rfl (by decide) (sg_psi_one a a K _ fun _ h => h) h0 (m.1.2 _ _ 1 le_rfl (by decide) ac1) (by
      rintro (i | i); exacts [hv i, hq i])).mpr ⟨old c f, old_lt (h0.trans (hf (ab.trans_le bc))) hf, fun j hj => ?_, ?_, fun _ h => h.elim⟩
    · simp only [Sum.elim_inr, old, Bc j hj, if_true]
      exact (hq _).trans (hf (ab.trans_le (L.le hj)))
    · have e : ∀ j, (j < a ∨ K j) → join a a (fun i => Sum.elim v q (.inl i)) (old c f) j = f j := by
        intro j hj
        by_cases hja : j < a
        · simp [join, mg, v, old, hja]
        · simp [join, old, hja, Bc j (hj.resolve_left hja)]
      rintro i j ⟨hi, hj, ij⟩
      rw [e i hi, e j hj]
      exact ⟨hf ij, fun l hl => m.1.2 _ _ _ (by omega) (by omega) hl⟩
  have high := (Pg.transfer h (by decide) (by decide) st h0 rb hv).mp low
  have ne : (Finset.univ.filter fun i : ι => i < b).Nonempty := ⟨a, by simpa using ab⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
  obtain ⟨w, w1, w2, w3, -⟩ := high (fun _ => f d) fun _ => hf (by simpa using hd)
  let G : ι → O := fun i => if K i then w i else f i
  have GK : ∀ i, K i → G i = w i := fun i h => if_pos h
  have GN : ∀ i, ¬ K i → G i = f i := fun i h => if_neg h
  have ba : ∀ j, K j → ¬ j < a := fun j hj h => ((ab.trans_le (L.le hj)).trans h).false
  have le : ∀ i, G i ≤ f i := fun i => by
    by_cases hi : K i
    · rw [GK i hi]; exact (w1 i).le.trans (hf.monotone (L.le hi))
    · exact (GN i hi).le
  have e : ∀ j, (j < a ∨ K j) → join a a (fun i => Sum.elim v (fun _ : Unit => f d) (.inl i)) w j = G j := by
    intro j hj
    by_cases hja : j < a
    · rw [GN j fun h => ba j h hja]; simp [join, mg, v, old, hja]
    · rw [GK j (hj.resolve_left hja)]; simp [join, hja]
  have bb : K b := Row3.refl le_rfl (by decide) b
  refine glue0 L m G (fun i j ij => ?_) le b (by rw [GK b bb]; exact w1 b)
  have both : (i < a ∨ K i) → K j → G i < G j ∧ ∀ l, 1 ≤ l → l ≤ 3 → P l i j → R l (G i) (G j) := fun hi hj => by
    have := w3 i j ⟨hi, .inr hj, ij⟩
    rw [e i hi, e j (.inr hj)] at this
    exact ⟨this.1, fun l l1 l3 hl => by
      have := this.2 ⟨l - 1, by omega⟩
      simp only [show l - 1 + 1 = l by omega] at this
      exact this hl⟩
  by_cases hj : K j
  · by_cases hib : i < b
    · by_cases hia : i < a
      · exact both (.inl hia) hj
      have hai := le_of_not_gt hia
      have ni : ¬ K i := fun h => (L.le h).not_gt hib
      have lt : f i < G j := by
        rw [GK j hj]
        exact (hf.monotone (hmax i (by simpa using hib))).trans_lt (w2 j hj)
      rw [GN i ni]
      refine ⟨lt, fun l l1 l3 hl => ?_⟩
      have l1' : l = 1 := by
        by_contra ne
        exact no i j hai hib hj (Row3.dn (by decide) (by omega) l3 hl)
      subst l1'
      exact rowOne_between h (by decide) lt.le (le j) (m.1.2 _ _ 1 le_rfl (by decide) hl)
    · exact both (.inr (L.bet (le_of_not_gt hib) ij.le hj)) hj
  · rw [GN j hj]
    refine ⟨(le i).trans_lt (hf ij), fun l l1 l3 hl => ?_⟩
    by_cases hi : K i
    · exact (hj (Row3.tr le_rfl (by decide) hi (Row3.dn le_rfl l1 l3 hl))).elim
    · rw [GN i hi]; exact m.1.2 _ _ _ l1 l3 hl

/-- **A minimal covering of a pattern of order 3 adds no relation.** -/
theorem min_exact (L : Laws P) (h : presents (· ≤ 3) false R) (m : Min P R f) {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3) {i j : ι} :
    R k (f i) (f j) ↔ P k i j := by
  refine ⟨fun r => ?_, m.1.2 i j k k1 k3⟩
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact one L h m r
  · exact two L h m r
  by_contra nt
  obtain ⟨b, -, nb, rb, first⟩ := least_new nt r
  have ab : i < b := lt_of_le_of_ne (m.1.1.le_iff_le.mp (presented_row_le h (by decide) rb)) fun e => nb (e ▸ Row3.refl (by decide) (by decide) i)
  have s : Spur P R f i b :=
    { laws := L, pres := h, cov := m.1, ab := ab, nab := nb, up := rb, first := first
      ab2 := two L h m (Row3.dn (by decide) (by decide) le_rfl rb) }
  exact s.absurd' m

end Low
end Setting

section Patterns
open Proofs.N27 RnGeneralCoreHierarchy

lemma row3_of_presents {R : Rows} (h : presents (· ≤ 3) false R) : Row3 R where
  refl k1 k3 x := RnHardWall.rows_refl_of_allowed h k1 k3 x
  tr _ k3 _ _ _ r s := presented_row_trans h k3 r s
  dn k1 kl l3 _ _ r := presented_row_down h (kl.trans l3) l3 kl r

theorem exists_min_below {ι : Type} [LinearOrder ι] [Finite ι] {P : Rel ι} {R : Rows} {g : ι → O} (hg : Cov P R g) :
    ∃ f, Min P R f ∧ ∀ i, f i ≤ g i := by
  obtain ⟨f, ⟨hf, fg⟩, hmin⟩ := (wellFounded_lt (α := ι → O)).has_min {f | Cov P R f ∧ ∀ i, f i ≤ g i} ⟨g, hg, fun _ => le_rfl⟩
  exact ⟨f, ⟨hf, fun e he ef => not_lt_iff_le_imp_ge.1 (hmin e ⟨he, fun i => (ef i).trans (fg i)⟩) ef⟩, fg⟩

variable {c : ℕ}

/-- The rows of a coded pattern. -/
def rows (c : ℕ) : Rel (Fin (size c)) := fun k i j => rel c k i j

lemma rows_dn (hc : pattern 3 c) {k l : ℕ} (k1 : 1 ≤ k) (kl : k ≤ l) (l3 : l ≤ 3) {x y : Fin (size c)} (h : rows c l x y) : rows c k x y := by
  induction l, kl using Nat.le_induction with
  | base => exact h
  | succ l kl ih => exact ih (by omega) ((hc.2 l (by omega) x x.isLt y y.isLt y y.isLt).2.1 h)

lemma row3_rows (hc : pattern 3 c) : Row3 (rows c) where
  refl {k} k1 k3 x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
    exact (hc.2 k (by omega) x x.isLt x x.isLt x x.isLt).1
  tr {k} k1 _ x y z := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
    exact (hc.2 k (by omega) x x.isLt y y.isLt z z.isLt).2.2.1
  dn k1 kl l3 _ _ h := rows_dn hc k1 kl l3 h

lemma laws_rows (hc : pattern 3 c) : Laws (rows c) where
  le {x y} h := by
    have := (hc.2 0 (by omega) x x.isLt y y.isLt y y.isLt).2.1 h
    simpa [rel] using this
  bet {x y z} h1 h2 h := by
    refine (hc.2 0 (by omega) x x.isLt y y.isLt z z.isLt).2.2.2 ?_ ?_ h
    · simpa [rel] using h1
    · simpa [rel] using h2
  resp {k} _ k3 x y z h1 h h2 := by
    refine (hc.2 k (by omega) x x.isLt y y.isLt z z.isLt).2.2.2 ?_ h2 h
    have xz := (hc.2 k (by omega) x x.isLt z z.isLt z z.isLt).2.1 h
    exact aux hc k (by omega) h1 xz h2
where
  /-- coherence in all rows below -/
  aux (hc : pattern 3 c) (k : ℕ) (k3 : k ≤ 3) {x y z : Fin (size c)} (h1 : x ≤ y) (h : rel c k x z) (h2 : rel c k y z) : rel c k x y := by
    induction k with
    | zero => simpa [rel] using h1
    | succ k ih =>
      have a := (hc.2 k (by omega) x x.isLt z z.isLt z z.isLt).2.1 h
      have b := (hc.2 k (by omega) y y.isLt z z.isLt z z.isLt).2.1 h2
      exact (hc.2 k (by omega) x x.isLt y y.isLt z z.isLt).2.2.2 (ih (by omega) a b) b h

/-- **Below every covering of a pattern of order 3 there is an exact one, and it is minimal.** -/
theorem exists_exact_below {R : Rows} (h : presents (· ≤ 3) false R) (hc : pattern 3 c) {g : Fin (size c) → O}
    (hg : covers R 3 c g) : ∃ f : Fin (size c) → O, StrictMono f ∧ (∀ k ≤ 3, ∀ i j, R k (f i) (f j) ↔ rel c k i j) ∧
      (∀ e, covers R 3 c e → (∀ i, e i ≤ f i) → e = f) ∧ ∀ i, f i ≤ g i := by
  have := row3_rows hc
  have := row3_of_presents h
  obtain ⟨f, m, le⟩ := exists_min_below (P := rows c) (R := R) ⟨hg.1, fun i j k _ k3 r => hg.2 k k3 i j r⟩
  refine ⟨f, m.1.1, fun k k3 i j => ?_, fun e he ef => ?_, le⟩
  · rcases Nat.eq_zero_or_pos k with rfl | k1
    · rw [h.1, m.1.1.le_iff_le]; simp [rel]
    · exact min_exact (laws_rows hc) h m k1 k3
  · exact funext fun i => le_antisymm (ef i) (m.2 e ⟨he.1, fun i j k _ k3 r => he.2 k k3 i j r⟩ ef i)

/-- **Every pattern of order 3 occurs exactly in pure R₃, below the supremum of the core.** -/
theorem pattern_occurs {R : Rows} (h : presents (· ≤ 3) false R) (hc : pattern 3 c) : ∃ f : Fin (size c) → O, StrictMono f ∧
    (∀ k ≤ 3, ∀ i j, R k (f i) (f j) ↔ rel c k i j) ∧ (∀ e, covers R 3 c e → (∀ i, e i ≤ f i) → e = f) ∧ ∀ i, f i < coreBoundN 3 := by
  obtain ⟨g, hg, top⟩ := (canonicalValue_spec hc).1
  have lt : ∀ i, g i < coreBoundN 3 := fun i => (top.2 ⟨i, rfl⟩).trans_lt (canonicalValue_lt_coreBoundN hc)
  have hg' : covers R 3 c g := ⟨hg.1, fun k k3 i j r =>
    ((all_row_coreAgreement_N h (by decide) (fun _ _ h => h) (g j) (lt j).le k k3 (g i)).2).2 (hg.2 k k3 i j r)⟩
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_exact_below h hc hg'
  exact ⟨f, h1, h2, h3, fun i => (h4 i).trans_lt (lt i)⟩

/-- The largest value of a minimal covering of a finite set of ordinals is passed by no `≤₁`; any order `n ≥ 1`. -/
theorem top_hardWall {R : Rows} {n : ℕ} (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {U : Finset O} {f : O → O}
    (m : Walls3CoverRepair.Minimal R n U f) {H : O} (hH : H ∈ U) (top : ∀ x ∈ U, x ≤ H) : RnSerialCalibration.HardWall R (f H) := by
  intro u uH y Hy uy
  have mono : ∀ x ∈ U, f x ≤ f H := fun x hx => (top x hx).eq_or_lt.elim (fun e => (congrArg f e).le) fun l => (m.1.1 x hx H hH l).le
  let V := U.image f
  let X := V.filter (· < u)
  let Y := V.filter (u ≤ ·)
  have XY : X ∪ Y = V := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (lt_or_ge v u).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have low' : ∀ v ∈ V, v < y := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact (mono x hx).trans_lt Hy
  obtain ⟨h, hh, fix, low⟩ := (Walls3LocalizedIsoReflection.rows1_iff_isoReflects hR hn (uH.trans Hy.le)).1 uy X Y
    (fun x hx => (Finset.mem_filter.1 hx).2) (fun v hv => ⟨(Finset.mem_filter.1 hv).2, low' v (Finset.mem_filter.1 hv).1⟩)
  rw [XY] at hh
  have hle : ∀ v ∈ V, h v ≤ v := fun v hv => by
    rcases lt_or_ge v u with l | l
    · exact (fix v (Finset.mem_filter.2 ⟨hv, l⟩)).le
    · exact (low v (Finset.mem_filter.2 ⟨hv, l⟩)).le.trans l
  have hH' := Finset.mem_image_of_mem f hH
  have := m.2 (h ∘ f) (Walls3OpusCoveringReflection.covering_comp m.1 hh.toCoveringN) (fun i hi => hle _ (Finset.mem_image_of_mem f hi)) H hH
  exact (low _ (Finset.mem_filter.2 ⟨hH', uH⟩)).not_ge (uH.trans this)

/-- **In pure R₃ the ordinals that nothing passes are the largest points of the isominimal sets.** -/
theorem hardWall_iff_top {R : Rows} (hR : presents (· ≤ 3) false R) {H : O} : RnSerialCalibration.HardWall R H ↔
    ∃ U : Finset O, H ∈ U ∧ (∀ x ∈ U, x ≤ H) ∧ Walls3CoverRepair.Minimal R 3 U id :=
  ⟨fun h => RoadWalls3Values.Exact.value_tight hR (by decide) ((RoadWalls3Values.hardWall_iff_three hR).1 h),
    fun ⟨_, hU, top, m⟩ => top_hardWall hR (by decide) m hU top⟩

end Patterns
end LogicUnity.CrossRepo.RoadWalls3Patterns

#print axioms LogicUnity.CrossRepo.RoadWalls3Patterns.min_exact
#print axioms LogicUnity.CrossRepo.RoadWalls3Patterns.exists_exact_below
#print axioms LogicUnity.CrossRepo.RoadWalls3Patterns.pattern_occurs
#print axioms LogicUnity.CrossRepo.RoadWalls3Patterns.hardWall_iff_top
