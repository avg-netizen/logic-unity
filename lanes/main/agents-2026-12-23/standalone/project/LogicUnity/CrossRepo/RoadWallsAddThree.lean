-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddThree; 588 of 659 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWallsAddTwo

/-! (Text of the whole file in the library; not everything it names is kept here.)

# In R₃ with addition a minimal covering adds no relation

`minimal_exact_add`: `U` finite and closed under summands, `f` a pointwise minimal additive covering of `U` in R₃⁺. Then `f`
adds no relation of the rows one to three. The proof is the one of `RoadWalls3CoverExact`, for the indecomposable points.

What addition changes: a point that moves occurs as a term of later points, so these move too, but only down, and a relation
of row one to a sum that moves down is kept (betweenness). The blocks above a bound point `y` have terms in `[b, y)`, which
have new places as well; so the clause of `Phi` on `y` speaks of all places `u` for `[b, y)`. It is used with the old places
of `[b, y)`: these are the highest ones.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddThree

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddTwo

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {R : Rows} {U : Finset O} {f : O → O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {tm : ι → List ι}

/-- The points moved with the bound point `y`. -/
def Blk (R : Rows) (η : ι → O) (K : ι → Prop) (y j : ι) : Prop := K j ∧ R 1 (η y) (η j)

def Bound (R : Rows) (η : ι → O) (a : ι) (K : ι → Prop) (y : ι) : Prop := K y ∧ R 3 (η a) (η y)

/-- The block of `y` finds places, over the places `u` of `[b, y)`. -/
def PhiB (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) (y : ι) : Stmt (ι ⊕ ι) := fun β v =>
  ∀ u : ι → O, (∀ j, u j < β) → Ab (fun i => i < y ∧ Ind (η i)) (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) u) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
      (jn y (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) u) w)

/-- The statement on the new places of `[a, b)`; two blocks, the first one universal. -/
def Phi (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  Gd R 3 η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)) ∧
  (∀ i, (a ≤ i ∧ i < b ∧ R 1 (η i) (η b)) → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → R 1 (v (.inr i)) (z ())) ∧
  (∀ i, (a ≤ i ∧ i < b ∧ R 2 (η i) (η b)) → ∀ q : Unit → O, (∀ j, q j < β) →
    ∃ z : Unit → O, (∀ j, z j < β) ∧ (q () < z () ∧ R 2 (v (.inr i)) (z ()))) ∧
  ∀ y, Bound R η a K y → PhiB R η tm a b K y β v

/-- The points of `K` have places over the new places; those in `link` are `≤₁` all later points. -/
def Psi (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K link : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (Gd R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → w j < z () → R 1 (w j) (z ()))

section Def

lemma sg_gd4 {n' : Type} (src tgt Z : ι → Prop) (a b c : ι) (e e' e'' e3 : ι → n') : Sg R 3 1 n' fun β v =>
    Gd R 3 η tm src tgt Z β (jn c (jn b (jn a (fun i => v (e i)) fun i => v (e' i)) fun i => v (e'' i)) fun i => v (e3 i)) := by
  have := sg_gd3 (R := R) (n := 3) (η := η) (tm := tm) src tgt Z b c (fun i => if i < a then e i else e' i) e'' e3
  simpa only [jn_eq] using this

lemma pg_phiB (a b : ι) (K : ι → Prop) (y : ι) : Pg R 3 2 (ι ⊕ ι) (PhiB R η tm a b K y) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Ab (fun i => i < y ∧ Ind (η i))
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
      (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w)) ?_).congr
    fun β v _ _ => Iff.rfl
  have h0 := (sg_ab (R := R) (n := 3) (fun i => i < y ∧ Ind (η i))
    fun i => if i < b then (Sum.inl (if i < a then Sum.inl i else Sum.inr i) : (ι ⊕ ι) ⊕ ι) else Sum.inr i).zero_not
  have h1 : Sg R 3 1 ((ι ⊕ ι) ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
      Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
        (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w) := by
    refine (Sg.ex (κ := ι) (F := fun β v => Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
      (jn y (jn b (jn a (fun i => v (.inl (.inl (.inl i)))) fun i => v (.inl (.inl (.inr i)))) fun i => v (.inl (.inr i)))
        fun i => v (.inr i))) ?_).congr fun β v _ _ => Iff.rfl
    exact sg_gd4 _ _ _ a b y (fun i => Sum.inl (Sum.inl (Sum.inl i))) (fun i => Sum.inl (Sum.inl (Sum.inr i)))
      (fun i => Sum.inl (Sum.inr i)) Sum.inr
  refine ((Sg.up h0).or h1).congr fun β v _ _ => ?_
  have e : (fun i => v (if i < b then (Sum.inl (if i < a then Sum.inl i else Sum.inr i) : (ι ⊕ ι) ⊕ ι) else Sum.inr i)) =
      jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i) := by
    funext i; unfold jn; split
    · split <;> rfl
    · rfl
  simp only [e]; tauto

lemma pg_phi (a b : ι) (K : ι → Prop) : Pg R 3 2 (ι ⊕ ι) (Phi R η tm a b K) := by
  refine Pg.and (Pg.of_sg (sg_gd2 _ _ _ a Sum.inl Sum.inr)) (Pg.and ?_ (Pg.and ?_ ?_))
  · exact (pg_link (by omega) (fun i => a ≤ i ∧ i < b ∧ R 1 (η i) (η b)) Sum.inr).up
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine (Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ z : Unit → O, (∀ j, z j < β) ∧ (v (Sum.inr ()) < z () ∧
      R 2 (v (Sum.inl (Sum.inr i))) (z ()))) ?_).congr fun β v _ _ => Iff.rfl
    exact Sg.ex_of_pg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧
      R 2 (v (Sum.inl (Sum.inl (Sum.inr i)))) (v (Sum.inr ()))) (Sg.zero_not ((Sg.lt _ _).and (Sg.row (by omega) _ _)))
  · exact Pg.all fun y => Pg.imp _ fun _ => pg_phiB a b K y

lemma sg_psi (a b : ι) (K link : ι → Prop) : Sg R 3 2 (ι ⊕ ι) (Psi R η tm a b K link) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr j) < z () → R 1 (v (.inr j)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  exact Sg.and (sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr).up
    (Sg.of_pg (pg_link (by omega) link Sum.inr))

/-- Without links one block is enough. -/
lemma sg_psi_one (a b : ι) (K link : ι → Prop) (hl : ∀ j, ¬ link j) : Sg R 3 1 (ι ⊕ ι) (Psi R η tm a b K link) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)))
    (sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr)).congr fun β v _ _ => ?_
  simp only [Psi, hl, false_imp_iff, implies_true, and_true]; rfl

/-- `Phi` implies `Psi`; three blocks. -/
def Sen (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K link : ι → Prop) : Stmt ι := fun β x =>
  ∀ w : ι → O, (∀ j, w j < β) → (Phi R η tm a b K β (Sum.elim x w) → Psi R η tm a b K link β (Sum.elim x w))

lemma pg_sen (a b : ι) (K link : ι → Prop) : Pg R 3 3 ι (Sen R η tm a b K link) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Phi R η tm a b K β v → Psi R η tm a b K link β v) ?_).congr fun β v _ _ => Iff.rfl
  exact (Sg.or (pg_phi (R := R) (η := η) (tm := tm) a b K) (sg_psi a b K link)).congr fun β v _ _ => by tauto

end Def

/-- `a ≤₂ b` in `U`, not `≤₃`, and `f a ≤₃ f b`; `b` is the first such point. -/
structure Spur (R : Rows) (U : Finset O) (f : O → O) (η : ι → O) (tm : ι → List ι) (a b : ι) : Prop extends Cx R 3 U f η tm where
  ab : a < b
  ha : Ind (η a)
  hb : Ind (η b)
  ab2 : R 2 (η a) (η b)
  nab : ¬ R 3 (η a) (η b)
  up : R 3 (f (η a)) (f (η b))
  first : ∀ i : ι, i < b → R 3 (f (η a)) (f (η i)) → R 3 (η a) (η i)

/-- `K` is an initial part of the points from `b` on that are above `b` for `≤₁`. -/
structure Init (R : Rows) (η : ι → O) (b : ι) (K : ι → Prop) : Prop where
  self : K b
  one : ∀ j, K j → R 1 (η b) (η j)
  down : ∀ i j : ι, b ≤ i → i ≤ j → K j → K i

lemma absorb_le {x x' y : O} (h : x ≤ x') (e : x' + y = y) : x + y = y :=
  le_antisymm ((add_le_add_left h y).trans_eq e) le_add_self

/-- Some places `g` are the old ones, the others are lower: relations from the old ones are kept. -/
lemma part_gd (s : Cx R 3 U f η tm) {src tgt Z : ι → Prop} {β : O} {g : ι → O} (h : Ab (fun i => Z i ∧ Ind (η i)) g)
    (tZ : ∀ x, tgt x → ∀ t ∈ tm x, Z t) (sZ : ∀ i, src i → Z i) (le : ∀ i, Z i → g i ≤ f (η i)) (es : ∀ i, src i → g i = f (η i))
    (et : ∀ x, tgt x → g x = f (η x)) (lt : ∀ x, tgt x → f (η x) < β) : Gd R 3 η tm src tgt Z β g := by
  refine ⟨h, fun x hx => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt ?_ (lt x hx)
    rw [← s.heq x]; exact hat_le_hat fun t ht => le t (tZ x hx t ht)
  · rintro i ⟨hi, pi, ix⟩ k r
    exact s.keep h ⟨sZ i hi, pi⟩ (tZ x hx) ix (fun t ht => le t (tZ x hx t ht)) (es i hi) (fun _ => et x hx) (by omega) (by omega) r

lemma gd_row {src tgt Z : ι → Prop} {β : O} {g : ι → O} (h : Gd R 3 η tm src tgt Z β g) {i x : ι} (hx : tgt x) (hi : src i)
    (pi : Ind (η i)) (ix : i < x) {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3) (r : R k (η i) (η x)) : R k (g i) (hat tm g x) := by
  have := (h.2 x hx).2 i ⟨hi, pi, ix⟩ ⟨k - 1, by omega⟩
  simp only [show k - 1 + 1 = k by omega] at this
  exact this r

/-- `x ≤₁ z` for all later `z` below a limit `L`. -/
lemma one_lim (s : Cx R 3 U f η tm) {x L : O} (xL : x < L) (hL : Order.IsSuccLimit L)
    (h : ∀ z < L, x < z → R 1 x z) : R 1 x L := by
  refine rowOne_right_at_limit s.pres (show 1 ≤ 3 by omega) xL (fun p hp => ⟨_, hL.succ_lt hp, Order.lt_succ p⟩) fun d id da => ?_
  rcases id.eq_or_lt with rfl | id
  · exact s.refl' _ le_rfl (by omega)
  · exact h d da id

variable {a b : ι}

namespace Spur

variable (s : Spur R U f η tm a b)

include s

local notation "φ" => fun i => f (η i)

lemma flt : f (η a) < f (η b) := s.mono s.ab

lemma alim : Order.IsSuccLimit (f (η a)) := s.lim (k := 3) (by omega) le_rfl s.up s.flt

lemma pos : 0 < f (η a) := s.alim.bot_lt

lemma blim : Order.IsSuccLimit (f (η b)) :=
  strict_higher_row_target_isLimit s.pres (by omega : 2 ≤ 3) (show 3 ≤ 3 by omega) s.flt s.up

/-- An edge from `[a, b)` to a point of `K`. -/
lemma edge {K : ι → Prop} (hK : Init R η b K) {i j : ι} (hai : a ≤ i) (hib : i < b) (hj : K j) {k : ℕ} (h1 : 1 ≤ k)
    (h3 : k ≤ 3) (h : R k (η i) (η j)) : R 1 (η i) (η b) ∧ R 2 (η a) (η i) ∧ (2 ≤ k → R 2 (η i) (η b)) ∧ (3 ≤ k → Bound R η a K j) := by
  have bj := hK.one j hj
  have hbj := s.le' (by omega) bj
  have r1 : R 1 (η i) (η b) := s.bet hib.le hbj (s.dn le_rfl h1 h3 h)
  have r2 : 2 ≤ k → R 2 (η i) (η b) := fun hk => s.resp le_rfl (by omega) hib.le (s.dn (by omega) hk h3 h) bj
  refine ⟨r1, s.resp le_rfl (by omega) hai s.ab2 r1, r2, fun k3 => ?_⟩
  have r3 : R 3 (η a) (η i) := s.first i hib (s.respO (by omega) (by omega) (s.mono' hai) s.up (s.cov (by omega) (by omega) (r2 (by omega))))
  exact ⟨hj, s.tr (by omega) r3 (s.dn (by omega) k3 h3 h)⟩

lemma hZ {K : ι → Prop} (hK : Init R η b K) (i j : ι) (h : i ≤ j) (hj : j < b ∨ K j) : i < b ∨ K i := by
  by_cases h' : i < b
  · exact .inl h'
  · exact .inr (hK.down i j (not_lt.1 h') h (hj.resolve_left ((not_lt.1 h').trans h).not_gt))

lemma bound_lt {K : ι → Prop} (hK : Init R η b K) {y : ι} (hy : Bound R η a K y) : b < y :=
  lt_of_le_of_ne (s.le' (by omega) (hK.one y hy.1)) fun e => s.nab (by rw [e]; exact hy.2)

lemma blkZ {K : ι → Prop} (hK : Init R η b K) {y : ι} (hy : Bound R η a K y) (i j : ι) (h : i ≤ j)
    (hj : j < y ∨ Blk R η K y j) : i < y ∨ Blk R η K y i := by
  by_cases h' : i < y
  · exact .inl h'
  · have hj := hj.resolve_left ((not_lt.1 h').trans h).not_gt
    exact .inr ⟨hK.down i j ((s.bound_lt hK hy).le.trans (not_lt.1 h')) h hj.1, s.bet (not_lt.1 h') h hj.2⟩

/-- **The filling.** If `Phi` holds for new places `p` of `[a, b)` below `f a`, all of `K` finds a place at or below the
old one; only the points that go with a bound point move. -/
lemma fill {K : ι → Prop} (hK : Init R η b K) {p : ι → O} (hp : ∀ i, p i < f (η a))
    (h : Phi R η tm a b K (f (η a)) (Sum.elim (old φ a) p)) :
    ∃ w : ι → O, (∀ j, K j → w j ≤ f (η j)) ∧ (∀ j, ¬ K j → w j = 0) ∧
      (∀ j, K j → (∀ y, Bound R η a K y → ¬ R 1 (η y) (η j)) → w j = f (η j)) ∧
      ∀ E, (∀ j, K j → f (η j) < E) →
        Gd R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) E (jn b (jn a (old φ a) p) w) := by
  obtain ⟨g0, g1, g2, g3⟩ := h
  simp only [Sum.elim_inl, Sum.elim_inr] at g0 g1 g2
  set p0 : ι → O := jn a (old φ a) p with hp0
  have p0lt : ∀ i, p0 i < f (η a) := fun i => by
    simp only [hp0, jn]; split
    · exact s.old_lt s.ha i
    · exact hp i
  have low : ∀ i, i < a → p0 i = f (η i) := fun i h => by simp [hp0, jn, old, h]
  have mid : ∀ i, ¬ i < a → p0 i = p i := fun i h => by simp [hp0, jn, h]
  have p0le : ∀ i, p0 i ≤ f (η i) := fun i => by
    by_cases h : i < a
    · exact (low i h).le
    · exact (p0lt i).le.trans (s.mono' (not_lt.1 h))
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' (by omega) (hK.one j hj)
  -- the copies below a bound point
  have copies : ∀ y, Bound R η a K y → ∃ w : ι → O, (∀ j, w j < f (η y)) ∧
      Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) (f (η y))
        (jn y (jn b p0 (old φ y)) w) := by
    intro y hy
    have by' := s.bound_lt hK hy
    have ay := s.ab.trans by'
    have ay2 : R 2 (f (η a)) (f (η y)) := s.cov (by omega) (by omega) (s.dn (by omega) (by omega) le_rfl hy.2)
    have iy : Ind (η y) := s.trg (by omega) le_rfl hy.2 (s.F.inc ay)
    have vlt : ∀ i, (Sum.elim (old φ a) p : ι ⊕ ι → O) i < f (η a) := by
      rintro (i | i); exacts [s.old_lt s.ha i, hp i]
    have h' := (Pg.transfer s.pres (by omega) (by omega) (pg_phiB (R := R) (η := η) (tm := tm) a b K y) s.pos ay2 vlt).1 (g3 y hy)
    refine h' (old φ y) (s.old_lt iy) ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    rintro i ⟨iy', pi⟩
    by_cases ib : i < b
    · have e : jn b (jn a (old φ a) p) (old φ y) i = p0 i := by simp [jn, ib, hp0]
      rw [e]
      refine ⟨(g0.1 i ⟨ib, pi⟩).1, fun j ⟨jy, pj⟩ ij => ?_⟩
      by_cases jb : j < b
      · rw [show jn b (jn a (old φ a) p) (old φ y) j = p0 j by simp [jn, jb, hp0]]
        exact (g0.1 i ⟨ib, pi⟩).2 j ⟨jb, pj⟩ ij
      · rw [show jn b (jn a (old φ a) p) (old φ y) j = f (η j) by simp [jn, old, jb, jy]]
        exact (s.ind pj).absorb ((p0le i).trans_lt (s.mono ij))
    · rw [show jn b (jn a (old φ a) p) (old φ y) i = f (η i) by simp [jn, old, ib, iy']]
      refine ⟨pos_iff_ne_zero.2 (s.ind pi).1, fun j ⟨jy, pj⟩ ij => ?_⟩
      have jb : ¬ j < b := ((not_lt.1 ib).trans ij.le).not_gt
      rw [show jn b (jn a (old φ a) p) (old φ y) j = f (η j) by simp [jn, old, jb, jy]]
      exact (s.ind pj).absorb (s.mono ij)
  choose! W W1 W2 using copies
  let Gy : ι → ι → O := fun y => jn y (jn b p0 (old φ y)) (W y)
  have Gy1 : ∀ y, b < y → ∀ i, i < b → Gy y i = p0 i := fun y h i hi => by simp [Gy, jn, hi, hi.trans h]
  have Gy2 : ∀ y i, ¬ i < b → i < y → Gy y i = f (η i) := fun y i h h' => by simp [Gy, jn, old, h, h']
  have Gy3 : ∀ y i, ¬ i < y → Gy y i = W y i := fun y i h => by simp [Gy, jn, h]
  -- the least bound point below j for the first row
  let mv : ι → Prop := fun j => ∃ y, Bound R η a K y ∧ R 1 (η y) (η j)
  have root : ∀ j, mv j → ∃ y, (Bound R η a K y ∧ R 1 (η y) (η j)) ∧ ∀ y', Bound R η a K y' → R 1 (η y') (η j) → y ≤ y' := by
    intro j hj
    obtain ⟨y, h1, h2⟩ := exmin (p := fun y => Bound R η a K y ∧ R 1 (η y) (η j)) hj
    exact ⟨y, h1, fun y' h3 h4 => not_lt.1 fun h => h2 y' h ⟨h3, h4⟩⟩
  choose! r r12 r3 using root
  have r1 : ∀ j, mv j → Bound R η a K (r j) := fun j h => (r12 j h).1
  have r2 : ∀ j, mv j → R 1 (η (r j)) (η j) := fun j h => (r12 j h).2
  have rle : ∀ j, mv j → r j ≤ j := fun j h => s.le' (by omega) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => s.bound_lt hK (r1 j h)
  have same : ∀ i j, mv i → r i ≤ j → j ≤ i → mv j ∧ r j = r i := by
    intro i j hi h1 h2
    have h3 : R 1 (η (r i)) (η j) := s.bet h1 h2 (r2 i hi)
    have hj : mv j := ⟨_, r1 i hi, h3⟩
    have l := r3 j hj _ (r1 i hi) h3
    exact ⟨hj, le_antisymm l (r3 i hi _ (r1 j hj) (s.tr (by omega) (s.bet l h1 (r2 j hj)) (r2 i hi)))⟩
  let w : ι → O := fun j => if K j then if mv j then W (r j) j else f (η j) else 0
  have wmv : ∀ j, K j → mv j → w j = Gy (r j) j := fun j h h' => by
    rw [Gy3 _ _ (rle j h').not_gt]; simp only [w, h, h', if_true]
  have wst : ∀ j, K j → ¬ mv j → w j = f (η j) := fun j h h' => by simp only [w, h, h', if_true, if_false]
  have wle : ∀ j, K j → w j ≤ f (η j) := fun j h => by
    by_cases h' : mv j
    · rw [wmv j h h', Gy3 _ _ (rle j h').not_gt]
      exact (W1 _ (r1 j h') j).le.trans (s.mono' (rle j h'))
    · exact (wst j h h').le
  refine ⟨w, wle, fun j h => by simp only [w, h, if_false], fun j hj h => wst j hj fun ⟨y, h1, h2⟩ => h y h1 h2, fun E hE => ?_⟩
  set G : ι → O := jn b p0 w with hG
  have G1 : ∀ i, i < b → G i = p0 i := fun i h => by simp [hG, jn, h]
  have G2 : ∀ i, K i → G i = w i := fun i h => by simp [hG, jn, (bge i h).not_gt]
  have Gle : ∀ i, (i < b ∨ K i) → G i ≤ f (η i) := fun i h => by
    rcases h with h | h
    · rw [G1 i h]; exact p0le i
    · rw [G2 i h]; exact wle i h
  have Gmv : ∀ j, K j → mv j → G j = Gy (r j) j := fun j h h' => (G2 j h).trans (wmv j h h')
  have Gst : ∀ j, K j → ¬ mv j → G j = f (η j) := fun j h h' => (G2 j h).trans (wst j h h')
  have GGy : ∀ y, b < y → ∀ i, i < y → (i < b ∨ K i) → G i ≤ Gy y i := fun y by' i iy hi => by
    by_cases ib : i < b
    · rw [G1 i ib, Gy1 y by' i ib]
    · rw [Gy2 y i ib iy]; exact Gle i hi
  have zdn := s.hZ hK
  have hab : Ab (fun i => (i < b ∨ K i) ∧ Ind (η i)) G := by
    rintro i ⟨zi, pi⟩
    have ipos : 0 < G i := by
      by_cases ib : i < b
      · rw [G1 i ib]; exact (g0.1 i ⟨ib, pi⟩).1
      have ki := zi.resolve_left ib
      by_cases mi : mv i
      · rw [Gmv i ki mi]; exact ((W2 _ (r1 i mi)).1 i ⟨.inr ⟨ki, r2 i mi⟩, pi⟩).1
      · rw [Gst i ki mi]; exact pos_iff_ne_zero.2 (s.ind pi).1
    refine ⟨ipos, ?_⟩
    rintro j ⟨zj, pj⟩ ij
    by_cases jb : j < b
    · rw [G1 i (ij.trans jb), G1 j jb]; exact (g0.1 i ⟨ij.trans jb, pi⟩).2 j ⟨jb, pj⟩ ij
    have kj := zj.resolve_left jb
    by_cases mj : mv j
    · by_cases ir : i < r j
      · rw [Gmv j kj mj]
        exact absorb_le (GGy _ (blt j mj) i ir zi) (((W2 _ (r1 j mj)).1 i ⟨.inl ir, pi⟩).2 j ⟨.inr ⟨kj, r2 j mj⟩, pj⟩ ij)
      · obtain ⟨mi, e⟩ := same j i mj (not_lt.1 ir) ij.le
        have ki := zi.resolve_left ((blt j mj).le.trans (not_lt.1 ir)).not_gt
        rw [Gmv j kj mj, Gmv i ki mi, e]
        exact ((W2 _ (r1 j mj)).1 i ⟨.inr ⟨ki, e ▸ r2 i mi⟩, pi⟩).2 j ⟨.inr ⟨kj, r2 j mj⟩, pj⟩ ij
    · rw [Gst j kj mj]; exact (s.ind pj).absorb ((Gle i zi).trans_lt (s.mono ij))
  have tK : ∀ x, K x → ∀ t ∈ tm x, t < b ∨ K t := fun x hx t ht => zdn t x (s.F.tm_le ht) (.inr hx)
  have hle : ∀ x, K x → hat tm G x ≤ f (η x) := fun x hx => by
    rw [← s.heq x]; exact hat_le_hat fun t ht => Gle t (tK x hx t ht)
  refine ⟨hab, fun x hx => ⟨(hle x hx).trans_lt (hE x hx), ?_⟩⟩
  rintro i ⟨zi, pi, ix⟩ k rk
  have glt := s.hat_lt hab (i := i) (x := x) ⟨zi, pi⟩ (tK x hx) ix
  have rk1 : R 1 (η i) (η x) := s.dn le_rfl (by omega) (by omega) rk
  have aj1 : R 1 (η a) (η x) := s.tr (by omega) (s.dn le_rfl (by omega) (by omega) s.ab2) (hK.one x hx)
  have fa1 : R 1 (f (η a)) (f (η x)) := s.cov le_rfl (by omega) aj1
  -- the new place of a point of `[a, b)` is `≤₁ f a`
  have p1 : ¬ i < a → i < b → R 1 (η i) (η b) → R 1 (G i) (f (η a)) := fun ia ib h => by
    rw [G1 i ib, mid i ia]
    exact one_lim s.toCx (hp i) s.alim fun z hz iz => g1 i ⟨not_lt.1 ia, ib, h⟩ (fun _ => z) (fun _ => hz) iz
  by_cases k0 : k.val = 0
  · rw [k0] at rk ⊢
    by_cases ib : i < b
    · refine s.betO glt.le (hle x hx) ?_
      by_cases ia : i < a
      · rw [G1 i ib, low i ia]; exact s.cov le_rfl (by omega) rk
      · exact s.tr (by omega) (p1 ia ib (s.edge hK (not_lt.1 ia) ib hx le_rfl (by omega) rk).1) fa1
    have ki := zi.resolve_left ib
    by_cases mi : mv i
    · -- `i` goes with a bound point, and `x` belongs to its block
      have xb : Blk R η K (r i) x := ⟨hx, s.tr (by omega) (r2 i mi) rk1⟩
      have h1 := gd_row (W2 _ (r1 i mi)) (x := x) xb (.inr ⟨ki, r2 i mi⟩) pi ix le_rfl (by omega) rk
      rw [Gmv i ki mi]; rw [Gmv i ki mi] at glt
      refine s.betO glt.le (hat_le_hat fun t ht => ?_) h1
      have zt := tK x hx t ht
      by_cases tr' : t < r i
      · exact GGy _ (blt i mi) t tr' zt
      · have kt := zt.resolve_left ((blt i mi).le.trans (not_lt.1 tr')).not_gt
        have h3 : R 1 (η (r i)) (η t) := s.bet (not_lt.1 tr') (s.F.tm_le ht) xb.2
        have mt : mv t := ⟨_, r1 i mi, h3⟩
        have l := r3 t mt _ (r1 i mi) h3
        have e : r t = r i := le_antisymm l (r3 i mi _ (r1 t mt)
          (s.tr (by omega) (s.bet l (not_lt.1 tr') (r2 t mt)) (r2 i mi)))
        rw [Gmv t kt mt, e]
    · refine s.betO glt.le (hle x hx) ?_
      rw [Gst i ki mi]; exact s.cov le_rfl (by omega) rk
  have px : Ind (η x) := s.trg (k := k.val + 1) (by omega) (by omega) rk (s.F.inc ix)
  have rk2 : R 2 (η i) (η x) := s.dn (by omega) (by omega) (by omega) rk
  rw [s.F.hat_ind px]
  by_cases mx : mv x
  · rw [Gmv x hx mx]
    have xb : Blk R η K (r x) x := ⟨hx, r2 x mx⟩
    by_cases ib : i < b
    · have := gd_row (W2 _ (r1 x mx)) (x := x) xb (.inl ib) pi ix (by omega) (by omega) rk
      rw [s.F.hat_ind px] at this
      rw [G1 i ib, ← Gy1 _ (blt x mx) i ib]; exact this
    have ki := zi.resolve_left ib
    by_cases ir : i < r x
    · have i2 : R 2 (η i) (η (r x)) := s.resp le_rfl (by omega) ir.le (s.dn (by omega) le_rfl (by omega) rk2) (r2 x mx)
      have i3 : R 3 (η a) (η i) := s.resp (by omega) (by omega) (s.ab.le.trans (not_lt.1 ib)) (r1 x mx).2 i2
      exact ((r3 x mx i ⟨ki, i3⟩ rk1).not_gt ir).elim
    · obtain ⟨mi, e⟩ := same x i mx (not_lt.1 ir) ix.le
      have := gd_row (W2 _ (r1 x mx)) (x := x) xb (.inr ⟨ki, e ▸ r2 i mi⟩) pi ix (by omega) (by omega) rk
      rw [s.F.hat_ind px] at this
      rw [Gmv i ki mi, e]; exact this
  · rw [Gst x hx mx]
    by_cases ib : i < b
    · by_cases ia : i < a
      · rw [G1 i ib, low i ia]; exact s.cov (by omega) (by omega) rk
      obtain ⟨e1, e2, e3, e4⟩ := s.edge hK (not_lt.1 ia) ib hx (by omega : 1 ≤ k.val + 1) (by omega) rk
      have k2 : k.val = 1 := by
        by_contra h
        exact mx ⟨x, e4 (by omega), s.refl' _ le_rfl (by omega)⟩
      rw [k2] at rk ⊢
      refine s.tr (by omega) (y := f (η a)) ?_ (s.cov (by omega) (by omega) (s.tr (by omega) e2 rk))
      rw [G1 i ib, mid i ia]
      refine rowTwo_of_cofinal s.pres (show 2 ≤ 3 by omega) (hp i) fun y hy => ?_
      obtain ⟨z, h1, h2, h3⟩ := g2 i ⟨not_lt.1 ia, ib, e3 (by omega)⟩ (fun _ => y) fun _ => hy
      exact ⟨z (), h2, h1 (), h3⟩
    · have ki := zi.resolve_left ib
      have mi : ¬ mv i := fun ⟨y, h1, h2⟩ => mx ⟨y, h1, s.tr (by omega) h2 rk1⟩
      rw [Gst i ki mi]; exact s.cov (by omega) (by omega) rk

/-- `Phi` holds for the old places in the ordinals below `f b`. -/
lemma phi_up {K : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound R η a K y → K j → R 1 (η y) (η j) → j < t) :
    Phi R η tm a b K (f (η b)) (Sum.elim (old φ a) (old φ b)) := by
  have bpos : 0 < f (η b) := s.pos.trans s.flt
  have ej : ∀ i, i < b → jn a (old φ a) (old φ b) i = f (η i) := fun i h => by
    by_cases h' : i < a <;> simp [jn, old, h, h']
  have eb : ∀ i, i < b → old φ b i = f (η i) := fun i h => by simp [old, h]
  have olt := s.old_lt s.hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine s.self_gd (fun x hx => s.mono hx) fun i hi => ej i ?_
    rcases hi with h | h | ⟨x, hx, h⟩
    · exact h
    · exact h
    · exact (s.F.tm_le h).trans_lt hx
  · rintro i ⟨-, hi, h1⟩ z hz hiz
    simp only [Sum.elim_inr, eb i hi] at hiz ⊢
    exact s.betO hiz.le (hz ()).le (s.cov le_rfl (by omega) h1)
  · rintro i ⟨-, hi, h2⟩ q hq
    obtain ⟨z, h1, h3, h4⟩ := R3FirstLaws.third_target_rowOne_cofinal s.pres (show 1 ≤ 3 by omega) (show 2 ≤ 3 by omega)
      (show 3 ≤ 3 by omega) s.flt s.up (max (q ()) (f (η i))) (max_lt (hq ()) (s.mono hi))
    refine ⟨fun _ => z, fun _ => h3, (le_max_left _ _).trans_lt h1, ?_⟩
    simp only [Sum.elim_inr, eb i hi]
    exact s.respO le_rfl (by omega) ((le_max_right _ _).trans h1.le) (s.cov (by omega) (by omega) h2) h4
  · intro y hy u hu hab
    simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
    have by' := s.bound_lt hK hy
    have ble : f (η b) ≤ f (η t) := s.mono' (s.le' (by omega) bt)
    have st : Sg R 3 1 ((ι ⊕ ι) ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
          (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w) := by
      refine (Sg.ex (κ := ι) (F := fun β v => Gd R 3 η tm (fun i => i < b ∨ Blk R η K y i) (Blk R η K y) (fun i => i < y ∨ Blk R η K y i) β
        (jn y (jn b (jn a (fun i => v (.inl (.inl (.inl i)))) fun i => v (.inl (.inl (.inr i)))) fun i => v (.inl (.inr i)))
          fun i => v (.inr i))) ?_).congr fun β v _ _ => Iff.rfl
      exact sg_gd4 _ _ _ a b y (fun i => Sum.inl (Sum.inl (Sum.inl i))) (fun i => Sum.inl (Sum.inl (Sum.inr i)))
        (fun i => Sum.inl (Sum.inr i)) Sum.inr
    refine (Sg.transfer s.pres le_rfl (by omega) st bpos (s.cov le_rfl (by omega) bt)
      (v := Sum.elim (Sum.elim (old φ a) (old φ b)) u) (by
        rintro ((i | i) | i)
        exacts [s.old_lt' bpos (fun j hj => s.mono (hj.trans s.ab)) i, olt i, hu i])).2 ?_
    refine ⟨old φ t, s.old_lt' (bpos.trans_le ble) fun i hi => s.mono hi, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    set g : ι → O := jn y (jn b (jn a (old φ a) (old φ b)) u) (old φ t) with hg
    have bt' : ∀ j, Blk R η K y j → j < t := fun j hj => cut y j hy hj.1 hj.2
    have yle : ∀ j, Blk R η K y j → y ≤ j := fun j hj => s.le' (by omega) hj.2
    have e1 : ∀ i, i < b → g i = f (η i) := fun i h => by
      have : g i = jn a (old φ a) (old φ b) i := by simp [hg, jn, h, h.trans by']
      rw [this, ej i h]
    have e2 : ∀ i, ¬ i < b → i < y → g i = u i := fun i h h' => by simp [hg, jn, h, h']
    have e3 : ∀ i, Blk R η K y i → g i = f (η i) := fun i h => by simp [hg, jn, old, (yle i h).not_gt, bt' i h]
    have ely : ∀ i, i < y → g i = jn b (jn a (old φ a) (old φ b)) u i := fun i h => by simp [hg, jn, h]
    have gle : ∀ i, (i < y ∨ Blk R η K y i) → g i ≤ f (η i) := fun i h => by
      rcases h with h | h
      · by_cases h' : i < b
        · exact (e1 i h').le
        · rw [e2 i h' h]; exact (hu i).le.trans (s.mono' (not_lt.1 h'))
      · exact (e3 i h).le
    refine part_gd s.toCx ?_ (fun x hx t ht => s.blkZ hK hy t x (s.F.tm_le ht) (.inr hx)) (fun i hi => hi.imp_left fun h => h.trans by')
      gle (fun i hi => hi.elim (e1 i) (e3 i)) e3 fun x hx => s.mono (bt' x hx)
    rintro i ⟨zi, pi⟩
    by_cases iy : i < y
    · refine ⟨by rw [ely i iy]; exact (hab i ⟨iy, pi⟩).1, fun x ⟨zx, px⟩ ix => ?_⟩
      by_cases xy : x < y
      · rw [ely i iy, ely x xy]; exact (hab i ⟨iy, pi⟩).2 x ⟨xy, px⟩ ix
      · rw [e3 x (zx.resolve_left xy)]; exact (s.ind px).absorb ((gle i zi).trans_lt (s.mono ix))
    · rw [e3 i (zi.resolve_left iy)]
      refine ⟨pos_iff_ne_zero.2 (s.ind pi).1, fun x ⟨zx, px⟩ ix => ?_⟩
      rw [e3 x (zx.resolve_left ((not_lt.1 iy).trans ix.le).not_gt)]; exact (s.ind px).absorb (s.mono ix)

/-- **Moving `K` down.** Above `f a` there is a world `E` that contains the points of `K`. -/
lemma move_down {K link : ι → Prop} (hK : Init R η b K) {t : ι} (bt : R 1 (η b) (η t))
    (cut : ∀ y j, Bound R η a K y → K j → R 1 (η y) (η j) → j < t) {E : O} (hE : ∀ j, K j → f (η j) < E)
    (hl : ∀ j, link j → K j ∧ (∀ y, Bound R η a K y → ¬ R 1 (η y) (η j)) ∧ R 1 (f (η j)) E)
    (row : R 2 (f (η a)) E ∨ (∀ j, ¬ link j) ∧ R 1 (f (η a)) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ k, 1 ≤ k → k ≤ 3 → R k (η i) (η j) → k = 1 ∧ link i ∧ R 1 (η b) (η j)) : False := by
  have E0 : 0 < E := (zero_le).trans_lt (hE b hK.self)
  have low : Sen R η tm a b K link (f (η a)) (old φ a) := by
    intro p hp hphi
    obtain ⟨w, h1, h0, h2, h3⟩ := s.fill hK hp hphi
    have big : Psi R η tm a b K link E (Sum.elim (old φ a) p) := by
      refine ⟨w, fun j => ?_, h3 E hE, fun j hj z hz hjz => ?_⟩
      · by_cases h : K j
        · exact (h1 j h).trans_lt (hE j h)
        · rw [h0 j h]; exact E0
      · obtain ⟨kj, nb, r⟩ := hl j hj
        rw [h2 j kj nb] at hjz ⊢
        exact s.betO hjz.le (hz ()).le r
    have vlt : ∀ i, (Sum.elim (old φ a) p : ι ⊕ ι → O) i < f (η a) := by
      rintro (i | i); exacts [s.old_lt s.ha i, hp i]
    rcases row with r | ⟨nl, r⟩
    · exact (Sg.transfer s.pres (by omega) (by omega) (sg_psi (R := R) (η := η) (tm := tm) a b K link) s.pos r vlt).2 big
    · exact (Sg.transfer s.pres le_rfl (by omega) (sg_psi_one (R := R) (η := η) (tm := tm) a b K link nl) s.pos r vlt).2 big
  have high := (Pg.transfer s.pres (by omega) (by omega) (pg_sen (R := R) (η := η) (tm := tm) a b K link) s.pos s.up (s.old_lt s.ha)).1 low
  obtain ⟨w, w1, w3, w4⟩ := high (old φ b) (s.old_lt s.hb) (s.phi_up hK bt cut)
  simp only [Sum.elim_inl, Sum.elim_inr] at w3
  set G : ι → O := jn b (jn a (old φ a) (old φ b)) w with hG
  have G1 : ∀ i, i < b → G i = f (η i) := fun i h => by
    have : G i = jn a (old φ a) (old φ b) i := by simp [hG, jn, h]
    rw [this]; by_cases h' : i < a <;> simp [jn, old, h, h']
  have G2 : ∀ i, ¬ i < b → G i = w i := fun i h => by simp [hG, jn, h]
  refine s.lower (s.hZ hK) w3.1 (fun i _ _ => ?_) (c := b) (.inr hK.self) s.hb (by rw [G2 b (lt_irrefl b)]; exact w1 b) ?_ ?_
  · by_cases h : i < b
    · exact (G1 i h).le
    · rw [G2 i h]; exact (w1 i).le.trans (s.mono' (not_lt.1 h))
  · intro i x zx hi ix k k1 k3 r _
    by_cases xb : x < b
    · have : hat tm G x = f (η x) := by
        rw [← s.heq x]; unfold hat; congr 1
        exact List.map_congr_left fun t ht => G1 t ((s.F.tm_le ht).trans_lt xb)
      rw [this, G1 i (ix.trans xb)]; exact s.cov k1 k3 r
    · exact gd_row w3 (zx.resolve_left xb) (s.hZ hK i x ix.le zx) hi ix k1 k3 r
  · intro i x zi zx _ ix l k k1 k3 r
    have ib : ¬ i < b := fun h => by rw [G1 i h] at l; exact l.false
    obtain ⟨rfl, li, r1⟩ := out i x (zi.resolve_left ib) (fun h => zx (.inr h)) ix k k1 k3 r
    refine ⟨rfl, s.tr (by omega) (y := f (η b)) ?_ (s.cov le_rfl (by omega) r1)⟩
    rw [G2 i ib]
    exact one_lim s.toCx (w1 i) s.blim fun z hz iz => w4 i li (fun _ => z) (fun _ => hz) iz

/-- **There are no spurious row-three edges.** -/
theorem absurd' : False := by
  obtain ⟨t, bt, tmax⟩ : ∃ t : ι, R 1 (η b) (η t) ∧ ∀ i : ι, R 1 (η b) (η i) → i ≤ t := by
    have ne : (Finset.univ.filter fun i : ι => R 1 (η b) (η i)).Nonempty := ⟨b, by simpa using s.refl' _ le_rfl (by omega)⟩
    obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
    exact ⟨t, by simpa using ht, fun i hi => htm i (by simpa using hi)⟩
  by_cases hc : ∃ y : ι, R 1 (η b) (η y) ∧ R 3 (η a) (η y) ∧ R 1 (η y) (η t)
  · -- a bound point that reaches the last point of the component of `b`
    obtain ⟨c, ⟨bc, ac3, ct⟩, cmin'⟩ := exmin hc
    have cmin : ∀ y : ι, R 1 (η b) (η y) → R 3 (η a) (η y) → R 1 (η y) (η t) → c ≤ y := fun y h1 h2 h3 =>
      not_lt.1 fun h => cmin' y h ⟨h1, h2, h3⟩
    have hbc : b < c := lt_of_le_of_ne (s.le' (by omega) bc) fun e => s.nab (by rw [e]; exact ac3)
    refine s.move_down (K := fun j => R 1 (η b) (η j) ∧ j < c) (link := fun j => (R 1 (η b) (η j) ∧ j < c) ∧ R 1 (η j) (η c))
      ⟨⟨s.refl' _ le_rfl (by omega), hbc⟩, fun j hj => hj.1, fun i j h1 h2 hj => ⟨s.bet h1 h2 hj.1, h2.trans_lt hj.2⟩⟩
      bc (fun y j _ hj _ => hj.2) (E := f (η c)) (fun j hj => s.mono hj.2) ?_
      (.inl (s.cov (by omega) (by omega) (s.dn (by omega) (by omega) (by omega) ac3))) ?_
    · rintro j ⟨hj, jc⟩
      refine ⟨hj, fun y hy yj => ?_, s.cov le_rfl (by omega) jc⟩
      exact (cmin y hy.1.1 hy.2 (s.tr (by omega) (s.tr (by omega) yj jc) ct)).not_gt hy.1.2
    · intro i j hi hj ij k k1 k3 r
      have ij1 := s.dn le_rfl k1 k3 r
      have bj1 := s.tr (by omega) hi.1 ij1
      have cj : c ≤ j := le_of_not_gt fun h => hj ⟨bj1, h⟩
      have cj1 : R 1 (η c) (η j) := s.bet cj (tmax j bj1) ct
      have ic1 : R 1 (η i) (η c) := s.bet hi.2.le cj ij1
      refine ⟨?_, ⟨hi, ic1⟩, bj1⟩
      by_contra hne
      have i2 : R 2 (η i) (η c) := s.resp le_rfl (by omega) hi.2.le (s.dn (by omega) (by omega) k3 r) cj1
      have i3 : R 3 (η a) (η i) := s.resp (by omega) (by omega) (s.ab.le.trans (s.le' (by omega) hi.1)) ac3 i2
      exact (cmin i hi.1 i3 (s.tr (by omega) ic1 ct)).not_gt hi.2
  · have hK : Init R η b fun j : ι => R 1 (η b) (η j) :=
      ⟨s.refl' _ le_rfl (by omega), fun j hj => hj, fun i j h1 h2 hj => s.bet h1 h2 hj⟩
    have cut : ∀ y j : ι, Bound R η a (fun j : ι => R 1 (η b) (η j)) y → R 1 (η b) (η j) → R 1 (η y) (η j) → j < t := by
      intro y j hy hj yj
      refine lt_of_le_of_ne (tmax j hj) ?_
      rintro rfl
      exact hc ⟨y, hy.1, hy.2, yj⟩
    by_cases he : ∃ e, f (η t) < e ∧ R 1 (f (η a)) e
    · -- `f a` reaches beyond the component of `b`
      obtain ⟨e, te, ae⟩ := he
      refine s.move_down hK (link := fun _ => False) bt cut (E := e)
        (fun j hj => (s.mono' (tmax j hj)).trans_lt te) (fun _ h => h.elim) (.inr ⟨fun _ h => h, ae⟩) ?_
      intro i j hi hj _ k k1 k3 r
      exact (hj (s.tr (by omega) hi (s.dn le_rfl k1 k3 r))).elim
    · -- `[a, b)` moves below `f a`
      obtain ⟨p, hp, hphi⟩ := (Sg.transfer s.pres (by omega) (by omega)
        (Sg.ex_of_pg (κ := ι) (pg_phi (R := R) (η := η) (tm := tm) a b fun j : ι => R 1 (η b) (η j))) s.pos s.up (s.old_lt s.ha)).2
        ⟨old φ b, s.old_lt s.hb, s.phi_up hK bt cut⟩
      obtain ⟨w, w1, -, -, w3⟩ := s.fill hK hp hphi
      obtain ⟨E, hE⟩ : ∃ E, ∀ j, R 1 (η b) (η j) → f (η j) < E :=
        ⟨f (η t) + 1, fun j hj => Order.lt_add_one_iff.2 (s.mono' (tmax j hj))⟩
      have g := w3 E hE
      have g0 := hphi.1
      simp only [Sum.elim_inl, Sum.elim_inr] at g0
      set p0 : ι → O := jn a (old φ a) p with hp0
      have low : ∀ i, i < a → p0 i = f (η i) := fun i h => by simp [hp0, jn, old, h]
      have mid : ∀ i, ¬ i < a → p0 i = p i := fun i h => by simp [hp0, jn, h]
      set G : ι → O := jn b p0 w with hG
      have G1 : ∀ i, i < b → G i = p0 i := fun i h => by simp [hG, jn, h]
      have G2 : ∀ i, ¬ i < b → G i = w i := fun i h => by simp [hG, jn, h]
      refine s.lower (s.hZ hK) g.1 (fun i zi _ => ?_) (c := a) (.inl s.ab) s.ha
        (by rw [G1 a s.ab, mid a (lt_irrefl a)]; exact hp a) ?_ ?_
      · by_cases h : i < b
        · rw [G1 i h]
          by_cases h' : i < a
          · exact (low i h').le
          · rw [mid i h']; exact (hp i).le.trans (s.mono' (not_lt.1 h'))
        · rw [G2 i h]; exact w1 i (zi.resolve_left h)
      · intro i x zx hi ix k k1 k3 r _
        by_cases xb : x < b
        · have : hat tm G x = hat tm p0 x := by
            unfold hat; congr 1
            exact List.map_congr_left fun t ht => G1 t ((s.F.tm_le ht).trans_lt xb)
          rw [this, G1 i (ix.trans xb)]; exact gd_row g0 (x := x) xb (ix.trans xb) hi ix k1 k3 r
        · exact gd_row g (zx.resolve_left xb) (s.hZ hK i x ix.le zx) hi ix k1 k3 r
      · intro i x zi zx _ ix l k k1 k3 r
        have r1 := s.dn le_rfl k1 k3 r
        have bx : b ≤ x := not_lt.1 fun h => zx (.inl h)
        by_cases ib : i < b
        · have ia : ¬ i < a := fun h => by rw [G1 i ib, low i h] at l; exact l.false
          have i1 : R 1 (η i) (η b) := s.bet ib.le bx r1
          have ai : R 2 (η a) (η i) := s.resp le_rfl (by omega) (not_lt.1 ia) s.ab2 i1
          have ax : R 1 (η a) (η x) := s.tr (by omega) (s.dn le_rfl (by omega) (by omega) ai) r1
          have tx : t < x := lt_of_not_ge fun h => zx (.inr (s.bet bx h bt))
          exact (he ⟨_, s.mono tx, s.cov le_rfl (by omega) ax⟩).elim
        · exact (zx (.inr (s.tr (by omega) (zi.resolve_left ib) r1))).elim

end Spur

/-- **In R₃ with addition a minimal covering of a finite set closed under summands adds no relation.** -/
theorem minimal_exact_add (hR : presents (· ≤ 3) true R) {U : Finset O} (hU : AddClosed (U : Set O)) {f : O → O}
    (m : AMin R 3 U f) : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ 3 → (R k (f x) (f y) ↔ R k x y) := by
  let η : Fin U.card → O := U.orderEmbOfFin rfl
  have rng : ∀ x, x ∈ U ↔ ∃ i, η i = x := fun x => by
    have e : x ∈ Set.range (U.orderEmbOfFin rfl) ↔ x ∈ U := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨tm, F⟩ := exists_frame hU (U.orderEmbOfFin rfl).strictMono rng
  have s : Cx R 3 U f η tm := ⟨F, hR, by omega, m⟩
  intro x hx y hy k k1 k3
  refine ⟨fun r => ?_, m.1.row x hx y hy k k1 k3⟩
  obtain ⟨i, rfl⟩ := (rng x).1 hx
  obtain ⟨j, rfl⟩ := (rng y).1 hy
  have ij : i ≤ j := not_lt.1 fun h => (s.mono h).not_ge (presented_row_le hR k3 r)
  rcases ij.eq_or_lt with rfl | ij
  · exact s.refl' _ k1 k3
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact s.row_one ij r
  · exact s.row_two ij r
  by_contra no
  obtain ⟨b, ⟨ab, rb, nb⟩, first⟩ := exmin (p := fun b => i < b ∧ R 3 (f (η i)) (f (η b)) ∧ ¬ R 3 (η i) (η b)) ⟨j, ij, r, no⟩
  have l := s.mono ab
  refine Spur.absurd' (a := i) (b := b) (R := R) (U := U) (f := f) (η := η) (tm := tm)
    { toCx := s, ab := ab, ha := s.ind_back (s.src (by omega) le_rfl rb l), hb := s.ind_back (s.trg (by omega) le_rfl rb l)
      ab2 := s.row_two ab (s.dn (by omega) (by omega) le_rfl rb), nab := nb, up := rb
      first := fun c cb r => ?_ }
  by_contra h
  have ic : i ≤ c := not_lt.1 fun h => (s.mono h).not_ge (presented_row_le hR (show 3 ≤ 3 by omega) r)
  rcases ic.eq_or_lt with rfl | ic
  · exact h (s.refl' _ (by omega) le_rfl)
  · exact first c cb ⟨ic, r, h⟩

/-- The same for order 2. -/
theorem minimal_exact_add_two (hR : presents (· ≤ 2) true R) {U : Finset O} (hU : AddClosed (U : Set O)) {f : O → O}
    (m : AMin R 2 U f) : ∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ 2 → (R k (f x) (f y) ↔ R k x y) := by
  let η : Fin U.card → O := U.orderEmbOfFin rfl
  have rng : ∀ x, x ∈ U ↔ ∃ i, η i = x := fun x => by
    have e : x ∈ Set.range (U.orderEmbOfFin rfl) ↔ x ∈ U := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
    exact e.symm
  obtain ⟨tm, F⟩ := exists_frame hU (U.orderEmbOfFin rfl).strictMono rng
  have s : Cx R 2 U f η tm := ⟨F, hR, le_rfl, m⟩
  intro x hx y hy k k1 k3
  refine ⟨fun r => ?_, m.1.row x hx y hy k k1 k3⟩
  obtain ⟨i, rfl⟩ := (rng x).1 hx
  obtain ⟨j, rfl⟩ := (rng y).1 hy
  have ij : i ≤ j := not_lt.1 fun h => (s.mono h).not_ge (presented_row_le hR k3 r)
  rcases ij.eq_or_lt with rfl | ij
  · exact s.refl' _ k1 k3
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · exact s.row_one ij r
  · exact s.row_two ij r

end LogicUnity.CrossRepo.RoadWallsAddThree
