-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddTwo; 371 of 451 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWallsAddHat
import Proofs.N61.RespectContinuity

/-! # RoadWallsAddTwo

44 of the 44 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWallsAddTwo.Cx:
`LogicUnity.CrossRepo.RoadWallsAddTwo.exmin`, `LogicUnity.CrossRepo.RoadWallsAddTwo.Gd`,
`LogicUnity.CrossRepo.RoadWallsAddTwo.sg_ab`, `LogicUnity.CrossRepo.RoadWallsAddTwo.old`,
`LogicUnity.CrossRepo.RoadWallsAddTwo.jn`, `LogicUnity.CrossRepo.RoadWallsAddTwo.jn_eq`,
`LogicUnity.CrossRepo.RoadWallsAddTwo.sg_gd2`, `LogicUnity.CrossRepo.RoadWallsAddTwo.sg_gd3`,
`LogicUnity.CrossRepo.RoadWallsAddTwo.Cx`, `mono`, `mono'`, `cov`, `ind`, `ind_back`, `heq`, `refl'`, `dn`,
`tr`, `betO`, `respO` and 19 more.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddTwo

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat

open PatMat.Add (principal_of_row target_principal)

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

variable {R : Rows} {n : ℕ} {U : Finset O} {f : O → O} {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {tm : ι → List ι}

lemma exmin {p : ι → Prop} (h : ∃ i, p i) : ∃ b, p b ∧ ∀ i < b, ¬ p i := by
  have ne : (Finset.univ.filter p).Nonempty := by obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image _ (fun i : ι => i) ne
  exact ⟨b, by simpa using hb, fun i ib hi => (hm i (by simpa using hi)).not_gt ib⟩

/-- The new places `g` of the points in `Z` keep the order and the rows from `src` to `tgt`, and `tgt` lies below `β`. -/
def Gd (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (src tgt Z : ι → Prop) (β : O) (g : ι → O) : Prop :=
  Ab (fun i => Z i ∧ Ind (η i)) g ∧ ∀ x, tgt x → hat tm g x < β ∧
    ∀ i, (src i ∧ Ind (η i) ∧ i < x) → ∀ k : Fin n, R (k.val + 1) (η i) (η x) → R (k.val + 1) (g i) (hat tm g x)

lemma sg_ab {n' : Type} (D : ι → Prop) (e : ι → n') : Sg R n 0 n' fun _ v => Ab D fun i => v (e i) := by
  refine Sg.all fun i => Sg.imp _ fun _ => Sg.and ?_ (Sg.all fun j => Sg.imp _ fun _ => Sg.imp _ fun _ => Sg.add _ _ _)
  obtain ⟨p, hp⟩ := Sg.add (R := R) (n := n) (e i) (e i) (e i)
  refine ⟨.not p, fun β v h0 hv => (pos_iff_ne_zero.trans (not_congr ?_)).trans (not_congr (hp β v h0 hv))⟩
  exact ⟨fun h => by show v (e i) + v (e i) = v (e i); rw [show v (e i) = 0 from h, add_zero], fun h => add_left_cancel (h.trans (add_zero _).symm)⟩

lemma sg_gd {n' : Type} (src tgt Z : ι → Prop) (e : ι → n') :
    Sg R n 1 n' fun β v => Gd R n η tm src tgt Z β fun i => v (e i) := by
  refine (sg_ab _ _).up.and (Sg.all fun x => Sg.imp _ fun _ => ?_)
  refine (Sg.sum ((tm x).map e) (F := fun _ v => ∀ i, (src i ∧ Ind (η i) ∧ i < x) → ∀ k : Fin n, R (k.val + 1) (η i) (η x) →
    R (k.val + 1) (v (.inl (e i))) (v (.inr ()))) ?_).congr fun β v _ _ => ?_
  · exact (Sg.all fun i => Sg.imp _ fun _ => Sg.all fun k => Sg.imp _ fun _ => Sg.row (by omega) _ _).up
  · simp only [hat, List.map_map]; exact Iff.rfl

/-- The old places of the points below `a`. -/
noncomputable def old (φ : ι → O) (a : ι) (i : ι) : O := if i < a then φ i else 0

/-- Old places below `a` (`v`), new ones from `a` on (`w`). -/
noncomputable def jn (a : ι) (v w : ι → O) (i : ι) : O := if i < a then v i else w i

lemma jn_eq (a : ι) {n' : Type} (v : n' → O) (e e' : ι → n') :
    (fun i => v (if i < a then e i else e' i)) = jn a (fun i => v (e i)) fun i => v (e' i) := by
  funext i; unfold jn; split <;> rfl

lemma sg_gd2 {n' : Type} (src tgt Z : ι → Prop) (a : ι) (e e' : ι → n') :
    Sg R n 1 n' fun β v => Gd R n η tm src tgt Z β (jn a (fun i => v (e i)) fun i => v (e' i)) := by
  have := sg_gd (R := R) (n := n) (η := η) (tm := tm) src tgt Z fun i => if i < a then e i else e' i
  simpa only [jn_eq] using this

lemma sg_gd3 {n' : Type} (src tgt Z : ι → Prop) (a b : ι) (e e' e'' : ι → n') :
    Sg R n 1 n' fun β v => Gd R n η tm src tgt Z β (jn b (jn a (fun i => v (e i)) fun i => v (e' i)) fun i => v (e'' i)) := by
  have := sg_gd2 (R := R) (n := n) (η := η) (tm := tm) src tgt Z b (fun i => if i < a then e i else e' i) e''
  simpa only [jn_eq] using this

/-- The common hypotheses. -/
structure Cx (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) (η : ι → O) (tm : ι → List ι) : Prop where
  F : Frame U η tm
  pres : presents (· ≤ n) true R
  two : 2 ≤ n
  m : AMin R n U f

namespace Cx

variable (s : Cx R n U f η tm)

include s

lemma mono {i j : ι} (h : i < j) : f (η i) < f (η j) := s.m.1.mono _ (s.F.mem i) _ (s.F.mem j) (s.F.inc h)

lemma mono' {i j : ι} (h : i ≤ j) : f (η i) ≤ f (η j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (s.mono h).le

lemma cov {i j : ι} {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (r : R k (η i) (η j)) : R k (f (η i)) (f (η j)) :=
  s.m.1.row _ (s.F.mem i) _ (s.F.mem j) k k1 kn r

lemma ind {i : ι} (h : Ind (η i)) : Ind (f (η i)) := s.m.1.ind _ (s.F.mem i) h

lemma ind_back {i : ι} (h : Ind (f (η i))) : Ind (η i) := by
  by_contra no
  by_cases h0 : η i = 0
  · exact h.1 (by rw [h0]; exact s.m.1.zero (h0 ▸ s.F.mem i))
  have : ∃ a b, a < η i ∧ b < η i ∧ a + b = η i := by
    by_contra h'
    push Not at h'
    exact no ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => h' a b ha hb⟩
  obtain ⟨a, ha, b, hb, l1, l2, e⟩ := s.F.cl _ (s.F.mem i) this
  exact isPrincipal_add_iff_add_lt_ne_self.1 h.2 _ (s.m.1.mono _ ha _ (s.F.mem i) l1) _ (s.m.1.mono _ hb _ (s.F.mem i) l2)
    (s.m.1.add _ ha _ hb _ (s.F.mem i) e)

lemma heq (x : ι) : hat tm (fun i => f (η i)) x = f (η x) := (s.F.cov_eq s.m.1 x).symm

lemma refl' (x : O) {k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : R k x x := RnHardWall.rows_refl_of_allowed s.pres h1 hn x

lemma dn {k l : ℕ} (h1 : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ n) {x y : O} (h : R l x y) : R k x y :=
  presented_row_down s.pres (hkl.trans hl) hl hkl h

lemma tr {k : ℕ} (hk : k ≤ n) {x y z : O} (h1 : R k x y) (h2 : R k y z) : R k x z := presented_row_trans s.pres hk h1 h2

lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y :=
  rowOne_between s.pres (one_le_two.trans s.two) h1 h2 h

lemma respO {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : O} (h1 : x ≤ y) (h : R (k + 1) x z) (h2 : R k y z) :
    R (k + 1) x y := R3FirstLaws.row_succ_respects s.pres hk (show k ≤ n by omega) hk3 h1 h h2

lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 (η x) (η z)) : R 1 (η x) (η y) :=
  s.betO (s.F.inc.monotone h1) (s.F.inc.monotone h2) h

lemma resp {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : ι} (h1 : x ≤ y) (h : R (k + 1) (η x) (η z))
    (h2 : R k (η y) (η z)) : R (k + 1) (η x) (η y) := s.respO hk hk3 (s.F.inc.monotone h1) h h2

lemma le' {k : ℕ} (hk : k ≤ n) {x y : ι} (h : R k (η x) (η y)) : x ≤ y := s.F.inc.le_iff_le.1 (presented_row_le s.pres hk h)

lemma src {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind x :=
  principal_of_row s.pres (one_le_two.trans s.two) (s.dn le_rfl h1 hk h) l

lemma trg {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind y :=
  ⟨(zero_le.trans_lt l).ne', target_principal s.pres (one_le_two.trans s.two) h2 hk h l⟩

lemma lim {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Order.IsSuccLimit x :=
  strict_row_source_isLimit s.pres h1 hk l h

lemma hat_lt {D : ι → Prop} {g : ι → O} (h : Ab (fun i => D i ∧ Ind (η i)) g) {i x : ι} (hi : D i ∧ Ind (η i))
    (hx : ∀ t ∈ tm x, D t) (ix : i < x) : g i < hat tm g x := by
  have := s.F.hat_lt (fun _ h => h.2) h (i := i) (x := x) (by simpa [s.F.tm_ind hi.2] using hi)
    (fun t ht => ⟨hx t ht, s.F.ind x t ht⟩) ix
  rwa [s.F.hat_ind hi.2] at this

/-- From a point that is at its old place, to a point that is there or has moved down with its terms. -/
lemma keep {D : ι → Prop} {g : ι → O} (h : Ab (fun i => D i ∧ Ind (η i)) g) {i x : ι} (hi : D i ∧ Ind (η i))
    (hx : ∀ t ∈ tm x, D t) (ix : i < x) (le : ∀ t ∈ tm x, g t ≤ f (η t)) (e : g i = f (η i))
    (ex : Ind (η x) → g x = f (η x)) {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (r : R k (η i) (η x)) : R k (g i) (hat tm g x) := by
  have c := s.cov k1 kn r
  rcases k1.lt_or_eq with k2 | rfl
  · have hx := s.trg k2 kn r (s.F.inc ix)
    rw [s.F.hat_ind hx, e, ex hx]; exact c
  · rw [← e] at c
    refine s.betO (s.hat_lt h hi hx ix).le ?_ c
    rw [← s.heq x]; exact hat_le_hat le

/-- **Lowering a part.** `Z` is an initial part of `U`; `g` gives new places to its indecomposable points, the others stay. -/
theorem lower {Z : ι → Prop} (hZ : ∀ i j, i ≤ j → Z j → Z i) {g : ι → O} (hg : Ab (fun i => Z i ∧ Ind (η i)) g)
    (le : ∀ i, Z i → Ind (η i) → g i ≤ f (η i)) {c : ι} (hc : Z c) (hc' : Ind (η c)) (lt : g c < f (η c))
    (inn : ∀ i x, Z x → Ind (η i) → i < x → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) → (2 ≤ k ∨ g i < f (η i)) →
      R k (g i) (hat tm g x))
    (out : ∀ i x, Z i → ¬ Z x → Ind (η i) → i < x → g i < f (η i) → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) →
      k = 1 ∧ R 1 (g i) (f (η x))) : False := by
  let G : ι → O := fun i => if Z i then g i else f (η i)
  have Gp : ∀ i, Z i → G i = g i := fun i h => if_pos h
  have Gn : ∀ i, ¬ Z i → G i = f (η i) := fun i h => if_neg h
  have Gle : ∀ i, Ind (η i) → G i ≤ f (η i) := fun i hi => by
    by_cases h : Z i
    · rw [Gp i h]; exact le i h hi
    · rw [Gn i h]
  have hG : Ab (fun i => Ind (η i)) G := by
    intro i hi
    by_cases zi : Z i
    · rw [Gp i zi]
      refine ⟨(hg i ⟨zi, hi⟩).1, fun j hj ij => ?_⟩
      by_cases zj : Z j
      · rw [Gp j zj]; exact (hg i ⟨zi, hi⟩).2 j ⟨zj, hj⟩ ij
      · rw [Gn j zj]; exact (s.ind hj).absorb ((le i zi hi).trans_lt (s.mono ij))
    · rw [Gn i zi]
      refine ⟨pos_iff_ne_zero.2 (s.ind hi).1, fun j hj ij => ?_⟩
      rw [Gn j fun h => zi (hZ i j ij.le h)]; exact (s.ind hj).absorb (s.mono ij)
  have hh : ∀ x, Z x → hat tm G x = hat tm g x := fun x zx => by
    unfold hat; congr 1
    exact List.map_congr_left fun t ht => Gp t (hZ t x (s.F.tm_le ht) zx)
  refine s.F.glue s.pres (one_le_two.trans s.two) s.m G hG Gle c hc' (by rwa [Gp c hc]) ?_ ?_
  · intro i x hi ix l k k1 kn r
    have zi : Z i := by by_contra h; rw [Gn i h] at l; exact l.false
    rw [Gp i zi] at l
    by_cases zx : Z x
    · rw [hh x zx, Gp i zi]; exact inn i x zx hi ix k k1 kn r (.inr l)
    · obtain ⟨rfl, r'⟩ := out i x zi zx hi ix l k k1 kn r
      rw [← Gp i zi] at r'
      refine s.betO ?_ ?_ r'
      · have := s.F.hat_lt (fun _ h => h) hG (s.F.ind i) (s.F.ind x) ix
        rw [s.F.hat_ind hi] at this; exact this.le
      · rw [← s.heq x]; exact hat_le_hat fun t ht => Gle t (s.F.ind x t ht)
  · intro i x hi hx ix _ l k k2 kn r
    have zx : Z x := by by_contra h; rw [Gn x h] at l; exact l.false
    rw [Gp i (hZ i x ix.le zx), Gp x zx, ← s.F.hat_ind hx g]
    exact inn i x zx hi ix k (one_le_two.trans k2) kn r (.inl k2)

end Cx

/-- `[a, b)` finds places; those in `lk` are `≤₁` all later points. -/
def Down (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (a b : ι) (lk : ι → Prop) : Stmt ι := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (Gd R n η tm (· < b) (· < b) (· < b) β (jn a v w) ∧
    ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → w i < z () → R 1 (w i) (z ()))

lemma pg_link {n' : Type} (hn : 1 ≤ n) (lk : ι → Prop) (e : ι → n') :
    Pg R n 1 n' fun β v => ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → v (e i) < z () → R 1 (v (e i)) (z ()) := by
  refine Pg.all fun i => Pg.imp _ fun _ => ?_
  refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (e i)) < v (Sum.inr ()) →
    R 1 (v (Sum.inl (e i))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl
  refine Sg.congr (Sg.or (Sg.lt (.inl (e i)) (.inr ())).zero_not
    (Sg.row (R := R) (n := n) (k := 1) hn (.inl (e i)) (.inr ()))) fun _ _ _ _ => ?_
  tauto

lemma sg_down (hn : 1 ≤ n) (a b : ι) (lk : ι → Prop) : Sg R n 2 ι (Down R n η tm a b lk) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R n η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)) ∧
    ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → R 1 (v (.inr i)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  exact Sg.and (sg_gd2 _ _ _ a Sum.inl Sum.inr).up (Sg.of_pg (pg_link hn lk Sum.inr))

lemma sg_down_one (a b : ι) : Sg R n 1 ι fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd R n η tm (· < b) (· < b) (· < b) β (jn a v w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R n η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)))
    ?_).congr fun β v _ _ => Iff.rfl
  exact sg_gd2 _ _ _ a Sum.inl Sum.inr

namespace Cx

variable (s : Cx R n U f η tm)

include s

/-- The old places are good. -/
lemma self_gd {src tgt Z : ι → Prop} {β : O} (h : ∀ x, tgt x → f (η x) < β) {g : ι → O}
    (e : ∀ i, (Z i ∨ src i ∨ ∃ x, tgt x ∧ i ∈ tm x) → g i = f (η i)) : Gd R n η tm src tgt Z β g := by
  have hh : ∀ x, tgt x → hat tm g x = f (η x) := fun x hx => by
    rw [← s.heq x]; unfold hat; congr 1
    exact List.map_congr_left fun t ht => e t (.inr (.inr ⟨x, hx, ht⟩))
  refine ⟨(s.F.cov_ab s.m.1).mono (fun i hi => hi.2) |>.congr fun i hi => (e i (.inl hi.1)).symm, fun x hx => ?_⟩
  rw [hh x hx]
  exact ⟨h x hx, fun i hi k r => by rw [e i (.inr (.inl hi.1))]; exact s.cov (by omega) (by omega) r⟩

lemma old_lt {a : ι} (h : Ind (η a)) (i : ι) : old (fun i => f (η i)) a i < f (η a) := by
  unfold old; split
  · exact s.mono ‹_›
  · exact pos_iff_ne_zero.2 (s.ind h).1

lemma old_lt' {a : ι} {β : O} (h0 : 0 < β) (h : ∀ i < a, f (η i) < β) (i : ι) : old (fun i => f (η i)) a i < β := by
  unfold old; split
  · exact h i ‹_›
  · exact h0

/-- `[a, b)` moves below `f a`, if every relation from there to a later point is one of row one and `f a ≤₁` that point. -/
lemma absurd_down {a b : ι} (ab : a < b) (ha : Ind (η a)) {lk : ι → Prop} {w : ι → O} (hw : ∀ j, w j < f (η a))
    (g : Gd R n η tm (· < b) (· < b) (· < b) (f (η a)) (jn a (old (fun i => f (η i)) a) w))
    (out : ∀ i x, a ≤ i → i < b → b ≤ x → Ind (η i) → ∀ k, 1 ≤ k → k ≤ n → R k (η i) (η x) →
      k = 1 ∧ R 1 (w i) (f (η x))) : False := by
  have low : ∀ i, i < a → jn a (old (fun i => f (η i)) a) w i = f (η i) := fun i h => by simp [jn, old, h]
  have hig : ∀ i, ¬ i < a → jn a (old (fun i => f (η i)) a) w i = w i := fun i h => by simp [jn, h]
  refine s.lower (Z := (· < b)) (fun i j h h' => h.trans_lt h') g.1 (fun i _ _ => ?_) ab ha (by rw [hig a (lt_irrefl a)]; exact hw a) ?_ ?_
  · by_cases h : i < a
    · rw [low i h]
    · rw [hig i h]; exact (hw i).le.trans (s.mono' (not_lt.1 h))
  · intro i x hx hi ix k k1 kn r _
    have := (g.2 x hx).2 i ⟨ix.trans hx, hi, ix⟩ ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at this
    exact this r
  · intro i x zi zx hi ix l k k1 kn r
    have h : ¬ i < a := fun h => by rw [low i h] at l; exact l.false
    rw [hig i h]
    exact out i x (not_lt.1 h) zi (not_lt.1 zx) hi k k1 kn r

/-- **Row one.** -/
theorem row_one {a b : ι} (ab : a < b) (r : R 1 (f (η a)) (f (η b))) : R 1 (η a) (η b) := by
  have n1 : 1 ≤ n := one_le_two.trans s.two
  by_contra no
  obtain ⟨b, ⟨ab, r, no⟩, first⟩ := exmin (p := fun b => a < b ∧ R 1 (f (η a)) (f (η b)) ∧ ¬ R 1 (η a) (η b)) ⟨b, ab, r, no⟩
  have ha : Ind (η a) := s.ind_back (s.src le_rfl n1 r (s.mono ab))
  have early : ∀ i, a ≤ i → i < b → R 1 (η a) (η i) := fun i ai ib => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ le_rfl n1
    · by_contra h
      exact first i ib ⟨ai, s.betO (s.mono ai).le (s.mono ib).le r, h⟩
  have a0 : 0 < f (η a) := pos_iff_ne_zero.2 (s.ind ha).1
  have up : ∀ i, old (fun i => f (η i)) b i < f (η b) := s.old_lt' (a0.trans (s.mono ab)) fun i hi => s.mono hi
  obtain ⟨w, hw, g⟩ := (Sg.transfer s.pres le_rfl n1 (sg_down_one (R := R) (η := η) (tm := tm) a b) a0 r (s.old_lt ha)).2
    ⟨_, up, s.self_gd (fun x hx => s.mono hx) fun i hi => by
      have hib : i < b := by
        rcases hi with h | h | ⟨x, hx, h⟩
        · exact h
        · exact h
        · exact (s.F.tm_le h).trans_lt hx
      by_cases h : i < a <;> simp [jn, old, h, hib]⟩
  refine s.absurd_down ab ha (lk := fun _ => False) hw g fun i x ai ib bx _ k k1 kn r' => (no ?_).elim
  exact s.tr n1 (early i ai ib) (s.bet ib.le bx (s.dn le_rfl k1 kn r'))

/-- `K` finds places above all new places of `[a, b)`. -/
def Slide (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) : Stmt ι := fun β v =>
  ∀ u : ι → O, (∀ j, u j < β) → Ab (fun i => i < b ∧ Ind (η i)) (jn a v u) → ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β (jn b (jn a v u) w)

omit s in
lemma sg_slide_in (a b : ι) (K : ι → Prop) : Sg R n 1 (ι ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β
    (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i))) ?_).congr fun β v _ _ => Iff.rfl
  exact sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr

omit s in
lemma pg_slide (a b : ι) (K : ι → Prop) : Pg R n 2 ι (Slide R n η tm a b K) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Ab (fun i => i < b ∧ Ind (η i)) (jn a (fun i => v (.inl i)) fun i => v (.inr i)) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w)) ?_).congr fun β v _ _ => Iff.rfl
  have h0 := (sg_ab (R := R) (n := n) (fun i => i < b ∧ Ind (η i)) fun i => if i < a then (Sum.inl i : ι ⊕ ι) else Sum.inr i).zero_not
  refine ((Sg.up h0).or (sg_slide_in (η := η) (tm := tm) a b K)).congr fun β v _ _ => ?_
  simp only [jn_eq a v Sum.inl Sum.inr]; tauto

/-- **Row two.** -/
theorem row_two {a b : ι} (ab : a < b) (r : R 2 (f (η a)) (f (η b))) : R 2 (η a) (η b) := by
  have n1 : 1 ≤ n := one_le_two.trans s.two
  have n2 := s.two
  by_contra no
  obtain ⟨b, ⟨ab, r, no⟩, first⟩ := exmin (p := fun b => a < b ∧ R 2 (f (η a)) (f (η b)) ∧ ¬ R 2 (η a) (η b)) ⟨b, ab, r, no⟩
  have ha : Ind (η a) := s.ind_back (s.src one_le_two n2 r (s.mono ab))
  have hb : Ind (η b) := s.ind_back (s.trg le_rfl n2 r (s.mono ab))
  have r1 : R 1 (η a) (η b) := s.row_one ab (s.dn le_rfl one_le_two n2 r)
  have a0 : 0 < f (η a) := pos_iff_ne_zero.2 (s.ind ha).1
  have early : ∀ i, a ≤ i → i < b → R 1 (η i) (η b) → R 2 (η a) (η i) := fun i ai ib ri => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ one_le_two n2
    · by_contra h
      exact first i ib ⟨ai, s.respO le_rfl n2 (s.mono ai).le r (s.cov le_rfl n1 ri), h⟩
  have inc : ∀ i x, a ≤ i → i < b → R 1 (η b) (η x) → ¬ R 2 (η i) (η x) := fun i x ai ib bx ix => by
    have i2 : R 2 (η i) (η b) := s.resp le_rfl n2 ib.le ix bx
    exact no (s.tr n2 (early i ai ib (s.dn le_rfl one_le_two n2 i2)) i2)
  by_cases cr : ∃ i j, a ≤ i ∧ i < b ∧ b ≤ j ∧ R 2 (η i) (η j)
  · -- the points above `b` for row one move below `f b`
    obtain ⟨i, j, ai, ib, bj, ij⟩ := cr
    have stop : ¬ R 1 (η b) (η j) := fun t => inc i j ai ib t ij
    have aj : R 1 (η a) (η j) := s.tr n1 (s.bet ai ib.le r1) (s.dn le_rfl one_le_two n2 ij)
    have hj : f (η a) < f (η j) := s.mono (ab.trans_le bj)
    let K : ι → Prop := fun x => R 1 (η b) (η x)
    have Kj : ∀ x, K x → x < j := fun x hx => lt_of_not_ge fun h => stop (s.bet bj h hx)
    have bK : ∀ x, K x → b ≤ x := fun x hx => s.le' n1 hx
    have hZ : ∀ i j, i ≤ j → (j < b ∨ K j) → (i < b ∨ K i) := fun i j h hj => by
      by_cases h' : i < b
      · exact .inl h'
      · exact .inr (s.bet (not_lt.1 h') h (hj.resolve_left ((not_lt.1 h').trans h).not_gt))
    have tK : ∀ x, K x → ∀ t ∈ tm x, t < b ∨ K t := fun x hx t ht => hZ t x (s.F.tm_le ht) (.inr hx)
    let wK : ι → O := fun x => if K x then f (η x) else 0
    have low : Slide R n η tm a b K (f (η a)) (old (fun i => f (η i)) a) := by
      intro u hu hab
      have vlt : ∀ i, (Sum.elim (old (fun i => f (η i)) a) u : ι ⊕ ι → O) i < f (η a) := by
        rintro (i | i); exacts [s.old_lt ha i, hu i]
      refine (Sg.transfer s.pres le_rfl n1 (sg_slide_in (R := R) (η := η) (tm := tm) a b K) a0 (s.cov le_rfl n1 aj) vlt).2
        ⟨wK, fun x => ?_, ?_⟩
      · dsimp only [wK]; split
        · exact s.mono (Kj x ‹_›)
        · exact a0.trans hj
      set g : ι → O := jn b (jn a (old (fun i => f (η i)) a) u) wK with hg
      have g1 : ∀ i, i < b → g i = jn a (old (fun i => f (η i)) a) u i := fun i h => by simp [hg, jn, h]
      have g2 : ∀ i, K i → g i = f (η i) := fun i h => by simp [hg, jn, wK, h, (bK i h).not_gt]
      have g3 : ∀ i, i < a → g i = f (η i) := fun i h => by simp [hg, jn, old, h, h.trans ab]
      have gu : ∀ i, i < b → ¬ i < a → g i = u i := fun i h h' => by simp [hg, jn, h, h']
      have gle : ∀ i, (i < b ∨ K i) → g i ≤ f (η i) := fun i h => by
        rcases h with h | h
        · by_cases h' : i < a
          · exact (g3 i h').le
          · rw [gu i h h']; exact (hu i).le.trans (s.mono' (not_lt.1 h'))
        · exact (g2 i h).le
      have hab' : Ab (fun i => (i < b ∨ K i) ∧ Ind (η i)) g := by
        rintro i ⟨zi, hi⟩
        by_cases ib : i < b
        · refine ⟨by rw [g1 i ib]; exact (hab i ⟨ib, hi⟩).1, fun x ⟨zx, hx⟩ ix => ?_⟩
          by_cases xb : x < b
          · rw [g1 i ib, g1 x xb]; exact (hab i ⟨ib, hi⟩).2 x ⟨xb, hx⟩ ix
          · rw [g2 x (zx.resolve_left xb)]; exact (s.ind hx).absorb ((gle i zi).trans_lt (s.mono ix))
        · have ki := zi.resolve_left ib
          rw [g2 i ki]
          refine ⟨pos_iff_ne_zero.2 (s.ind hi).1, fun x ⟨zx, hx⟩ ix => ?_⟩
          rw [g2 x (zx.resolve_left ((not_lt.1 ib).trans ix.le).not_gt)]; exact (s.ind hx).absorb (s.mono ix)
      refine ⟨hab', fun x hx => ⟨?_, ?_⟩⟩
      · refine lt_of_le_of_lt ?_ (s.mono (Kj x hx))
        rw [← s.heq x]; exact hat_le_hat fun t ht => gle t (tK x hx t ht)
      · rintro i ⟨hi, pi, ix⟩ k r
        have zi : i < b ∨ K i := hi.imp_left fun h => h.trans ab
        exact s.keep hab' ⟨zi, pi⟩ (tK x hx) ix (fun t ht => gle t (tK x hx t ht)) (hi.elim (g3 i) (g2 i)) (fun _ => g2 x hx)
          (by omega) (by omega) r
    have hi := (Pg.transfer s.pres one_le_two n2 (pg_slide (R := R) (η := η) (tm := tm) a b K) a0 r (s.old_lt ha)).1 low
    have b0 := a0.trans (s.mono ab)
    have ej : ∀ i, i < b → jn a (old (fun i => f (η i)) a) (old (fun i => f (η i)) b) i = f (η i) := fun i h => by
      by_cases h' : i < a <;> simp [jn, old, h, h']
    obtain ⟨w, hw, g⟩ := hi (old (fun i => f (η i)) b) (s.old_lt hb)
      (((s.F.cov_ab s.m.1).mono fun i hi => hi.2).congr fun i hi => (ej i hi.1).symm)
    set G : ι → O := jn b (jn a (old (fun i => f (η i)) a) (old (fun i => f (η i)) b)) w with hG
    have G1 : ∀ i, i < b → G i = f (η i) := fun i h => by rw [hG]; unfold jn; rw [if_pos h]; exact ej i h
    have G2 : ∀ i, ¬ i < b → G i = w i := fun i h => by simp [hG, jn, h]
    have Kb : K b := s.refl' _ le_rfl n1
    refine s.lower hZ g.1 (fun i zi _ => ?_) (c := b) (.inr Kb) hb (by rw [G2 b (lt_irrefl b)]; exact hw b) ?_ ?_
    · by_cases h : i < b
      · exact (G1 i h).le
      · rw [G2 i h]; exact (hw i).le.trans (s.mono' (not_lt.1 h))
    · intro i x zx hi ix k k1 kn r' alt
      by_cases xb : x < b
      · have ib := ix.trans xb
        have : hat tm G x = f (η x) := by
          rw [← s.heq x]; unfold hat; congr 1
          exact List.map_congr_left fun t ht => G1 t ((s.F.tm_le ht).trans_lt xb)
        rw [this, G1 i ib]; exact s.cov k1 kn r'
      have kx := zx.resolve_left xb
      have si : i < a ∨ K i := by
        by_cases ia : i < a
        · exact .inl ia
        by_cases ib : i < b
        · rcases alt with k2 | l
          · exact (inc i x (not_lt.1 ia) ib kx (s.dn one_le_two k2 kn r')).elim
          · rw [G1 i ib] at l; exact l.false.elim
        · exact .inr (s.bet (not_lt.1 ib) ix.le kx)
      have := (g.2 x kx).2 i ⟨si, hi, ix⟩ ⟨k - 1, by omega⟩
      simp only [show k - 1 + 1 = k by omega] at this
      exact this r'
    · intro i x zi zx _ _ l k k1 kn r'
      have ib : ¬ i < b := fun h => by rw [G1 i h] at l; exact l.false
      exact (zx (.inr (s.tr n1 (zi.resolve_left ib) (s.dn le_rfl k1 kn r')))).elim
  · -- `[a, b)` moves below `f a`
    push Not at cr
    let lk : ι → Prop := fun i => a ≤ i ∧ i < b ∧ R 1 (η i) (η b)
    have up : ∀ i, old (fun i => f (η i)) b i < f (η b) := s.old_lt hb
    obtain ⟨w, hw, g, l⟩ := (Sg.transfer s.pres one_le_two n2 (sg_down (R := R) (η := η) (tm := tm) n1 a b lk) a0 r (s.old_lt ha)).2
      ⟨_, up, s.self_gd (fun x hx => s.mono hx) fun i hi => by
        have hib : i < b := by
          rcases hi with h | h | ⟨x, hx, h⟩
          · exact h
          · exact h
          · exact (s.F.tm_le h).trans_lt hx
        by_cases h : i < a <;> simp [jn, old, h, hib], by
        rintro i ⟨ai, ib, ri⟩ z hz iz
        rw [show old (fun i => f (η i)) b i = f (η i) by simp [old, ib]] at iz ⊢
        exact s.betO iz.le (hz ()).le (s.cov le_rfl n1 ri)⟩
    have al := s.lim one_le_two n2 r (s.mono ab)
    refine s.absurd_down ab ha (lk := lk) hw g fun i x ai ib bx _ k k1 kn r' => ?_
    have k0 : k = 1 := by
      by_contra h
      exact cr i x ai ib bx (s.dn one_le_two (by omega) kn r')
    subst k0
    have r2 := s.bet ib.le bx r'
    refine ⟨rfl, s.tr n1 (y := f (η a)) ?_ (s.cov le_rfl n1 (s.tr n1 (s.bet ai ib.le r1) r'))⟩
    refine rowOne_right_at_limit s.pres n1 (hw i) (fun p hp => ⟨_, al.succ_lt hp, Order.lt_succ p⟩) fun d id da => ?_
    rcases id.eq_or_lt with rfl | id
    · exact s.refl' _ le_rfl n1
    · exact l i ⟨ai, ib, r2⟩ (fun _ => d) (fun _ => da) id

end Cx

end LogicUnity.CrossRepo.RoadWallsAddTwo
