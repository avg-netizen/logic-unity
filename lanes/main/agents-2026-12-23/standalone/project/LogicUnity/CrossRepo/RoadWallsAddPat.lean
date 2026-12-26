-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddPat; 1026 of 1187 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWallsAddThree

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Abstract patterns of orders 2 and 3 with addition: minimal coverings are exact

A pattern of order `n` with addition is a finite closed set of ordinals `U` (listed by `η`, with terms `tm`; only its order and sums matter) together
with abstract rows `P` on it that satisfy `IsPat`. These are the laws of Carlson 2009, Definition 5.6, there for order 2: each row is a partial
order, contained in the one before and respecting it; a source of a proper relation is indecomposable, and so is a target from row 2 on.
`Exact.min_exact`: a pointwise minimal covering of such a pattern in Rₙ with addition, `n = 2, 3`, adds no relation.

The proof is the one of `RoadWallsAddTwo` and `RoadWallsAddThree`, which are on the rows of a set of ordinals, with `P k i j` for
`R k (η i) (η j)`: it uses only these laws.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddPat

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat

open RoadWallsAddTwo (exmin sg_ab old jn jn_eq pg_link)

open RoadWallsAddThree (absorb_le)

open PatMat.Add (lead lead_pos lead_le lead_principal lead_of_principal lt_lead principal_of_row target_principal)

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

/-- Rows on a set. -/
abbrev Rel (X : Type) := ℕ → X → X → Prop

/-- Rows 1 to `n` are reflexive and transitive, and each is contained in the one before. -/
class RowN {X : Type*} (n : outParam ℕ) (T : ℕ → X → X → Prop) : Prop where
  refl : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ x, T k x x
  tr : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ {x y z}, T k x y → T k y z → T k x z
  dn : ∀ {k l : ℕ}, 1 ≤ k → k ≤ l → l ≤ n → ∀ {x y}, T l x y → T k x y

variable {ι : Type} [LinearOrder ι] {η : ι → O} {tm : ι → List ι} {P : Rel ι} {R : Rows} {n : ℕ} {U : Finset O}

/-- The laws of a pattern of order `n` with addition, for the rows `P` on the points `η i` (Carlson 2009, Definition 5.6). -/
structure IsPat (n : ℕ) (η : ι → O) (P : Rel ι) : Prop where
  refl : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ x, P k x x
  tr : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ {x y z}, P k x y → P k y z → P k x z
  dn : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n → ∀ {x y}, P (k + 1) x y → P k x y
  le : ∀ {x y : ι}, P 1 x y → x ≤ y
  bet : ∀ {x y z : ι}, x ≤ y → y ≤ z → P 1 x z → P 1 x y
  resp : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n → ∀ {x y z : ι}, x ≤ y → P (k + 1) x z → P k y z → P (k + 1) x y
  src : ∀ {x y : ι}, P 1 x y → x < y → Ind (η x)
  trg : ∀ {x y : ι}, P 2 x y → x < y → Ind (η y)

lemma IsPat.rowN (L : IsPat n η P) : RowN n P where
  refl := L.refl
  tr := L.tr
  dn {k l} k1 kl := by
    induction l, kl using Nat.le_induction with
    | base => exact fun _ _ _ h => h
    | succ l kl ih => exact fun ln _ _ h => ih (by omega) (L.dn (by omega) ln h)

lemma rowN_of_presents (hR : presents (· ≤ n) true R) : RowN n R where
  refl k1 kn x := RnHardWall.rows_refl_of_allowed hR k1 kn x
  tr _ kn _ _ _ r s := presented_row_trans hR kn r s
  dn _ kl ln _ _ r := presented_row_down hR (kl.trans ln) ln kl r

/-- The places `e` of the points keep order, sums and indecomposable points, and the rows to the points in `E`. -/
structure Cve (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (E : ι → Prop) (e : ι → O) : Prop where
  mono : StrictMono e
  ind : ∀ i, Ind (η i) → Ind (e i)
  sum : ∀ i, hat tm e i = e i
  rowE : ∀ i j k, E j → 1 ≤ k → k ≤ n → P k i j → R k (e i) (e j)

/-- The places `e` form a covering of the pattern. -/
abbrev Cv (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (e : ι → O) : Prop := Cve P R n η tm (fun _ => True) e

lemma Cve.row {e : ι → O} (c : Cv P R n η tm e) (i j : ι) (k : ℕ) (k1 : 1 ≤ k) (kn : k ≤ n) (r : P k i j) : R k (e i) (e j) :=
  c.rowE i j k trivial k1 kn r

/-- `f` is a pointwise minimal covering. -/
def CMin (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (f : ι → O) : Prop :=
  Cv P R n η tm f ∧ ∀ g, Cv P R n η tm g → (∀ i, g i ≤ f i) → ∀ i, f i ≤ g i

/-- The common hypotheses: a pattern, and Rₙ with addition. -/
structure Fr (P : Rel ι) (R : Rows) (n : ℕ) (U : Finset O) (η : ι → O) (tm : ι → List ι) : Prop where
  F : Frame U η tm
  pres : presents (· ≤ n) true R
  two : 2 ≤ n
  L : IsPat n η P

/-- A minimal covering of a pattern. -/
structure Cx (P : Rel ι) (R : Rows) (n : ℕ) (U : Finset O) (f : ι → O) (η : ι → O) (tm : ι → List ι) : Prop extends Fr P R n U η tm where
  m : CMin P R n η tm f

/-- The new places `g` of the points in `Z` keep the order and the rows from `src` to `tgt`, and `tgt` lies below `β`. -/
def Gd (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (src tgt Z : ι → Prop) (β : O) (g : ι → O) : Prop :=
  Ab (fun i => Z i ∧ Ind (η i)) g ∧ ∀ x, tgt x → hat tm g x < β ∧
    ∀ i, (src i ∧ Ind (η i) ∧ i < x) → ∀ k : Fin n, P (k.val + 1) i x → R (k.val + 1) (g i) (hat tm g x)

/-- `[a, b)` finds places; those in `lk` are `≤₁` all later points. -/
def Down (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (a b : ι) (lk : ι → Prop) : Stmt ι := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (Gd P R n η tm (· < b) (· < b) (· < b) β (jn a v w) ∧
    ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → w i < z () → R 1 (w i) (z ()))

/-- `K` finds places above all new places of `[a, b)`. -/
def Slide (P : Rel ι) (R : Rows) (n : ℕ) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) : Stmt ι := fun β v =>
  ∀ u : ι → O, (∀ j, u j < β) → Ab (fun i => i < b ∧ Ind (η i)) (jn a v u) → ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd P R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β (jn b (jn a v u) w)

/-- The points moved with the bound point `y`. -/
def Blk (P : Rel ι) (K : ι → Prop) (y j : ι) : Prop := K j ∧ P 1 y j

def Bound (P : Rel ι) (a : ι) (K : ι → Prop) (y : ι) : Prop := K y ∧ P 3 a y

/-- The block of `y` finds places, over the places `u` of `[b, y)`. -/
def PhiB (P : Rel ι) (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) (y : ι) : Stmt (ι ⊕ ι) := fun β v =>
  ∀ u : ι → O, (∀ j, u j < β) → Ab (fun i => i < y ∧ Ind (η i)) (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) u) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
      (jn y (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) u) w)

/-- The statement on the new places of `[a, b)`; two blocks, the first one universal. -/
def Phi (P : Rel ι) (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  Gd P R 3 η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)) ∧
  (∀ i, (a ≤ i ∧ i < b ∧ P 1 i b) → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → R 1 (v (.inr i)) (z ())) ∧
  (∀ i, (a ≤ i ∧ i < b ∧ P 2 i b) → ∀ q : Unit → O, (∀ j, q j < β) →
    ∃ z : Unit → O, (∀ j, z j < β) ∧ (q () < z () ∧ R 2 (v (.inr i)) (z ()))) ∧
  ∀ y, Bound P a K y → PhiB P R η tm a b K y β v

/-- The points of `K` have places over the new places; those in `link` are `≤₁` all later points. -/
def Psi (P : Rel ι) (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K link : ι → Prop) : Stmt (ι ⊕ ι) := fun β v =>
  ∃ w : ι → O, (∀ j, w j < β) ∧ (Gd P R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → w j < z () → R 1 (w j) (z ()))

/-- `Phi` implies `Psi`; three blocks. -/
def Sen (P : Rel ι) (R : Rows) (η : ι → O) (tm : ι → List ι) (a b : ι) (K link : ι → Prop) : Stmt ι := fun β x =>
  ∀ w : ι → O, (∀ j, w j < β) → (Phi P R η tm a b K β (Sum.elim x w) → Psi P R η tm a b K link β (Sum.elim x w))

/-- `a ≤₂ b` in `U`, not `≤₃`, and `f a ≤₃ f b`; `b` is the first such point. -/
structure Spur (P : Rel ι) (R : Rows) (U : Finset O) (f : ι → O) (η : ι → O) (tm : ι → List ι) (a b : ι) : Prop extends Cx P R 3 U f η tm where
  ab : a < b
  ha : Ind (η a)
  hb : Ind (η b)
  ab2 : P 2 a b
  nab : ¬ P 3 a b
  up : R 3 (f a) (f b)
  first : ∀ i : ι, i < b → R 3 (f a) (f i) → P 3 a i

/-- `K` is an initial part of the points from `b` on that are above `b` for `≤₁`. -/
structure Init (P : Rel ι) (b : ι) (K : ι → Prop) : Prop where
  self : K b
  one : ∀ j, K j → P 1 b j
  down : ∀ i j : ι, b ≤ i → i ≤ j → K j → K i

variable [Fintype ι]

lemma sg_gd {n' : Type} (src tgt Z : ι → Prop) (e : ι → n') :
    Sg R n 1 n' fun β v => Gd P R n η tm src tgt Z β fun i => v (e i) := by
  refine (sg_ab _ _).up.and (Sg.all fun x => Sg.imp _ fun _ => ?_)
  refine (Sg.sum ((tm x).map e) (F := fun _ v => ∀ i, (src i ∧ Ind (η i) ∧ i < x) → ∀ k : Fin n, P (k.val + 1) i x →
    R (k.val + 1) (v (.inl (e i))) (v (.inr ()))) ?_).congr fun β v _ _ => ?_
  · exact (Sg.all fun i => Sg.imp _ fun _ => Sg.all fun k => Sg.imp _ fun _ => Sg.row (by omega) _ _).up
  · simp only [hat, List.map_map]; exact Iff.rfl

lemma sg_gd2 {n' : Type} (src tgt Z : ι → Prop) (a : ι) (e e' : ι → n') :
    Sg R n 1 n' fun β v => Gd P R n η tm src tgt Z β (jn a (fun i => v (e i)) fun i => v (e' i)) := by
  have := sg_gd (P := P) (R := R) (n := n) (η := η) (tm := tm) src tgt Z fun i => if i < a then e i else e' i
  simpa only [jn_eq] using this

lemma sg_gd3 {n' : Type} (src tgt Z : ι → Prop) (a b : ι) (e e' e'' : ι → n') :
    Sg R n 1 n' fun β v => Gd P R n η tm src tgt Z β (jn b (jn a (fun i => v (e i)) fun i => v (e' i)) fun i => v (e'' i)) := by
  have := sg_gd2 (P := P) (R := R) (n := n) (η := η) (tm := tm) src tgt Z b (fun i => if i < a then e i else e' i) e''
  simpa only [jn_eq] using this

section Base

variable [RowN n P] [RowN n R]

namespace Fr

variable (s : Fr P R n U η tm)

include s

lemma one : 1 ≤ n := one_le_two.trans s.two

lemma refl' {X : Type*} {T : ℕ → X → X → Prop} [RowN n T] (x : X) {k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : T k x x := RowN.refl h1 hn x

lemma dn {X : Type*} {T : ℕ → X → X → Prop} [RowN n T] {k l : ℕ} (h1 : 1 ≤ k) (hkl : k ≤ l) (hl : l ≤ n) {x y : X} (h : T l x y) : T k x y :=
  RowN.dn h1 hkl hl h

lemma tr {X : Type*} {T : ℕ → X → X → Prop} [RowN n T] {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y z : X} (a : T k x y) (b : T k y z) : T k x z :=
  RowN.tr h1 hk a b

lemma betO {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) (h : R 1 x z) : R 1 x y := rowOne_between s.pres s.one h1 h2 h

lemma respO {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : O} (h1 : x ≤ y) (h : R (k + 1) x z) (h2 : R k y z) :
    R (k + 1) x y := R3FirstLaws.row_succ_respects s.pres hk (show k ≤ n by omega) hk3 h1 h h2

lemma bet {x y z : ι} (h1 : x ≤ y) (h2 : y ≤ z) (h : P 1 x z) : P 1 x y := s.L.bet h1 h2 h

lemma resp {k : ℕ} (hk : 1 ≤ k) (hk3 : k + 1 ≤ n) {x y z : ι} (h1 : x ≤ y) (h : P (k + 1) x z) (h2 : P k y z) : P (k + 1) x y :=
  s.L.resp hk hk3 h1 h h2

lemma le' {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : ι} (h : P k x y) : x ≤ y := s.L.le (s.dn le_rfl h1 hk h)

lemma src {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind x :=
  principal_of_row s.pres s.one (s.dn le_rfl h1 hk h) l

lemma trg {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Ind y :=
  ⟨(zero_le.trans_lt l).ne', target_principal s.pres s.one h2 hk h l⟩

lemma srcP {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : ι} (h : P k x y) (l : x < y) : Ind (η x) := s.L.src (s.dn le_rfl h1 hk h) l

lemma trgP {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) {x y : ι} (h : P k x y) (l : x < y) : Ind (η y) :=
  s.L.trg (s.dn one_le_two h2 hk h) l

lemma lim {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) {x y : O} (h : R k x y) (l : x < y) : Order.IsSuccLimit x :=
  strict_row_source_isLimit s.pres h1 hk l h

omit s in
lemma tm_nil (F : Frame U η tm) {i : ι} (h0 : η i = 0) : tm i = [] := by
  by_contra ne
  have := F.ab.pos (F.ind i) ne
  rw [F.sum, h0] at this; exact this.false

lemma ab {E : ι → Prop} {e : ι → O} (c : Cve P R n η tm E e) : Ab (fun i => Ind (η i)) e := fun i hi =>
  ⟨pos_iff_ne_zero.2 (c.ind i hi).1, fun j hj ij => (c.ind j hj).absorb (c.mono ij)⟩

lemma ind_back {E : ι → Prop} {e : ι → O} (c : Cve P R n η tm E e) {i : ι} (h : Ind (e i)) : Ind (η i) := by
  by_contra no
  by_cases h0 : η i = 0
  · refine h.1 ?_
    rw [← c.sum i, hat, tm_nil s.F h0]; simp
  obtain ⟨a, b, l1, l2, e'⟩ : ∃ a b, a < η i ∧ b < η i ∧ a + b = η i := by
    by_contra h'
    push Not at h'
    exact no ⟨h0, isPrincipal_add_iff_add_lt_ne_self.2 fun a ha b hb => h' a b ha hb⟩
  obtain ⟨a, ha, b, hb, l1, l2, e'⟩ := s.F.cl _ (s.F.mem i) ⟨a, b, l1, l2, e'⟩
  obtain ⟨j, rfl⟩ := (s.F.rng a).1 ha
  obtain ⟨l, rfl⟩ := (s.F.rng b).1 hb
  have := s.F.hat_add (s.ab c) e'
  rw [c.sum, c.sum, c.sum] at this
  exact isPrincipal_add_iff_add_lt_ne_self.1 h.2 _ (c.mono (s.F.inc.lt_iff_lt.1 l1)) _ (c.mono (s.F.inc.lt_iff_lt.1 l2)) this

/-- **Putting a covering together** from places of the indecomposable points. -/
theorem tidy {E : ι → Prop} {G : ι → O} (hG : Ab (fun i => Ind (η i)) G)
    (row : ∀ i x, E x → Ind (η i) → i < x → G i < hat tm G x → ∀ k, 1 ≤ k → k ≤ n → P k i x → R k (G i) (hat tm G x)) :
    ∃ e, Cve P R n η tm E e ∧ (∀ i, e i ≤ hat tm G i) ∧ ∀ i, (∀ t ∈ tm i, Ind (G t)) → e i = hat tm G i := by
  have F := s.F
  let H : ι → O := fun i => lead (G i)
  have G0 : ∀ i, Ind (η i) → G i ≠ 0 := fun i hi => (hG i hi).1.ne'
  have hH : Ab (fun i => Ind (η i)) H := fun i hi => ⟨lead_pos _, fun j hj ij =>
    ind_lead.absorb ((lead_le (G0 i hi)).trans_lt (lt_lead (G0 j hj) ((hG i hi).2 j hj ij)))⟩
  have HG : ∀ x, hat tm H x ≤ hat tm G x := fun x => hat_le_hat fun t ht => lead_le (G0 t (F.ind x t ht))
  have Hlt : ∀ i x, i < x → hat tm H i < hat tm H x := fun i x ix => F.hat_lt (fun _ h => h) hH (F.ind i) (F.ind x) ix
  refine ⟨hat tm H, ⟨fun i j ij => Hlt i j ij, fun i hi => by rw [F.hat_ind hi]; exact ind_lead, fun i => ?_, fun i j k Ej k1 kn r => ?_⟩, HG,
    fun i hi => ?_⟩
  · unfold hat; congr 1
    exact List.map_congr_left fun t ht => F.hat_ind (F.ind i t ht) H
  · rcases (s.le' k1 kn r).eq_or_lt with rfl | ij
    · exact s.refl' _ k1 kn
    have hi : Ind (η i) := s.srcP k1 kn r ij
    have l : G i < hat tm G j := by
      have := F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind j) ij
      rwa [F.hat_ind hi] at this
    have r' := row i j Ej hi ij l k k1 kn r
    have pi := s.src k1 kn r' l
    have ei : hat tm H i = G i := (F.hat_ind hi H).trans (lead_of_principal pi.1 pi.2)
    have l' := Hlt i j ij
    rw [ei] at l' ⊢
    rcases k1.lt_or_eq with k2 | rfl
    · have hj : Ind (η j) := s.trgP k2 kn r ij
      have e : hat tm G j = G j := F.hat_ind hj G
      have pj := (s.trg k2 kn r' l).2
      rw [F.hat_ind hj]; rw [e] at r' pj
      rwa [show H j = G j from lead_of_principal (G0 j hj) pj]
    · exact s.betO l'.le (HG j) r'
  · unfold hat; congr 1
    exact List.map_congr_left fun t ht => lead_of_principal (hi t ht).1 (hi t ht).2

end Fr

namespace Cx

variable {f : ι → O} (s : Cx P R n U f η tm)

include s

/-- `G` gives new places to the indecomposable points, none higher and one lower. Then `f` is not minimal, if the rows are kept (1) from the
points that moved, (2) from the others in the rows `k ≥ 2`, to the points that moved. -/
theorem glue (G : ι → O) (hG : Ab (fun i => Ind (η i)) G)
    (le : ∀ i, Ind (η i) → G i ≤ f i) (c : ι) (hc : Ind (η c)) (lt : G c < f c)
    (mv : ∀ i x, Ind (η i) → i < x → G i < f i → ∀ k, 1 ≤ k → k ≤ n → P k i x → R k (G i) (hat tm G x))
    (fx : ∀ i x, Ind (η i) → Ind (η x) → i < x → G i = f i → G x < f x →
      ∀ k, 2 ≤ k → k ≤ n → P k i x → R k (G i) (G x)) : False := by
  have hle : ∀ x, hat tm G x ≤ f x := fun x => by
    rw [← s.m.1.sum x]; exact hat_le_hat fun t ht => le t (s.F.ind x t ht)
  obtain ⟨e, ce, h1, -⟩ := s.tidy (E := fun _ => True) hG fun i x _ hi ix l k k1 kn r => by
    rcases (le i hi).lt_or_eq with l' | e
    · exact mv i x hi ix l' k k1 kn r
    have cv := s.m.1.row _ _ k k1 kn r
    rcases k1.lt_or_eq with k2 | rfl
    · have hx := s.trgP k2 kn r ix
      rw [s.F.hat_ind hx]
      rcases (le x hx).lt_or_eq with l'' | e'
      · exact fx i x hi hx ix e l'' k k2 kn r
      · rw [e, e']; exact cv
    · rw [e] at l ⊢; exact s.betO l.le (hle x) cv
  refine (s.m.2 e ce (fun i => (h1 i).trans (hle i)) c).not_gt ((h1 c).trans_lt ?_)
  rwa [s.F.hat_ind hc]

lemma mono {i j : ι} (h : i < j) : f i < f j := s.m.1.mono h

lemma mono' {i j : ι} (h : i ≤ j) : f i ≤ f j := s.m.1.mono.monotone h

lemma cov {i j : ι} {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (r : P k i j) : R k (f i) (f j) := s.m.1.row _ _ k k1 kn r

lemma ind {i : ι} (h : Ind (η i)) : Ind (f i) := s.m.1.ind _ h

lemma indb {i : ι} (h : Ind (f i)) : Ind (η i) := s.toFr.ind_back s.m.1 h

lemma heq (x : ι) : hat tm (fun i => f i) x = f x := s.m.1.sum x

lemma hat_lt {D : ι → Prop} {g : ι → O} (h : Ab (fun i => D i ∧ Ind (η i)) g) {i x : ι} (hi : D i ∧ Ind (η i))
    (hx : ∀ t ∈ tm x, D t) (ix : i < x) : g i < hat tm g x := by
  have := s.F.hat_lt (fun _ h => h.2) h (i := i) (x := x) (by simpa [s.F.tm_ind hi.2] using hi)
    (fun t ht => ⟨hx t ht, s.F.ind x t ht⟩) ix
  rwa [s.F.hat_ind hi.2] at this

/-- From a point that is at its old place, to a point that is there or has moved down with its terms. -/
lemma keep {D : ι → Prop} {g : ι → O} (h : Ab (fun i => D i ∧ Ind (η i)) g) {i x : ι} (hi : D i ∧ Ind (η i))
    (hx : ∀ t ∈ tm x, D t) (ix : i < x) (le : ∀ t ∈ tm x, g t ≤ f t) (e : g i = f i)
    (ex : Ind (η x) → g x = f x) {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) (r : P k i x) : R k (g i) (hat tm g x) := by
  have c := s.cov k1 kn r
  rcases k1.lt_or_eq with k2 | rfl
  · have hx := s.trgP k2 kn r ix
    rw [s.F.hat_ind hx, e, ex hx]; exact c
  · rw [← e] at c
    refine s.betO (s.hat_lt h hi hx ix).le ?_ c
    rw [← s.heq x]; exact hat_le_hat le

/-- **Lowering a part.** `Z` is an initial part of `U`; `g` gives new places to its indecomposable points, the others stay. -/
theorem lower {Z : ι → Prop} (hZ : ∀ i j, i ≤ j → Z j → Z i) {g : ι → O} (hg : Ab (fun i => Z i ∧ Ind (η i)) g)
    (le : ∀ i, Z i → Ind (η i) → g i ≤ f i) {c : ι} (hc : Z c) (hc' : Ind (η c)) (lt : g c < f c)
    (inn : ∀ i x, Z x → Ind (η i) → i < x → ∀ k, 1 ≤ k → k ≤ n → P k i x → (2 ≤ k ∨ g i < f i) →
      R k (g i) (hat tm g x))
    (out : ∀ i x, Z i → ¬ Z x → Ind (η i) → i < x → g i < f i → ∀ k, 1 ≤ k → k ≤ n → P k i x →
      k = 1 ∧ R 1 (g i) (f x)) : False := by
  let G : ι → O := fun i => if Z i then g i else f i
  have Gp : ∀ i, Z i → G i = g i := fun i h => if_pos h
  have Gn : ∀ i, ¬ Z i → G i = f i := fun i h => if_neg h
  have Gle : ∀ i, Ind (η i) → G i ≤ f i := fun i hi => by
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
  refine s.glue G hG Gle c hc' (by rwa [Gp c hc]) ?_ ?_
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

lemma pg_link {n' : Type} (hn : 1 ≤ n) (lk : ι → Prop) (e : ι → n') :
    Pg R n 1 n' fun β v => ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → v (e i) < z () → R 1 (v (e i)) (z ()) := by
  refine Pg.all fun i => Pg.imp _ fun _ => ?_
  refine Pg.congr (Pg.all_of_sg (κ := Unit) (F := fun _ v => v (Sum.inl (e i)) < v (Sum.inr ()) →
    R 1 (v (Sum.inl (e i))) (v (Sum.inr ()))) ?_) fun _ _ _ _ => Iff.rfl
  refine Sg.congr (Sg.or (Sg.lt (.inl (e i)) (.inr ())).zero_not
    (Sg.row (R := R) (n := n) (k := 1) hn (.inl (e i)) (.inr ()))) fun _ _ _ _ => ?_
  tauto

lemma sg_down (hn : 1 ≤ n) (a b : ι) (lk : ι → Prop) : Sg R n 2 ι (Down P R n η tm a b lk) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd P R n η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)) ∧
    ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → R 1 (v (.inr i)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  exact Sg.and (sg_gd2 _ _ _ a Sum.inl Sum.inr).up (Sg.of_pg (pg_link hn lk Sum.inr))

lemma sg_down_one (a b : ι) : Sg R n 1 ι fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd P R n η tm (· < b) (· < b) (· < b) β (jn a v w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd P R n η tm (· < b) (· < b) (· < b) β (jn a (fun i => v (.inl i)) fun i => v (.inr i)))
    ?_).congr fun β v _ _ => Iff.rfl
  exact sg_gd2 _ _ _ a Sum.inl Sum.inr

namespace Cx

variable {f : ι → O} (s : Cx P R n U f η tm)

include s

/-- The old places are good. -/
lemma self_gd {src tgt Z : ι → Prop} {β : O} (h : ∀ x, tgt x → f x < β) {g : ι → O}
    (e : ∀ i, (Z i ∨ src i ∨ ∃ x, tgt x ∧ i ∈ tm x) → g i = f i) : Gd P R n η tm src tgt Z β g := by
  have hh : ∀ x, tgt x → hat tm g x = f x := fun x hx => by
    rw [← s.heq x]; unfold hat; congr 1
    exact List.map_congr_left fun t ht => e t (.inr (.inr ⟨x, hx, ht⟩))
  refine ⟨(s.toFr.ab s.m.1).mono (fun i hi => hi.2) |>.congr fun i hi => (e i (.inl hi.1)).symm, fun x hx => ?_⟩
  rw [hh x hx]
  exact ⟨h x hx, fun i hi k r => by rw [e i (.inr (.inl hi.1))]; exact s.cov (by omega) (by omega) r⟩

lemma old_lt {a : ι} (h : Ind (η a)) (i : ι) : old (fun i => f i) a i < f a := by
  unfold old; split
  · exact s.mono ‹_›
  · exact pos_iff_ne_zero.2 (s.ind h).1

lemma old_lt' {a : ι} {β : O} (h0 : 0 < β) (h : ∀ i < a, f i < β) (i : ι) : old (fun i => f i) a i < β := by
  unfold old; split
  · exact h i ‹_›
  · exact h0

/-- `[a, b)` moves below `f a`, if every relation from there to a later point is one of row one and `f a ≤₁` that point. -/
lemma absurd_down {a b : ι} (ab : a < b) (ha : Ind (η a)) {lk : ι → Prop} {w : ι → O} (hw : ∀ j, w j < f a)
    (g : Gd P R n η tm (· < b) (· < b) (· < b) (f a) (jn a (old (fun i => f i) a) w))
    (out : ∀ i x, a ≤ i → i < b → b ≤ x → Ind (η i) → ∀ k, 1 ≤ k → k ≤ n → P k i x →
      k = 1 ∧ R 1 (w i) (f x)) : False := by
  have low : ∀ i, i < a → jn a (old (fun i => f i) a) w i = f i := fun i h => by simp [jn, old, h]
  have hig : ∀ i, ¬ i < a → jn a (old (fun i => f i) a) w i = w i := fun i h => by simp [jn, h]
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
theorem row_one {a b : ι} (ab : a < b) (r : R 1 (f a) (f b)) : P 1 a b := by
  have n1 : 1 ≤ n := one_le_two.trans s.two
  by_contra no
  obtain ⟨b, ⟨ab, r, no⟩, first⟩ := exmin (p := fun b => a < b ∧ R 1 (f a) (f b) ∧ ¬ P 1 a b) ⟨b, ab, r, no⟩
  have ha : Ind (η a) := s.indb (s.src le_rfl n1 r (s.mono ab))
  have early : ∀ i, a ≤ i → i < b → P 1 a i := fun i ai ib => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ le_rfl n1
    · by_contra h
      exact first i ib ⟨ai, s.betO (s.mono ai).le (s.mono ib).le r, h⟩
  have a0 : 0 < f a := pos_iff_ne_zero.2 (s.ind ha).1
  have up : ∀ i, old (fun i => f i) b i < f b := s.old_lt' (a0.trans (s.mono ab)) fun i hi => s.mono hi
  obtain ⟨w, hw, g⟩ := (Sg.transfer s.pres le_rfl n1 (sg_down_one (P := P) (R := R) (η := η) (tm := tm) a b) a0 r (s.old_lt ha)).2
    ⟨_, up, s.self_gd (fun x hx => s.mono hx) fun i hi => by
      have hib : i < b := by
        rcases hi with h | h | ⟨x, hx, h⟩
        · exact h
        · exact h
        · exact (s.F.tm_le h).trans_lt hx
      by_cases h : i < a <;> simp [jn, old, h, hib]⟩
  refine s.absurd_down ab ha (lk := fun _ => False) hw g fun i x ai ib bx _ k k1 kn r' => (no ?_).elim
  exact s.tr le_rfl n1 (early i ai ib) (s.bet ib.le bx (s.dn le_rfl k1 kn r'))

omit s in
lemma sg_slide_in (a b : ι) (K : ι → Prop) : Sg R n 1 (ι ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    Gd P R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd P R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β
    (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i))) ?_).congr fun β v _ _ => Iff.rfl
  exact sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr

omit s in
lemma pg_slide (a b : ι) (K : ι → Prop) : Pg R n 2 ι (Slide P R n η tm a b K) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Ab (fun i => i < b ∧ Ind (η i)) (jn a (fun i => v (.inl i)) fun i => v (.inr i)) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd P R n η tm (fun i => i < a ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl i)) fun i => v (.inr i)) w)) ?_).congr fun β v _ _ => Iff.rfl
  have h0 := (sg_ab (R := R) (n := n) (fun i => i < b ∧ Ind (η i)) fun i => if i < a then (Sum.inl i : ι ⊕ ι) else Sum.inr i).zero_not
  refine ((Sg.up h0).or (sg_slide_in (P := P) (R := R) (η := η) (tm := tm) a b K)).congr fun β v _ _ => ?_
  simp only [jn_eq a v Sum.inl Sum.inr]; tauto

/-- **Row two.** -/
theorem row_two {a b : ι} (ab : a < b) (r : R 2 (f a) (f b)) : P 2 a b := by
  have n1 : 1 ≤ n := one_le_two.trans s.two
  have n2 := s.two
  by_contra no
  obtain ⟨b, ⟨ab, r, no⟩, first⟩ := exmin (p := fun b => a < b ∧ R 2 (f a) (f b) ∧ ¬ P 2 a b) ⟨b, ab, r, no⟩
  have ha : Ind (η a) := s.indb (s.src one_le_two n2 r (s.mono ab))
  have hb : Ind (η b) := s.indb (s.trg le_rfl n2 r (s.mono ab))
  have r1 : P 1 a b := s.row_one ab (s.dn le_rfl one_le_two n2 r)
  have a0 : 0 < f a := pos_iff_ne_zero.2 (s.ind ha).1
  have early : ∀ i, a ≤ i → i < b → P 1 i b → P 2 a i := fun i ai ib ri => by
    rcases ai.eq_or_lt with rfl | ai
    · exact s.refl' _ one_le_two n2
    · by_contra h
      exact first i ib ⟨ai, s.respO le_rfl n2 (s.mono ai).le r (s.cov le_rfl n1 ri), h⟩
  have inc : ∀ i x, a ≤ i → i < b → P 1 b x → ¬ P 2 i x := fun i x ai ib bx ix => by
    have i2 : P 2 i b := s.resp le_rfl n2 ib.le ix bx
    exact no (s.tr one_le_two n2 (early i ai ib (s.dn le_rfl one_le_two n2 i2)) i2)
  by_cases cr : ∃ i j, a ≤ i ∧ i < b ∧ b ≤ j ∧ P 2 i j
  · -- the points above `b` for row one move below `f b`
    obtain ⟨i, j, ai, ib, bj, ij⟩ := cr
    have stop : ¬ P 1 b j := fun t => inc i j ai ib t ij
    have aj : P 1 a j := s.tr le_rfl n1 (s.bet ai ib.le r1) (s.dn le_rfl one_le_two n2 ij)
    have hj : f a < f j := s.mono (ab.trans_le bj)
    let K : ι → Prop := fun x => P 1 b x
    have Kj : ∀ x, K x → x < j := fun x hx => lt_of_not_ge fun h => stop (s.bet bj h hx)
    have bK : ∀ x, K x → b ≤ x := fun x hx => s.le' le_rfl n1 hx
    have hZ : ∀ i j, i ≤ j → (j < b ∨ K j) → (i < b ∨ K i) := fun i j h hj => by
      by_cases h' : i < b
      · exact .inl h'
      · exact .inr (s.bet (not_lt.1 h') h (hj.resolve_left ((not_lt.1 h').trans h).not_gt))
    have tK : ∀ x, K x → ∀ t ∈ tm x, t < b ∨ K t := fun x hx t ht => hZ t x (s.F.tm_le ht) (.inr hx)
    let wK : ι → O := fun x => if K x then f x else 0
    have low : Slide P R n η tm a b K (f a) (old (fun i => f i) a) := by
      intro u hu hab
      have vlt : ∀ i, (Sum.elim (old (fun i => f i) a) u : ι ⊕ ι → O) i < f a := by
        rintro (i | i); exacts [s.old_lt ha i, hu i]
      refine (Sg.transfer s.pres le_rfl n1 (sg_slide_in (P := P) (R := R) (η := η) (tm := tm) a b K) a0 (s.cov le_rfl n1 aj) vlt).2
        ⟨wK, fun x => ?_, ?_⟩
      · dsimp only [wK]; split
        · exact s.mono (Kj x ‹_›)
        · exact a0.trans hj
      set g : ι → O := jn b (jn a (old (fun i => f i) a) u) wK with hg
      have g1 : ∀ i, i < b → g i = jn a (old (fun i => f i) a) u i := fun i h => by simp [hg, jn, h]
      have g2 : ∀ i, K i → g i = f i := fun i h => by simp [hg, jn, wK, h, (bK i h).not_gt]
      have g3 : ∀ i, i < a → g i = f i := fun i h => by simp [hg, jn, old, h, h.trans ab]
      have gu : ∀ i, i < b → ¬ i < a → g i = u i := fun i h h' => by simp [hg, jn, h, h']
      have gle : ∀ i, (i < b ∨ K i) → g i ≤ f i := fun i h => by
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
    have hi := (Pg.transfer s.pres one_le_two n2 (pg_slide (P := P) (R := R) (η := η) (tm := tm) a b K) a0 r (s.old_lt ha)).1 low
    have b0 := a0.trans (s.mono ab)
    have ej : ∀ i, i < b → jn a (old (fun i => f i) a) (old (fun i => f i) b) i = f i := fun i h => by
      by_cases h' : i < a <;> simp [jn, old, h, h']
    obtain ⟨w, hw, g⟩ := hi (old (fun i => f i) b) (s.old_lt hb)
      (((s.toFr.ab s.m.1).mono fun i hi => hi.2).congr fun i hi => (ej i hi.1).symm)
    set G : ι → O := jn b (jn a (old (fun i => f i) a) (old (fun i => f i) b)) w with hG
    have G1 : ∀ i, i < b → G i = f i := fun i h => by rw [hG]; unfold jn; rw [if_pos h]; exact ej i h
    have G2 : ∀ i, ¬ i < b → G i = w i := fun i h => by simp [hG, jn, h]
    have Kb : K b := s.refl' _ le_rfl n1
    refine s.lower hZ g.1 (fun i zi _ => ?_) (c := b) (.inr Kb) hb (by rw [G2 b (lt_irrefl b)]; exact hw b) ?_ ?_
    · by_cases h : i < b
      · exact (G1 i h).le
      · rw [G2 i h]; exact (hw i).le.trans (s.mono' (not_lt.1 h))
    · intro i x zx hi ix k k1 kn r' alt
      by_cases xb : x < b
      · have ib := ix.trans xb
        have : hat tm G x = f x := by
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
      exact (zx (.inr (s.tr le_rfl n1 (zi.resolve_left ib) (s.dn le_rfl k1 kn r')))).elim
  · -- `[a, b)` moves below `f a`
    push Not at cr
    let lk : ι → Prop := fun i => a ≤ i ∧ i < b ∧ P 1 i b
    have up : ∀ i, old (fun i => f i) b i < f b := s.old_lt hb
    obtain ⟨w, hw, g, l⟩ := (Sg.transfer s.pres one_le_two n2 (sg_down (P := P) (R := R) (η := η) (tm := tm) n1 a b lk) a0 r (s.old_lt ha)).2
      ⟨_, up, s.self_gd (fun x hx => s.mono hx) fun i hi => by
        have hib : i < b := by
          rcases hi with h | h | ⟨x, hx, h⟩
          · exact h
          · exact h
          · exact (s.F.tm_le h).trans_lt hx
        by_cases h : i < a <;> simp [jn, old, h, hib], by
        rintro i ⟨ai, ib, ri⟩ z hz iz
        rw [show old (fun i => f i) b i = f i by simp [old, ib]] at iz ⊢
        exact s.betO iz.le (hz ()).le (s.cov le_rfl n1 ri)⟩
    have al := s.lim one_le_two n2 r (s.mono ab)
    refine s.absurd_down ab ha (lk := lk) hw g fun i x ai ib bx _ k k1 kn r' => ?_
    have k0 : k = 1 := by
      by_contra h
      exact cr i x ai ib bx (s.dn one_le_two (by omega) kn r')
    subst k0
    have r2 := s.bet ib.le bx r'
    refine ⟨rfl, s.tr le_rfl n1 (y := f a) ?_ (s.cov le_rfl n1 (s.tr le_rfl n1 (s.bet ai ib.le r1) r'))⟩
    refine rowOne_right_at_limit s.pres n1 (hw i) (fun p hp => ⟨_, al.succ_lt hp, Order.lt_succ p⟩) fun d id da => ?_
    rcases id.eq_or_lt with rfl | id
    · exact s.refl' _ le_rfl n1
    · exact l i ⟨ai, ib, r2⟩ (fun _ => d) (fun _ => da) id

end Cx

end Base

section Three

variable [RowN 3 P] [RowN 3 R]

section Def

lemma sg_gd4 {n' : Type} (src tgt Z : ι → Prop) (a b c : ι) (e e' e'' e3 : ι → n') : Sg R 3 1 n' fun β v =>
    Gd P R 3 η tm src tgt Z β (jn c (jn b (jn a (fun i => v (e i)) fun i => v (e' i)) fun i => v (e'' i)) fun i => v (e3 i)) := by
  have := sg_gd3 (P := P) (R := R) (n := 3) (η := η) (tm := tm) src tgt Z b c (fun i => if i < a then e i else e' i) e'' e3
  simpa only [jn_eq] using this

lemma pg_phiB (a b : ι) (K : ι → Prop) (y : ι) : Pg R 3 2 (ι ⊕ ι) (PhiB P R η tm a b K y) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Ab (fun i => i < y ∧ Ind (η i))
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) →
    ∃ w : ι → O, (∀ j, w j < β) ∧ Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
      (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w)) ?_).congr
    fun β v _ _ => Iff.rfl
  have h0 := (sg_ab (R := R) (n := 3) (fun i => i < y ∧ Ind (η i))
    fun i => if i < b then (Sum.inl (if i < a then Sum.inl i else Sum.inr i) : (ι ⊕ ι) ⊕ ι) else Sum.inr i).zero_not
  have h1 : Sg R 3 1 ((ι ⊕ ι) ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
      Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
        (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w) := by
    refine (Sg.ex (κ := ι) (F := fun β v => Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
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

lemma pg_phi (a b : ι) (K : ι → Prop) : Pg R 3 2 (ι ⊕ ι) (Phi P R η tm a b K) := by
  refine Pg.and (Pg.of_sg (sg_gd2 _ _ _ a Sum.inl Sum.inr)) (Pg.and ?_ (Pg.and ?_ ?_))
  · exact (pg_link (by omega) (fun i => a ≤ i ∧ i < b ∧ P 1 i b) Sum.inr).up
  · refine Pg.all fun i => Pg.imp _ fun _ => ?_
    refine (Pg.all_of_sg (κ := Unit) (F := fun β v => ∃ z : Unit → O, (∀ j, z j < β) ∧ (v (Sum.inr ()) < z () ∧
      R 2 (v (Sum.inl (Sum.inr i))) (z ()))) ?_).congr fun β v _ _ => Iff.rfl
    exact Sg.ex_of_pg (κ := Unit) (F := fun _ v => v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧
      R 2 (v (Sum.inl (Sum.inl (Sum.inr i)))) (v (Sum.inr ()))) (Sg.zero_not ((Sg.lt _ _).and (Sg.row (by omega) _ _)))
  · exact Pg.all fun y => Pg.imp _ fun _ => pg_phiB a b K y

lemma sg_psi (a b : ι) (K link : ι → Prop) : Sg R 3 2 (ι ⊕ ι) (Psi P R η tm a b K link) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd P R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) ∧
    ∀ j, link j → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr j) < z () → R 1 (v (.inr j)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  exact Sg.and (sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr).up
    (Sg.of_pg (pg_link (by omega) link Sum.inr))

/-- Without links one block is enough. -/
lemma sg_psi_one (a b : ι) (K link : ι → Prop) (hl : ∀ j, ¬ link j) : Sg R 3 1 (ι ⊕ ι) (Psi P R η tm a b K link) := by
  refine (Sg.ex (κ := ι) (F := fun β v => Gd P R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) β
      (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)))
    (sg_gd3 _ _ _ a b (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inl (Sum.inr i)) Sum.inr)).congr fun β v _ _ => ?_
  simp only [Psi, hl, false_imp_iff, implies_true, and_true]; rfl

lemma pg_sen (a b : ι) (K link : ι → Prop) : Pg R 3 3 ι (Sen P R η tm a b K link) := by
  refine (Pg.all_of_sg (κ := ι) (F := fun β v => Phi P R η tm a b K β v → Psi P R η tm a b K link β v) ?_).congr fun β v _ _ => Iff.rfl
  exact (Sg.or (pg_phi (P := P) (R := R) (η := η) (tm := tm) a b K) (sg_psi a b K link)).congr fun β v _ _ => by tauto

end Def

/-- Some places `g` are the old ones, the others are lower: relations from the old ones are kept. -/
lemma part_gd (s : Cx P R 3 U f η tm) {src tgt Z : ι → Prop} {β : O} {g : ι → O} (h : Ab (fun i => Z i ∧ Ind (η i)) g)
    (tZ : ∀ x, tgt x → ∀ t ∈ tm x, Z t) (sZ : ∀ i, src i → Z i) (le : ∀ i, Z i → g i ≤ f i) (es : ∀ i, src i → g i = f i)
    (et : ∀ x, tgt x → g x = f x) (lt : ∀ x, tgt x → f x < β) : Gd P R 3 η tm src tgt Z β g := by
  refine ⟨h, fun x hx => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt ?_ (lt x hx)
    rw [← s.heq x]; exact hat_le_hat fun t ht => le t (tZ x hx t ht)
  · rintro i ⟨hi, pi, ix⟩ k r
    exact s.keep h ⟨sZ i hi, pi⟩ (tZ x hx) ix (fun t ht => le t (tZ x hx t ht)) (es i hi) (fun _ => et x hx) (by omega) (by omega) r

lemma gd_row {src tgt Z : ι → Prop} {β : O} {g : ι → O} (h : Gd P R 3 η tm src tgt Z β g) {i x : ι} (hx : tgt x) (hi : src i)
    (pi : Ind (η i)) (ix : i < x) {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3) (r : P k i x) : R k (g i) (hat tm g x) := by
  have := (h.2 x hx).2 i ⟨hi, pi, ix⟩ ⟨k - 1, by omega⟩
  simp only [show k - 1 + 1 = k by omega] at this
  exact this r

/-- `x ≤₁ z` for all later `z` below a limit `L`. -/
lemma one_lim (s : Cx P R 3 U f η tm) {x L : O} (xL : x < L) (hL : Order.IsSuccLimit L)
    (h : ∀ z < L, x < z → R 1 x z) : R 1 x L := by
  refine rowOne_right_at_limit s.pres (show 1 ≤ 3 by omega) xL (fun p hp => ⟨_, hL.succ_lt hp, Order.lt_succ p⟩) fun d id da => ?_
  rcases id.eq_or_lt with rfl | id
  · exact s.refl' _ le_rfl (by omega)
  · exact h d da id

variable {a b : ι}

namespace Spur

variable {f : ι → O} (s : Spur P R U f η tm a b)

include s

local notation "φ" => fun i => f i

lemma flt : f a < f b := s.mono s.ab

lemma alim : Order.IsSuccLimit (f a) := s.lim (k := 3) (by omega) le_rfl s.up s.flt

lemma pos : 0 < f a := s.alim.bot_lt

lemma blim : Order.IsSuccLimit (f b) :=
  strict_higher_row_target_isLimit s.pres (by omega : 2 ≤ 3) (show 3 ≤ 3 by omega) s.flt s.up

/-- An edge from `[a, b)` to a point of `K`. -/
lemma edge {K : ι → Prop} (hK : Init P b K) {i j : ι} (hai : a ≤ i) (hib : i < b) (hj : K j) {k : ℕ} (h1 : 1 ≤ k)
    (h3 : k ≤ 3) (h : P k i j) : P 1 i b ∧ P 2 a i ∧ (2 ≤ k → P 2 i b) ∧ (3 ≤ k → Bound P a K j) := by
  have bj := hK.one j hj
  have hbj := s.le' (by omega) (by omega) bj
  have r1 : P 1 i b := s.bet hib.le hbj (s.dn le_rfl h1 h3 h)
  have r2 : 2 ≤ k → P 2 i b := fun hk => s.resp le_rfl (by omega) hib.le (s.dn (by omega) hk h3 h) bj
  refine ⟨r1, s.resp le_rfl (by omega) hai s.ab2 r1, r2, fun k3 => ?_⟩
  have r3 : P 3 a i := s.first i hib (s.respO (by omega) (by omega) (s.mono' hai) s.up (s.cov (by omega) (by omega) (r2 (by omega))))
  exact ⟨hj, s.tr (by omega) (by omega) r3 (s.dn (by omega) k3 h3 h)⟩

lemma hZ {K : ι → Prop} (hK : Init P b K) (i j : ι) (h : i ≤ j) (hj : j < b ∨ K j) : i < b ∨ K i := by
  by_cases h' : i < b
  · exact .inl h'
  · exact .inr (hK.down i j (not_lt.1 h') h (hj.resolve_left ((not_lt.1 h').trans h).not_gt))

lemma bound_lt {K : ι → Prop} (hK : Init P b K) {y : ι} (hy : Bound P a K y) : b < y :=
  lt_of_le_of_ne (s.le' (by omega) (by omega) (hK.one y hy.1)) fun e => s.nab (by rw [e]; exact hy.2)

lemma blkZ {K : ι → Prop} (hK : Init P b K) {y : ι} (hy : Bound P a K y) (i j : ι) (h : i ≤ j)
    (hj : j < y ∨ Blk P K y j) : i < y ∨ Blk P K y i := by
  by_cases h' : i < y
  · exact .inl h'
  · have hj := hj.resolve_left ((not_lt.1 h').trans h).not_gt
    exact .inr ⟨hK.down i j ((s.bound_lt hK hy).le.trans (not_lt.1 h')) h hj.1, s.bet (not_lt.1 h') h hj.2⟩

/-- **The filling.** If `Phi` holds for new places `p` of `[a, b)` below `f a`, all of `K` finds a place at or below the
old one; only the points that go with a bound point move. -/
lemma fill {K : ι → Prop} (hK : Init P b K) {p : ι → O} (hp : ∀ i, p i < f a)
    (h : Phi P R η tm a b K (f a) (Sum.elim (old φ a) p)) :
    ∃ w : ι → O, (∀ j, K j → w j ≤ f j) ∧ (∀ j, ¬ K j → w j = 0) ∧
      (∀ j, K j → (∀ y, Bound P a K y → ¬ P 1 y j) → w j = f j) ∧
      ∀ E, (∀ j, K j → f j < E) →
        Gd P R 3 η tm (fun i => i < b ∨ K i) K (fun i => i < b ∨ K i) E (jn b (jn a (old φ a) p) w) := by
  obtain ⟨g0, g1, g2, g3⟩ := h
  simp only [Sum.elim_inl, Sum.elim_inr] at g0 g1 g2
  set p0 : ι → O := jn a (old φ a) p with hp0
  have p0lt : ∀ i, p0 i < f a := fun i => by
    simp only [hp0, jn]; split
    · exact s.old_lt s.ha i
    · exact hp i
  have low : ∀ i, i < a → p0 i = f i := fun i h => by simp [hp0, jn, old, h]
  have mid : ∀ i, ¬ i < a → p0 i = p i := fun i h => by simp [hp0, jn, h]
  have p0le : ∀ i, p0 i ≤ f i := fun i => by
    by_cases h : i < a
    · exact (low i h).le
    · exact (p0lt i).le.trans (s.mono' (not_lt.1 h))
  have bge : ∀ j, K j → b ≤ j := fun j hj => s.le' (by omega) (by omega) (hK.one j hj)
  -- the copies below a bound point
  have copies : ∀ y, Bound P a K y → ∃ w : ι → O, (∀ j, w j < f y) ∧
      Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) (f y)
        (jn y (jn b p0 (old φ y)) w) := by
    intro y hy
    have by' := s.bound_lt hK hy
    have ay := s.ab.trans by'
    have ay2 : R 2 (f a) (f y) := s.cov (by omega) (by omega) (s.dn (by omega) (by omega) le_rfl hy.2)
    have iy : Ind (η y) := s.trgP (by omega) le_rfl hy.2 ay
    have vlt : ∀ i, (Sum.elim (old φ a) p : ι ⊕ ι → O) i < f a := by
      rintro (i | i); exacts [s.old_lt s.ha i, hp i]
    have h' := (Pg.transfer s.pres (by omega) (by omega) (pg_phiB (P := P) (R := R) (η := η) (tm := tm) a b K y) s.pos ay2 vlt).1 (g3 y hy)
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
      · rw [show jn b (jn a (old φ a) p) (old φ y) j = f j by simp [jn, old, jb, jy]]
        exact (s.ind pj).absorb ((p0le i).trans_lt (s.mono ij))
    · rw [show jn b (jn a (old φ a) p) (old φ y) i = f i by simp [jn, old, ib, iy']]
      refine ⟨pos_iff_ne_zero.2 (s.ind pi).1, fun j ⟨jy, pj⟩ ij => ?_⟩
      have jb : ¬ j < b := ((not_lt.1 ib).trans ij.le).not_gt
      rw [show jn b (jn a (old φ a) p) (old φ y) j = f j by simp [jn, old, jb, jy]]
      exact (s.ind pj).absorb (s.mono ij)
  choose! W W1 W2 using copies
  let Gy : ι → ι → O := fun y => jn y (jn b p0 (old φ y)) (W y)
  have Gy1 : ∀ y, b < y → ∀ i, i < b → Gy y i = p0 i := fun y h i hi => by simp [Gy, jn, hi, hi.trans h]
  have Gy2 : ∀ y i, ¬ i < b → i < y → Gy y i = f i := fun y i h h' => by simp [Gy, jn, old, h, h']
  have Gy3 : ∀ y i, ¬ i < y → Gy y i = W y i := fun y i h => by simp [Gy, jn, h]
  -- the least bound point below j for the first row
  let mv : ι → Prop := fun j => ∃ y, Bound P a K y ∧ P 1 y j
  have root : ∀ j, mv j → ∃ y, (Bound P a K y ∧ P 1 y j) ∧ ∀ y', Bound P a K y' → P 1 y' j → y ≤ y' := by
    intro j hj
    obtain ⟨y, h1, h2⟩ := exmin (p := fun y => Bound P a K y ∧ P 1 y j) hj
    exact ⟨y, h1, fun y' h3 h4 => not_lt.1 fun h => h2 y' h ⟨h3, h4⟩⟩
  choose! r r12 r3 using root
  have r1 : ∀ j, mv j → Bound P a K (r j) := fun j h => (r12 j h).1
  have r2 : ∀ j, mv j → P 1 (r j) j := fun j h => (r12 j h).2
  have rle : ∀ j, mv j → r j ≤ j := fun j h => s.le' (by omega) (by omega) (r2 j h)
  have blt : ∀ j, mv j → b < r j := fun j h => s.bound_lt hK (r1 j h)
  have same : ∀ i j, mv i → r i ≤ j → j ≤ i → mv j ∧ r j = r i := by
    intro i j hi h1 h2
    have h3 : P 1 (r i) j := s.bet h1 h2 (r2 i hi)
    have hj : mv j := ⟨_, r1 i hi, h3⟩
    have l := r3 j hj _ (r1 i hi) h3
    exact ⟨hj, le_antisymm l (r3 i hi _ (r1 j hj) (s.tr (by omega) (by omega) (s.bet l h1 (r2 j hj)) (r2 i hi)))⟩
  let w : ι → O := fun j => if K j then if mv j then W (r j) j else f j else 0
  have wmv : ∀ j, K j → mv j → w j = Gy (r j) j := fun j h h' => by
    rw [Gy3 _ _ (rle j h').not_gt]; simp only [w, h, h', if_true]
  have wst : ∀ j, K j → ¬ mv j → w j = f j := fun j h h' => by simp only [w, h, h', if_true, if_false]
  have wle : ∀ j, K j → w j ≤ f j := fun j h => by
    by_cases h' : mv j
    · rw [wmv j h h', Gy3 _ _ (rle j h').not_gt]
      exact (W1 _ (r1 j h') j).le.trans (s.mono' (rle j h'))
    · exact (wst j h h').le
  refine ⟨w, wle, fun j h => by simp only [w, h, if_false], fun j hj h => wst j hj fun ⟨y, h1, h2⟩ => h y h1 h2, fun E hE => ?_⟩
  set G : ι → O := jn b p0 w with hG
  have G1 : ∀ i, i < b → G i = p0 i := fun i h => by simp [hG, jn, h]
  have G2 : ∀ i, K i → G i = w i := fun i h => by simp [hG, jn, (bge i h).not_gt]
  have Gle : ∀ i, (i < b ∨ K i) → G i ≤ f i := fun i h => by
    rcases h with h | h
    · rw [G1 i h]; exact p0le i
    · rw [G2 i h]; exact wle i h
  have Gmv : ∀ j, K j → mv j → G j = Gy (r j) j := fun j h h' => (G2 j h).trans (wmv j h h')
  have Gst : ∀ j, K j → ¬ mv j → G j = f j := fun j h h' => (G2 j h).trans (wst j h h')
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
  have hle : ∀ x, K x → hat tm G x ≤ f x := fun x hx => by
    rw [← s.heq x]; exact hat_le_hat fun t ht => Gle t (tK x hx t ht)
  refine ⟨hab, fun x hx => ⟨(hle x hx).trans_lt (hE x hx), ?_⟩⟩
  rintro i ⟨zi, pi, ix⟩ k rk
  have glt := s.hat_lt hab (i := i) (x := x) ⟨zi, pi⟩ (tK x hx) ix
  have rk1 : P 1 i x := s.dn le_rfl (by omega) (by omega) rk
  have aj1 : P 1 a x := s.tr (by omega) (by omega) (s.dn le_rfl (by omega) (by omega) s.ab2) (hK.one x hx)
  have fa1 : R 1 (f a) (f x) := s.cov le_rfl (by omega) aj1
  -- the new place of a point of `[a, b)` is `≤₁ f a`
  have p1 : ¬ i < a → i < b → P 1 i b → R 1 (G i) (f a) := fun ia ib h => by
    rw [G1 i ib, mid i ia]
    exact one_lim s.toCx (hp i) s.alim fun z hz iz => g1 i ⟨not_lt.1 ia, ib, h⟩ (fun _ => z) (fun _ => hz) iz
  by_cases k0 : k.val = 0
  · rw [k0] at rk ⊢
    by_cases ib : i < b
    · refine s.betO glt.le (hle x hx) ?_
      by_cases ia : i < a
      · rw [G1 i ib, low i ia]; exact s.cov le_rfl (by omega) rk
      · exact s.tr (by omega) (by omega) (p1 ia ib (s.edge hK (not_lt.1 ia) ib hx le_rfl (by omega) rk).1) fa1
    have ki := zi.resolve_left ib
    by_cases mi : mv i
    · -- `i` goes with a bound point, and `x` belongs to its block
      have xb : Blk P K (r i) x := ⟨hx, s.tr (by omega) (by omega) (r2 i mi) rk1⟩
      have h1 := gd_row (W2 _ (r1 i mi)) (x := x) xb (.inr ⟨ki, r2 i mi⟩) pi ix le_rfl (by omega) rk
      rw [Gmv i ki mi]; rw [Gmv i ki mi] at glt
      refine s.betO glt.le (hat_le_hat fun t ht => ?_) h1
      have zt := tK x hx t ht
      by_cases tr' : t < r i
      · exact GGy _ (blt i mi) t tr' zt
      · have kt := zt.resolve_left ((blt i mi).le.trans (not_lt.1 tr')).not_gt
        have h3 : P 1 (r i) t := s.bet (not_lt.1 tr') (s.F.tm_le ht) xb.2
        have mt : mv t := ⟨_, r1 i mi, h3⟩
        have l := r3 t mt _ (r1 i mi) h3
        have e : r t = r i := le_antisymm l (r3 i mi _ (r1 t mt)
          (s.tr (by omega) (by omega) (s.bet l (not_lt.1 tr') (r2 t mt)) (r2 i mi)))
        rw [Gmv t kt mt, e]
    · refine s.betO glt.le (hle x hx) ?_
      rw [Gst i ki mi]; exact s.cov le_rfl (by omega) rk
  have px : Ind (η x) := s.trgP (k := k.val + 1) (by omega) (by omega) rk ix
  have rk2 : P 2 i x := s.dn (by omega) (by omega) (by omega) rk
  rw [s.F.hat_ind px]
  by_cases mx : mv x
  · rw [Gmv x hx mx]
    have xb : Blk P K (r x) x := ⟨hx, r2 x mx⟩
    by_cases ib : i < b
    · have := gd_row (W2 _ (r1 x mx)) (x := x) xb (.inl ib) pi ix (by omega) (by omega) rk
      rw [s.F.hat_ind px] at this
      rw [G1 i ib, ← Gy1 _ (blt x mx) i ib]; exact this
    have ki := zi.resolve_left ib
    by_cases ir : i < r x
    · have i2 : P 2 i (r x) := s.resp le_rfl (by omega) ir.le (s.dn (by omega) le_rfl (by omega) rk2) (r2 x mx)
      have i3 : P 3 a i := s.resp (by omega) (by omega) (s.ab.le.trans (not_lt.1 ib)) (r1 x mx).2 i2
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
      refine s.tr (by omega) (by omega) (y := f a) ?_ (s.cov (by omega) (by omega) (s.tr (by omega) (by omega) e2 rk))
      rw [G1 i ib, mid i ia]
      refine rowTwo_of_cofinal s.pres (show 2 ≤ 3 by omega) (hp i) fun y hy => ?_
      obtain ⟨z, h1, h2, h3⟩ := g2 i ⟨not_lt.1 ia, ib, e3 (by omega)⟩ (fun _ => y) fun _ => hy
      exact ⟨z (), h2, h1 (), h3⟩
    · have ki := zi.resolve_left ib
      have mi : ¬ mv i := fun ⟨y, h1, h2⟩ => mx ⟨y, h1, s.tr (by omega) (by omega) h2 rk1⟩
      rw [Gst i ki mi]; exact s.cov (by omega) (by omega) rk

/-- `Phi` holds for the old places in the ordinals below `f b`. -/
lemma phi_up {K : ι → Prop} (hK : Init P b K) {t : ι} (bt : P 1 b t)
    (cut : ∀ y j, Bound P a K y → K j → P 1 y j → j < t) :
    Phi P R η tm a b K (f b) (Sum.elim (old φ a) (old φ b)) := by
  have bpos : 0 < f b := s.pos.trans s.flt
  have ej : ∀ i, i < b → jn a (old φ a) (old φ b) i = f i := fun i h => by
    by_cases h' : i < a <;> simp [jn, old, h, h']
  have eb : ∀ i, i < b → old φ b i = f i := fun i h => by simp [old, h]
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
      (show 3 ≤ 3 by omega) s.flt s.up (max (q ()) (f i)) (max_lt (hq ()) (s.mono hi))
    refine ⟨fun _ => z, fun _ => h3, (le_max_left _ _).trans_lt h1, ?_⟩
    simp only [Sum.elim_inr, eb i hi]
    exact s.respO le_rfl (by omega) ((le_max_right _ _).trans h1.le) (s.cov (by omega) (by omega) h2) h4
  · intro y hy u hu hab
    simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
    have by' := s.bound_lt hK hy
    have ble : f b ≤ f t := s.mono' (s.le' (by omega) (by omega) bt)
    have st : Sg R 3 1 ((ι ⊕ ι) ⊕ ι) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
        Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
          (jn y (jn b (jn a (fun i => v (.inl (.inl i))) fun i => v (.inl (.inr i))) fun i => v (.inr i)) w) := by
      refine (Sg.ex (κ := ι) (F := fun β v => Gd P R 3 η tm (fun i => i < b ∨ Blk P K y i) (Blk P K y) (fun i => i < y ∨ Blk P K y i) β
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
    have bt' : ∀ j, Blk P K y j → j < t := fun j hj => cut y j hy hj.1 hj.2
    have yle : ∀ j, Blk P K y j → y ≤ j := fun j hj => s.le' (by omega) (by omega) hj.2
    have e1 : ∀ i, i < b → g i = f i := fun i h => by
      have : g i = jn a (old φ a) (old φ b) i := by simp [hg, jn, h, h.trans by']
      rw [this, ej i h]
    have e2 : ∀ i, ¬ i < b → i < y → g i = u i := fun i h h' => by simp [hg, jn, h, h']
    have e3 : ∀ i, Blk P K y i → g i = f i := fun i h => by simp [hg, jn, old, (yle i h).not_gt, bt' i h]
    have ely : ∀ i, i < y → g i = jn b (jn a (old φ a) (old φ b)) u i := fun i h => by simp [hg, jn, h]
    have gle : ∀ i, (i < y ∨ Blk P K y i) → g i ≤ f i := fun i h => by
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
lemma move_down {K link : ι → Prop} (hK : Init P b K) {t : ι} (bt : P 1 b t)
    (cut : ∀ y j, Bound P a K y → K j → P 1 y j → j < t) {E : O} (hE : ∀ j, K j → f j < E)
    (hl : ∀ j, link j → K j ∧ (∀ y, Bound P a K y → ¬ P 1 y j) ∧ R 1 (f j) E)
    (row : R 2 (f a) E ∨ (∀ j, ¬ link j) ∧ R 1 (f a) E)
    (out : ∀ i j : ι, K i → ¬ K j → i < j → ∀ k, 1 ≤ k → k ≤ 3 → P k i j → k = 1 ∧ link i ∧ P 1 b j) : False := by
  have E0 : 0 < E := (zero_le).trans_lt (hE b hK.self)
  have low : Sen P R η tm a b K link (f a) (old φ a) := by
    intro p hp hphi
    obtain ⟨w, h1, h0, h2, h3⟩ := s.fill hK hp hphi
    have big : Psi P R η tm a b K link E (Sum.elim (old φ a) p) := by
      refine ⟨w, fun j => ?_, h3 E hE, fun j hj z hz hjz => ?_⟩
      · by_cases h : K j
        · exact (h1 j h).trans_lt (hE j h)
        · rw [h0 j h]; exact E0
      · obtain ⟨kj, nb, r⟩ := hl j hj
        rw [h2 j kj nb] at hjz ⊢
        exact s.betO hjz.le (hz ()).le r
    have vlt : ∀ i, (Sum.elim (old φ a) p : ι ⊕ ι → O) i < f a := by
      rintro (i | i); exacts [s.old_lt s.ha i, hp i]
    rcases row with r | ⟨nl, r⟩
    · exact (Sg.transfer s.pres (by omega) (by omega) (sg_psi (P := P) (R := R) (η := η) (tm := tm) a b K link) s.pos r vlt).2 big
    · exact (Sg.transfer s.pres le_rfl (by omega) (sg_psi_one (P := P) (R := R) (η := η) (tm := tm) a b K link nl) s.pos r vlt).2 big
  have high := (Pg.transfer s.pres (by omega) (by omega) (pg_sen (P := P) (R := R) (η := η) (tm := tm) a b K link) s.pos s.up (s.old_lt s.ha)).1 low
  obtain ⟨w, w1, w3, w4⟩ := high (old φ b) (s.old_lt s.hb) (s.phi_up hK bt cut)
  simp only [Sum.elim_inl, Sum.elim_inr] at w3
  set G : ι → O := jn b (jn a (old φ a) (old φ b)) w with hG
  have G1 : ∀ i, i < b → G i = f i := fun i h => by
    have : G i = jn a (old φ a) (old φ b) i := by simp [hG, jn, h]
    rw [this]; by_cases h' : i < a <;> simp [jn, old, h, h']
  have G2 : ∀ i, ¬ i < b → G i = w i := fun i h => by simp [hG, jn, h]
  refine s.lower (s.hZ hK) w3.1 (fun i _ _ => ?_) (c := b) (.inr hK.self) s.hb (by rw [G2 b (lt_irrefl b)]; exact w1 b) ?_ ?_
  · by_cases h : i < b
    · exact (G1 i h).le
    · rw [G2 i h]; exact (w1 i).le.trans (s.mono' (not_lt.1 h))
  · intro i x zx hi ix k k1 k3 r _
    by_cases xb : x < b
    · have : hat tm G x = f x := by
        rw [← s.heq x]; unfold hat; congr 1
        exact List.map_congr_left fun t ht => G1 t ((s.F.tm_le ht).trans_lt xb)
      rw [this, G1 i (ix.trans xb)]; exact s.cov k1 k3 r
    · exact gd_row w3 (zx.resolve_left xb) (s.hZ hK i x ix.le zx) hi ix k1 k3 r
  · intro i x zi zx _ ix l k k1 k3 r
    have ib : ¬ i < b := fun h => by rw [G1 i h] at l; exact l.false
    obtain ⟨rfl, li, r1⟩ := out i x (zi.resolve_left ib) (fun h => zx (.inr h)) ix k k1 k3 r
    refine ⟨rfl, s.tr (by omega) (by omega) (y := f b) ?_ (s.cov le_rfl (by omega) r1)⟩
    rw [G2 i ib]
    exact one_lim s.toCx (w1 i) s.blim fun z hz iz => w4 i li (fun _ => z) (fun _ => hz) iz

/-- **There are no spurious row-three edges.** -/
theorem absurd' : False := by
  obtain ⟨t, bt, tmax⟩ : ∃ t : ι, P 1 b t ∧ ∀ i : ι, P 1 b i → i ≤ t := by
    have ne : (Finset.univ.filter fun i : ι => P 1 b i).Nonempty := ⟨b, by simpa using s.refl' _ le_rfl (by omega)⟩
    obtain ⟨t, ht, htm⟩ := Finset.exists_max_image _ (fun i : ι => i) ne
    exact ⟨t, by simpa using ht, fun i hi => htm i (by simpa using hi)⟩
  by_cases hc : ∃ y : ι, P 1 b y ∧ P 3 a y ∧ P 1 y t
  · -- a bound point that reaches the last point of the component of `b`
    obtain ⟨c, ⟨bc, ac3, ct⟩, cmin'⟩ := exmin hc
    have cmin : ∀ y : ι, P 1 b y → P 3 a y → P 1 y t → c ≤ y := fun y h1 h2 h3 =>
      not_lt.1 fun h => cmin' y h ⟨h1, h2, h3⟩
    have hbc : b < c := lt_of_le_of_ne (s.le' (by omega) (by omega) bc) fun e => s.nab (by rw [e]; exact ac3)
    refine s.move_down (K := fun j => P 1 b j ∧ j < c) (link := fun j => (P 1 b j ∧ j < c) ∧ P 1 j c)
      ⟨⟨s.refl' _ le_rfl (by omega), hbc⟩, fun j hj => hj.1, fun i j h1 h2 hj => ⟨s.bet h1 h2 hj.1, h2.trans_lt hj.2⟩⟩
      bc (fun y j _ hj _ => hj.2) (E := f c) (fun j hj => s.mono hj.2) ?_
      (.inl (s.cov (by omega) (by omega) (s.dn (by omega) (by omega) (by omega) ac3))) ?_
    · rintro j ⟨hj, jc⟩
      refine ⟨hj, fun y hy yj => ?_, s.cov le_rfl (by omega) jc⟩
      exact (cmin y hy.1.1 hy.2 (s.tr (by omega) (by omega) (s.tr (by omega) (by omega) yj jc) ct)).not_gt hy.1.2
    · intro i j hi hj ij k k1 k3 r
      have ij1 := s.dn le_rfl k1 k3 r
      have bj1 := s.tr (by omega) (by omega) hi.1 ij1
      have cj : c ≤ j := le_of_not_gt fun h => hj ⟨bj1, h⟩
      have cj1 : P 1 c j := s.bet cj (tmax j bj1) ct
      have ic1 : P 1 i c := s.bet hi.2.le cj ij1
      refine ⟨?_, ⟨hi, ic1⟩, bj1⟩
      by_contra hne
      have i2 : P 2 i c := s.resp le_rfl (by omega) hi.2.le (s.dn (by omega) (by omega) k3 r) cj1
      have i3 : P 3 a i := s.resp (by omega) (by omega) (s.ab.le.trans (s.le' (by omega) (by omega) hi.1)) ac3 i2
      exact (cmin i hi.1 i3 (s.tr (by omega) (by omega) ic1 ct)).not_gt hi.2
  · have hK : Init P b fun j : ι => P 1 b j :=
      ⟨s.refl' _ le_rfl (by omega), fun j hj => hj, fun i j h1 h2 hj => s.bet h1 h2 hj⟩
    have cut : ∀ y j : ι, Bound P a (fun j : ι => P 1 b j) y → P 1 b j → P 1 y j → j < t := by
      intro y j hy hj yj
      refine lt_of_le_of_ne (tmax j hj) ?_
      rintro rfl
      exact hc ⟨y, hy.1, hy.2, yj⟩
    by_cases he : ∃ e, f t < e ∧ R 1 (f a) e
    · -- `f a` reaches beyond the component of `b`
      obtain ⟨e, te, ae⟩ := he
      refine s.move_down hK (link := fun _ => False) bt cut (E := e)
        (fun j hj => (s.mono' (tmax j hj)).trans_lt te) (fun _ h => h.elim) (.inr ⟨fun _ h => h, ae⟩) ?_
      intro i j hi hj _ k k1 k3 r
      exact (hj (s.tr (by omega) (by omega) hi (s.dn le_rfl k1 k3 r))).elim
    · -- `[a, b)` moves below `f a`
      obtain ⟨p, hp, hphi⟩ := (Sg.transfer s.pres (by omega) (by omega)
        (Sg.ex_of_pg (κ := ι) (pg_phi (P := P) (R := R) (η := η) (tm := tm) a b fun j : ι => P 1 b j)) s.pos s.up (s.old_lt s.ha)).2
        ⟨old φ b, s.old_lt s.hb, s.phi_up hK bt cut⟩
      obtain ⟨w, w1, -, -, w3⟩ := s.fill hK hp hphi
      obtain ⟨E, hE⟩ : ∃ E, ∀ j, P 1 b j → f j < E :=
        ⟨f t + 1, fun j hj => Order.lt_add_one_iff.2 (s.mono' (tmax j hj))⟩
      have g := w3 E hE
      have g0 := hphi.1
      simp only [Sum.elim_inl, Sum.elim_inr] at g0
      set p0 : ι → O := jn a (old φ a) p with hp0
      have low : ∀ i, i < a → p0 i = f i := fun i h => by simp [hp0, jn, old, h]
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
          have i1 : P 1 i b := s.bet ib.le bx r1
          have ai : P 2 a i := s.resp le_rfl (by omega) (not_lt.1 ia) s.ab2 i1
          have ax : P 1 a x := s.tr (by omega) (by omega) (s.dn le_rfl (by omega) (by omega) ai) r1
          have tx : t < x := lt_of_not_ge fun h => zx (.inr (s.bet bx h bt))
          exact (he ⟨_, s.mono tx, s.cov le_rfl (by omega) ax⟩).elim
        · exact (zx (.inr (s.tr (by omega) (by omega) (zi.resolve_left ib) r1))).elim

end Spur

end Three

/-- **A minimal covering of a pattern of order 2 or 3 with addition adds no relation.** -/
theorem min_exact (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (F : Frame U η tm) (L : IsPat n η P) {f : ι → O}
    (m : CMin P R n η tm f) : ∀ i j k, 1 ≤ k → k ≤ n → (R k (f i) (f j) ↔ P k i j) := by
  have := L.rowN
  have := rowN_of_presents hR
  have s : Cx P R n U f η tm := ⟨⟨F, hR, n2, L⟩, m⟩
  intro i j k k1 kn
  refine ⟨fun r => ?_, m.1.row i j k k1 kn⟩
  have ij : i ≤ j := not_lt.1 fun h => (s.mono h).not_ge (presented_row_le hR kn r)
  rcases ij.eq_or_lt with rfl | ij
  · exact s.refl' _ k1 kn
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact s.row_one ij r
  · exact s.row_two ij r
  obtain rfl : n = 3 := by omega
  by_contra no
  obtain ⟨b, ⟨ab, rb, nb⟩, first⟩ := exmin (p := fun b => i < b ∧ R 3 (f i) (f b) ∧ ¬ P 3 i b) ⟨j, ij, r, no⟩
  have l := s.mono ab
  refine Spur.absurd' (a := i) (b := b) (P := P) (R := R) (U := U) (f := f) (η := η) (tm := tm)
    { toCx := s, ab := ab, ha := s.indb (s.src (by omega) le_rfl rb l), hb := s.indb (s.trg (by omega) le_rfl rb l)
      ab2 := s.row_two ab (s.dn (by omega) (by omega) le_rfl rb), nab := nb, up := rb
      first := fun c cb r => ?_ }
  by_contra h
  have ic : i ≤ c := not_lt.1 fun h => (s.mono h).not_ge (presented_row_le hR (show 3 ≤ 3 by omega) r)
  rcases ic.eq_or_lt with rfl | ic
  · exact h (s.refl' _ (by omega) le_rfl)
  · exact first c cb ⟨ic, r, h⟩

end LogicUnity.CrossRepo.RoadWallsAddPat
