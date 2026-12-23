import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabName

/-!
# The patterns of closed sets

Two closures are treated at once: `Cls true` is `Cl` (closed under the parts of the normal form), `Cls false` is `Ca` (Carlson's).

* `Sh k n φ`: the closure as a condition on facts. `sh_iff`: it says that the set of the points is closed.
* `CP k D`: D lists all facts, with signs; the points are listed in increasing order; the condition `Sh` holds; and D has a copy along ω. `cp_primrec`: this is
  primitive recursive.
* `cp_of_copy`, `cp_typ`: **the copies of these patterns are exactly the closed finite sets**, listed in increasing order, in every iterate. `typ_unique`: each
  is a copy of one pattern only.
* `Iso`, `iso_iff`: **two closed sets are copies of the same pattern if and only if they are isomorphic** for the eight relations.
* `least_cls`: the pattern of a closed set has a least copy.
* `srt`, `hs`: the least closed set of a list of names, in increasing order, as a primitive recursive function of the names.
-/

namespace LogicUnity.CrossRepo.MainMeasClos
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### The facts of a tuple -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The fact with code c is in range and true. -/
def fa (x : Fin n → (plus r h).Iter I) (c : Cd) : Prop := ∃ hc : In n c, yh r h x c hc

variable (x : Fin n → (plus r h).Iter I)

theorem fa_lt (a b c : Fin n) : fa r h x (0, a, b, c) ↔ x a < x b :=
  ⟨fun ⟨hc, t⟩ => (yh_low r h x hc (by norm_num)).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_low r h x (c := (0, a, b, c)) ⟨a.2, b.2, c.2⟩ (by norm_num)).mpr t⟩⟩
theorem fa_sum (a b c : Fin n) : fa r h x (1, a, b, c) ↔ iadd r h (x a) (x b) = x c :=
  ⟨fun ⟨hc, t⟩ => (yh_low r h x hc (by norm_num)).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_low r h x (c := (1, a, b, c)) ⟨a.2, b.2, c.2⟩ (by norm_num)).mpr t⟩⟩
theorem fa_closed (a b c : Fin n) : fa r h x (2, a, b, c) ↔ Closed r h (x a) :=
  ⟨fun ⟨hc, t⟩ => (yh_low r h x hc (by norm_num)).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_low r h x (c := (2, a, b, c)) ⟨a.2, b.2, c.2⟩ (by norm_num)).mpr t⟩⟩
theorem fa_one (a b c : Fin n) : fa r h x (3, a, b, c) ↔ x a = o1 r h :=
  ⟨fun ⟨hc, t⟩ => (yh_low r h x hc (by norm_num)).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_low r h x (c := (3, a, b, c)) ⟨a.2, b.2, c.2⟩ (by norm_num)).mpr t⟩⟩
theorem fa_ind (a b c : Fin n) : fa r h x (4, a, b, c) ↔ Ind r h (x a) :=
  ⟨fun ⟨hc, t⟩ => (yh_low r h x hc (by norm_num)).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_low r h x (c := (4, a, b, c)) ⟨a.2, b.2, c.2⟩ (by norm_num)).mpr t⟩⟩
theorem fa_tim (a b c : Fin n) : fa r h x (5, a, b, c) ↔ Tim r h (x a) (x b) (x c) :=
  ⟨fun ⟨hc, t⟩ => (yh_tim r h x hc rfl).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_tim r h x (c := (5, a, b, c)) ⟨a.2, b.2, c.2⟩ rfl).mpr t⟩⟩
theorem fa_mark (a b c : Fin n) : fa r h x (6, a, b, c) ↔ Mark r h (x a) :=
  ⟨fun ⟨hc, t⟩ => (yh_mark r h x hc rfl).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_mark r h x (c := (6, a, b, c)) ⟨a.2, b.2, c.2⟩ rfl).mpr t⟩⟩
theorem fa_next (a b c : Fin n) : fa r h x (7, a, b, c) ↔ Next r h (x a) (x b) :=
  ⟨fun ⟨hc, t⟩ => (yh_next r h x hc rfl).mp t, fun t => ⟨⟨a.2, b.2, c.2⟩, (yh_next r h x (c := (7, a, b, c)) ⟨a.2, b.2, c.2⟩ rfl).mpr t⟩⟩

theorem fa_zero (a : Fin n) : fa r h x (1, a, a, a) ↔ x a = o0 r h := by
  rw [fa_sum]
  constructor
  · intro e
    by_contra ne
    have := add_lt r h (a := x a) ne
    rw [e] at this; exact lt_irrefl _ this
  · intro e; rw [e, iadd_pt]; rfl

end

/-! ### Closure as a condition on facts -/

/-- The conditions that both closures share: 0 and 1 are there. -/
def Sh0 (n : ℕ) (φ : Cd → Prop) : Prop := (∃ a < n, φ (1, a, a, a)) ∧ ∃ a < n, φ (3, a, a, a)

/-- **Closed under the parts of the normal form, in facts.** -/
def ShT (n : ℕ) (φ : Cd → Prop) : Prop := Sh0 n φ ∧ (∀ p < n, φ (1, p, p, p) ∨ ∃ a < n, ∃ b < n, φ (4, b, b, b) ∧ φ (1, a, b, p)) ∧
  ∀ p < n, φ (4, p, p, p) → φ (2, p, p, p) ∨ ∃ x < n, ∃ m < n, φ (5, x, m, p)

/-- **Closed in Carlson's sense, in facts.** -/
def ShF (n : ℕ) (φ : Cd → Prop) : Prop := Sh0 n φ ∧ ∀ p < n, (φ (1, p, p, p) ∨ φ (4, p, p, p) ∧ (φ (2, p, p, p) ∨ φ (6, p, p, p))) ∨
  (∃ a < n, ∃ b < n, φ (0, a, p, a) ∧ φ (0, b, p, b) ∧ φ (1, a, b, p)) ∨ ∃ x < n, ∃ m < n, φ (0, x, p, x) ∧ φ (0, m, p, m) ∧ φ (5, x, m, p)

/-- The two conditions. -/
def Sh (k : Bool) (n : ℕ) (φ : Cd → Prop) : Prop := (k = true → ShT n φ) ∧ (k = false → ShF n φ)

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- **The two closures.** -/
def Cls (k : Bool) (S : Set ((plus r h).Iter I)) : Prop := (k = true → Cl r h S) ∧ (k = false → Ca r h S)

theorem cls_ca {k : Bool} {S : Set ((plus r h).Iter I)} (H : Cls r h k S) : Ca r h S := by
  cases k
  exacts [H.2 rfl, cl_ca r h (H.1 rfl)]

theorem cl_cls (k : Bool) {S : Set ((plus r h).Iter I)} (H : Cl r h S) : Cls r h k S := ⟨fun _ => H, fun _ => cl_ca r h H⟩

theorem ex_range {x : Fin n → (plus r h).Iter I} {P : ℕ → Prop} {Q : (plus r h).Iter I → Prop} (H : ∀ a : Fin n, P a ↔ Q (x a)) :
    (∃ a < n, P a) ↔ ∃ p ∈ range x, Q p :=
  ⟨fun ⟨a, ha, t⟩ => ⟨_, ⟨⟨a, ha⟩, rfl⟩, (H ⟨a, ha⟩).mp t⟩, fun ⟨_, ⟨a, e⟩, t⟩ => ⟨a, a.2, (H a).mpr (e ▸ t)⟩⟩

theorem all_range {x : Fin n → (plus r h).Iter I} {P : ℕ → Prop} {Q : (plus r h).Iter I → Prop} (H : ∀ a : Fin n, P a ↔ Q (x a)) :
    (∀ a < n, P a) ↔ ∀ p ∈ range x, Q p :=
  ⟨fun G _ ⟨a, e⟩ => e ▸ (H a).mp (G a a.2), fun G a ha => (H ⟨a, ha⟩).mpr (G _ ⟨_, rfl⟩)⟩

theorem sh0_iff (x : Fin n → (plus r h).Iter I) : Sh0 n (fa r h x) ↔ o0 r h ∈ range x ∧ o1 r h ∈ range x :=
  and_congr ((ex_range r h (Q := fun p => p = o0 r h) fun a => fa_zero r h x a).trans (by simp))
    ((ex_range r h (Q := fun p => p = o1 r h) fun a => fa_one r h x a a a).trans (by simp))

/-- **The condition on facts says that the set is closed.** -/
theorem sh_iff [WellFoundedLT I] (k : Bool) (x : Fin n → (plus r h).Iter I) : Sh k n (fa r h x) ↔ Cls r h k (range x) := by
  refine and_congr (imp_congr Iff.rfl ?_) (imp_congr Iff.rfl ?_)
  · rw [cl_read]
    refine Iff.trans ?_ (show (o0 r h ∈ range x ∧ o1 r h ∈ range x) ∧ (∀ p ∈ range x, p = o0 r h ∨ ∃ a ∈ range x, ∃ b ∈ range x, Ind r h b ∧ iadd r h a b = p) ∧
      (∀ p ∈ range x, Ind r h p → Closed r h p ∨ ∃ y ∈ range x, ∃ m ∈ range x, Tim r h y m p) ↔ Rd r h (range x) from
      ⟨fun H => ⟨H.1.1, H.1.2, H.2.1, H.2.2⟩, fun H => ⟨⟨H.zero, H.one⟩, H.sum, H.mul⟩⟩)
    refine and_congr (sh0_iff r h x) (and_congr ?_ ?_)
    · refine all_range r h fun p => or_congr (fa_zero r h x p) (ex_range r h fun a => ex_range r h fun b => and_congr (fa_ind r h x b b b) (fa_sum r h x a b p))
    · refine all_range r h fun p => imp_congr (fa_ind r h x p p p) (or_congr (fa_closed r h x p p p) (ex_range r h fun a => ex_range r h fun b => fa_tim r h x a b p))
  · rw [ca_read, ← and_assoc]
    refine and_congr (sh0_iff r h x) (all_range r h fun p => or_congr ?_ (or_congr ?_ ?_))
    · exact or_congr (fa_zero r h x p) (and_congr (fa_ind r h x p p p) (or_congr (fa_closed r h x p p p) (fa_mark r h x p p p)))
    · exact ex_range r h fun a => ex_range r h fun b => and_congr (fa_lt r h x a p a) (and_congr (fa_lt r h x b p b) (fa_sum r h x a b p))
    · exact ex_range r h fun a => ex_range r h fun b => and_congr (fa_lt r h x a p a) (and_congr (fa_lt r h x b p b) (fa_tim r h x a b p))

/-! ### The patterns -/

/-- All facts are listed, once each, in the fixed order. -/
def Canon (D : Dat) : Prop := D.2.map Prod.fst = codes 3 D.1

/-- The facts that D calls true. -/
def Tr (D : Dat) (c : Cd) : Prop := (c, true) ∈ D.2

/-- **The patterns of closed sets.** -/
def CP (k : Bool) (D : Dat) : Prop := Canon D ∧ (∀ b < D.1, ∀ a < b, Tr D (0, a, b, a)) ∧ Sh k D.1 (Tr D) ∧ minY D ≠ []

theorem canon_typ (x : Fin n → (plus r h).Iter I) : Canon (typ r h x) := by
  change List.map _ (List.map _ _) = codes 3 n
  rw [List.map_map]; exact List.map_id _

/-- **A pattern that lists all facts is the pattern of each of its copies.** -/
theorem canon_eq {D : Dat} (C : Canon D) {y : Fin D.1 → (plus r h).Iter I} (H : CopY r h D y) : D = typ r h y := by
  classical
  obtain ⟨n, L⟩ := D
  refine Prod.ext rfl ?_
  change L = (codes 3 n).map _
  have C : L.map Prod.fst = codes 3 n := C
  rw [← C, List.map_map]
  refine (List.map_id L).symm.trans (List.map_congr_left fun f hf => ?_)
  have hc : In n f.1 := (mem_codes.mp (C ▸ List.mem_map_of_mem hf : f.1 ∈ codes 3 n)).2
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ((H f hf hc).symm.trans ?_))
  change _ ↔ decide _ = true
  rw [decide_eq_true_iff]
  exact ⟨fun t => ⟨hc, t⟩, fun ⟨_, t⟩ => t⟩

/-- Two copies of such a pattern have the same facts. -/
theorem copy_same {D : Dat} (C : Canon D) {y : Fin D.1 → (plus r h).Iter I} {z : Fin D.1 → (plus r' h').Iter J} (H : CopY r h D y) (H' : CopY r' h' D z)
    (c : Cd) (hc : In D.1 c) : yh r h y c hc ↔ yh r' h' z c hc := by
  rw [← yh_low7 r h y, ← yh_low7 r' h' z]
  have m : low7 c ∈ D.2.map Prod.fst := by
    rw [C]; exact mem_codes.mpr ⟨by change min c.1 7 < 5 + 3; omega, hc⟩
  obtain ⟨f, hf, e⟩ := List.mem_map.mp m
  have a := H f hf (e ▸ hc)
  have b := H' f hf (e ▸ hc)
  obtain ⟨c', s⟩ := f
  obtain rfl : c' = low7 c := e
  exact a.trans b.symm

theorem tr_typ (x : Fin n → (plus r h).Iter I) {c : Cd} (l : c.1 < 8) : Tr (typ r h x) c ↔ fa r h x c := by
  classical
  constructor
  · intro m
    obtain ⟨c', -, e⟩ := List.mem_map.mp m
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    have t : ∃ hc : In n c', yh r h x c' hc := of_decide_eq_true e2
    exact t
  · intro t
    exact List.mem_map.mpr ⟨c, mem_codes.mpr ⟨l, t.1⟩, Prod.ext rfl (decide_eq_true t)⟩

theorem sh_congr {k : Bool} {φ ψ : Cd → Prop} (H : ∀ c : Cd, c.1 < 8 → (φ c ↔ ψ c)) : Sh k n φ ↔ Sh k n ψ := by
  have e0 (a b c) := H (0, a, b, c) (by norm_num)
  have e1 (a b c) := H (1, a, b, c) (by norm_num)
  have e2 (a b c) := H (2, a, b, c) (by norm_num)
  have e3 (a b c) := H (3, a, b, c) (by norm_num)
  have e4 (a b c) := H (4, a, b, c) (by norm_num)
  have e5 (a b c) := H (5, a, b, c) (by norm_num)
  have e6 (a b c) := H (6, a, b, c) (by norm_num)
  simp only [Sh, ShT, ShF, Sh0, e0, e1, e2, e3, e4, e5, e6]

/-- Every tuple in an iterate along a well-order has the same facts as a tuple along ω. -/
theorem to_omega [WellFoundedLT J] (y : Fin n → (plus r' h').Iter J) : ∃ x : Fin n → (plus r h).Iter ℕ, ∀ c hc, yh r h x c hc ↔ yh r' h' y c hc := by
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨k, σ, hσ, -⟩ := exists_begin J
    exact ⟨shf r' h' r h σ ∘ y, fun c hc => shf_yh r' h' r h hσ y c hc⟩
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    obtain ⟨x, e, -⟩ := low_inf r h r' h' hen y
    exact ⟨x, e⟩

theorem occ_iff (D : Dat) : minY D ≠ [] ↔ ∃ x : Fin D.1 → (plus r h).Iter ℕ, CopY r h D x := by
  constructor
  · intro ne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨_, ((minY_iff r h D _).mpr ⟨v, hv, rfl⟩).prop⟩
  · rintro ⟨x, hx⟩ e
    obtain ⟨c, -, M⟩ := below_min r h D hx
    obtain ⟨v, hv, -⟩ := (minY_iff r h D c).mp M
    rw [e] at hv; exact absurd hv List.not_mem_nil

/-- **The copies of the patterns are closed sets in increasing order.** -/
theorem cp_of_copy [WellFoundedLT I] {k : Bool} {D : Dat} (P : CP k D) {y : Fin D.1 → (plus r h).Iter I} (H : CopY r h D y) :
    D = typ r h y ∧ StrictMono y ∧ Cls r h k (range y) := by
  have e := canon_eq r h P.1 H
  have t {c : Cd} (l : c.1 < 8) : Tr D c ↔ fa r h y c := (iff_of_eq (congrArg (fun D => Tr D c) e)).trans (tr_typ r h y l)
  refine ⟨e, fun a b l => (fa_lt r h y a b a).mp ((t (by norm_num)).mp (P.2.1 b b.2 a l)), (sh_iff r h k y).mp ((sh_congr fun c l => t l).mp P.2.2.1)⟩

/-- **Every closed finite set, listed in increasing order, is a copy of its pattern.** -/
theorem cp_typ [WellFoundedLT I] {k : Bool} {y : Fin n → (plus r h).Iter I} (m : StrictMono y) (H : Cls r h k (range y)) : CP k (typ r h y) := by
  refine ⟨canon_typ r h y, fun b hb a l => (tr_typ r h y (by norm_num)).mpr ((fa_lt r h y ⟨a, l.trans hb⟩ ⟨b, hb⟩ ⟨a, l.trans hb⟩).mpr (m l)),
    (sh_congr fun c l => tr_typ r h y l).mpr ((sh_iff r h k y).mpr H), ?_⟩
  obtain ⟨x, e⟩ := to_omega r h r h y
  exact (occ_iff r h _).mpr ⟨x, fun f hf hc => (e _ hc).trans (typ_copy r h y f hf hc)⟩

/-- Tuples with the same facts have the same pattern. -/
theorem typ_eq {x : Fin n → (plus r h).Iter I} {y : Fin n → (plus r' h').Iter J} (H : ∀ c hc, yh r h x c hc ↔ yh r' h' y c hc) : typ r h x = typ r' h' y :=
  canon_eq r' h' (D := typ r h x) (canon_typ r h x) (y := y) fun f hf hc => (H _ hc).symm.trans (typ_copy r h x f hf hc)

/-! ### Isomorphism -/

/-- The set S is a copy of D: S is the set of the points of a copy. -/
def Is (D : Dat) (S : Set ((plus r h).Iter I)) : Prop := ∃ y : Fin D.1 → (plus r h).Iter I, CopY r h D y ∧ range y = S

/-- **Isomorphic for the relations of the language**: x < y, x + y = z, closed, x = 1, indecomposable, x·m = y for a mark m, mark, consecutive marks. -/
def Iso (S : Set ((plus r h).Iter I)) (S' : Set ((plus r' h').Iter J)) : Prop :=
  ∃ f : (plus r h).Iter I → (plus r' h').Iter J, BijOn f S S' ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a < b ↔ f a < f b) ∧ (iadd r h a b = c ↔ iadd r' h' (f a) (f b) = f c) ∧
    (Closed r h a ↔ Closed r' h' (f a)) ∧ (a = o1 r h ↔ f a = o1 r' h') ∧ (Ind r h a ↔ Ind r' h' (f a)) ∧ (Tim r h a b c ↔ Tim r' h' (f a) (f b) (f c)) ∧
    (Mark r h a ↔ Mark r' h' (f a)) ∧ (Next r h a b ↔ Next r' h' (f a) (f b))

/-- All facts, relation by relation. -/
theorem yh_tab (x : Fin n → (plus r h).Iter I) (y : Fin n → (plus r' h').Iter J) : (∀ c hc, yh r h x c hc ↔ yh r' h' y c hc) ↔
    ∀ a b c, (x a < x b ↔ y a < y b) ∧ (iadd r h (x a) (x b) = x c ↔ iadd r' h' (y a) (y b) = y c) ∧ (Closed r h (x a) ↔ Closed r' h' (y a)) ∧
      (x a = o1 r h ↔ y a = o1 r' h') ∧ (Ind r h (x a) ↔ Ind r' h' (y a)) ∧ (Tim r h (x a) (x b) (x c) ↔ Tim r' h' (y a) (y b) (y c)) ∧
      (Mark r h (x a) ↔ Mark r' h' (y a)) ∧ (Next r h (x a) (x b) ↔ Next r' h' (y a) (y b)) := by
  constructor
  · intro H a b c
    have F (d : Cd) : fa r h x d ↔ fa r' h' y d := exists_congr fun hc => H d hc
    exact ⟨(fa_lt r h x a b c).symm.trans ((F _).trans (fa_lt r' h' y a b c)), (fa_sum r h x a b c).symm.trans ((F _).trans (fa_sum r' h' y a b c)),
      (fa_closed r h x a b c).symm.trans ((F _).trans (fa_closed r' h' y a b c)), (fa_one r h x a b c).symm.trans ((F _).trans (fa_one r' h' y a b c)),
      (fa_ind r h x a b c).symm.trans ((F _).trans (fa_ind r' h' y a b c)), (fa_tim r h x a b c).symm.trans ((F _).trans (fa_tim r' h' y a b c)),
      (fa_mark r h x a b c).symm.trans ((F _).trans (fa_mark r' h' y a b c)), (fa_next r h x a b c).symm.trans ((F _).trans (fa_next r' h' y a b c))⟩
  · intro H
    suffices G : ∀ d : Cd, d.1 ≤ 7 → ∀ hd : In n d, fa r h x d ↔ fa r' h' y d from fun c hc =>
      (yh_low7 r h x c hc).symm.trans (Iff.trans ⟨fun t => ((G (low7 c) (min_le_right _ _) hc).mp ⟨hc, t⟩).2, fun t => ((G (low7 c) (min_le_right _ _) hc).mpr ⟨hc, t⟩).2⟩
        (yh_low7 r' h' y c hc))
    rintro ⟨k, a, b, c⟩ l ⟨ha, hb, hc⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := H ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have l : k ≤ 7 := l
    interval_cases k
    · exact (fa_lt r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h0.trans (fa_lt r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_sum r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h1.trans (fa_sum r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_closed r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h2.trans (fa_closed r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_one r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h3.trans (fa_one r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_ind r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h4.trans (fa_ind r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_tim r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h5.trans (fa_tim r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_mark r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h6.trans (fa_mark r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)
    · exact (fa_next r h x ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).trans (h7.trans (fa_next r' h' y ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).symm)

/-- A finite set in increasing order. -/
theorem exists_list (S : Set ((plus r h).Iter I)) (hS : S.Finite) : ∃ (n : ℕ) (y : Fin n → (plus r h).Iter I), StrictMono y ∧ range y = S := by
  classical
  refine ⟨hS.toFinset.card, hS.toFinset.orderEmbOfFin rfl, (hS.toFinset.orderEmbOfFin rfl).strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin]; simp

/-- Two increasing tuples with the same points are equal. -/
theorem mono_unique {m : ℕ} {x : Fin n → (plus r h).Iter I} {y : Fin m → (plus r h).Iter I} (hx : StrictMono x) (hy : StrictMono y) (e : range x = range y) :
    ∃ e : n = m, x = y ∘ Fin.cast e := by
  have c : n = m := by
    have := congrArg Set.ncard e
    rwa [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hx.injective, Set.ncard_image_of_injective _ hy.injective, Set.ncard_univ, Set.ncard_univ,
      Nat.card_fin, Nat.card_fin] at this
  subst c
  exact ⟨rfl, (StrictMono.range_inj hx hy).mp e⟩

/-- **Each closed set is a copy of exactly one pattern.** -/
theorem typ_unique [WellFoundedLT I] {k : Bool} {S : Set ((plus r h).Iter I)} (hS : S.Finite) (H : Cls r h k S) : ∃! D : Dat, CP k D ∧ Is r h D S := by
  obtain ⟨n, y, m, rfl⟩ := exists_list r h S hS
  refine ⟨typ r h y, ⟨cp_typ r h m H, y, typ_copy r h y, rfl⟩, ?_⟩
  rintro D ⟨P, z, hz, e⟩
  obtain ⟨e1, m', -⟩ := cp_of_copy r h P hz
  obtain ⟨c, e2⟩ := mono_unique r h m' m e
  rw [e1]
  obtain ⟨N, L⟩ := D
  have c : N = n := c
  subst c
  exact congrArg (typ r h) e2

/-- **Two closed sets are copies of one pattern if and only if they are isomorphic**, also in different iterates. -/
theorem iso_iff [WellFoundedLT I] [WellFoundedLT J] (k : Bool) {S : Set ((plus r h).Iter I)} {S' : Set ((plus r' h').Iter J)} (hS : S.Finite) (H : Cls r h k S) :
    Iso r h r' h' S S' ↔ ∃ D, CP k D ∧ Is r h D S ∧ Is r' h' D S' := by
  constructor
  · rintro ⟨f, B, G⟩
    obtain ⟨n, y, m, rfl⟩ := exists_list r h S hS
    refine ⟨typ r h y, cp_typ r h m H, ⟨y, typ_copy r h y, rfl⟩, f ∘ y, ?_, by rw [range_comp]; exact B.image_eq⟩
    have := (yh_tab r h r' h' y (f ∘ y)).mpr fun a b c => G _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact fun g hg hc => (this _ hc).symm.trans (typ_copy r h y g hg hc)
  · rintro ⟨D, P, ⟨y, hy, rfl⟩, y', hy', rfl⟩
    obtain ⟨-, m, -⟩ := cp_of_copy r h P hy
    obtain ⟨-, m', -⟩ := cp_of_copy r' h' P hy'
    have same := copy_same r h r' h' P.1 hy hy'
    let f := Function.extend y y' fun _ => o0 r' h'
    have fy (a) : f (y a) = y' a := m.injective.extend_apply _ _ a
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩; exact ⟨a, (fy a).symm⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
      rw [fy, fy] at e; rw [m'.injective e]
    · rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, fy a⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
      rw [fy, fy, fy]
      exact (yh_tab r h r' h' y y').mp same a b c

/-! ### Least copies -/

/-- The facts of a tuple that contains 1 and is closed in Carlson's sense decompose it. -/
theorem full_ca {X : Fin n → (plus r h).Iter I} [WellFoundedLT I] (H : Ca r h (range X)) : Full (ty r h 0 X) := by
  classical
  have wf := iter_wf r h I
  refine ⟨fun a => ?_, fun a b _ _ _ => ⟨decide (X a < X b), (mem_ty r h).mpr ⟨trivial, by simp [fholds, holds]⟩⟩⟩
  have go : ∀ p : (plus r h).Iter I, ∀ a, X a = p → Built (ty r h 0 X) a := by
    intro p
    induction p using WellFoundedLT.induction with
    | _ p ih =>
    rintro a rfl
    by_cases i : Ind r h (X a)
    · exact .ind a (true_ty r h trivial i)
    rcases ((ca_read r h _).mp H).2.2 _ ⟨a, rfl⟩ with (e | ⟨i', -⟩) | ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, l, l', e⟩ | ⟨_, ⟨b, rfl⟩, _, -, l, -, j, -, e⟩
    · refine .zero a (true_ty r h trivial ?_)
      change iadd r h (X a) (X a) = X a
      rw [e, iadd_pt]; rfl
    · exact absurd i' i
    · exact .sum b c a (true_ty r h trivial e) (ih _ l b rfl) (ih _ l' c rfl)
    · refine absurd (e ▸ mul_ind r h j fun e0 => ?_) i
      rw [e0, mul_zero'] at e
      rw [e0, ← e] at l; exact lt_irrefl _ l
  exact go _ a rfl

/-- **With 1 in front, the pattern of a closed set is a pattern of the level `fin`.** The point 1 is a point y i, and s puts it in front. -/
theorem good_front {I : Type v} [LinearOrder I] [WellFoundedLT I] {y : Fin n → (plus r h).Iter I} (H : Ca r h (range y)) : ∃ s : Fin (n+1) → Fin n,
    (∀ a, s (Fin.succ a) = a) ∧ y (s 0) = qp r h 0 ∧ Good (dia r h (y ∘ s)) ∧
      ∀ d : Fin n → (plus r h).Iter I, CopY r h (typ r h y) d → CopY r h (dia r h (y ∘ s)) (d ∘ s) := by
  obtain ⟨i, hi⟩ := H.one
  let s : Fin (n+1) → Fin n := Fin.cons i id
  have rg : range (y ∘ s) = range y := by
    refine Subset.antisymm (range_comp_subset_range _ _) ?_
    rintro _ ⟨a, rfl⟩; exact ⟨a.succ, rfl⟩
  refine ⟨s, fun a => rfl, hi, dia_good r h (full_ca r h (rg ▸ H)) n.succ_pos hi, fun d hd f hf hc => ?_⟩
  refine Iff.trans ?_ (dia_copy r h (y ∘ s) f hf hc)
  exact (yh_comp r h d s f.1 hc).trans ((typ_same r h r h y d hd _ _).symm.trans (yh_comp r h y s f.1 hc).symm)

/-- **The pattern of a closed set has a least copy.** -/
theorem least_ca {I : Type v} [LinearOrder I] [WellFoundedLT I] {y : Fin n → (plus r h).Iter I} (H : Ca r h (range y)) :
    ∃ c : Fin n → (plus r h).Iter I, CopY r h (typ r h y) c ∧ ∀ d : Fin n → (plus r h).Iter I, CopY r h (typ r h y) d → c ≤ d := by
  obtain ⟨s, s1, x0, G, cp⟩ := good_front r h H
  obtain ⟨c, hc, lc⟩ := fin_passes.{u, v}.2.1 ⟨θ, r, h, I⟩ ⟨_, G⟩ ⟨y ∘ s, dia_copy r h _⟩
  let c : Fin (n+1) → (plus r h).Iter I := c
  have e {d : Fin n → (plus r h).Iter I} : (d ∘ s) ∘ Fin.succ = d := funext fun a => congrArg d (s1 a)
  refine ⟨c ∘ Fin.succ, fun f hf hc' => ?_, fun d hd a => (lc (d ∘ s) (cp d hd) a.succ).trans_eq (congrFun e a)⟩
  refine Iff.trans ?_ (typ_copy r h y f hf hc')
  refine (yh_comp r h c Fin.succ f.1 hc').trans ((dia_all r h r h n.succ_pos x0 hc _ _).symm.trans ?_)
  exact (yh_comp r h (y ∘ s) Fin.succ f.1 hc').symm.trans (iff_of_eq (congrArg (fun z => yh r h z f.1 hc') e))

theorem least_cp {I : Type v} [LinearOrder I] [WellFoundedLT I] {k : Bool} {D : Dat} (P : CP k D) {y : Fin D.1 → (plus r h).Iter I} (H : CopY r h D y) :
    ∃ c : Fin D.1 → (plus r h).Iter I, CopY r h D c ∧ ∀ d : Fin D.1 → (plus r h).Iter I, CopY r h D d → c ≤ d := by
  obtain ⟨e, -, C⟩ := cp_of_copy r h P H
  obtain ⟨c, hc, l⟩ := least_ca r h (cls_ca r h C)
  have g (d : Fin D.1 → (plus r h).Iter I) : CopY r h D d ↔ CopY r h (typ r h y) d :=
    iff_of_eq (congrArg (fun E : Dat => ∀ f ∈ E.2, ∀ hc : In D.1 f.1, yh r h d f.1 hc ↔ f.2 = true) e)
  exact ⟨c, (g c).mpr hc, fun d hd => l d ((g d).mp hd)⟩

end

/-! ### The hull as a program -/

section
variable {I : Type v} [LinearOrder I]

/-- Insert a name in an increasing list; a name of the same point is replaced. -/
def ins (a : Tm I) (l : List (Tm I)) : List (Tm I) := l.filter (fun b => cmp b a) ++ a :: l.filter fun b => cmp a b

/-- Sort. -/
def srt (v : List (Tm I)) : List (Tm I) := v.foldr ins []

/-- **The least closed set, in increasing order.** -/
def hs (v : List (Tm I)) : List (Tm I) := srt (hull v)

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem srt_ptS : ∀ v : List (Tm I), ptS r h (srt v) = ptS r h v
  | [] => rfl
  | a :: v => by
    have ih := srt_ptS v
    ext p
    constructor
    · rintro ⟨K, hK, rfl⟩
      have : K = a ∨ K ∈ srt v := by
        rcases List.mem_append.mp hK with hK | hK
        · exact .inr (List.mem_filter.mp hK).1
        · exact (List.mem_cons.mp hK).imp id fun hK => (List.mem_filter.mp hK).1
      rcases this with rfl | hK
      · exact ⟨K, List.mem_cons_self, rfl⟩
      · obtain ⟨M, hM, e⟩ := (ih ▸ ⟨K, hK, rfl⟩ : pt r h K ∈ ptS r h v)
        exact ⟨M, List.mem_cons_of_mem _ hM, e⟩
    · rintro ⟨K, hK, rfl⟩
      rcases lt_trichotomy (pt r h K) (pt r h a) with l | e | l
      · rcases List.mem_cons.mp hK with rfl | hK
        · exact absurd l (lt_irrefl _)
        obtain ⟨M, hM, e⟩ := (ih ▸ ⟨K, hK, rfl⟩ : pt r h K ∈ ptS r h (srt v))
        exact ⟨M, List.mem_append_left _ (List.mem_filter.mpr ⟨hM, (cmp_iff r h _ _).mpr (e ▸ l)⟩), e⟩
      · exact ⟨a, List.mem_append_right _ List.mem_cons_self, e.symm⟩
      · rcases List.mem_cons.mp hK with rfl | hK
        · exact absurd l (lt_irrefl _)
        obtain ⟨M, hM, e⟩ := (ih ▸ ⟨K, hK, rfl⟩ : pt r h K ∈ ptS r h (srt v))
        exact ⟨M, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hM, (cmp_iff r h _ _).mpr (e ▸ l)⟩)), e⟩

theorem srt_sorted : ∀ v : List (Tm I), (srt v).Pairwise fun a b => pt r h a < pt r h b
  | [] => List.Pairwise.nil
  | a :: v => by
    have ih := srt_sorted v
    refine List.pairwise_append.mpr ⟨ih.sublist List.filter_sublist, List.pairwise_cons.mpr ⟨fun b hb => (cmp_iff r h _ _).mp (List.mem_filter.mp hb).2,
      ih.sublist List.filter_sublist⟩, fun b hb c hc => ?_⟩
    have l := (cmp_iff r h _ _).mp (List.mem_filter.mp hb).2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact l
    · exact l.trans ((cmp_iff r h _ _).mp (List.mem_filter.mp hc).2)

/-- The points of the hull. -/
noncomputable def hx (v : List (Tm I)) : Fin (hs v).length → (plus r h).Iter I := ptl r h (hs v)

theorem range_ptl (v : List (Tm I)) : range (ptl r h v) = ptS r h v := by
  ext p; constructor
  · rintro ⟨a, rfl⟩; exact ⟨v[a], List.getElem_mem _, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨a, e, -⟩ := ptl_mem r h hK
    exact ⟨a, e⟩

theorem hx_strict (v : List (Tm I)) : StrictMono (hx r h v) := fun a b l =>
  List.pairwise_iff_getElem.mp (srt_sorted r h (hull v)) a b a.2 b.2 l

theorem hx_range (v : List (Tm I)) : range (hx r h v) = ptS r h (hull v) := (range_ptl r h _).trans (srt_ptS r h _)

theorem hx_cls [WellFoundedLT I] (k : Bool) (v : List (Tm I)) : Cls r h k (range (hx r h v)) := by
  rw [hx_range]; exact cl_cls r h k (hull_cl r h v)

/-- The points of v are among them. -/
theorem hx_cover [WellFoundedLT I] {v : List (Tm I)} {K : Tm I} (hK : K ∈ v) : ∃ i, hx r h v i = pt r h K :=
  ((hx_range r h v).symm ▸ sub_hull r h v ⟨K, hK, rfl⟩ : pt r h K ∈ range (hx r h v))

/-- **Every tuple lies in a closed set**, which is the least one. -/
theorem in_hull [WellFoundedLT I] {n : ℕ} (x : Fin n → (plus r h).Iter I) : ∃ (m : ℕ) (y : Fin m → (plus r h).Iter I) (s : Fin n → Fin m), StrictMono y ∧
    Cl r h (range y) ∧ x = y ∘ s ∧ ∀ S, Cl r h S → range x ⊆ S → range y ⊆ S := by
  choose L hL using fun a => all_named r h (x a)
  choose s hs using fun a => hx_cover r h (v := List.ofFn L) (List.mem_ofFn.mpr ⟨a, rfl⟩)
  refine ⟨_, hx r h (List.ofFn L), s, hx_strict r h _, (hx_cls r h true _).1 rfl, funext fun a => ((hs a).trans (hL a)).symm, fun S H sub => ?_⟩
  rw [hx_range]
  refine hull_least r h _ H ?_
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hK
  exact sub ⟨a, (hL a).symm⟩

end

/-! ### It is primitive recursive -/

section
variable {α : Type} [Primcodable α]
open MainMeasMov (pr_all pr_all_lt pr_ex_lt pr_imp pr_eq pr_lt)

theorem hl_primrec : Primrec (hl : Tm ℕ → List (Tm ℕ)) := by
  have N : Primrec fun L : Tm ℕ => nrm L := nrm_pr
  have t : Primrec fun x : Tm ℕ × Nm ℕ => x.2 := Primrec.snd
  have a : Primrec fun x : Tm ℕ × Nm ℕ => (begs x.2.2).map fun l => ([(x.2.1, l)] : Tm ℕ) :=
    Primrec.list_map (g := fun (x : Tm ℕ × Nm ℕ) l => ([(x.2.1, l)] : Tm ℕ)) (begs_primrec.comp (Primrec.snd.comp t))
      (pr_one ((Primrec.fst.comp (t.comp Primrec.fst)).pair Primrec.snd))
  have b : Primrec fun x : Tm ℕ × Nm ℕ => x.2.2.map fun j => ([(none, [j])] : Tm ℕ) :=
    Primrec.list_map (g := fun (_ : Tm ℕ × Nm ℕ) j => ([(none, [j])] : Tm ℕ)) (Primrec.snd.comp t) (pr_one ((Primrec.const none).pair (pr_one Primrec.snd)))
  exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp (begs_primrec.comp N)
    (Primrec.list_flatMap (g := fun (_ : Tm ℕ) (t : Nm ℕ) => (begs t.2).map (fun l => ([(t.1, l)] : Tm ℕ)) ++ t.2.map fun j => ([(none, [j])] : Tm ℕ)) N
      (Primrec.list_append.comp a b)))

/-- **The hull is a primitive recursive function of the names.** -/
theorem hs_primrec : Primrec (hs : List (Tm ℕ) → List (Tm ℕ)) := by
  have H : Primrec (hull : List (Tm ℕ) → List (Tm ℕ)) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_flatMap Primrec.id (hl_primrec.comp Primrec.snd)))
  have c1 : PrimrecRel fun (b a : Tm ℕ) => cmp b a = true := Primrec.eq.comp (cmp_pr.comp Primrec.fst Primrec.snd) (Primrec.const true)
  have c2 : PrimrecRel fun (b a : Tm ℕ) => cmp a b = true := Primrec.eq.comp (cmp_pr.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have i : Primrec₂ (ins : Tm ℕ → List (Tm ℕ) → List (Tm ℕ)) := by
    have := Primrec.list_append.comp (c1.listFilter.comp Primrec.snd Primrec.fst : Primrec fun x : Tm ℕ × List (Tm ℕ) => x.2.filter fun b => cmp b x.1 = true)
      (Primrec.list_cons.comp Primrec.fst (c2.listFilter.comp Primrec.snd Primrec.fst : Primrec fun x : Tm ℕ × List (Tm ℕ) => x.2.filter fun b => cmp x.1 b = true))
    exact this.of_eq fun x => by simp [ins]
  have S : Primrec (srt : List (Tm ℕ) → List (Tm ℕ)) :=
    Primrec.list_foldr (f := fun v => v) (g := fun _ => []) (h := fun (_ : List (Tm ℕ)) (x : Tm ℕ × List (Tm ℕ)) => ins x.1 x.2) Primrec.id (Primrec.const [])
      (i.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact S.comp H

/-- The pattern of a list of names. -/
def typN (w : List (Tm ℕ)) : Dat := (w.length, (codes 3 w.length).map fun c => (c, decide (TstY w c)))

theorem typN_primrec : Primrec typN :=
  Primrec.list_length.pair (Primrec.list_map (g := fun (w : List (Tm ℕ)) c => (c, decide (TstY w c))) (codes_primrec.comp (Primrec.const 3) Primrec.list_length)
    (Primrec.snd.pair (tstY_primrec.comp Primrec.fst Primrec.snd).decide))

theorem typN_eq {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (w : List (Tm ℕ)) : typN w = typ r h (ptl r h w) := by
  classical
  refine Prod.ext rfl (List.map_congr_left fun c hc => Prod.ext rfl ?_)
  have hi := (mem_codes.mp hc).2
  have T : TstY w c ↔ yh r h (ptl r h w) c hi := by rw [← pts_ptl]; exact tstY_iff r h w hi
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact T.trans ⟨fun k => ⟨hi, k⟩, fun ⟨_, k⟩ => k⟩)

/-- **Being a pattern of closed sets is primitive recursive.** -/
theorem cp_primrec (k : Bool) : PrimrecPred (CP k) := by
  have T {β : Type} [Primcodable β] {D : β → Dat} {e a b c : β → ℕ} (hD : Primrec D) (h1 : Primrec e) (h2 : Primrec a) (h3 : Primrec b) (h4 : Primrec c) :
      PrimrecPred fun x => Tr (D x) (e x, a x, b x, c x) := pr_in ((h1.pair (h2.pair (h3.pair h4))).pair (Primrec.const true)) (Primrec.snd.comp hD)
  have kk {β : Type} [Primcodable β] (i : ℕ) : Primrec fun _ : β => i := Primrec.const i
  -- one place, two places, three places
  have D1 : Primrec fun x : Dat × ℕ => x.1 := Primrec.fst
  have p1 : Primrec fun x : Dat × ℕ => x.2 := Primrec.snd
  have D2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun x : (Dat × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have q2 : Primrec fun x : (Dat × ℕ) × ℕ => x.2 := Primrec.snd
  have D3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have p3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.1.2 := p2.comp Primrec.fst
  have q3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.1.2 := q2.comp Primrec.fst
  have s3 : Primrec fun x : ((Dat × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have n : Primrec fun D : Dat => D.1 := Primrec.fst
  have S0 : PrimrecPred fun D : Dat => Sh0 D.1 (Tr D) :=
    (pr_ex_lt (P := fun (D : Dat) a => Tr D (1, a, a, a)) n (T D1 (kk 1) p1 p1 p1)).and (pr_ex_lt (P := fun (D : Dat) a => Tr D (3, a, a, a)) n (T D1 (kk 3) p1 p1 p1))
  have ST : PrimrecPred fun D : Dat => ShT D.1 (Tr D) := by
    refine S0.and (PrimrecPred.and ?_ ?_)
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (1, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (4, b, b, b) ∧ Tr D (1, a, b, p)) n ((T D1 (kk 1) p1 p1 p1).or ?_)
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (4, b, b, b) ∧ Tr x.1 (1, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (4, b, b, b) ∧ Tr x.1.1 (1, x.2, b, x.1.2)) (n.comp D2)
        ((T D3 (kk 4) s3 s3 s3).and (T D3 (kk 1) q3 s3 p3))
    · refine pr_all_lt (P := fun (D : Dat) p => Tr D (4, p, p, p) → Tr D (2, p, p, p) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (5, a, b, p)) n
        (pr_imp (T D1 (kk 4) p1 p1 p1) ((T D1 (kk 2) p1 p1 p1).or ?_))
      refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (5, a, b, x.2)) (n.comp D1) ?_
      exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (5, x.2, b, x.1.2)) (n.comp D2) (T D3 (kk 5) q3 s3 p3)
  have two (e : ℕ) : PrimrecPred fun x : Dat × ℕ => ∃ a < x.1.1, ∃ b < x.1.1, Tr x.1 (0, a, x.2, a) ∧ Tr x.1 (0, b, x.2, b) ∧ Tr x.1 (e, a, b, x.2) := by
    refine pr_ex_lt (P := fun (x : Dat × ℕ) a => ∃ b < x.1.1, Tr x.1 (0, a, x.2, a) ∧ Tr x.1 (0, b, x.2, b) ∧ Tr x.1 (e, a, b, x.2)) (n.comp D1) ?_
    exact pr_ex_lt (P := fun (x : (Dat × ℕ) × ℕ) b => Tr x.1.1 (0, x.2, x.1.2, x.2) ∧ Tr x.1.1 (0, b, x.1.2, b) ∧ Tr x.1.1 (e, x.2, b, x.1.2)) (n.comp D2)
      ((T D3 (kk 0) q3 p3 q3).and ((T D3 (kk 0) s3 p3 s3).and (T D3 (kk e) q3 s3 p3)))
  have SF : PrimrecPred fun D : Dat => ShF D.1 (Tr D) :=
    S0.and (pr_all_lt (P := fun (D : Dat) p => (Tr D (1, p, p, p) ∨ Tr D (4, p, p, p) ∧ (Tr D (2, p, p, p) ∨ Tr D (6, p, p, p))) ∨
      (∃ a < D.1, ∃ b < D.1, Tr D (0, a, p, a) ∧ Tr D (0, b, p, b) ∧ Tr D (1, a, b, p)) ∨ ∃ a < D.1, ∃ b < D.1, Tr D (0, a, p, a) ∧ Tr D (0, b, p, b) ∧ Tr D (5, a, b, p)) n
      (((T D1 (kk 1) p1 p1 p1).or ((T D1 (kk 4) p1 p1 p1).and ((T D1 (kk 2) p1 p1 p1).or (T D1 (kk 6) p1 p1 p1)))).or ((two 1).or (two 5))))
  have S : PrimrecPred fun D : Dat => Sh k D.1 (Tr D) := by
    cases k
    · exact SF.of_eq fun D => by simp [Sh]
    · exact ST.of_eq fun D => by simp [Sh]
  have C : PrimrecPred Canon := Primrec.eq.comp (Primrec.list_map (g := fun (_ : Dat) f => f.1) Primrec.snd (Primrec.fst.comp Primrec.snd).to₂)
    (codes_primrec.comp (Primrec.const 3) n)
  refine C.and (PrimrecPred.and ?_ (S.and (Primrec.eq.comp minY_primrec (Primrec.const [])).not))
  refine pr_all_lt (P := fun (D : Dat) b => ∀ a < b, Tr D (0, a, b, a)) n ?_
  exact pr_all_lt (P := fun (x : Dat × ℕ) a => Tr x.1 (0, a, x.2, a)) p1 (T D2 (kk 0) q2 p2 q2)

end

end LogicUnity.CrossRepo.MainMeasClos

#print axioms LogicUnity.CrossRepo.MainMeasClos.typ_unique
#print axioms LogicUnity.CrossRepo.MainMeasClos.iso_iff
#print axioms LogicUnity.CrossRepo.MainMeasClos.least_cp
#print axioms LogicUnity.CrossRepo.MainMeasClos.cp_primrec
#print axioms LogicUnity.CrossRepo.MainMeasClos.hs_primrec
