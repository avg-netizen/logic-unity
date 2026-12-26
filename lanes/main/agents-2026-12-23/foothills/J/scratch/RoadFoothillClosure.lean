import RoadFoothillSystems

/-!
# Term systems closed under themselves

D is a system in the sense of `RoadFoothillSystems`, with any number of constructors. A linear order E is a closure of D over X (`Clo`) if E = X + D(E) and E is generated: every element of E is
either an element of X or a constructor of D applied to elements of E, all elements of X are below all proper terms, proper terms are ordered by D, and E has no smaller part of this kind.

* `exists_clo`: there is a closure over every X (the limit of the stages X, X + D(X), X + D(X + D(X)), …).
* `clo_iff`: all closures over well-orders are well-founded **if and only if** D is well-founded over every well-order and in D **the greatest argument decides** (`Top`): if the greatest argument of
  one term is above all arguments of another, then the first term is greater. `Top` speaks of the relative position of two tuples only, so for finitely many constructors it is a finite test;
  the first condition then is one too (`wf_iff_up`), see `clo_iff_up`.
* `not_wf_of_not_top`: without `Top` the closure over ℕ has an infinite descending sequence: it feeds one term into the last place of another again and again.
-/

namespace LogicUnity.FoothillSystems
open Set

section closure
variable {T : Type} {ar : T → ℕ}

/-- **The greatest argument decides.** -/
def Top (D : Sys ar) (X : Type) [LinearOrder X] : Prop := ∀ p q : Tm ar X, (∃ i, ∀ j, q.v j < p.v i) → D.lt X q p

/-- E is a closure of D over X: E = X + D(E), and E is generated. -/
structure Clo (D : Sys ar) (X E : Type) [LinearOrder X] [LinearOrder E] where
  at' : X → E
  tm : Tm ar E → E
  at_lt : StrictMono at'
  at_tm : ∀ x p, at' x < tm p
  tm_lt : ∀ p q, D.lt E p q → tm p < tm q
  gen : ∀ S : Set E, (∀ x, at' x ∈ S) → (∀ p, (∀ i, p.v i ∈ S) → tm p ∈ S) → ∀ e, e ∈ S

theorem rank_nat {X : Type} [LinearOrder X] (Z : Finset X) : ∃ g : X → ℕ, ∀ x ∈ Z, ∀ y, x < y ↔ g x < g y := by
  classical
  refine ⟨fun x => (Z.filter (· < x)).card, fun x hx y => ?_⟩
  have mo : ∀ a b : X, a ≤ b → (Z.filter (· < a)).card ≤ (Z.filter (· < b)).card := fun a b l => Finset.card_le_card fun z hz => by
    rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le l⟩
  constructor
  · intro l
    refine Finset.card_lt_card ⟨fun z hz => by rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans l⟩, fun c => ?_⟩
    exact lt_irrefl x (Finset.mem_filter.1 (c (Finset.mem_filter.2 ⟨hx, l⟩))).2
  · intro l; by_contra c; exact absurd (mo y x (not_lt.1 c)) (not_le.2 l)

theorem top_of_nat {D : Sys ar} (h : Top D ℕ) (X : Type) [LinearOrder X] : Top D X := by
  classical
  rintro ⟨s, v, hv⟩ ⟨t, w, hw⟩ ⟨i, hi⟩
  obtain ⟨g, hg⟩ := rank_nat (Finset.univ.image v ∪ Finset.univ.image w)
  have zv : ∀ i, v i ∈ Finset.univ.image v ∪ Finset.univ.image w := fun i => by simp
  have zw : ∀ i, w i ∈ Finset.univ.image v ∪ Finset.univ.image w := fun i => by simp
  have sv : StrictMono (g ∘ v) := fun a b l => (hg _ (zv a) _).1 (hv l)
  have sw : StrictMono (g ∘ w) := fun a b l => (hg _ (zw a) _).1 (hw l)
  exact (D.pattern hw hv sw sv (fun a b => hg _ (zw a) _) fun a b => hg _ (zv b) _).2 (h ⟨s, g ∘ v, sv⟩ ⟨t, g ∘ w, sw⟩ ⟨i, fun j => (hg _ (zw j) _).1 (hi j)⟩)

namespace Clo
variable {D : Sys ar} {X E : Type} [LinearOrder X] [LinearOrder E] (C : Clo D X E)
include C

theorem tm_lt_iff {p q : Tm ar E} : C.tm p < C.tm q ↔ D.lt E p q := by
  refine ⟨fun h => ?_, C.tm_lt p q⟩
  rcases D.tot E p q with l | rfl | l
  · exact l
  · exact absurd h (lt_irrefl _)
  · exact absurd h (C.tm_lt _ _ l).asymm
theorem cases (e : E) : (∃ x, e = C.at' x) ∨ ∃ p, e = C.tm p := C.gen {e | (∃ x, e = C.at' x) ∨ ∃ p, e = C.tm p} (fun x => .inl ⟨x, rfl⟩) (fun p _ => .inr ⟨p, rfl⟩) e

/-- D over X sits inside E. -/
theorem wf_base (h : WellFoundedLT E) : D.Wf X :=
  Subrelation.wf (r := InvImage (· < ·) fun p : Tm ar X => C.tm (p.map C.at' C.at_lt)) (fun {p q} l => C.tm_lt _ _ ((D.nat _ _ _ C.at_lt p q).1 l)) (InvImage.wf _ h.wf)

/-- The stages inside E. -/
def S : ℕ → Set E
  | 0 => range C.at'
  | n + 1 => range C.at' ∪ {e | ∃ p, (∀ i, p.v i ∈ S n) ∧ e = C.tm p}
theorem S_all (e : E) : ∃ n, e ∈ C.S n := by
  have at0 : ∀ n x, C.at' x ∈ C.S n := fun n x => by cases n; exacts [⟨x, rfl⟩, .inl ⟨x, rfl⟩]
  have mo : ∀ n, C.S n ⊆ C.S (n + 1) := fun n => by
    induction n with
    | zero => exact fun e h => .inl h
    | succ n ih =>
      rintro e (h | ⟨p, h, rfl⟩)
      · exact .inl h
      · exact .inr ⟨p, fun i => ih (h i), rfl⟩
  have mo := monotone_nat_of_le_succ mo
  refine C.gen {e | ∃ n, e ∈ C.S n} (fun x => ⟨0, at0 0 x⟩) (fun p h => ?_) e
  choose n hn using h
  exact ⟨Finset.univ.sup n + 1, .inr ⟨p, fun i => mo (Finset.le_sup (Finset.mem_univ i)) (hn i), rfl⟩⟩
/-- **With `Top` the stages are initial segments.** -/
theorem S_init (h : Top D E) : ∀ n, ∀ e ∈ C.S n, ∀ e' < e, e' ∈ C.S n := by
  have low : ∀ x, ∀ e' < C.at' x, e' ∈ range C.at' := fun x e' l => by
    obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
    · exact ⟨y, rfl⟩
    · exact absurd l (C.at_tm x p).asymm
  intro n
  induction n with
  | zero => rintro _ ⟨x, rfl⟩ e' l; exact low x e' l
  | succ n ih =>
    rintro _ (⟨x, rfl⟩ | ⟨p, hp, rfl⟩) e' l
    · exact .inl (low x e' l)
    · obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := C.cases e'
      · exact .inl ⟨y, rfl⟩
      · refine .inr ⟨q, fun i => ?_, rfl⟩
        by_contra c
        have : ∀ j, p.v j < q.v i := fun j => by
          by_contra d
          rcases (not_lt.1 d).lt_or_eq with d | d
          · exact c (ih _ (hp j) _ d)
          · exact c (d ▸ hp j)
        exact absurd (C.tm_lt _ _ (h q p ⟨i, this⟩)) l.asymm
theorem S_wf [WellFoundedLT X] (h : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y) : ∀ n, WellFounded fun a b : C.S n => a.1 < b.1 := by
  have base : ∀ x, Acc (fun a b : E => a < b) (C.at' x) := fun x => by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      refine ⟨_, fun e l => ?_⟩
      obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := C.cases e
      · exact ih y (C.at_lt.lt_iff_lt.1 l)
      · exact absurd l (C.at_tm x p).asymm
  intro n
  induction n with
  | zero => exact ⟨fun ⟨_, x, rfl⟩ => InvImage.accessible (r := fun a b : E => a < b) Subtype.val (base x)⟩
  | succ n ih =>
    haveI : WellFoundedLT (C.S n) := ⟨ih⟩
    have key : ∀ (p : Tm ar (C.S n)) (hp : C.tm (p.map Subtype.val fun _ _ l => l) ∈ C.S (n + 1)), Acc (fun a b : C.S (n + 1) => a.1 < b.1) ⟨_, hp⟩ := fun p => by
      induction p using (h (C.S n)).induction with
      | _ p ihp =>
        refine fun hp => ⟨_, ?_⟩
        rintro ⟨_, ⟨x, rfl⟩ | ⟨q, hq, rfl⟩⟩ l
        · exact InvImage.accessible (r := fun a b : E => a < b) Subtype.val (base x)
        · let q' : Tm ar (C.S n) := ⟨q.t, fun i => ⟨q.v i, hq i⟩, fun i j hij => q.sm hij⟩
          exact ihp q' ((D.nat _ _ Subtype.val (fun _ _ l => l) q' p).2 (C.tm_lt_iff.1 l)) _
    refine ⟨?_⟩
    rintro ⟨_, ⟨x, rfl⟩ | ⟨q, hq, rfl⟩⟩
    · exact InvImage.accessible (r := fun a b : E => a < b) Subtype.val (base x)
    · exact key ⟨q.t, fun i => ⟨q.v i, hq i⟩, fun i j hij => q.sm hij⟩ _
/-- **If the greatest argument decides, closing keeps well-foundedness.** -/
theorem wf [WellFoundedLT X] (h : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y) (t : Top D ℕ) : WellFoundedLT E := by
  refine ⟨⟨fun e => ?_⟩⟩
  obtain ⟨n, hn⟩ := C.S_all e
  have : ∀ a : C.S n, Acc (fun a b : E => a < b) a.1 := fun a => by
    induction a using (C.S_wf h n).induction with
    | _ a ih => exact ⟨_, fun e' l => ih ⟨e', C.S_init (top_of_nat t E) n _ a.2 _ l⟩ l⟩
  exact this ⟨e, hn⟩
end Clo

/-- **Without `Top` the closure over ℕ is not well-founded.** -/
theorem not_wf_of_not_top {D : Sys ar} (h : ¬ Top D ℕ) {E : Type} [LinearOrder E] (C : Clo D ℕ E) (u : Up D ℕ) : ¬ WellFoundedLT E := by
  classical
  intro wf
  unfold Top at h; push Not at h
  obtain ⟨⟨s, v, hv⟩, ⟨t, w, hw⟩, ⟨i, hi⟩, hn⟩ := h
  have pq : D.lt ℕ ⟨s, v, hv⟩ ⟨t, w, hw⟩ := by
    rcases D.tot ℕ ⟨s, v, hv⟩ ⟨t, w, hw⟩ with l | e | l
    · exact l
    · cases e; exact absurd (hi i) (lt_irrefl _)
    · exact absurd l hn
  let l : Fin (ar s) := ⟨ar s - 1, by have h : i.1 < ar s := i.2; omega⟩
  have hl : ∀ j, j ≤ l := fun j => Fin.le_def.2 (by have := j.2; show j.1 ≤ ar s - 1; omega)
  have hl' : ∀ {j}, j ≠ l → j < l := fun {j} c => lt_of_le_of_ne (hl j) c
  let W : E → Fin (ar s) → E := fun e j => if j = l then e else C.at' (v j)
  have Wl : ∀ e, W e l = e := fun e => if_pos rfl
  have Wn : ∀ e {j}, j ≠ l → W e j = C.at' (v j) := fun e j c => if_neg c
  have sW : ∀ e, (∀ x, C.at' x < e) → StrictMono (W e) := fun e he a b hab => by
    have ha : a ≠ l := fun c => (hl b).not_gt (c ▸ hab)
    rw [Wn e ha]
    by_cases hb : b = l
    · rw [hb, Wl]; exact he _
    · rw [Wn e hb]; exact C.at_lt (hv hab)
  let A : Type := {e : E // ∀ x, C.at' x < e}
  let q : A := ⟨C.tm ⟨t, C.at' ∘ w, C.at_lt.comp hw⟩, fun x => C.at_tm x _⟩
  let nx : A → A := fun a => ⟨C.tm ⟨s, W a.1, sW _ a.2⟩, fun x => C.at_tm x _⟩
  have mono : ∀ a b : A, a.1 < b.1 → (nx a).1 < (nx b).1 := fun a b hab => by
    refine C.tm_lt _ _ (up_of_nat u E s _ _ _ _ {l} ⟨l, by simp⟩ (fun j hj => ?_) fun a ha b hb => ?_)
    · have : j ≠ l := by simpa using hj
      rw [Wn _ this, Wn _ this]
    · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb, Wl, Wl]; exact hab
  have first : (nx q).1 < q.1 := by
    refine C.tm_lt _ _ ((D.pattern hv hw _ _ (fun a b => ?_) fun a b => ?_).1 pq)
    · by_cases c : a = l
      · subst c
        rw [Wl]
        exact ⟨fun h => absurd ((hi b).trans_le (hv.monotone (hl i))) h.asymm, fun h => absurd (q.2 (w b)) h.asymm⟩
      · rw [Wn _ c]; exact C.at_lt.lt_iff_lt.symm
    · by_cases c : a = l
      · subst c
        rw [Wl]
        exact ⟨fun _ => q.2 (w b), fun _ => (hi b).trans_le (hv.monotone (hl i))⟩
      · rw [Wn _ c]; exact C.at_lt.lt_iff_lt.symm
  have all : ∀ n, (nx^[n + 1] q).1 < (nx^[n] q).1 := fun n => by
    induction n with
    | zero => exact first
    | succ n ih =>
      have := mono _ _ ih
      rwa [← Function.iterate_succ_apply' nx, ← Function.iterate_succ_apply' nx] at this
  exact not_wf_of (f := fun n => (nx^[n] q).1) (fun m n hn => strictAnti_nat_of_succ_lt (f := fun n => (nx^[n] q).1) all hn) wf.wf
theorem wf_nat : WellFoundedLT ℕ := inferInstance
theorem up_of_wf {D : Sys ar} (h : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X) : Up D ℕ := by
  haveI : WellFoundedLT (ℕ ×ₗ (ℕ ×ₗ ℕ)) := inferInstance
  exact by_contra fun u => not_wf_of_not_up u (h _)
end closure

/-! ### Existence -/
section exists_
variable {T : Type} {ar : T → ℕ}

/-- The order of the terms. -/
@[reducible] noncomputable def Sys.lo (D : Sys ar) (X : Type) [LinearOrder X] : LinearOrder (Tm ar X) := by
  classical
  haveI : Std.Trichotomous (D.lt X) := ⟨fun a b h1 h2 => ((D.tot X a b).resolve_left h1).resolve_right h2⟩
  haveI : IsStrictTotalOrder (Tm ar X) (D.lt X) := { irrefl := D.irr X, trans := D.tr X }
  exact linearOrderOfSTO (D.lt X)
/-- X + D(E). -/
noncomputable def Sys.next (D : Sys ar) (X : Type) [LinearOrder X] (E : (E : Type) × LinearOrder E) : (E : Type) × LinearOrder E :=
  letI := E.2; letI := D.lo E.1; ⟨X ⊕ₗ Tm ar E.1, inferInstance⟩
/-- The stages. -/
noncomputable def Sys.st (D : Sys ar) (X : Type) [i : LinearOrder X] : ℕ → (E : Type) × LinearOrder E
  | 0 => ⟨X, i⟩
  | n + 1 => D.next X (D.st X n)
def Sys.E (D : Sys ar) (X : Type) [LinearOrder X] (n : ℕ) : Type := (D.st X n).1
noncomputable instance (D : Sys ar) (X : Type) [LinearOrder X] (n : ℕ) : LinearOrder (D.E X n) := (D.st X n).2

variable (D : Sys ar) {X : Type} [LinearOrder X]
def at1 (n : ℕ) (x : X) : D.E X (n + 1) := toLex (Sum.inl x)
def tm1 (n : ℕ) (p : Tm ar (D.E X n)) : D.E X (n + 1) := toLex (Sum.inr p)
theorem at_at {n : ℕ} {x y : X} : at1 D n x < at1 D n y ↔ x < y := by
  letI : LinearOrder (D.st X n).1 := (D.st X n).2; letI : LinearOrder (Tm ar (D.st X n).1) := D.lo _; exact Sum.Lex.inl_lt_inl_iff
theorem at_tm {n : ℕ} (x : X) (p : Tm ar (D.E X n)) : at1 D n x < tm1 D n p := by
  letI : LinearOrder (D.st X n).1 := (D.st X n).2; letI : LinearOrder (Tm ar (D.st X n).1) := D.lo _; exact Sum.Lex.inl_lt_inr _ _
theorem tm_tm {n : ℕ} {p q : Tm ar (D.E X n)} : tm1 D n p < tm1 D n q ↔ D.lt _ p q := by
  letI : LinearOrder (D.st X n).1 := (D.st X n).2; letI : LinearOrder (Tm ar (D.st X n).1) := D.lo _; exact Sum.Lex.inr_lt_inr_iff
theorem cases_st {n : ℕ} (e : D.E X (n + 1)) : (∃ x, e = at1 D n x) ∨ ∃ p, e = tm1 D n p := by
  rcases h : ofLex e with x | p
  · exact .inl ⟨x, by rw [at1, ← h]; rfl⟩
  · exact .inr ⟨p, by rw [tm1, ← h]; rfl⟩

/-- The step from a stage to the next one, strictly increasing. -/
noncomputable def stepAux : ∀ n, {j : D.E X n → D.E X (n + 1) // StrictMono j}
  | 0 => ⟨fun x => at1 D 0 x, fun _ _ h => (at_at D).2 h⟩
  | n + 1 => ⟨fun e => match ofLex e with
      | .inl x => at1 D (n + 1) x
      | .inr p => tm1 D (n + 1) (p.map (stepAux n).1 (stepAux n).2), by
    intro a b h
    obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := cases_st D a <;> obtain ⟨y, rfl⟩ | ⟨q, rfl⟩ := cases_st D b
    · exact (at_at D).2 ((at_at D).1 h)
    · exact at_tm D _ _
    · exact ((at_tm D _ _).asymm h).elim
    · exact (tm_tm D).2 ((D.nat _ _ _ _ p q).1 ((tm_tm D).1 h))⟩
noncomputable def step (n : ℕ) : D.E X n → D.E X (n + 1) := (stepAux D n).1
theorem step_mono (n : ℕ) : StrictMono (step D n : D.E X n → _) := (stepAux D n).2
theorem step_at (n : ℕ) (x : X) : step D (n + 1) (at1 D n x) = at1 D (n + 1) x := rfl
theorem step_tm (n : ℕ) (p : Tm ar (D.E X n)) : step D (n + 1) (tm1 D n p) = tm1 D (n + 1) (p.map (step D n) (step_mono D n)) := rfl

/-- From stage n to stage m ≥ n. -/
noncomputable def up {n m : ℕ} (h : n ≤ m) : D.E X n → D.E X m := Nat.leRecOn h fun {k} => step D k
theorem up_self (n : ℕ) (e : D.E X n) : up D le_rfl e = e := Nat.leRecOn_self e
theorem up_succ {n m : ℕ} (h : n ≤ m) (e : D.E X n) : up D (h.trans m.le_succ) e = step D m (up D h e) := Nat.leRecOn_succ h e
theorem up_mono {n m : ℕ} (h : n ≤ m) : StrictMono (up D h : D.E X n → _) := by
  induction m, h using Nat.le_induction with
  | base => intro a b l; rwa [up_self, up_self]
  | succ m h ih => intro a b l; rw [up_succ D h, up_succ D h]; exact step_mono D m (ih l)
theorem up_up {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (e : D.E X n) : up D h' (up D h e) = up D (h.trans h') e := by
  induction k, h' using Nat.le_induction with
  | base => rw [up_self]
  | succ k h' ih => rw [up_succ D h', up_succ D (h.trans h'), ih]
theorem up_at {n m : ℕ} (h : n ≤ m) (x : X) : up D (Nat.succ_le_succ h) (at1 D n x) = at1 D m x := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self]
  | succ m h ih => rw [up_succ D (Nat.succ_le_succ h), ih, step_at]
theorem up_at0 {m : ℕ} (x : X) : up D (Nat.zero_le (m + 1)) (show D.E X 0 from x) = at1 D m x := by
  have h : up D (Nat.zero_le 1) (show D.E X 0 from x) = at1 D 0 x := by rw [up_succ D (le_refl 0), up_self]; rfl
  rw [← up_up D (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le m)), h]; exact up_at D (Nat.zero_le m) x
theorem up_tm {n m : ℕ} (h : n ≤ m) (p : Tm ar (D.E X n)) : up D (Nat.succ_le_succ h) (tm1 D n p) = tm1 D m (p.map (up D h) (up_mono D h)) := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self]; congr 1; cases p; simp only [Tm.map]; congr 1; funext i; exact (up_self D n _).symm
  | succ m h ih =>
    rw [up_succ D (Nat.succ_le_succ h), ih, step_tm]; congr 1; simp only [Tm.map]; congr 1; funext i; exact (up_succ D h _).symm

/-- The union of the stages, before identification. -/
def Pre (D : Sys ar) (X : Type) [LinearOrder X] : Type := Σ n, D.E X n
noncomputable instance : Preorder (Pre D X) where
  le a b := up D (le_max_left a.1 b.1) a.2 ≤ up D (le_max_right a.1 b.1) b.2
  le_refl a := le_rfl
  le_trans a b c h1 h2 := by
    have key : ∀ (a b : Pre D X) (m : ℕ) (ha : a.1 ≤ m) (hb : b.1 ≤ m), up D (le_max_left a.1 b.1) a.2 ≤ up D (le_max_right a.1 b.1) b.2 ↔ up D ha a.2 ≤ up D hb b.2 := fun a b m ha hb => by
      rw [← (up_mono D (max_le ha hb)).le_iff_le, up_up, up_up]
    rw [key a b (max a.1 (max b.1 c.1)) (by simp) (by simp)] at h1
    rw [key b c (max a.1 (max b.1 c.1)) (by simp) (by simp)] at h2
    rw [key a c (max a.1 (max b.1 c.1)) (by simp) (by simp)]
    exact h1.trans h2
theorem pre_le {a b : Pre D X} {m : ℕ} (ha : a.1 ≤ m) (hb : b.1 ≤ m) : a ≤ b ↔ up D ha a.2 ≤ up D hb b.2 := by
  show up D (le_max_left a.1 b.1) a.2 ≤ up D (le_max_right a.1 b.1) b.2 ↔ _
  rw [← (up_mono D (max_le ha hb)).le_iff_le, up_up, up_up]
instance : @Std.Total (Pre D X) (· ≤ ·) := ⟨fun a b => by
  rw [pre_le D (le_max_left a.1 b.1) (le_max_right a.1 b.1), pre_le D (le_max_right a.1 b.1) (le_max_left a.1 b.1)]; exact le_total _ _⟩

/-- The limit of the stages. -/
def Lim (D : Sys ar) (X : Type) [LinearOrder X] : Type := Antisymmetrization (Pre D X) (· ≤ ·)
open Classical in
noncomputable instance : LinearOrder (Lim D X) := inferInstanceAs (LinearOrder (Antisymmetrization (Pre D X) (· ≤ ·)))
def io (n : ℕ) (e : D.E X n) : Lim D X := toAntisymmetrization (· ≤ ·) (⟨n, e⟩ : Pre D X)
theorem io_mono (n : ℕ) : StrictMono (io D n : D.E X n → _) := by
  intro a b l
  refine toAntisymmetrization_lt_toAntisymmetrization_iff.2 (lt_iff_le_not_ge.2 ⟨(pre_le D (m := n) le_rfl le_rfl).2 ?_, fun h => ?_⟩)
  · rw [up_self, up_self]; exact l.le
  · have := (pre_le D (a := ⟨n, b⟩) (b := ⟨n, a⟩) (m := n) le_rfl le_rfl).1 h
    rw [up_self, up_self] at this; exact this.not_gt l
theorem io_up {n m : ℕ} (h : n ≤ m) (e : D.E X n) : io D m (up D h e) = io D n e := by
  refine le_antisymm (toAntisymmetrization_le_toAntisymmetrization_iff.2 ((pre_le D (m := m) le_rfl h).2 ?_)) (toAntisymmetrization_le_toAntisymmetrization_iff.2 ((pre_le D (m := m) h le_rfl).2 ?_)) <;> rw [up_self]
theorem io_all (e : Lim D X) : ∃ n a, io D n a = e := by
  induction e using Quotient.inductionOn' with
  | h a => exact ⟨a.1, a.2, rfl⟩
theorem common (p : Tm ar (Lim D X)) : ∃ n, ∃ q : Tm ar (D.E X n), q.map (io D n) (io_mono D n) = p := by
  choose n a h using fun i => io_all D (p.v i)
  refine ⟨Finset.univ.sup n, ⟨p.t, fun i => up D (Finset.le_sup (Finset.mem_univ i)) (a i), fun i j l => ?_⟩, ?_⟩
  · rw [← (io_mono D _).lt_iff_lt, io_up, io_up, h, h]; exact p.sm l
  · cases p; simp only [Tm.map]; congr 1; funext i; exact (io_up D _ _).trans (h i)
/-- The constructors on the limit. -/
noncomputable def tmL (p : Tm ar (Lim D X)) : Lim D X := io D _ (tm1 D _ (common D p).choose_spec.choose)
theorem tmL_lt {n m : ℕ} (p : Tm ar (D.E X n)) (q : Tm ar (D.E X m)) :
    io D _ (tm1 D n p) < io D _ (tm1 D m q) ↔ D.lt _ (p.map (io D n) (io_mono D n)) (q.map (io D m) (io_mono D m)) := by
  have e : ∀ {n k} (h : n ≤ k) (p : Tm ar (D.E X n)), (p.map (up D h) (up_mono D h)).map (io D k) (io_mono D k) = p.map (io D n) (io_mono D n) := fun h p => by
    simp only [Tm.map]; congr 1; funext i; exact io_up D h _
  rw [← io_up D (Nat.succ_le_succ (le_max_left n m)), ← io_up D (Nat.succ_le_succ (le_max_right n m)), up_tm, up_tm, (io_mono D _).lt_iff_lt, tm_tm, ← e (le_max_left n m) p, ← e (le_max_right n m) q]
  exact D.nat _ _ _ _ _ _
theorem tmL_io {n : ℕ} (p : Tm ar (D.E X n)) : tmL D (p.map (io D n) (io_mono D n)) = io D _ (tm1 D n p) := by
  have h := (common D (p.map (io D n) (io_mono D n))).choose_spec.choose_spec
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_) <;>
  · have := (tmL_lt D _ _).1 c; rw [h] at this; exact D.irr _ _ this

/-- **There is a closure over every X.** -/
noncomputable def limClo : Clo D X (Lim D X) where
  at' x := io D 0 x
  tm := tmL D
  at_lt := io_mono D 0
  at_tm x p := by
    have : io D 0 (x : D.E X 0) = io D ((common D p).choose + 1) (at1 D _ x) := by rw [← up_at0 D x, io_up]
    show io D 0 (x : D.E X 0) < _; rw [this]; exact io_mono D _ (at_tm D _ _)
  tm_lt p q h := (tmL_lt D _ _).2 (by rw [(common D p).choose_spec.choose_spec, (common D q).choose_spec.choose_spec]; exact h)
  gen S h1 h2 e := by
    have : ∀ n (a : D.E X n), io D n a ∈ S := fun n => by
      induction n with
      | zero => exact h1
      | succ n ih =>
        intro a
        obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := cases_st D a
        · rw [← up_at0 D x, io_up]; exact h1 x
        · rw [← tmL_io]; exact h2 _ fun i => ih _
    obtain ⟨n, a, rfl⟩ := io_all D e
    exact this n a
theorem exists_clo (X : Type) [LinearOrder X] : ∃ (E : Type) (_ : LinearOrder E), Nonempty (Clo D X E) := ⟨Lim D X, inferInstance, ⟨limClo D⟩⟩

/-- **When is the closure well-founded?** Exactly when D is, and the greatest argument decides. -/
theorem clo_iff : (∀ (X E : Type) [LinearOrder X] [LinearOrder E] [WellFoundedLT X], Clo D X E → WellFoundedLT E) ↔ (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X) ∧ Top D ℕ := by
  refine ⟨fun h => ?_, fun h X E _ _ _ C => C.wf h.1 h.2⟩
  have w : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X := fun X _ _ => (limClo D (X := X)).wf_base (h X _ (limClo D))
  exact ⟨w, by_contra fun t => not_wf_of_not_top t (limClo D) (up_of_wf w) (@h ℕ _ _ _ wf_nat (limClo D))⟩
/-- **Finitely many constructors: a finite test.** -/
theorem clo_iff_up [Finite T] : (∀ (X E : Type) [LinearOrder X] [LinearOrder E] [WellFoundedLT X], Clo D X E → WellFoundedLT E) ↔ Up D ℕ ∧ Top D ℕ := by
  rw [clo_iff, wf_iff_up]
end exists_

end LogicUnity.FoothillSystems
#print axioms LogicUnity.FoothillSystems.clo_iff
#print axioms LogicUnity.FoothillSystems.clo_iff_up
#print axioms LogicUnity.FoothillSystems.exists_clo
