import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbUnif

/-!
# Programs for formulas, with codes

`Pg`: seven kinds of programs, built from "false", "the last two entries are equal", "the last but one is in the last", "the last is in V", with "forget the last entry but one", "if then", "for all". `ev V M p x`: the value of p at the
sequence x = ((∅, x₀), x₁), … over the set M. `exists_pg`: **each formula is a program**, the same for all M that are closed under pairs. `gc p`: the code of p, a hereditarily finite set whose first entry is the depth of p.

`Cor t M C s`: a bounded condition: each member of C is made by the seven rules from members of C, and s has the right values at them. `cor_iff`: **then C consists of codes, and (c, x) ∈ s iff the program with the code c is true at x.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

inductive Pg
  | bot | eq | mem | big
  | skip (p : Pg)
  | imp (p q : Pg)
  | all (p : Pg)

/-- The value of a program at x, over M. -/
def ev (V : Set ZFSet.{u}) (M : ZFSet.{u}) : Pg → ZFSet.{u} → Prop
  | .bot, _ => False
  | .eq, x => ∃ y a, x = ZFSet.pair (ZFSet.pair y a) a
  | .mem, x => ∃ y a b, x = ZFSet.pair (ZFSet.pair y a) b ∧ a ∈ b
  | .big, x => ∃ y a, x = ZFSet.pair y a ∧ a ∈ V
  | .skip p, x => ∃ y a b, x = ZFSet.pair (ZFSet.pair y a) b ∧ ev V M p (ZFSet.pair y b)
  | .imp p q, x => ev V M p x → ev V M q x
  | .all p, x => ∀ a ∈ M, ev V M p (ZFSet.pair x a)

/-- The depth. -/
def dp : Pg → ℕ
  | .bot | .eq | .mem | .big => 0
  | .skip p => dp p + 1
  | .imp p q => max (dp p) (dp q) + 1
  | .all p => dp p + 1

/-- The number n as a set. -/
noncomputable def nu (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem nu_inj {n m : ℕ} (h : nu.{u} n = nu m) : n = m := by exact_mod_cast Ordinal.toZFSet_injective h
theorem nu_mem {n m : ℕ} : nu.{u} n ∈ nu m ↔ n < m := Ordinal.toZFSet_mem_toZFSet_iff.trans Nat.cast_lt
theorem mem_nu {n : ℕ} {z : ZFSet.{u}} : z ∈ nu n ↔ ∃ m < n, z = nu m := by
  rw [nu, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨m, by exact_mod_cast ha, rfl⟩
  · rintro ⟨m, h, rfl⟩; exact ⟨m, by exact_mod_cast h, rfl⟩

/-- **The code of a program.** -/
noncomputable def gc : Pg → ZFSet.{u}
  | .bot => ZFSet.pair (nu 0) (ZFSet.pair (nu 0) (nu 0))
  | .eq => ZFSet.pair (nu 0) (ZFSet.pair (nu 1) (nu 0))
  | .mem => ZFSet.pair (nu 0) (ZFSet.pair (nu 2) (nu 0))
  | .big => ZFSet.pair (nu 0) (ZFSet.pair (nu 3) (nu 0))
  | .skip p => ZFSet.pair (nu (dp p + 1)) (ZFSet.pair (nu 4) (gc p))
  | .imp p q => ZFSet.pair (nu (max (dp p) (dp q) + 1)) (ZFSet.pair (nu 5) (ZFSet.pair (gc p) (gc q)))
  | .all p => ZFSet.pair (nu (dp p + 1)) (ZFSet.pair (nu 6) (gc p))

theorem pair_iff {a b c d : ZFSet.{u}} : ZFSet.pair a b = ZFSet.pair c d ↔ a = c ∧ b = d :=
  ⟨fun h => ZFSet.pair_injective h, fun ⟨h, k⟩ => by rw [h, k]⟩

/-- The first entry is the depth. -/
theorem gc_dp (p : Pg) : ∃ r, gc.{u} p = ZFSet.pair (nu (dp p)) r := by
  cases p <;> exact ⟨_, rfl⟩

theorem gc_inj : ∀ {p q : Pg}, gc.{u} p = gc q → p = q := by
  have n (i j : ℕ) : nu.{u} i = nu j ↔ i = j := ⟨nu_inj, fun h => h ▸ rfl⟩
  intro p
  induction p with
  | skip p ih => intro q h; cases q <;> simp [gc, n] at h ⊢; exact ih h.2
  | all p ih => intro q h; cases q <;> simp [gc, n] at h ⊢; exact ih h.2
  | imp p p' ih ih' => intro q h; cases q <;> simp [gc, n] at h ⊢; exact ⟨ih h.2.1, ih' h.2.2⟩
  | _ => intro q h; cases q <;> simp [gc, n] at h ⊢

/-- **There are finitely many programs of depth ≤ n.** -/
theorem dp_finite (n : ℕ) : {p : Pg | dp p ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (show ({.bot, .eq, .mem, .big} : Set Pg).Finite from by simp).subset fun p hp => ?_
    cases p <;> simp [dp] at hp ⊢
  | succ n ih =>
    refine (((ih.union ((ih.image .skip).union (ih.image .all))).union ((ih.prod ih).image fun x => .imp x.1 x.2)).union
      (show ({.bot, .eq, .mem, .big} : Set Pg).Finite from by simp)).subset fun p hp => ?_
    cases p with
    | skip p => exact .inl (.inl (.inr (.inl ⟨p, by simpa [dp] using hp, rfl⟩)))
    | all p => exact .inl (.inl (.inr (.inr ⟨p, by simpa [dp] using hp, rfl⟩)))
    | imp p q => exact .inl (.inr ⟨(p, q), by simpa [dp] using hp, rfl⟩)
    | _ => exact .inr (by simp)

/-! ### Formulas are programs -/

/-- The sequence ((∅, x₀), x₁), … -/
noncomputable def vt : ∀ {n : ℕ}, (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _+1, w => ZFSet.pair (vt (Fin.init w)) (w (Fin.last _))

theorem vt_snoc {n : ℕ} (w : Fin n → ZFSet.{u}) (a : ZFSet.{u}) : vt (Fin.snoc w a : Fin (n+1) → ZFSet.{u}) = ZFSet.pair (vt w) a := by
  rw [vt, Fin.init_snoc, Fin.snoc_last]

/-- "The last entry is the entry i." -/
theorem exists_pick : ∀ {n : ℕ} (i : Fin n), ∃ p : Pg, ∀ (V : Set ZFSet.{u}) (M : ZFSet.{u}) (w : Fin n → ZFSet.{u}) (a : ZFSet.{u}), ev V M p (ZFSet.pair (vt w) a) ↔ w i = a
  | 0, i => i.elim0
  | n+1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine ⟨.eq, fun V M w a => ?_⟩
      simp only [ev, vt, pair_iff]
      exact ⟨fun ⟨y, b, ⟨h1, h2⟩, h3⟩ => h2.trans h3.symm, fun h => ⟨_, a, ⟨rfl, h⟩, rfl⟩⟩
    · obtain ⟨p, hp⟩ := exists_pick i
      refine ⟨.skip p, fun V M w a => ?_⟩
      simp only [ev, vt, pair_iff]
      constructor
      · rintro ⟨y, c, b, ⟨⟨rfl, -⟩, rfl⟩, h⟩; exact (hp V M _ _).mp h
      · exact fun h => ⟨_, _, a, ⟨⟨rfl, rfl⟩, rfl⟩, (hp V M _ _).mpr h⟩

/-- **Each formula is a program.** -/
theorem exists_pg : ∀ (n : ℕ) (φ : F n), ∃ p : Pg, ∀ (V X : Set ZFSet.{u}) (M : ZFSet.{u}), (∀ z, z ∈ M ↔ z ∈ X) → ∀ v : Fin n → X, ev V M p (vt fun i => (v i).1) ↔ In' V X φ v := by
  refine Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun n => ⟨.bot, fun V X M h v => Iff.rfl⟩
  · intro n i j
    obtain ⟨p, hp⟩ := exists_pick.{u} i
    obtain ⟨q, hq⟩ := exists_pick.{u} j
    refine ⟨.all (.imp p q), fun V X M h v => ?_⟩
    simp only [ev, hp, hq]
    exact ⟨fun k => Subtype.ext (k _ ((h _).mpr (v i).2) rfl).symm, fun k a _ e => (congrArg Subtype.val (show v i = v j from k)).symm.trans e⟩
  · intro n i j
    obtain ⟨p, hp⟩ := exists_pick.{u} i
    obtain ⟨q, hq⟩ := exists_pick.{u} j
    refine ⟨.all (.imp p (.all (.imp (.skip q) .mem))), fun V X M h v => ?_⟩
    have e (a b : ZFSet.{u}) : ev V M (.skip q) (ZFSet.pair (ZFSet.pair (vt fun i => (v i).1) a) b) ↔ (v j).1 = b := by
      simp only [ev, pair_iff]
      constructor
      · rintro ⟨y, c, b, ⟨⟨rfl, -⟩, rfl⟩, h⟩; exact (hq V M _ _).mp h
      · exact fun h => ⟨_, _, b, ⟨⟨rfl, rfl⟩, rfl⟩, (hq V M _ _).mpr h⟩
    have e' (y a b : ZFSet.{u}) : ev V M .mem (ZFSet.pair (ZFSet.pair y a) b) ↔ a ∈ b := by
      simp only [ev, pair_iff]
      exact ⟨fun ⟨_, _, _, ⟨⟨_, h1⟩, h2⟩, h3⟩ => by rw [h1, h2]; exact h3, fun h => ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, h⟩⟩
    have e0 : ev V M (.all (.imp p (.all (.imp (.skip q) .mem)))) (vt fun i => (v i).1) ↔ ∀ a ∈ M, (v i).1 = a → ∀ b ∈ M, (v j).1 = b → a ∈ b := by
      refine forall_congr' fun a => imp_congr_right fun _ => imp_congr (hp V M _ _) (forall_congr' fun b => imp_congr_right fun _ => imp_congr (e a b) (e' _ a b))
    refine e0.trans ⟨fun k => k _ ((h _).mpr (v i).2) rfl _ ((h _).mpr (v j).2) rfl, ?_⟩
    rintro k a - rfl b - rfl; exact k
  · intro n i
    obtain ⟨p, hp⟩ := exists_pick.{u} i
    refine ⟨.all (.imp p .big), fun V X M h v => ?_⟩
    have e' (y a : ZFSet.{u}) : ev V M .big (ZFSet.pair y a) ↔ a ∈ V := by
      simp only [ev, pair_iff]
      exact ⟨fun ⟨_, _, ⟨_, h1⟩, h3⟩ => by rw [h1]; exact h3, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
    have e0 : ev V M (.all (.imp p .big)) (vt fun i => (v i).1) ↔ ∀ a ∈ M, (v i).1 = a → a ∈ V :=
      forall_congr' fun a => imp_congr_right fun _ => imp_congr (hp V M _ _) (e' _ a)
    refine e0.trans ⟨fun k => k _ ((h _).mpr (v i).2) rfl, ?_⟩
    rintro k a - rfl; exact k
  · rintro n φ ψ ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨.imp p q, fun V X M h v => imp_congr (hp V X M h v) (hq V X M h v)⟩
  · rintro n φ ⟨p, hp⟩
    refine ⟨.all p, fun V X M h v => ?_⟩
    have s (x : X) : ZFSet.pair (vt fun i => (v i).1) x.1 = vt fun i => ((Fin.snoc v x : Fin (n+1) → X) i).1 := by
      rw [← vt_snoc]
      refine congrArg _ (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    constructor
    · exact fun k x => (hp V X M h _).mp (s x ▸ k x.1 ((h _).mpr x.2))
    · exact fun k a ha => by
        have := (hp V X M h _).mpr (k ⟨a, (h a).mp ha⟩)
        rw [← s] at this; exact this

/-! ### The condition on partial truth -/

section Cor
variable (S : Str.{v})

/-- n = m + 1. -/
def Sc (n m : S.M) : Prop := S.E m n ∧ (∀ z, S.E z n → S.E z m ∨ z = m) ∧ ∀ z, S.E z m → S.E z n
/-- m ⊆ k. -/
def Sb (m k : S.M) : Prop := ∀ z, S.E z m → S.E z k

/-- "n is one more than the first entry of p." -/
def D1 (M n p : S.M) : Prop := ∃ m, S.E m M ∧ ∃ r, S.E r M ∧ S.Pr p m r ∧ Sc S n m
/-- "n is one more than the maximum of the first entries of p and q." -/
def D2 (M n p q : S.M) : Prop := ∃ m, S.E m M ∧ ∃ r, S.E r M ∧ ∃ k, S.E k M ∧ ∃ l, S.E l M ∧ S.Pr p m r ∧ S.Pr q k l ∧ (Sb S k m ∧ Sc S n m ∨ Sb S m k ∧ Sc S n k)

def XEq (M x : S.M) : Prop := ∃ u, S.E u M ∧ ∃ y, S.E y M ∧ ∃ a, S.E a M ∧ S.Pr x u a ∧ S.Pr u y a
def XMem (M x : S.M) : Prop := ∃ u, S.E u M ∧ ∃ y, S.E y M ∧ ∃ a, S.E a M ∧ ∃ b, S.E b M ∧ S.Pr x u b ∧ S.Pr u y a ∧ S.E a b
def XBig (M x : S.M) : Prop := ∃ y, S.E y M ∧ ∃ a, S.E a M ∧ S.Pr x y a ∧ S.P a
def XSkip (M s p x : S.M) : Prop := ∃ u, S.E u M ∧ ∃ y, S.E y M ∧ ∃ a, S.E a M ∧ ∃ b, S.E b M ∧ ∃ z, S.E z M ∧ S.Pr x u b ∧ S.Pr u y a ∧ S.Pr z y b ∧ S.Vl s p z
def XAll (M s p x : S.M) : Prop := ∀ a, S.E a M → ∀ z, S.E z M → S.Pr z x a → S.Vl s p z

/-- One member c = (n, r) of C, with its values in s. The t i are the numbers 0, …, 6. -/
def Cl (t : Fin 7 → S.M) (M C s c n r : S.M) : Prop :=
  (n = t 0 ∧ S.Pr r (t 0) (t 0) ∧ ∀ x, S.E x M → ¬ S.Vl s c x) ∨
  (n = t 0 ∧ S.Pr r (t 1) (t 0) ∧ ∀ x, S.E x M → (S.Vl s c x ↔ XEq S M x)) ∨
  (n = t 0 ∧ S.Pr r (t 2) (t 0) ∧ ∀ x, S.E x M → (S.Vl s c x ↔ XMem S M x)) ∨
  (n = t 0 ∧ S.Pr r (t 3) (t 0) ∧ ∀ x, S.E x M → (S.Vl s c x ↔ XBig S M x)) ∨
  (∃ p, S.E p C ∧ S.Pr r (t 4) p ∧ D1 S M n p ∧ ∀ x, S.E x M → (S.Vl s c x ↔ XSkip S M s p x)) ∨
  (∃ p, S.E p C ∧ ∃ q, S.E q C ∧ ∃ w, S.E w M ∧ S.Pr r (t 5) w ∧ S.Pr w p q ∧ D2 S M n p q ∧ ∀ x, S.E x M → (S.Vl s c x ↔ (S.Vl s p x → S.Vl s q x))) ∨
  ∃ p, S.E p C ∧ S.Pr r (t 6) p ∧ D1 S M n p ∧ ∀ x, S.E x M → (S.Vl s c x ↔ XAll S M s p x)

/-- **Each member of C is made by the rules from members of C, and s has the right values.** -/
def Cor (t : Fin 7 → S.M) (M C s : S.M) : Prop := ∀ c, S.E c C → ∃ n, S.E n M ∧ ∃ r, S.E r M ∧ S.Pr c n r ∧ Cl S t M C s c n r

end Cor

macro "vr" : tactic => `(tactic| exact ⟨_, fun _ _ => rfl⟩)
/-- Like `bdf`, with pairs and values. -/
macro "bdp" : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Bd.false
  | with_reducible apply bd_pr
  | with_reducible apply bd_vl
  | with_reducible apply Bd.iff
  | with_reducible apply Bd.and
  | with_reducible apply Bd.or
  | with_reducible apply Bd.not
  | with_reducible apply Bd.all
  | with_reducible apply Bd.ex
  | with_reducible apply Bd.imp
  | with_reducible apply Bd.eq
  | with_reducible apply Bd.mem
  | with_reducible apply Bd.big
  | exact ⟨_, fun _ _ => rfl⟩)

theorem bd_sc : Bd.{v} 2 fun S x => Sc S (x 0) (x 1) := by unfold Sc; bdp
theorem bd_d1 : Bd.{v} 3 fun S x => D1 S (x 0) (x 1) (x 2) := by unfold D1 Sc; bdp
theorem bd_d2 : Bd.{v} 4 fun S x => D2 S (x 0) (x 1) (x 2) (x 3) := by unfold D2 Sc Sb; bdp
theorem bd_cl : Bd.{v} 13 fun S x => Cl S (fun i => x (Fin.castLE (by omega) i)) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) := by
  unfold Cl D1 D2 Sc Sb XEq XMem XBig XSkip XAll
  bdp
/-- **The condition is one bounded formula.** -/
theorem bd_cor : Bd.{v} 10 fun S x => Cor S (fun i => x (Fin.castLE (by omega) i)) (x 7) (x 8) (x 9) := by
  unfold Cor Cl D1 D2 Sc Sb XEq XMem XBig XSkip XAll
  bdp

/-! ### What the condition says for sets -/

/-- M is transitive, closed under pairs, and has the numbers. -/
structure Goo (M : ZFSet.{u}) : Prop where
  tr : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  pr : ∀ x ∈ M, ∀ y ∈ M, ZFSet.pair x y ∈ M
  num : ∀ n, nu n ∈ M

section Sets
variable {V : Set ZFSet.{u}} {M C s : ZFSet.{u}} (g : Goo M)

theorem rk_pair {a b : ZFSet.{u}} : a.rank < (ZFSet.pair a b).rank ∧ b.rank < (ZFSet.pair a b).rank := by
  have h1 : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
  have h2 : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
  exact ⟨(ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans (ZFSet.rank_lt_of_mem h1), (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inr rfl))).trans (ZFSet.rank_lt_of_mem h2)⟩

include g in
theorem Goo.parts {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ M) : a ∈ M ∧ b ∈ M :=
  have t : Trans' {z | z ∈ M} := g.tr
  have h1 : ({a} : ZFSet.{u}) ∈ M := t _ h _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
  ⟨t _ h1 _ (ZFSet.mem_singleton.mpr rfl), right_mem t h⟩

include g in
theorem gc_mem (p : Pg) : gc p ∈ M := by
  induction p with
  | skip p ih => exact g.pr _ (g.num _) _ (g.pr _ (g.num _) _ ih)
  | all p ih => exact g.pr _ (g.num _) _ (g.pr _ (g.num _) _ ih)
  | imp p q ih ih' => exact g.pr _ (g.num _) _ (g.pr _ (g.num _) _ (g.pr _ ih _ ih'))
  | _ => exact g.pr _ (g.num _) _ (g.pr _ (g.num _) _ (g.num _))

theorem scZ {n : ZFSet.{u}} {m : ℕ} : Sc (ZV V) n (nu m) ↔ n = nu (m+1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext z
    constructor
    · intro hz
      rcases h2 z hz with h | h
      · obtain ⟨k, hk, rfl⟩ := mem_nu.mp h; exact nu_mem.mpr (by omega)
      · rw [show z = nu m from h]; exact nu_mem.mpr (by omega)
    · intro hz
      obtain ⟨k, hk, rfl⟩ := mem_nu.mp hz
      rcases (show k < m ∨ k = m by omega) with h | rfl
      · exact h3 _ (nu_mem.mpr h)
      · exact h1
  · rintro rfl
    refine ⟨nu_mem.mpr (by omega), fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_nu.mp hz
      rcases (show k < m ∨ k = m by omega) with h | rfl
      · exact .inl (nu_mem.mpr h)
      · exact .inr rfl
    · obtain ⟨k, hk, rfl⟩ := mem_nu.mp hz; exact nu_mem.mpr (by omega)

theorem sbZ {m k : ℕ} : Sb (ZV V) (nu.{u} m) (nu k) ↔ m ≤ k := by
  constructor
  · intro h
    by_contra l
    exact absurd (nu_mem.mp (h (nu k) (nu_mem.mpr (by omega)))) (lt_irrefl _)
  · intro h z hz
    obtain ⟨i, hi, rfl⟩ := mem_nu.mp hz; exact nu_mem.mpr (by omega)

include g in
theorem d1Z {n : ZFSet.{u}} {p : Pg} : D1 (ZV V) M n (gc p) ↔ n = nu (dp p + 1) := by
  obtain ⟨r, e⟩ := gc_dp.{u} p
  constructor
  · rintro ⟨m, -, r', -, h1, h2⟩
    have h1 := prZ.mp h1
    rw [e, pair_iff] at h1
    rw [← h1.1] at h2; exact scZ.mp h2
  · rintro rfl
    exact ⟨nu (dp p), g.num _, r, (g.parts (e ▸ gc_mem g p)).2, prZ.mpr e, scZ.mpr rfl⟩

include g in
theorem d2Z {n : ZFSet.{u}} {p q : Pg} : D2 (ZV V) M n (gc p) (gc q) ↔ n = nu (max (dp p) (dp q) + 1) := by
  obtain ⟨r, e⟩ := gc_dp.{u} p
  obtain ⟨r', e'⟩ := gc_dp.{u} q
  constructor
  · rintro ⟨m, -, l, -, k, -, l', -, h1, h2, h3⟩
    have h1 := prZ.mp h1
    have h2 := prZ.mp h2
    rw [e, pair_iff] at h1
    rw [e', pair_iff] at h2
    rw [← h1.1, ← h2.1] at h3
    rcases h3 with ⟨h, k⟩ | ⟨h, k⟩
    · rw [max_eq_left (sbZ.mp h)]; exact scZ.mp k
    · rw [max_eq_right (sbZ.mp h)]; exact scZ.mp k
  · rintro rfl
    refine ⟨nu (dp p), g.num _, r, (g.parts (e ▸ gc_mem g p)).2, nu (dp q), g.num _, r', (g.parts (e' ▸ gc_mem g q)).2, prZ.mpr e, prZ.mpr e', ?_⟩
    rcases le_total (dp q) (dp p) with h | h
    · exact .inl ⟨sbZ.mpr h, scZ.mpr (by rw [max_eq_left h])⟩
    · exact .inr ⟨sbZ.mpr h, scZ.mpr (by rw [max_eq_right h])⟩

variable {x : ZFSet.{u}}
include g

theorem xeqZ (hx : x ∈ M) : XEq (ZV V) M x ↔ ev V M .eq x := by
  constructor
  · rintro ⟨u, -, y, -, a, -, h1, h2⟩
    exact ⟨y, a, by rw [← prZ.mp h2]; exact prZ.mp h1⟩
  · rintro ⟨y, a, rfl⟩
    have h1 := g.parts hx
    have h2 := g.parts h1.1
    exact ⟨_, h1.1, y, h2.1, a, h2.2, prZ.mpr rfl, prZ.mpr rfl⟩

theorem xmemZ (hx : x ∈ M) : XMem (ZV V) M x ↔ ev V M .mem x := by
  constructor
  · rintro ⟨u, -, y, -, a, -, b, -, h1, h2, h3⟩
    exact ⟨y, a, b, by rw [← prZ.mp h2]; exact prZ.mp h1, h3⟩
  · rintro ⟨y, a, b, rfl, h⟩
    have h1 := g.parts hx
    have h2 := g.parts h1.1
    exact ⟨_, h1.1, y, h2.1, a, h2.2, b, h1.2, prZ.mpr rfl, prZ.mpr rfl, h⟩

theorem xbigZ (hx : x ∈ M) : XBig (ZV V) M x ↔ ev V M .big x := by
  constructor
  · rintro ⟨y, -, a, -, h1, h2⟩; exact ⟨y, a, prZ.mp h1, h2⟩
  · rintro ⟨y, a, rfl, h⟩
    have h1 := g.parts hx
    exact ⟨y, h1.1, a, h1.2, prZ.mpr rfl, h⟩

theorem xskipZ {c : ZFSet.{u}} {p : Pg} (hs : ∀ z ∈ M, ZFSet.pair c z ∈ s ↔ ev V M p z) (hx : x ∈ M) : XSkip (ZV V) M s c x ↔ ev V M (.skip p) x := by
  constructor
  · rintro ⟨u, -, y, -, a, -, b, -, z, hz, h1, h2, h3, h4⟩
    refine ⟨y, a, b, by rw [← prZ.mp h2]; exact prZ.mp h1, ?_⟩
    rw [← prZ.mp h3]; exact (hs z hz).mp (vlZ.mp h4)
  · rintro ⟨y, a, b, rfl, h⟩
    have h1 := g.parts hx
    have h2 := g.parts h1.1
    have h3 := g.pr _ h2.1 _ h1.2
    exact ⟨_, h1.1, y, h2.1, a, h2.2, b, h1.2, _, h3, prZ.mpr rfl, prZ.mpr rfl, prZ.mpr rfl, vlZ.mpr ((hs _ h3).mpr h)⟩

theorem xallZ {c : ZFSet.{u}} {p : Pg} (hs : ∀ z ∈ M, ZFSet.pair c z ∈ s ↔ ev V M p z) (hx : x ∈ M) : XAll (ZV V) M s c x ↔ ev V M (.all p) x := by
  constructor
  · intro h a ha
    have h3 := g.pr _ hx _ ha
    exact (hs _ h3).mp (vlZ.mp (h a ha _ h3 (prZ.mpr rfl)))
  · intro h a ha z hz e
    obtain rfl := prZ.mp e
    exact vlZ.mpr ((hs _ hz).mpr (h a ha))

/-- **The members of C are codes, and s has the values of the programs.** -/
theorem cor_iff (h : Cor (ZV V) (fun i => nu i) M C s) : ∀ c ∈ C, ∃ p, c = gc p ∧ ∀ x ∈ M, ZFSet.pair c x ∈ s ↔ ev V M p x := by
  have key : ∀ o : Ordinal.{u}, ∀ c ∈ C, c.rank = o → ∃ p, c = gc p ∧ ∀ x ∈ M, ZFSet.pair c x ∈ s ↔ ev V M p x := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
    rintro c hc rfl
    have ih (c' : ZFSet.{u}) (hc' : c' ∈ C) (l : c'.rank < c.rank) := ih _ l c' hc' rfl
    obtain ⟨n, -, r, -, e, h⟩ := h c hc
    have e := prZ.mp e
    have rr : r.rank < c.rank := by rw [e]; exact rk_pair.2
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨p, hp, h1, h2, h3⟩ | ⟨p, hp, q, hq, w, -, h1, h2, h3, h4⟩ | ⟨p, hp, h1, h2, h3⟩
    · exact ⟨.bot, by rw [e, prZ.mp h2, h1]; rfl, fun x hx => ⟨fun k => h3 x hx (vlZ.mpr k), fun k => k.elim⟩⟩
    · exact ⟨.eq, by rw [e, prZ.mp h2, h1]; rfl, fun x hx => vlZ.symm.trans ((h3 x hx).trans (xeqZ g hx))⟩
    · exact ⟨.mem, by rw [e, prZ.mp h2, h1]; rfl, fun x hx => vlZ.symm.trans ((h3 x hx).trans (xmemZ g hx))⟩
    · exact ⟨.big, by rw [e, prZ.mp h2, h1]; rfl, fun x hx => vlZ.symm.trans ((h3 x hx).trans (xbigZ g hx))⟩
    · have h1 := prZ.mp h1
      obtain ⟨P, rfl, k⟩ := ih p hp (lt_trans (by rw [h1]; exact rk_pair.2) rr)
      exact ⟨.skip P, by rw [e, h1, (d1Z g).mp h2]; rfl, fun x hx => vlZ.symm.trans ((h3 x hx).trans (xskipZ g k hx))⟩
    · have h1 := prZ.mp h1
      have h2 := prZ.mp h2
      have rw' : w.rank < c.rank := lt_trans (by rw [h1]; exact rk_pair.2) rr
      obtain ⟨P, rfl, k⟩ := ih p hp (lt_trans (by rw [h2]; exact rk_pair.1) rw')
      obtain ⟨Q, rfl, k'⟩ := ih q hq (lt_trans (by rw [h2]; exact rk_pair.2) rw')
      exact ⟨.imp P Q, by rw [e, h1, h2, (d2Z g).mp h3]; rfl, fun x hx => vlZ.symm.trans ((h4 x hx).trans (imp_congr (vlZ.trans (k x hx)) (vlZ.trans (k' x hx))))⟩
    · have h1 := prZ.mp h1
      obtain ⟨P, rfl, k⟩ := ih p hp (lt_trans (by rw [h1]; exact rk_pair.2) rr)
      exact ⟨.all P, by rw [e, h1, (d1Z g).mp h2]; rfl, fun x hx => vlZ.symm.trans ((h3 x hx).trans (xallZ g k hx))⟩
  exact fun c hc => key _ c hc rfl

/-- The codes of the direct parts of a program are in C. -/
def Pin (C : ZFSet.{u}) : Pg → Prop
  | .skip p => gc p ∈ C
  | .imp p q => gc p ∈ C ∧ gc q ∈ C
  | .all p => gc p ∈ C
  | _ => True

/-- **The converse.** -/
theorem cor_of (h : ∀ c ∈ C, ∃ p, c = gc p ∧ Pin C p ∧ ∀ x ∈ M, ZFSet.pair c x ∈ s ↔ ev V M p x) : Cor (ZV V) (fun i => nu i) M C s := by
  have val (p : Pg) (hp : gc p ∈ C) : ∀ x ∈ M, ZFSet.pair (gc p) x ∈ s ↔ ev V M p x := by
    obtain ⟨q, e, -, k⟩ := h _ hp
    obtain rfl := gc_inj e; exact k
  intro c hc
  obtain ⟨p, rfl, hp, k⟩ := h c hc
  cases p with
  | bot => exact ⟨_, (g.num _), _, (g.parts (gc_mem g .bot)).2, prZ.mpr rfl, .inl ⟨rfl, prZ.mpr rfl, fun x hx k' => (k x hx).mp (vlZ.mp k')⟩⟩
  | eq => exact ⟨_, (g.num _), _, (g.parts (gc_mem g .eq)).2, prZ.mpr rfl, .inr (.inl ⟨rfl, prZ.mpr rfl, fun x hx => (vlZ.trans (k x hx)).trans (xeqZ g hx).symm⟩)⟩
  | mem => exact ⟨_, (g.num _), _, (g.parts (gc_mem g .mem)).2, prZ.mpr rfl, .inr (.inr (.inl ⟨rfl, prZ.mpr rfl, fun x hx => (vlZ.trans (k x hx)).trans (xmemZ g hx).symm⟩))⟩
  | big => exact ⟨_, (g.num _), _, (g.parts (gc_mem g .big)).2, prZ.mpr rfl, .inr (.inr (.inr (.inl ⟨rfl, prZ.mpr rfl, fun x hx => (vlZ.trans (k x hx)).trans (xbigZ g hx).symm⟩)))⟩
  | skip p => exact ⟨_, (g.num _), _, (g.parts (gc_mem g (.skip p))).2, prZ.mpr rfl, .inr (.inr (.inr (.inr (.inl ⟨gc p, hp, prZ.mpr rfl, (d1Z g).mpr rfl,
      fun x hx => (vlZ.trans (k x hx)).trans (xskipZ g (val p hp) hx).symm⟩))))⟩
  | imp p q => exact ⟨_, (g.num _), _, (g.parts (gc_mem g (.imp p q))).2, prZ.mpr rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨gc p, hp.1, gc q, hp.2, _, g.pr _ (gc_mem g p) _ (gc_mem g q), prZ.mpr rfl, prZ.mpr rfl, (d2Z g).mpr rfl,
      fun x hx => (vlZ.trans (k x hx)).trans (imp_congr (vlZ.trans (val p hp.1 x hx)) (vlZ.trans (val q hp.2 x hx))).symm⟩)))))⟩
  | all p => exact ⟨_, (g.num _), _, (g.parts (gc_mem g (.all p))).2, prZ.mpr rfl, .inr (.inr (.inr (.inr (.inr (.inr ⟨gc p, hp, prZ.mpr rfl, (d1Z g).mpr rfl,
      fun x hx => (vlZ.trans (k x hx)).trans (xallZ g (val p hp) hx).symm⟩)))))⟩

end Sets
end Tru
end LogicUnity.CrossRepo.MainCoitPart
