import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruPg

/-!
# The truth relation of L_d[V], as a set

d is a limit, M = L_d[V] as a set. `exists_part`: for each program p, a part of the truth relation that contains p is an element of L_{d+1}[V]. `dl_sat`: so the truth relation {(c, x) : the program with the code c is true at x} is definable over
L_{d+1}[V], and it is an **element of L_{d+2}[V]** (`truth_mem`), **but not of L_{d+1}[V]** (`truth_not`).

`Full`: one bounded formula, the same for all V and d, that says "C is the set of the codes and T is the truth relation" (`full_iff`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

/-! ### The formula for the whole truth relation -/

section Formula
variable (S : Str.{v})

/-- c = (n, r) is made by one of the rules from members of C. -/
def Mk (t : Fin 7 → S.M) (M C n r : S.M) : Prop :=
  (n = t 0 ∧ (S.Pr r (t 0) (t 0) ∨ S.Pr r (t 1) (t 0) ∨ S.Pr r (t 2) (t 0) ∨ S.Pr r (t 3) (t 0))) ∨ (∃ p, S.E p C ∧ (S.Pr r (t 4) p ∨ S.Pr r (t 6) p) ∧ D1 S M n p) ∨
  ∃ p, S.E p C ∧ ∃ q, S.E q C ∧ ∃ w, S.E w M ∧ S.Pr r (t 5) w ∧ S.Pr w p q ∧ D2 S M n p q

/-- **"C is the set of the codes and T is the truth relation of (M, ∈, V)."** The t i are the numbers 0, …, 6. -/
def Full (t : Fin 7 → S.M) (M C T : S.M) : Prop := Cor S t M C T ∧ (∀ c, S.E c M → ∀ n, S.E n M → ∀ r, S.E r M → S.Pr c n r → Mk S t M C n r → S.E c C) ∧
  ∀ z, S.E z T → ∃ c, S.E c C ∧ ∃ x, S.E x M ∧ S.Pr z c x

end Formula

/-- **One bounded formula.** -/
theorem bd_full : Bd.{v} 10 fun S x => Full S (fun i => x (Fin.castLE (by omega) i)) (x 7) (x 8) (x 9) := by
  refine bd_cor.and (Bd.and ?_ ?_)
  · unfold Mk D1 D2 Sc Sb
    bdp
  · bdp

theorem full_iff {V : Set ZFSet.{u}} {M C T : ZFSet.{u}} (g : Goo M) : Full (ZV V) (fun i => nu i) M C T ↔ (∀ c, c ∈ C ↔ ∃ p, c = gc p) ∧ ∀ z, z ∈ T ↔ ∃ p, ∃ x ∈ M, z = ZFSet.pair (gc p) x ∧ ev V M p x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have cor := cor_iff g h1
    have all (p : Pg) : gc p ∈ C := by
      have mk (p : Pg) (n r : ZFSet.{u}) (e : gc p = ZFSet.pair n r) (h : Mk (ZV V) (fun i => nu i) M C n r) : gc p ∈ C := by
        have m := g.parts (e ▸ gc_mem g p)
        exact h2 _ (gc_mem g p) n m.1 r m.2 (prZ.mpr e) h
      induction p with
      | bot => exact mk _ _ _ rfl (.inl ⟨rfl, .inl (prZ.mpr rfl)⟩)
      | eq => exact mk _ _ _ rfl (.inl ⟨rfl, .inr (.inl (prZ.mpr rfl))⟩)
      | mem => exact mk _ _ _ rfl (.inl ⟨rfl, .inr (.inr (.inl (prZ.mpr rfl)))⟩)
      | big => exact mk _ _ _ rfl (.inl ⟨rfl, .inr (.inr (.inr (prZ.mpr rfl)))⟩)
      | skip p ih => exact mk _ _ _ rfl (.inr (.inl ⟨_, ih, .inl (prZ.mpr rfl), (d1Z g).mpr rfl⟩))
      | all p ih => exact mk _ _ _ rfl (.inr (.inl ⟨_, ih, .inr (prZ.mpr rfl), (d1Z g).mpr rfl⟩))
      | imp p q ih ih' => exact mk _ _ _ rfl (.inr (.inr ⟨_, ih, _, ih', _, g.pr _ (gc_mem g p) _ (gc_mem g q), prZ.mpr rfl, prZ.mpr rfl, (d2Z g).mpr rfl⟩))
    refine ⟨fun c => ⟨fun h => (cor c h).imp fun _ k => k.1, fun ⟨p, e⟩ => e ▸ all p⟩, fun z => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨c, hc, x, hx, e⟩ := h3 z h
      obtain ⟨p, rfl, k⟩ := cor c hc
      obtain rfl := prZ.mp e
      exact ⟨p, x, hx, rfl, (k x hx).mp h⟩
    · rintro ⟨p, x, hx, rfl, h⟩
      obtain ⟨q, e, k⟩ := cor _ (all p)
      obtain rfl := gc_inj e
      exact (k x hx).mpr h
  · rintro ⟨h1, h2⟩
    have all (p : Pg) : gc p ∈ C := (h1 _).mpr ⟨p, rfl⟩
    refine ⟨cor_of g fun c hc => ?_, fun c _ n _ r _ e h => ?_, fun z hz => ?_⟩
    · obtain ⟨p, rfl⟩ := (h1 c).mp hc
      refine ⟨p, rfl, ?_, fun x hx => (h2 _).trans ⟨?_, fun k => ⟨p, x, hx, rfl, k⟩⟩⟩
      · cases p with
        | skip p => exact all p
        | all p => exact all p
        | imp p q => exact ⟨all p, all q⟩
        | _ => trivial
      · rintro ⟨q, y, -, e, k⟩
        obtain ⟨e1, rfl⟩ := pair_iff.mp e
        obtain rfl := gc_inj e1; exact k
    · refine (h1 c).mpr ?_
      have e := prZ.mp e
      rcases h with ⟨h, k | k | k | k⟩ | ⟨p, hp, k, h⟩ | ⟨p, hp, q, hq, w, -, k, k', h⟩
      · exact ⟨.bot, by rw [e, prZ.mp k, h]; rfl⟩
      · exact ⟨.eq, by rw [e, prZ.mp k, h]; rfl⟩
      · exact ⟨.mem, by rw [e, prZ.mp k, h]; rfl⟩
      · exact ⟨.big, by rw [e, prZ.mp k, h]; rfl⟩
      · obtain ⟨p, rfl⟩ := (h1 p).mp hp
        rcases k with k | k
        · exact ⟨.skip p, by rw [e, prZ.mp k, (d1Z g).mp h]; rfl⟩
        · exact ⟨.all p, by rw [e, prZ.mp k, (d1Z g).mp h]; rfl⟩
      · obtain ⟨p, rfl⟩ := (h1 p).mp hp
        obtain ⟨q, rfl⟩ := (h1 q).mp hq
        exact ⟨.imp p q, by rw [e, prZ.mp k, prZ.mp k', (d2Z g).mp h]; rfl⟩
    · obtain ⟨p, x, hx, rfl, -⟩ := (h2 z).mp hz
      exact ⟨_, all p, x, hx, prZ.mpr rfl⟩

/-! ### The level as a set -/

section Level
variable (V : Set ZFSet.{u}) (d : Ordinal.{u})

theorem exists_lz : ∃ y ∈ Lev V (Order.succ d), ∀ z, z ∈ y ↔ z ∈ Lev V d := by
  obtain ⟨y, hy, h⟩ := Dl.cut (V := V) (a := d) (Q := fun _ => True) Df.true
  exact ⟨y, hy, fun z => (h z).trans (and_iff_left trivial)⟩

/-- **L_d[V] as a set.** -/
noncomputable def lz : ZFSet.{u} := (exists_lz V d).choose
theorem lz_mem : lz V d ∈ Lev V (Order.succ d) := (exists_lz V d).choose_spec.1
theorem mem_lz {z : ZFSet.{u}} : z ∈ lz V d ↔ z ∈ Lev V d := (exists_lz V d).choose_spec.2 z

variable {V d} (hd : Order.IsSuccLimit d)
include hd

theorem nu_lev (n : ℕ) : nu n ∈ Lev V d := (ord_mem _ _).mpr (natCast_lt_of_isSuccLimit hd n)

theorem goo_lz : Goo (lz V d) where
  tr _ hx _ hy := (mem_lz V d).mpr (lev_transitive d _ ((mem_lz V d).mp hx) _ hy)
  pr _ hx _ hy := (mem_lz V d).mpr (pair_lim hd ((mem_lz V d).mp hx) ((mem_lz V d).mp hy))
  num n := (mem_lz V d).mpr (nu_lev hd n)

/-- **The values of one program are definable over L_d[V].** -/
theorem dl_ev : ∀ p : Pg, Dl V (Lev V d) 1 fun v => ev V (lz V d) p (v 0).1
  | .bot => Df.false
  | .eq => by
    have t := lev_transitive (V := V) d
    refine (Df.ex (Q := fun (v : Fin 1 → Lev V d) (u : Lev V d) => ∃ y a : Lev V d, (v 0).1 = ZFSet.pair u.1 a.1 ∧ u.1 = ZFSet.pair y.1 a.1) (Df.ex (Q := fun (v : Fin 2 → Lev V d) (y : Lev V d) => ∃ a : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 a.1 ∧ (v 1).1 = ZFSet.pair y.1 a.1)
      (Df.ex (Q := fun (v : Fin 3 → Lev V d) (a : Lev V d) => (v 0).1 = ZFSet.pair (v 1).1 a.1 ∧ (v 1).1 = ZFSet.pair (v 2).1 a.1) ((Dl.pair t 0 1 3).and (Dl.pair t 1 2 3))))).congr fun v => ?_
    constructor
    · rintro ⟨y, a, e⟩
      have h1 := (goo_lz hd).parts ((mem_lz V d).mpr (e ▸ (v 0).2))
      have h2 := (goo_lz hd).parts h1.1
      exact ⟨⟨_, (mem_lz V d).mp h1.1⟩, ⟨y, (mem_lz V d).mp h2.1⟩, ⟨a, (mem_lz V d).mp h1.2⟩, e, rfl⟩
    · rintro ⟨u, y, a, e, e'⟩; exact ⟨y.1, a.1, by rw [← e']; exact e⟩
  | .mem => by
    have t := lev_transitive (V := V) d
    refine (Df.ex (Q := fun (v : Fin 1 → Lev V d) (u : Lev V d) => ∃ y a b : Lev V d, (v 0).1 = ZFSet.pair u.1 b.1 ∧ u.1 = ZFSet.pair y.1 a.1 ∧ a.1 ∈ b.1) (Df.ex (Q := fun (v : Fin 2 → Lev V d) (y : Lev V d) => ∃ a b : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair y.1 a.1 ∧ a.1 ∈ b.1)
      (Df.ex (Q := fun (v : Fin 3 → Lev V d) (a : Lev V d) => ∃ b : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair (v 2).1 a.1 ∧ a.1 ∈ b.1)
        (Df.ex (Q := fun (v : Fin 4 → Lev V d) (b : Lev V d) => (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair (v 2).1 (v 3).1 ∧ (v 3).1 ∈ b.1) ((Dl.pair t 0 1 4).and ((Dl.pair t 1 2 3).and (Dl.mem 3 4))))))).congr fun v => ?_
    constructor
    · rintro ⟨y, a, b, e, h⟩
      have h1 := (goo_lz hd).parts ((mem_lz V d).mpr (e ▸ (v 0).2))
      have h2 := (goo_lz hd).parts h1.1
      exact ⟨⟨_, (mem_lz V d).mp h1.1⟩, ⟨y, (mem_lz V d).mp h2.1⟩, ⟨a, (mem_lz V d).mp h2.2⟩, ⟨b, (mem_lz V d).mp h1.2⟩, e, rfl, h⟩
    · rintro ⟨u, y, a, b, e, e', h⟩; exact ⟨y.1, a.1, b.1, by rw [← e']; exact e, h⟩
  | .big => by
    have t := lev_transitive (V := V) d
    refine (Df.ex (Q := fun (v : Fin 1 → Lev V d) (y : Lev V d) => ∃ a : Lev V d, (v 0).1 = ZFSet.pair y.1 a.1 ∧ a.1 ∈ V) (Df.ex (Q := fun (v : Fin 2 → Lev V d) (a : Lev V d) => (v 0).1 = ZFSet.pair (v 1).1 a.1 ∧ a.1 ∈ V) ((Dl.pair t 0 1 2).and (Dl.big 2)))).congr fun v => ?_
    constructor
    · rintro ⟨y, a, e, h⟩
      have h1 := (goo_lz hd).parts ((mem_lz V d).mpr (e ▸ (v 0).2))
      exact ⟨⟨y, (mem_lz V d).mp h1.1⟩, ⟨a, (mem_lz V d).mp h1.2⟩, e, h⟩
    · rintro ⟨y, a, e, h⟩; exact ⟨y.1, a.1, e, h⟩
  | .skip p => by
    have t := lev_transitive (V := V) d
    have ih := dl_ev p
    refine (Df.ex (Q := fun (v : Fin 1 → Lev V d) (u : Lev V d) => ∃ y a b z : Lev V d, (v 0).1 = ZFSet.pair u.1 b.1 ∧ u.1 = ZFSet.pair y.1 a.1 ∧ z.1 = ZFSet.pair y.1 b.1 ∧ ev V (lz V d) p z.1)
      (Df.ex (Q := fun (v : Fin 2 → Lev V d) (y : Lev V d) => ∃ a b z : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair y.1 a.1 ∧ z.1 = ZFSet.pair y.1 b.1 ∧ ev V (lz V d) p z.1)
      (Df.ex (Q := fun (v : Fin 3 → Lev V d) (a : Lev V d) => ∃ b z : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair (v 2).1 a.1 ∧ z.1 = ZFSet.pair (v 2).1 b.1 ∧ ev V (lz V d) p z.1)
      (Df.ex (Q := fun (v : Fin 4 → Lev V d) (b : Lev V d) => ∃ z : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 b.1 ∧ (v 1).1 = ZFSet.pair (v 2).1 (v 3).1 ∧ z.1 = ZFSet.pair (v 2).1 b.1 ∧ ev V (lz V d) p z.1)
      (Df.ex (Q := fun (v : Fin 5 → Lev V d) (z : Lev V d) => (v 0).1 = ZFSet.pair (v 1).1 (v 4).1 ∧ (v 1).1 = ZFSet.pair (v 2).1 (v 3).1 ∧ z.1 = ZFSet.pair (v 2).1 (v 4).1 ∧ ev V (lz V d) p z.1)
        ((Dl.pair t 0 1 4).and ((Dl.pair t 1 2 3).and ((Dl.pair t 5 2 4).and (ih.rename fun _ => 5))))))))).congr fun v => ?_
    constructor
    · rintro ⟨y, a, b, e, h⟩
      have h1 := (goo_lz hd).parts ((mem_lz V d).mpr (e ▸ (v 0).2))
      have h2 := (goo_lz hd).parts h1.1
      exact ⟨⟨_, (mem_lz V d).mp h1.1⟩, ⟨y, (mem_lz V d).mp h2.1⟩, ⟨a, (mem_lz V d).mp h2.2⟩, ⟨b, (mem_lz V d).mp h1.2⟩, ⟨_, pair_lim hd ((mem_lz V d).mp h2.1) ((mem_lz V d).mp h1.2)⟩, e, rfl, rfl, h⟩
    · rintro ⟨u, y, a, b, z, e, e', e2, h⟩; exact ⟨y.1, a.1, b.1, by rw [← e']; exact e, e2 ▸ h⟩
  | .imp p q => (dl_ev p).imp (dl_ev q)
  | .all p => by
    have t := lev_transitive (V := V) d
    refine (Df.all (Q := fun (v : Fin 1 → Lev V d) (a : Lev V d) => ∀ z : Lev V d, z.1 = ZFSet.pair (v 0).1 a.1 → ev V (lz V d) p z.1) (Df.all (Q := fun (v : Fin 2 → Lev V d) (z : Lev V d) => z.1 = ZFSet.pair (v 0).1 (v 1).1 → ev V (lz V d) p z.1)
      ((Dl.pair t 2 0 1).imp ((dl_ev p).rename fun _ => 2)))).congr fun v => ?_
    constructor
    · intro h a z e; rw [e]; exact h a.1 ((mem_lz V d).mpr a.2)
    · intro h a ha; exact h ⟨a, (mem_lz V d).mp ha⟩ ⟨_, pair_lim hd (v 0).2 ((mem_lz V d).mp ha)⟩ rfl

/-! ### Parts of the truth relation in L_{d+1}[V] -/

end Level

/-- The parts of a program. -/
def sbs : Pg → List Pg
  | .skip p => .skip p :: sbs p
  | .imp p q => .imp p q :: (sbs p ++ sbs q)
  | .all p => .all p :: sbs p
  | p => [p]

theorem self_sbs (p : Pg) : p ∈ sbs p := by cases p <;> simp [sbs]

theorem pin_sbs {C : ZFSet.{u}} : ∀ {p : Pg}, (∀ q ∈ sbs p, gc q ∈ C) → ∀ q ∈ sbs p, Pin C q := by
  intro p
  induction p with
  | skip p ih =>
    intro h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h _ (List.mem_cons_of_mem _ (self_sbs p))
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq
  | all p ih =>
    intro h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h _ (List.mem_cons_of_mem _ (self_sbs p))
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq
  | imp p p' ih ih' =>
    intro h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h _ (List.mem_cons_of_mem _ (List.mem_append_left _ (self_sbs p))), h _ (List.mem_cons_of_mem _ (List.mem_append_right _ (self_sbs p')))⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact ih (fun r hr => h r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) q hq
      · exact ih' (fun r hr => h r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) q hq
  | _ => intro h q hq; obtain rfl := List.mem_singleton.mp hq; trivial

theorem Df.list {L : Language.{0,0}} {M : Type v} {S : L.Structure M} {n : ℕ} {α : Type} {R : α → (Fin n → M) → Prop} : ∀ l : List α, (∀ a, Df S n (R a)) → Df S n fun v => ∃ a ∈ l, R a v
  | [], _ => Df.false.congr fun v => by simp
  | a :: l, h => ((h a).or (Df.list l h)).congr fun v => by simp

section Sat
variable {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d)
include hd

/-- **Each program is in a part of the truth relation that is an element of L_{d+1}[V].** -/
theorem exists_part (p : Pg) : ∃ C ∈ Lev V (Order.succ d), ∃ s ∈ Lev V (Order.succ d), gc p ∈ C ∧ Cor (ZV V) (fun i => nu i) (lz V d) C s := by
  have t := lev_transitive (V := V) d
  have g := goo_lz (V := V) hd
  obtain ⟨C, hC, eC⟩ := Dl.cut (V := V) (a := d) (Q := fun z => ∃ q ∈ sbs p, z = gc q) (Df.list _ fun q => Dl.eqc ((mem_lz V d).mp (gc_mem g q)) 0)
  obtain ⟨s, hs, es⟩ := Dl.cut (V := V) (a := d) (Q := fun z => ∃ q ∈ sbs p, ∃ x : Lev V d, z = ZFSet.pair (gc q) x.1 ∧ ev V (lz V d) q x.1) (Df.list _ fun q => by
    refine (Df.ex (Q := fun (v : Fin 1 → Lev V d) (c : Lev V d) => ∃ x : Lev V d, c.1 = gc q ∧ (v 0).1 = ZFSet.pair c.1 x.1 ∧ ev V (lz V d) q x.1) (Df.ex (Q := fun (v : Fin 2 → Lev V d) (x : Lev V d) => (v 1).1 = gc q ∧ (v 0).1 = ZFSet.pair (v 1).1 x.1 ∧ ev V (lz V d) q x.1)
      ((Dl.eqc ((mem_lz V d).mp (gc_mem g q)) 1).and ((Dl.pair t 0 1 2).and ((dl_ev hd q).rename fun _ => 2))))).congr fun v => ?_
    constructor
    · rintro ⟨x, e, h⟩; exact ⟨⟨_, (mem_lz V d).mp (gc_mem g q)⟩, x, rfl, e, h⟩
    · rintro ⟨c, x, e, e', h⟩; exact ⟨x, by rw [← e]; exact e', h⟩)
  have inC (q) (hq : q ∈ sbs p) : gc q ∈ C := (eC _).mpr ⟨(mem_lz V d).mp (gc_mem g q), q, hq, rfl⟩
  refine ⟨C, hC, s, hs, inC p (self_sbs p), cor_of g fun c hc => ?_⟩
  obtain ⟨-, q, hq, rfl⟩ := (eC c).mp hc
  refine ⟨q, rfl, pin_sbs inC q hq, fun x hx => (es _).trans ⟨?_, fun h => ⟨pair_lim hd ((mem_lz V d).mp (gc_mem g q)) ((mem_lz V d).mp hx), q, hq, ⟨x, (mem_lz V d).mp hx⟩, rfl, h⟩⟩⟩
  rintro ⟨-, r, -, y, e, h⟩
  obtain ⟨e1, e2⟩ := pair_iff.mp e
  obtain rfl := gc_inj e1
  rw [e2]; exact h

theorem dl_cor : Dl V (Lev V (Order.succ d)) 2 fun v => Cor (ZV V) (fun i => nu i) (lz V d) (v 0).1 (v 1).1 := by
  have h := bd_cor.{u+1}.dl (V := V) (Order.succ d)
  let ρ : Fin 10 → Fin (2+8) := ![3, 4, 5, 6, 7, 8, 9, 2, 0, 1]
  let c : Fin 8 → Lev V (Order.succ d) := Fin.cons ⟨lz V d, lz_mem V d⟩ fun i : Fin 7 => ⟨nu i, lev_mono (Order.le_succ d) (nu_lev hd i)⟩
  refine (Df.fixN (n := 2) (k := 8) (h.rename ρ) c).congr fun v => ?_
  have e : (fun i : Fin 7 => ((Fin.append v c : Fin (2+8) → Lev V (Order.succ d)) (ρ (Fin.castLE (by omega) i))).1) = fun i : Fin 7 => nu i := by
    funext i; fin_cases i <;> rfl
  change _ ↔ Cor (ZV V) (fun i : Fin 7 => ((Fin.append v c : Fin (2+8) → Lev V (Order.succ d)) (ρ (Fin.castLE (by omega) i))).1) _ _ _
  rw [e]; exact Iff.rfl

/-- **The codes are definable over L_{d+1}[V].** -/
theorem dl_code : Dl V (Lev V (Order.succ d)) 1 fun v => ∃ p, (v 0).1 = gc p := by
  refine (Df.ex (Q := fun (v : Fin 1 → Lev V (Order.succ d)) (C : Lev V (Order.succ d)) => ∃ s : Lev V (Order.succ d), Cor (ZV V) (fun i => nu i) (lz V d) C.1 s.1 ∧ (v 0).1 ∈ C.1) (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (s : Lev V (Order.succ d)) => Cor (ZV V) (fun i => nu i) (lz V d) (v 1).1 s.1 ∧ (v 0).1 ∈ (v 1).1)
    (((dl_cor hd).rename ![1, 2]).and (Dl.mem 0 1)))).congr fun v => ?_
  constructor
  · rintro ⟨p, e⟩
    obtain ⟨C, hC, s, hs, h, k⟩ := exists_part (V := V) hd p
    exact ⟨⟨C, hC⟩, ⟨s, hs⟩, k, e ▸ h⟩
  · rintro ⟨C, s, k, h⟩; exact (cor_iff (goo_lz hd) k _ h).imp fun _ k => k.1

/-- **The truth relation is definable over L_{d+1}[V].** -/
theorem dl_sat : Dl V (Lev V (Order.succ d)) 2 fun v => ∃ p, (v 0).1 = gc p ∧ (v 1).1 ∈ Lev V d ∧ ev V (lz V d) p (v 1).1 := by
  have t := lev_transitive (V := V) (Order.succ d)
  refine (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (C : Lev V (Order.succ d)) => ∃ s : Lev V (Order.succ d), Cor (ZV V) (fun i => nu i) (lz V d) C.1 s.1 ∧ (v 0).1 ∈ C.1 ∧ (v 1).1 ∈ lz V d ∧ ZFSet.pair (v 0).1 (v 1).1 ∈ s.1)
    (Df.ex (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (s : Lev V (Order.succ d)) => Cor (ZV V) (fun i => nu i) (lz V d) (v 2).1 s.1 ∧ (v 0).1 ∈ (v 2).1 ∧ (v 1).1 ∈ lz V d ∧ ZFSet.pair (v 0).1 (v 1).1 ∈ s.1)
    (((dl_cor hd).rename ![2, 3]).and ((Dl.mem 0 2).and ((Dl.memc (lz_mem V d) 1).and (Dl.at t 3 0 1)))))).congr fun v => ?_
  constructor
  · rintro ⟨p, e, hx, k⟩
    obtain ⟨C, hC, s, hs, h, k'⟩ := exists_part (V := V) hd p
    obtain ⟨q, e', k2⟩ := cor_iff (goo_lz hd) k' _ h
    obtain rfl := gc_inj e'
    exact ⟨⟨C, hC⟩, ⟨s, hs⟩, k', e ▸ h, (mem_lz V d).mpr hx, by rw [e]; exact (k2 _ ((mem_lz V d).mpr hx)).mpr k⟩
  · rintro ⟨C, s, k, h, hx, h'⟩
    obtain ⟨p, e, k2⟩ := cor_iff (goo_lz hd) k _ h
    exact ⟨p, e, (mem_lz V d).mp hx, (k2 _ hx).mp h'⟩

/-- **The truth relation is an element of L_{d+2}[V].** -/
theorem truth_mem : ∃ C ∈ Lev V (Order.succ (Order.succ d)), ∃ T ∈ Lev V (Order.succ (Order.succ d)), Full (ZV V) (fun i => nu i) (lz V d) C T := by
  have t := lev_transitive (V := V) (Order.succ d)
  have g := goo_lz (V := V) hd
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  obtain ⟨C, hC, eC⟩ := Dl.cut (V := V) (Q := fun z => ∃ p, z = gc p) (dl_code hd)
  obtain ⟨T, hT, eT⟩ := Dl.cut (V := V) (a := Order.succ d) (Q := fun z => ∃ c x : Lev V (Order.succ d), z = ZFSet.pair c.1 x.1 ∧ ∃ p, c.1 = gc p ∧ x.1 ∈ Lev V d ∧ ev V (lz V d) p x.1)
    (Df.ex (Q := fun (v : Fin 1 → Lev V (Order.succ d)) (c : Lev V (Order.succ d)) => ∃ x : Lev V (Order.succ d), (v 0).1 = ZFSet.pair c.1 x.1 ∧ ∃ p, c.1 = gc p ∧ x.1 ∈ Lev V d ∧ ev V (lz V d) p x.1)
      (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (x : Lev V (Order.succ d)) => (v 0).1 = ZFSet.pair (v 1).1 x.1 ∧ ∃ p, (v 1).1 = gc p ∧ x.1 ∈ Lev V d ∧ ev V (lz V d) p x.1) ((Dl.pair t 0 1 2).and ((dl_sat hd).rename ![1, 2]))))
  refine ⟨C, hC, T, hT, (full_iff g).mpr ⟨fun c => (eC c).trans ⟨fun h => h.2, fun ⟨p, e⟩ => ⟨e ▸ up ((mem_lz V d).mp (gc_mem g p)), p, e⟩⟩, fun z => (eT z).trans ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, c, x, e, p, e', hx, h⟩; exact ⟨p, x.1, (mem_lz V d).mpr hx, by rw [← e']; exact e, h⟩
  · rintro ⟨p, x, hx, rfl, h⟩
    have h1 := (mem_lz V d).mp (gc_mem g p)
    have h2 := (mem_lz V d).mp hx
    exact ⟨up (pair_lim hd h1 h2), ⟨_, up h1⟩, ⟨x, up h2⟩, rfl, p, rfl, h2, h⟩

/-- The sequence of a tuple is in the level. -/
theorem vt_lev : ∀ {n : ℕ} (w : Fin n → ZFSet.{u}), (∀ i, w i ∈ Lev V d) → vt w ∈ Lev V d
  | 0, _, _ => by simpa [vt] using (ord_mem (V := V) d 0).mpr hd.bot_lt
  | _+1, w, h => pair_lim hd (vt_lev _ fun i => h i.castSucc) (h _)

/-- **Truth of formulas is read from T.** -/
theorem truth_iff {C T : ZFSet.{u}} (h : Full (ZV V) (fun i => nu i) (lz V d) C T) {n : ℕ} (φ : F n) : ∃ p, ∀ v : Fin n → Lev V d, In' V (Lev V d) φ v ↔ ZFSet.pair (gc p) (vt fun i => (v i).1) ∈ T := by
  obtain ⟨p, hp⟩ := exists_pg n φ
  refine ⟨p, fun v => (hp V (Lev V d) (lz V d) (fun z => mem_lz V d) v).symm.trans ?_⟩
  rw [((full_iff (goo_lz hd)).mp h).2]
  constructor
  · exact fun k => ⟨p, _, (mem_lz V d).mpr (vt_lev hd _ fun i => (v i).2), rfl, k⟩
  · rintro ⟨q, x, -, e, k⟩
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    obtain rfl := gc_inj e1
    rw [e2]; exact k

/-- **The truth relation is not an element of L_{d+1}[V]**: it would be definable over L_d[V]. -/
theorem truth_not {C T : ZFSet.{u}} (h : Full (ZV V) (fun i => nu i) (lz V d) C T) : T ∉ Lev V (Order.succ d) := by
  intro hT
  have t := lev_transitive (V := V) d
  have g := goo_lz (V := V) hd
  rw [lev_succ] at hT
  obtain ⟨n, φ, p, e⟩ := hT
  -- y = (c, a) such that (c, (a, y)) is not in T
  have D : Dl V (Lev V d) 1 fun v => ∃ c a z w : Lev V d, (v 0).1 = ZFSet.pair c.1 a.1 ∧ z.1 = ZFSet.pair a.1 (v 0).1 ∧ w.1 = ZFSet.pair c.1 z.1 ∧ ¬ w.1 ∈ T := by
    have hφ : Dl V (Lev V d) 1 fun v => (v 0).1 ∈ T := by
      refine (Df.fixN (n := 1) (k := n) ((Dl.form φ).rename (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) p).congr fun v => (e _).trans ⟨fun ⟨_, k⟩ => ?_, fun k => ⟨(v 0).2, ?_⟩⟩
      · refine Eq.mp (congrArg _ (funext fun i => ?_)) k
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · refine Eq.mp (congrArg _ (funext fun i => ?_)) k
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    exact Df.ex (Q := fun (v : Fin 1 → Lev V d) (c : Lev V d) => ∃ a z w : Lev V d, (v 0).1 = ZFSet.pair c.1 a.1 ∧ z.1 = ZFSet.pair a.1 (v 0).1 ∧ w.1 = ZFSet.pair c.1 z.1 ∧ ¬ w.1 ∈ T)
      (Df.ex (Q := fun (v : Fin 2 → Lev V d) (a : Lev V d) => ∃ z w : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 a.1 ∧ z.1 = ZFSet.pair a.1 (v 0).1 ∧ w.1 = ZFSet.pair (v 1).1 z.1 ∧ ¬ w.1 ∈ T)
      (Df.ex (Q := fun (v : Fin 3 → Lev V d) (z : Lev V d) => ∃ w : Lev V d, (v 0).1 = ZFSet.pair (v 1).1 (v 2).1 ∧ z.1 = ZFSet.pair (v 2).1 (v 0).1 ∧ w.1 = ZFSet.pair (v 1).1 z.1 ∧ ¬ w.1 ∈ T)
      (Df.ex (Q := fun (v : Fin 4 → Lev V d) (w : Lev V d) => (v 0).1 = ZFSet.pair (v 1).1 (v 2).1 ∧ (v 3).1 = ZFSet.pair (v 2).1 (v 0).1 ∧ w.1 = ZFSet.pair (v 1).1 (v 3).1 ∧ ¬ w.1 ∈ T)
        ((Dl.pair t 0 1 2).and ((Dl.pair t 3 2 0).and ((Dl.pair t 4 1 3).and (hφ.rename fun _ => 4).not))))))
  obtain ⟨m, χ, q, k⟩ := D
  obtain ⟨P, hP⟩ := truth_iff hd h (χ : F (m+1))
  let a : Lev V d := ⟨vt fun i => (q i).1, vt_lev hd _ fun i => (q i).2⟩
  have hc := (mem_lz V d).mp (gc_mem g P)
  let y : Lev V d := ⟨ZFSet.pair (gc P) a.1, pair_lim hd hc a.2⟩
  have hz := pair_lim hd a.2 y.2
  have e1 : (vt fun i => ((Fin.snoc q y : Fin (m+1) → Lev V d) i).1) = ZFSet.pair a.1 y.1 := by
    rw [← vt_snoc]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have h1 := hP (Fin.snoc q y)
  rw [e1] at h1
  have h2 := k fun _ => y
  rw [Fin.append_right_eq_snoc] at h2
  have h3 : (∃ c a z w : Lev V d, y.1 = ZFSet.pair c.1 a.1 ∧ z.1 = ZFSet.pair a.1 y.1 ∧ w.1 = ZFSet.pair c.1 z.1 ∧ ¬ w.1 ∈ T) ↔ ZFSet.pair (gc P) (ZFSet.pair a.1 y.1) ∈ T := h2.trans h1
  by_cases no : ZFSet.pair (gc P) (ZFSet.pair a.1 y.1) ∈ T
  · obtain ⟨c, a', z, w, e1, e2, e3, k'⟩ := h3.mpr no
    obtain ⟨e4, e5⟩ := pair_iff.mp e1
    rw [e3, e2, ← e4, ← e5] at k'; exact k' no
  · exact no (h3.mp ⟨⟨_, hc⟩, a, ⟨_, hz⟩, ⟨_, pair_lim hd hc hz⟩, rfl, rfl, rfl, no⟩)

end Sat
end Tru
end LogicUnity.CrossRepo.MainCoitPart
