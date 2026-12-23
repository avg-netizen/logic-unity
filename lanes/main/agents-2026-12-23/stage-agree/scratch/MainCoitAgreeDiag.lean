import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeTail

/-!
# The measure of a stage is not in a later stage

`diag`: V is a normal measure on κ for L_δ[V], δ ample, and f ∈ L_δ[V]. **It is not true for all y ⊆ κ in L_δ[V] that y ∈ V iff {x < κ : y ∩ x ∈ f(x)} ∈ V.** Proof: there is a y
in L_δ[V] with x ∈ y iff y ∩ x ∉ f(x), for all x < κ. It is defined by recursion on x. The recursion can be done inside one level B that contains all elements of the values f(x),
since a set y ∩ x outside of B is not in f(x) (`diag_core`).

`pred_notin`: **V_a ∉ N_b for a < b.** For b = a+1 an element u of N_b with the same subsets of κ_a as V_a is the value of a function f ∈ N_a at κ_a, against `diag`. For later b the
set V_a would be bounded in N_b by the image of a set Q ∈ N_{a+1}, and `low_on` gives its part in Q as an element of N_{a+1}.

`pred_in`: V ∩ L_δ[V] ∈ L_δ[V] if the cofinality of δ is above 2^κ; then V_a ∈ N_a for each stage (`pred_in_stage`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- Bounded relations are the same in a level and in the universe. -/
theorem lev_bd (V : Set ZFSet.{u}) (a : Ordinal.{u}) {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → Lev V a) :
    Q (levZ V a) x ↔ Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]; exact lev_sat V a φ x

theorem iso_bd {S T : Str.{u+1}} (i : Iso S T) {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → S.M) :
    Q S x ↔ Q T fun k => i.e (x k) := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]; exact i.sat φ x

/-! ### The formulas -/

/-- The value of f at x has the element y ∩ x. -/
def Cut (S : Str.{v}) (f y x : S.M) : Prop :=
  ∃ z, S.Vl f x z ∧ ∃ w, S.E w z ∧ (∀ t, S.E t w → S.E t y ∧ S.E t x) ∧ ∀ t, S.E t x → S.E t y → S.E t w

theorem bd_cut : Bd.{v} 3 fun S x => Cut S (x 0) (x 1) (x 2) := by
  have : Bd.{v} 3 fun S x => S.Vb (x 0) (x 2) fun z => ∃ w, S.E w z ∧ (∀ t, S.E t w → S.E t (x 1) ∧ S.E t (x 2)) ∧ ∀ t, S.E t (x 2) → S.E t (x 1) → S.E t w :=
    bd_vb (R := fun S x z => ∃ w, S.E w z ∧ (∀ t, S.E t w → S.E t (x 1) ∧ S.E t (x 2)) ∧ ∀ t, S.E t (x 2) → S.E t (x 1) → S.E t w) ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
      (Bd.ex ⟨5, fun _ _ => rfl⟩ (Bd.and (Bd.all ⟨6, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) (Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)))
        (Bd.all ⟨2, fun _ _ => rfl⟩ ((Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).imp (Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩)))))
  exact this.congr fun S x => Str.vb_iff.symm

/-- z is an attempt at the recursion below x. -/
def App (S : Str.{v}) (f x z : S.M) : Prop := (∀ t, S.E t z → S.E t x) ∧ ∀ t, S.E t x → (S.E t z ↔ ¬ Cut S f z t)

/-- No attempt in B is an element of the value. -/
theorem bd_rec : Bd.{v} 3 fun S x => ∀ z, S.E z (x 1) → App S (x 0) (x 2) z → ¬ ∃ v, S.Vl (x 0) (x 2) v ∧ S.E z v := by
  have h1 : Bd.{v} 5 fun S x => Cut S (x 0) (x 3) (x 4) :=
    bd_cut.sub (f := ![fun S x => x 0, fun S x => x 3, fun S x => x 4]) (Fin.forall_fin_succ.mpr ⟨⟨0, fun _ _ => rfl⟩, Fin.forall_fin_two.mpr
      ⟨⟨3, fun _ _ => rfl⟩, ⟨4, fun _ _ => rfl⟩⟩⟩)
  have h2 : Bd.{v} 4 fun S x => ∃ v, S.Vl (x 0) (x 2) v ∧ S.E (x 3) v :=
    bd_at.sub (f := ![fun S x => x 0, fun S x => x 3, fun S x => x 2]) (Fin.forall_fin_succ.mpr ⟨⟨0, fun _ _ => rfl⟩, Fin.forall_fin_two.mpr
      ⟨⟨3, fun _ _ => rfl⟩, ⟨2, fun _ _ => rfl⟩⟩⟩)
  exact Bd.all ⟨1, fun _ _ => rfl⟩ (Bd.imp (Bd.and (Bd.all ⟨3, fun _ _ => rfl⟩ (Bd.mem ⟨4, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
    (Bd.all ⟨2, fun _ _ => rfl⟩ (Bd.iff (Bd.mem ⟨4, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) h1.not))) h2.not)

/-! ### The recursion -/

/-- **The recursion inside B.** -/
theorem diag_core {κ : Ordinal.{u}} (F : ZFSet.{u} → ZFSet.{u} → Prop) (B : ZFSet.{u} → Prop) (y : ZFSet.{u}) (hB : ∀ x z, F x z → B z)
    (hy : ∀ x, x ∈ y ↔ x ∈ κ.toZFSet ∧ ∀ z, B z → (z ⊆ x ∧ ∀ t ∈ x, (t ∈ z ↔ ¬ F t (z ∩ t))) → ¬ F x z) :
    ∀ x ∈ κ.toZFSet, (x ∈ y ↔ ¬ F x (y ∩ x)) := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
  intro hx
  have sub {t s : ZFSet.{u}} (hs : s ∈ κ.toZFSet) (h : t ∈ s) : t ⊆ s := by
    obtain ⟨a, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
    exact fun w hw => ord_trans hw h
  have cut {z t : ZFSet.{u}} (h : t ∈ x) : (z ∩ x) ∩ t = z ∩ t := by
    ext w; rw [ZFSet.mem_inter, ZFSet.mem_inter, ZFSet.mem_inter]
    exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, sub hx h k.2⟩, k.2⟩⟩
  have ih : ∀ t ∈ x, (t ∈ y ↔ ¬ F t (y ∩ t)) := fun t ht => ih t ht (ord_trans ht hx)
  have app : y ∩ x ⊆ x ∧ ∀ t ∈ x, (t ∈ y ∩ x ↔ ¬ F t ((y ∩ x) ∩ t)) :=
    ⟨fun w hw => (ZFSet.mem_inter.mp hw).2, fun t ht => by rw [ZFSet.mem_inter, cut ht, ← ih t ht]; exact ⟨fun k => k.1, fun k => ⟨k, ht⟩⟩⟩
  rw [hy]
  constructor
  · rintro ⟨-, k⟩ no
    exact k _ (hB _ _ no) app no
  · intro no
    refine ⟨hx, fun z _ ⟨h1, h2⟩ k => no ?_⟩
    have eq : ∀ t : ZFSet.{u}, t ∈ x → (t ∈ z ↔ t ∈ y) := by
      intro t
      induction t using ZFSet.inductionOn with
      | _ t iht =>
      intro ht
      have : z ∩ t = y ∩ t := by
        ext w; rw [ZFSet.mem_inter, ZFSet.mem_inter]
        exact and_congr_left fun hw => iht w hw (sub hx ht hw)
      rw [h2 t ht, ih t ht, this]
    have : y ∩ x = z := by
      ext w; rw [ZFSet.mem_inter]
      exact ⟨fun h => (eq w h.2).mpr h.1, fun h => ⟨(eq w (h1 h)).mp h, h1 h⟩⟩
    rwa [this]

/-- The formula `Cut` in the universe. -/
theorem cut_zv {V : Set ZFSet.{u}} {f y x : ZFSet.{u}} : Cut (ZV V) f y x ↔ ∃ v, ZFSet.pair x v ∈ f ∧ y ∩ x ∈ v := by
  constructor
  · rintro ⟨v, h1, w, h2, h3, h4⟩
    have h2 : @Membership.mem ZFSet.{u} ZFSet.{u} _ v w := h2
    have : @Eq ZFSet.{u} (y ∩ x) w := by
      ext t; rw [ZFSet.mem_inter]
      exact ⟨fun k => h4 t k.2 k.1, fun k => h3 t k⟩
    exact ⟨v, vlZ.mp h1, by rw [this]; exact h2⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨v, vlZ.mpr h1, (show ZFSet.{u} from y ∩ x), h2, fun t ht => ZFSet.mem_inter.mp ht, fun t h k => ZFSet.mem_inter.mpr ⟨k, h⟩⟩

section Diag
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE in
/-- One level has the given elements of L_δ[V], as a set that is itself an element. -/
theorem lev_set {k : ℕ} (y : Fin k → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) (a : A) : ∃ d : A, ∃ B ∈ Lev V (typeLT A), place a < place d ∧
    (∀ i, y i ∈ Lev V (place d)) ∧ ∀ z, z ∈ B ↔ z ∈ Lev V (Order.succ (place d)) := by
  obtain ⟨d, -, h2, h3⟩ := lev_place (V := V) hE y hy a
  have LE := (hE.closed (pos_type a)).limit
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := Order.succ (place d)) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  exact ⟨d, B, lev_mono (LE.succ_lt (LE.succ_lt (typein_lt_type _ d))).le hB, h2, h3, fun z => (kB z).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩

include H in
/-- **The diagonal set.** -/
theorem diag (f : (levS A V).M) : ¬ ∀ y : (levS A V).M, y.1 ⊆ (place c).toZFSet →
    (y.1 ∈ V ↔ (levS A V).Large (kapL c V hE) fun x => Cut (levS A V) f y x) := by
  intro all
  have t := lev_transitive (V := V) (typeLT A)
  have hk := lev_kap (c := c) (V := V) hE
  obtain ⟨d, B, hB, -, hf, kB⟩ := lev_set hE (V := V) ![f.1] (Fin.forall_fin_one.mpr f.2) c
  have td := lev_transitive (V := V) (Order.succ (place d))
  have hf : f.1 ∈ Lev V (Order.succ (place d)) := lev_mono (Order.le_succ _) (hf 0)
  obtain ⟨g, hg, kg⟩ := sfun_sep (n := 0) (c := c) hE (k := 2) (F := ![fun _ => f.1, fun _ => B]) (Fin.forall_fin_two.mpr ⟨sfun_const₀ hE f.2, sfun_const₀ hE hB⟩)
    (B := fun _ => (place c).toZFSet) (sfun_const₀ hE hk) bd_rec
  let y : (levS A V).M := ⟨g Fin.elim0, hg.into _⟩
  let F : ZFSet.{u} → ZFSet.{u} → Prop := fun x z => ∃ v, ZFSet.pair x v ∈ f.1 ∧ z ∈ v
  have core := diag_core (κ := place c) F (· ∈ B) y.1 (fun x z ⟨v, h1, h2⟩ => (kB z).mpr (td _ (right_mem td (td _ hf _ h1)) _ h2)) fun x => (kg _ x).trans (and_congr_right fun _ => by
    change (∀ z, z ∈ B → App (ZV V) f.1 x z → ¬ ∃ v, (ZV V).Vl f.1 x v ∧ (ZV V).E z v) ↔ _
    refine forall_congr' fun z => imp_congr_right fun _ => imp_congr (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_)) ?_
    · exact iff_congr Iff.rfl (not_congr cut_zv)
    · exact not_congr (exists_congr fun v => and_congr vlZ Iff.rfl))
  have sub : y.1 ⊆ (place c).toZFSet := fun z hz => ((kg _ z).mp hz).1
  have key (x : (levS A V).M) (hx : x.1 ∈ (place c).toZFSet) : Cut (levS A V) f y x ↔ x.1 ∉ y.1 := by
    refine (lev_bd V (typeLT A) bd_cut ![f, y, x]).trans ((cut_zv (V := V) (f := f.1) (y := y.1) (x := x.1)).trans ?_)
    change F x.1 (y.1 ∩ x.1) ↔ _
    rw [core _ hx, not_not]
  obtain ⟨g', hg', kg'⟩ := sfun_sep (n := 0) (c := c) hE (k := 1) (F := fun _ _ => y.1) (fun _ => sfun_const₀ hE y.2)
    (B := fun _ => (place c).toZFSet) (sfun_const₀ hE hk) (R := fun S x => ¬ S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).not
  have e : (place c).toZFSet \ y.1 = g' Fin.elim0 := by ext z; rw [ZFSet.mem_sdiff, kg']; exact Iff.rfl
  have e' : (place c).toZFSet \ y.1 ∈ Lev V (typeLT A) := by rw [e]; exact hg'.into _
  have co : (levS A V).Large (kapL c V hE) (fun x => Cut (levS A V) f y x) ↔ (place c).toZFSet \ y.1 ∈ V := by
    constructor
    · rintro ⟨u, h1, h2⟩
      have : (place c).toZFSet \ y.1 = u.1 := by
        ext z
        rw [ZFSet.mem_sdiff]
        constructor
        · rintro ⟨a, b⟩; exact (h1 ⟨z, t _ hk _ a⟩).mpr ⟨a, (key ⟨z, t _ hk _ a⟩ a).mpr b⟩
        · intro a
          obtain ⟨b, e⟩ := (h1 ⟨z, t _ u.2 _ a⟩).mp a
          exact ⟨b, (key ⟨z, t _ u.2 _ a⟩ b).mp e⟩
      rw [this]; exact h2
    · intro h
      refine ⟨⟨_, e'⟩, fun x => ?_, h⟩
      change x.1 ∈ (place c).toZFSet \ y.1 ↔ x.1 ∈ (place c).toZFSet ∧ _
      rw [ZFSet.mem_sdiff]
      exact and_congr_right fun hx => (key x hx).symm
  have a := (all y sub).trans co
  have both (h : y.1 ∈ V) (h' : (place c).toZFSet \ y.1 ∈ V) : False := by
    refine H.empty ((congrArg (· ∈ V) ((ZFSet.eq_empty _).mpr fun z hz => ?_)).mp (H.inter _ y.2 _ e' h h'))
    obtain ⟨a, b⟩ := ZFSet.mem_inter.mp hz
    exact (ZFSet.mem_sdiff.mp b).2 a
  rcases H.ultra y.1 y.2 sub with h | h
  · exact both h (a.mp h)
  · exact both (a.mpr h) h

end Diag

/-! ### A later stage -/

section Trace
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include H in
/-- **The trace of a function on any set Q of the level** (`trace` is the case Q = κ). -/
theorem trace_on (f Q : (levS A V).M) : ∃ u : (levS A V).M, ∀ q : (levS A V).M, q.1 ∈ Q.1 →
    (q.1 ∈ u.1 ↔ (levS A V).Large (kapL c V hE) fun x => ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1) := by
  have t := lev_transitive (V := V) (typeLT A)
  have hk := lev_kap (c := c) (V := V) hE
  obtain ⟨d, B, hB, -, h3, kB⟩ := lev_set hE (V := V) ![f.1, Q.1, (place c).toZFSet] (Fin.forall_fin_succ.mpr ⟨f.2, Fin.forall_fin_two.mpr ⟨Q.2, hk⟩⟩) c
  have td := lev_transitive (V := V) (place d)
  have hf : f.1 ∈ Lev V (place d) := h3 0
  have hQ : Q.1 ∈ Lev V (place d) := h3 1
  have hκ : (place c).toZFSet ∈ Lev V (place d) := h3 2
  -- all sections are in B
  have sec (q : ZFSet.{u}) (hq : q ∈ Q.1) : ∃ r ∈ B, ∀ x, x ∈ r ↔ x ∈ (place c).toZFSet ∧ ∃ z, (ZV V).Vl f.1 x z ∧ (ZV V).E q z := by
    have bd : Bd.{u+1} 4 fun S x => S.E (x 0) (x 3) ∧ ∃ z, S.Vl (x 1) (x 0) z ∧ S.E (x 2) z :=
      Bd.and (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) (bd_at.sub (f := ![fun S x => x 1, fun S x => x 2, fun S x => x 0])
        (Fin.forall_fin_succ.mpr ⟨⟨1, fun _ _ => rfl⟩, Fin.forall_fin_two.mpr ⟨⟨2, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩⟩⟩))
    have df := Df.fixN (n := 1) (k := 3) (bd.dl (V := V) (place d)) ![⟨f.1, hf⟩, ⟨q, td _ hQ _ hq⟩, ⟨(place c).toZFSet, hκ⟩]
    obtain ⟨r, hr, kr⟩ := Dl.cut (V := V) (a := place d) (Q := fun x => x ∈ (place c).toZFSet ∧ ∃ z, (ZV V).Vl f.1 x z ∧ (ZV V).E q z) df
    exact ⟨r, (kB _).mpr hr, fun x => (kr x).trans ⟨fun h => h.2, fun h => ⟨td _ hκ _ h.1, h⟩⟩⟩
  obtain ⟨u, hu, ku⟩ := sfun_sep (n := 0) (c := c) hE (k := 3) (F := ![fun _ => f.1, fun _ => (place c).toZFSet, fun _ => B])
    (Fin.forall_fin_succ.mpr ⟨sfun_const₀ hE f.2, Fin.forall_fin_two.mpr ⟨sfun_const₀ hE hk, sfun_const₀ hE hB⟩⟩)
    (B := fun _ => Q.1) (sfun_const₀ hE Q.2) bd_tr
  refine ⟨⟨u Fin.elim0, hu.into _⟩, fun q hq => (ku _ _).trans ?_⟩
  have val (x : (levS A V).M) : (∃ z, (ZV V).Vl f.1 x.1 z ∧ (ZV V).E q.1 z) ↔ ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1 :=
    (lev_bd V (typeLT A) bd_at ![f, q, x]).symm
  obtain ⟨r₀, h0, k0⟩ := sec q.1 hq
  constructor
  · rintro ⟨-, r, hr, h1, h2, h3⟩
    have h1 : r ∈ V := h1
    have hr : r ∈ B := hr
    exact ⟨⟨r, t _ hB _ hr⟩, fun x => ⟨fun hx => ⟨(h2 x.1 hx).1, (val x).mp (h2 x.1 hx).2⟩, fun hx => h3 x.1 hx.1 ((val x).mpr hx.2)⟩, h1⟩
  · rintro ⟨r, h1, h2⟩
    have : r.1 = r₀ := by
      ext y
      rw [k0]
      constructor
      · intro hy
        obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
      · rintro ⟨a, b⟩; exact (h1 ⟨y, t _ hk _ a⟩).mpr ⟨a, (val ⟨y, t _ hk _ a⟩).mp b⟩
    refine ⟨hq, r.1, by change r.1 ∈ B; rw [this]; exact h0, h2, fun y hy => ?_, fun y hy hz => ?_⟩
    · obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
    · have hy : y ∈ (place c).toZFSet := hy
      exact (h1 ⟨y, t _ hk _ hy⟩).mpr ⟨hy, (val ⟨y, t _ hk _ hy⟩).mp hz⟩

variable {I : Type u} [LinearOrder I] [WellFoundedLT (OI hE H I)]

/-- The same in a stage. -/
theorem trace_stage_on (f Q : SIter hE H I) : ∃ u, ∀ q, SIter.mem hE H I q Q → (SIter.mem hE H I q u ↔
    (siterS hE H I).Large (SIter.kap hE H I) fun x => ∃ z, (siterS hE H I).Vl f x z ∧ SIter.mem hE H I q z) := by
  let i := col hE H I
  obtain ⟨u, hu⟩ := trace_on (ampI hE H I) (norI hE H I) (i.e f) (i.e Q)
  refine ⟨i.e.symm u, fun q hq => ?_⟩
  have h1 : SIter.mem hE H I q (i.e.symm u) ↔ (i.e q).1 ∈ u.1 := (i.mem _ _).trans (by rw [i.e.apply_symm_apply]; exact Iff.rfl)
  rw [h1, hu _ ((i.mem q Q).mp hq), ← col_kap]
  exact (i.large fun x => i.ex_iff fun z => and_congr i.vl (i.mem _ _)).symm
end Trace

section Later
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

/-- **An element of M_b has a trace in M_a on each set Q ∈ M_a.** -/
theorem low_on (b : W) : ∀ {a : W} (h : a ≤ b) (Q) (y), ∃ u, ∀ q, SIter.mem hE H (Iio a) q Q →
    (SIter.mem hE H (Iio a) q u ↔ SIter.mem hE H (Iio b) (mp hE H h q) y) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro a h Q y
  rcases h.eq_or_lt with rfl | l
  · exact ⟨y, fun q _ => by rw [mp_refl]⟩
  by_cases sc : ∃ d, d ⋖ b
  · obtain ⟨d, k⟩ := sc
    have ad : a ≤ d := not_lt.mp fun x => k.2 x l
    have lt : ∀ i : Iio d, (⟨i.1, i.2.trans k.lt⟩ : Iio b) < ⟨d, k.lt⟩ := fun i => i.2
    obtain ⟨ev, k1, k2⟩ := siter_succ hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (next_cov k)
    obtain ⟨f, rfl⟩ := k1.onto y
    obtain ⟨u', hu'⟩ := trace_stage_on hE H f.1 (mp hE H ad Q)
    obtain ⟨u, hu⟩ := ih d k.lt ad Q u'
    refine ⟨u, fun q hq => ?_⟩
    have hq' : SIter.mem hE H (Iio d) (mp hE H ad q) (mp hE H ad Q) := (map_mem hE H (incl_mono ad) q Q).mpr hq
    have fn : (siterS hE H (Iio b)).Fn (mp hE H k.le f.1) (SIter.kap hE H (Iio b)) :=
      (map_bd hE H (incl_mono k.le) bd_fn ![f.1, SIter.kap hE H (Iio d)]).mpr f.2
    obtain ⟨w, -, hw⟩ := fn.1 (SIter.pt hE H ⟨d, k.lt⟩) (pt_kap hE H _)
    have k3 := last_bd hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (n := 2) bd_at ![f.1, mp hE H ad q]
    refine (hu q hq).trans ((hu' _ hq').trans (k3.symm.trans ?_))
    rw [← mp_trans hE H ad k.le]
    constructor
    · rintro ⟨z, h1, h2⟩
      have : z = ev f := (hw z h1).trans (hw _ (k2 f)).symm
      exact this ▸ h2
    · exact fun h => ⟨ev f, k2 f, h⟩
  · obtain ⟨d, k, x, rfl⟩ := (siter_isIter hE H W).lim_onto b (not_isMin_iff.mpr ⟨a, l⟩) (fun d k => sc ⟨d, k⟩) y
    let e := max a d
    have he : e < b := max_lt l k
    obtain ⟨u, hu⟩ := ih e he (le_max_left a d) Q (mp hE H (le_max_right a d) x)
    refine ⟨u, fun q hq => (hu q hq).trans ?_⟩
    change _ ↔ SIter.mem hE H (Iio b) _ (mp hE H k.le x)
    rw [← mp_trans hE H (le_max_right a d) he.le, ← mp_trans hE H (le_max_left a d) he.le]
    exact (map_mem hE H (incl_mono he.le) _ _).symm

/-- **V_a is not a part of an element of the next stage in the sense of the subsets of κ_a.** -/
theorem next_notin {a s : W} (h : a ⋖ s) (u : Lev (vv hE H s) (dl hE H s)) :
    ¬ ∀ y ∈ Lev (vv hE H a) (dl hE H a), y ⊆ (kp hE H a).toZFSet → (y ∈ vv hE H a ↔ y ∈ u.1) := by
  intro all
  obtain ⟨p, rfl⟩ := exists_col hE H u
  have lt : ∀ i : Iio a, (⟨i.1, i.2.trans h.lt⟩ : Iio s) < ⟨a, h.lt⟩ := fun i => i.2
  obtain ⟨ev, k1, k2⟩ := siter_succ hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) lt (next_cov h)
  obtain ⟨f, rfl⟩ := k1.onto p
  have fn : (siterS hE H (Iio s)).Fn (mp hE H h.le f.1) (SIter.kap hE H (Iio s)) :=
    (map_bd hE H (incl_mono h.le) bd_fn ![f.1, SIter.kap hE H (Iio a)]).mpr f.2
  obtain ⟨w, -, hw⟩ := fn.1 (SIter.pt hE H ⟨a, h.lt⟩) (pt_kap hE H _)
  refine diag (ampI hE H (Iio a)) (norI hE H (Iio a)) ((col hE H (Iio a)).e f.1) fun y sub => (all y.1 y.2 sub).trans ?_
  obtain ⟨q, rfl⟩ := exists_col hE H y
  have k3 := last_bd hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) lt (n := 2) bd_cut ![f.1, q]
  have k4 : (siterS hE H (Iio a)).Large (SIter.kap hE H (Iio a)) (fun x => Cut (siterS hE H (Iio a)) f.1 q x) ↔
      (levS (OI hE H (Iio a)) (vv hE H a)).Large (kapL (cI hE H (Iio a)) (vv hE H a) (ampI hE H (Iio a)))
        fun x => Cut (levS (OI hE H (Iio a)) (vv hE H a)) ((col hE H (Iio a)).e f.1) ((col hE H (Iio a)).e q) x := by
    rw [← col_kap]
    exact (col hE H (Iio a)).large fun x => iso_bd (col hE H (Iio a)) bd_cut ![f.1, q, x]
  refine Iff.trans ?_ (k3.trans k4)
  have k5 : Cut (siterS hE H (Iio s)) (mp hE H h.le f.1) (mp hE H h.le q) (SIter.pt hE H ⟨a, h.lt⟩) ↔ _ :=
    (iso_bd (col hE H (Iio s)) bd_cut ![mp hE H h.le f.1, mp hE H h.le q, SIter.pt hE H ⟨a, h.lt⟩]).trans
    ((lev_bd (vv hE H s) (dl hE H s) bd_cut ![(col hE H (Iio s)).e (mp hE H h.le f.1), (col hE H (Iio s)).e (mp hE H h.le q),
      (col hE H (Iio s)).e (SIter.pt hE H ⟨a, h.lt⟩)]).trans (cut_zv (f := ((col hE H (Iio s)).e (mp hE H h.le f.1)).1)
      (y := ((col hE H (Iio s)).e (mp hE H h.le q)).1) (x := ((col hE H (Iio s)).e (SIter.pt hE H ⟨a, h.lt⟩)).1)))
  refine Iff.trans ?_ k5.symm
  have val (v : ZFSet.{u}) : ZFSet.pair ((col hE H (Iio s)).e (SIter.pt hE H ⟨a, h.lt⟩)).1 v ∈ ((col hE H (Iio s)).e (mp hE H h.le f.1)).1 ↔
      v = ((col hE H (Iio s)).e (ev f)).1 := by
    constructor
    · intro hv
      have t := lev_transitive (V := vv hE H s) (dl hE H s)
      obtain ⟨z, hz⟩ := exists_col hE H (⟨v, right_mem t (t _ ((col hE H (Iio s)).e (mp hE H h.le f.1)).2 _ hv)⟩ : Lev (vv hE H s) (dl hE H s))
      have ez : ((col hE H (Iio s)).e z).1 = v := congrArg Subtype.val hz
      have : (siterS hE H (Iio s)).Vl (mp hE H h.le f.1) (SIter.pt hE H ⟨a, h.lt⟩) z :=
        (col hE H (Iio s)).vl.mpr ((lev_vl (a := dl hE H s) _ _ _).mpr (by rw [ez]; exact hv))
      rw [← ez, (hw z this).trans (hw _ (k2 f)).symm]
    · rintro rfl
      exact (lev_vl (a := dl hE H s) _ _ _).mp ((col hE H (Iio s)).vl.mp (k2 f))
  have part : ((col hE H (Iio s)).e (mp hE H h.le q)).1 ∩ ((col hE H (Iio s)).e (SIter.pt hE H ⟨a, h.lt⟩)).1 = ((col hE H (Iio a)).e q).1 := by
    rw [pt_col, ← pi_col]; exact pi_part hE H h.le _ sub
  constructor
  · intro k
    exact ⟨_, (val _).mpr rfl, by
      rw [part]; exact k⟩
  · rintro ⟨v, h1, h2⟩
    have h1 := (val v).mp h1
    have h2 : ((col hE H (Iio s)).e (mp hE H h.le q)).1 ∩ ((col hE H (Iio s)).e (SIter.pt hE H ⟨a, h.lt⟩)).1 ∈ v := h2
    rwa [part, h1] at h2

/-- An element of a stage is a part of the image of a set B ∈ L_δ[V]. -/
theorem cst_cover (I : Type u) [LinearOrder I] (p : SIter hE H I) : ∃ B, ∀ q, SIter.mem hE H I q p → SIter.mem hE H I q (SIter.cst hE H I B) := by
  obtain ⟨B, hB⟩ := cst_cofinal hE H p
  obtain ⟨d, D, hD, -, h, kD⟩ := lev_set hE (V := V) ![B.1] (Fin.forall_fin_one.mpr B.2) c
  have td := lev_transitive (V := V) (Order.succ (place d))
  refine ⟨⟨D, hD⟩, fun q hq => ?_⟩
  have k : (siterS hE H I).M → Prop := fun _ => True
  obtain ⟨F, rfl⟩ := exists_cl hE H p
  obtain ⟨G, rfl⟩ := exists_cl hE H q
  have hB : Lg hE H I {s | F.1 s ∈ B.1} := hB
  have hq : Lg hE H I {s | G.1 s ∈ F.1 s} := hq
  change Lg hE H I {s | G.1 s ∈ D}
  exact AE.mono (AE.inter hB hq) fun s hs => (kD _).mpr (td _ (td _ (lev_mono (Order.le_succ _) (h 0)) _ hs.1) _ hs.2)

/-- **Theorem.** W is a well-order and all stages N_a, a ∈ W, are well-founded. For a < b the predicate V_a is not an element of N_b. -/
theorem pred_notin {a b : W} (h : a < b) : ¬ ∃ u ∈ Lev (vv hE H b) (dl hE H b), ∀ y, y ∈ u ↔ y ∈ vv hE H a := by
  rintro ⟨u, hu, ku⟩
  obtain ⟨p, hp⟩ := exists_col hE H (⟨u, hu⟩ : Lev (vv hE H b) (dl hE H b))
  have ep : ((col hE H (Iio b)).e p).1 = u := congrArg Subtype.val hp
  obtain ⟨s, hs, sb⟩ := exists_next h
  obtain ⟨B, hB⟩ := cst_cover hE H (Iio b) p
  let Q := SIter.cst hE H (Iio s) B
  obtain ⟨u', hu'⟩ := low_on hE H b sb Q p
  refine next_notin hE H hs ⟨_, lev_inter (ampI hE H (Iio s)) (cI hE H (Iio s)) ((col hE H (Iio s)).e u').2 ((col hE H (Iio s)).e Q).2⟩ fun y hy sub => ?_
  obtain ⟨q, hq⟩ := exists_col hE H (⟨y, (sub_iff hE H hs.le sub).mp hy⟩ : Lev (vv hE H s) (dl hE H s))
  have eq : ((col hE H (Iio s)).e q).1 = y := congrArg Subtype.val hq
  -- y does not move from s to b
  have fix : ((col hE H (Iio b)).e (mp hE H sb q)).1 = y := by
    have k := (pi_mem hE H sb)
    have e1 : (pi hE H sb ((col hE H (Iio s)).e q)).1 ⊆ (kp hE H s).toZFSet := by
      intro z hz
      -- the image of y is a part of the image of κ_a, and κ_a does not move
      have ks : (kp hE H a).toZFSet ∈ (kp hE H s).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_lt hE H hs.lt)
      let K : Lev (vv hE H s) (dl hE H s) := ⟨_, lev_transitive _ _ (kl hE H s).2 _ ks⟩
      have eK := pi_fix hE H sb K ks
      have bs : Bd.{u+1} 2 fun S x => ∀ t, S.E t (x 0) → S.E t (x 1) := Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
      obtain ⟨φ, sp⟩ := bs
      have su := pi_sat hE H sb φ ![(col hE H (Iio s)).e q, K]
      have := (sp _ _).mpr (su.mpr ((sp _ _).mp fun z hz => by
        change z.1 ∈ (kp hE H a).toZFSet
        have hz : z.1 ∈ ((col hE H (Iio s)).e q).1 := hz
        rw [eq] at hz; exact sub hz)) ⟨z, lev_transitive _ _ (pi hE H sb _).2 _ hz⟩ hz
      have this : z ∈ (pi hE H sb K).1 := this
      rw [eK] at this
      exact ord_trans this ks
    have e2 := pi_part hE H sb ((col hE H (Iio s)).e q) (by rw [eq]; exact fun z hz => ord_trans (sub hz) (Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_lt hE H hs.lt)))
    rw [← pi_col]
    refine Eq.trans ?_ (e2.trans eq)
    ext z; rw [ZFSet.mem_inter]
    exact ⟨fun hz => ⟨hz, e1 hz⟩, fun hz => hz.1⟩
  have m1 : SIter.mem hE H (Iio b) (mp hE H sb q) p ↔ y ∈ vv hE H a := by
    refine ((col hE H (Iio b)).mem _ _).trans ?_
    change ((col hE H (Iio b)).e (mp hE H sb q)).1 ∈ ((col hE H (Iio b)).e p).1 ↔ _
    rw [fix, ep]; exact ku y
  have m2 (r) : SIter.mem hE H (Iio s) q r ↔ y ∈ ((col hE H (Iio s)).e r).1 := by
    refine ((col hE H (Iio s)).mem _ _).trans ?_
    change ((col hE H (Iio s)).e q).1 ∈ _ ↔ _
    rw [eq]
  rw [ZFSet.mem_inter, ← m2, ← m2, ← m1]
  constructor
  · intro k
    have : SIter.mem hE H (Iio s) q Q := (map_mem hE H (incl_mono sb) q Q).mp (hB _ k)
    exact ⟨(hu' q this).mpr k, this⟩
  · rintro ⟨k1, k2⟩; exact (hu' q k2).mp k1

end Later

/-! ### The measure as an element of its own stage -/

section Own
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE in
/-- **If the cofinality of δ is above 2^κ then V ∩ L_δ[V] ∈ L_δ[V].** -/
theorem pred_in (hc : 2 ^ #(Iio c) < (typeLT A).cof) (sub : ∀ x ∈ V, x ⊆ (place c).toZFSet) :
    ∃ u ∈ Lev V (typeLT A), ∀ y, y ∈ u ↔ y ∈ V ∧ y ∈ Lev V (typeLT A) := by
  have LE := (hE.closed (pos_type c)).limit
  -- the elements of V in the level, given by subsets of κ
  let co : Set (Iio c) → ZFSet.{u} := fun X => os (place c) (im c X)
  have onto (y) (hy : y ∈ V) : ∃ X, co X = y := by
    refine ⟨{x | (place x.1).toZFSet ∈ y}, ?_⟩
    ext z
    rw [Rel.mem_os]
    constructor
    · rintro ⟨a, -, ⟨x, hx, rfl⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (sub y hy hz)
      obtain ⟨x, rfl⟩ := place_onto (A := A) (ha.trans (typein_lt_type _ c))
      exact ⟨_, ha, ⟨⟨x, place_lt.mp ha⟩, hz, rfl⟩, rfl⟩
  have ex (X : Set (Iio c)) : ∃ b < typeLT A, co X ∈ Lev V (typeLT A) → co X ∈ Lev V b := by
    by_cases h : co X ∈ Lev V (typeLT A)
    · rw [lev_limit LE] at h
      obtain ⟨b, hb, k⟩ := mem_iUnion₂.mp h
      exact ⟨b, hb, fun _ => k⟩
    · exact ⟨0, LE.bot_lt, fun k => absurd k h⟩
  choose b hb kb using ex
  have lt : (⨆ X, b X) < typeLT A := Ordinal.iSup_lt_of_lt_cof (by rwa [mk_set]) hb
  obtain ⟨u, hu, ku⟩ := Dl.cut (V := V) (a := ⨆ X, b X) (Q := fun y => y ∈ V) (Dl.big 0)
  refine ⟨u, lev_mono (LE.succ_lt lt).le hu, fun y => (ku y).trans ⟨fun h => ⟨h.2, lev_mono lt.le h.1⟩, fun h => ⟨?_, h.1⟩⟩⟩
  obtain ⟨X, rfl⟩ := onto y h.1
  exact lev_mono (Ordinal.le_iSup b X) (kb X h.2)

/-- **Then V' ∈ L_δ'[V'] for each stage.** -/
theorem pred_in_stage (h : ∃ u ∈ Lev V (typeLT A), ∀ y, y ∈ u ↔ y ∈ V ∧ y ∈ Lev V (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT (OI hE H I)] :
    ∃ u ∈ Lev (VI hE H I) (typeLT (OI hE H I)), ∀ y, y ∈ u ↔ y ∈ VI hE H I := by
  obtain ⟨u, hu, ku⟩ := h
  let i := col hE H I
  have key (q : SIter hE H I) : SIter.mem hE H I q (SIter.cst hE H I ⟨u, hu⟩) ↔ SIter.big hE H I q := by
    obtain ⟨F, rfl⟩ := exists_cl hE H q
    change Lg hE H I {s | F.1 s ∈ u} ↔ Lg hE H I {s | F.1 s ∈ V}
    have : {s | F.1 s ∈ u} = {s | F.1 s ∈ V} := by
      ext s; exact (ku _).trans ⟨fun h => h.1, fun h => ⟨h, by obtain ⟨n, f, a, hf, e⟩ := F.2; rw [e]; exact hf.into _⟩⟩
    rw [this]
  refine ⟨_, (i.e (SIter.cst hE H I ⟨u, hu⟩)).2, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨q, hq⟩ := i.e.surjective ⟨y, lev_transitive _ _ (i.e _).2 _ hy⟩
    have e : (i.e q).1 = y := congrArg Subtype.val hq
    have := (i.big q).mp ((key q).mp ((i.mem _ _).mpr (by change (i.e q).1 ∈ _; rw [e]; exact hy)))
    change (i.e q).1 ∈ _ at this
    rwa [e] at this
  · obtain ⟨q, hq⟩ := i.e.surjective ⟨y, stV_lev hE H I hy⟩
    have e : (i.e q).1 = y := congrArg Subtype.val hq
    have := (i.mem _ _).mp ((key q).mpr ((i.big q).mpr (by change (i.e q).1 ∈ _; rw [e]; exact hy)))
    change (i.e q).1 ∈ _ at this
    rwa [e] at this
end Own
end Stg
end LogicUnity.CrossRepo.MainCoitPart
