import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdDiag

/-!
# After the first step there is no definable unbounded function

M = (L_δ[V], ∈, V) with `Acc V δ`, h : κ → δ nondecreasing, unbounded, definable over M. T = the ultrapower of M, with functions in M; κ_1 = the image of κ.

`ult_no`: **over T no nondecreasing function from κ_1 to the ordinals of T that is unbounded in T is definable.** Proof: let k be such a function. For ξ < κ choose f_ξ : κ → κ in
M with k([f_ξ]) ≥ j(h(ξ)). Truth in T is definable over M (`tr_ult`), so ξ ↦ f_ξ can be chosen in M. Let g(σ) < κ be above f_ξ(σ) for all ξ < σ; κ is regular in M. Then
[f_ξ] < [g] < κ_1 for all ξ < κ, so k([g]) ≥ j(h(ξ)) for all ξ. But the values j(h(ξ)) are unbounded in T.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Later
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem vlL {f x y : Lev V (typeLT A)} : (levS A V).Vl f x y ↔ ZFSet.pair x.1 y.1 ∈ f.1 := by
  obtain ⟨φ, e⟩ := bd_vl.{u+1} (n := 3) ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
  exact ((e (levS A V) ![f, x, y]).trans ((lev_sat V (typeLT A) φ _).trans (e (ZV V) _).symm)).trans vlZ

theorem fnL {f : Lev V (typeLT A)} : (levS A V).Fn f (kapL c V hE) ↔ (∀ x : Iio c, ∃! y, ZFSet.pair (place x.1).toZFSet y ∈ f.1) ∧ ∀ p ∈ f.1, ∃ x : Iio c, ∃ y, p = ZFSet.pair (place x.1).toZFSet y := by
  obtain ⟨φ, e⟩ := bd_fn.{u+1}
  refine ((e (levS A V) ![f, kapL c V hE]).trans ((lev_sat V (typeLT A) φ _).trans (e (ZV V) _).symm)).trans (fnZ.trans (and_congr ⟨fun h x => h _ (mem_kap.mpr ⟨x, rfl⟩), fun h x hx => ?_⟩
    (forall₂_congr fun p _ => ⟨fun ⟨x, hx, y, e⟩ => ?_, fun ⟨x, y, e⟩ => ⟨_, mem_kap.mpr ⟨x, rfl⟩, y, e⟩⟩)))
  · obtain ⟨x, rfl⟩ := mem_kap.mp hx; exact h x
  · obtain ⟨x, rfl⟩ := mem_kap.mp hx; exact ⟨x, y, e⟩

/-- A pair of elements of κ. -/
def PP (c : A) (z : ZFSet.{u}) : Prop := ∃ x y : Iio c, z = ZFSet.pair (place x.1).toZFSet (place y.1).toZFSet

include hE in
theorem dm_pp : DM A V 1 fun v => PP c (v 0).1 := by
  have tr := lev_transitive (V := V) (typeLT A)
  have k := lev_kap (c := c) (V := V) hE
  refine (Df.exN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧ (w 1).1 ∈ (place c).toZFSet ∧ (w 2).1 ∈ (place c).toZFSet)
    ((Dl.pair tr 0 1 2).and ((Dl.memc k _).and (Dl.memc k _)))).congr fun v => ?_
  constructor
  · rintro ⟨x, y, e⟩; exact ⟨![⟨_, plM x⟩, ⟨_, plM y⟩], e, mem_kap.mpr ⟨x, rfl⟩, mem_kap.mpr ⟨y, rfl⟩⟩
  · rintro ⟨w, e, h1, h2⟩
    obtain ⟨x, e1⟩ := mem_kap.mp h1
    obtain ⟨y, e2⟩ := mem_kap.mp h2
    have e1 : (w 0).1 = _ := e1
    have e2 : (w 1).1 = _ := e2
    exact ⟨x, y, by rw [← e1, ← e2]; exact e⟩

theorem dm_lt (f g : Lev V (typeLT A)) : DM A V 1 fun v => ∃ y, (levS A V).Vl f (v 0) y ∧ ∃ z, (levS A V).Vl g (v 0) z ∧ (levS A V).E y z := by
  refine (Df.fixN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => ∃ y, (levS A V).Vl (w 1) (w 0) y ∧ ∃ z, (levS A V).Vl (w 2) (w 0) z ∧ (levS A V).E y z) ?_ ![f, g]).congr
    fun v => Iff.rfl
  refine Df.ex (Q := fun (w : Fin 3 → Lev V (typeLT A)) y => (levS A V).Vl (w 1) (w 0) y ∧ ∃ z, (levS A V).Vl (w 2) (w 0) z ∧ (levS A V).E y z) ((dm_vl (1 : Fin 4) 0 3).and ?_)
  exact Df.ex (Q := fun (w : Fin 4 → Lev V (typeLT A)) z => (levS A V).Vl (w 2) (w 0) z ∧ (levS A V).E (w 3) z) ((dm_vl (2 : Fin 5) 0 4).and (Dl.mem (3 : Fin 5) 4))

variable {hE} {T : Str.{u+1}} {j : (levS A V).M → T.M} {k : T.M} {ev : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)} → T.M}

theorem tu_mem {v : Fin 2 → Lev V (typeLT A)} : TU ev (mem' 0 1) v ↔ ∃ h0 h1, T.E (ev ⟨v 0, h0⟩) (ev ⟨v 1, h1⟩) :=
  ⟨fun ⟨h, k⟩ => ⟨h 0, h 1, (tr_mem _ _ _ _ _).mp k⟩, fun ⟨h0, h1, k⟩ => ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, (tr_mem _ _ _ _ _).mpr k⟩⟩
theorem tu_eq {v : Fin 2 → Lev V (typeLT A)} : TU ev (eq' 0 1) v ↔ ∃ h0 h1, ev ⟨v 0, h0⟩ = ev ⟨v 1, h1⟩ :=
  ⟨fun ⟨h, k⟩ => ⟨h 0, h 1, (tr_eq _ _ _ _ _).mp k⟩, fun ⟨h0, h1, k⟩ => ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, (tr_eq _ _ _ _ _).mpr k⟩⟩
theorem tu_two {r : ℕ} (χ : F (r+2)) (p : Fin r → {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)}) {f g : Lev V (typeLT A)} :
    TU ev χ (Fin.append (fun i => (p i).1) ![f, g] : Fin (r+2) → Lev V (typeLT A)) ↔ ∃ h0 h1, Tr T.E T.P χ (Fin.append (fun i => ev (p i)) ![ev ⟨f, h0⟩, ev ⟨g, h1⟩]) := by
  have key (h0 : (levS A V).Fn f (kapL c V hE)) (h1 : (levS A V).Fn g (kapL c V hE)) (h : ∀ i, (levS A V).Fn ((Fin.append (fun i => (p i).1) ![f, g] : Fin (r+2) → Lev V (typeLT A)) i) (kapL c V hE)) :
      (fun i => ev ⟨(Fin.append (fun i => (p i).1) ![f, g] : Fin (r+2) → Lev V (typeLT A)) i, h i⟩) = Fin.append (fun i => ev (p i)) ![ev ⟨f, h0⟩, ev ⟨g, h1⟩] := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (congrArg ev (Subtype.ext (Fin.append_left (fun i => (p i).1) ![f, g] i))).trans (Fin.append_left (fun i => ev (p i)) ![ev ⟨f, h0⟩, ev ⟨g, h1⟩] i).symm
    · refine Eq.trans ?_ (Fin.append_right (fun i => ev (p i)) ![ev ⟨f, h0⟩, ev ⟨g, h1⟩] i).symm
      revert i
      exact Fin.forall_fin_two.mpr ⟨congrArg ev (Subtype.ext (Fin.append_right (fun i => (p i).1) ![f, g] 0)), congrArg ev (Subtype.ext (Fin.append_right (fun i => (p i).1) ![f, g] 1))⟩
  constructor
  · rintro ⟨h, l⟩
    have h0 : (levS A V).Fn f (kapL c V hE) := by have := h (Fin.natAdd r 0); rwa [Fin.append_right] at this
    have h1 : (levS A V).Fn g (kapL c V hE) := by have := h (Fin.natAdd r 1); rwa [Fin.append_right] at this
    exact ⟨h0, h1, by rw [← key h0 h1 h]; exact l⟩
  · rintro ⟨h0, h1, l⟩
    have h : ∀ i, (levS A V).Fn ((Fin.append (fun i => (p i).1) ![f, g] : Fin (r+2) → Lev V (typeLT A)) i) (kapL c V hE) := fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact (p i).2
      · rw [Fin.append_right]; revert i; exact Fin.forall_fin_two.mpr ⟨h0, h1⟩
    exact ⟨h, by rw [key h0 h1 h]; exact l⟩

/-- A function that is constant on κ has the class of the constant. -/
theorem ev_const (U : (levS A V).IsUlt (kapL c V hE) T j k ev) {g : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)}} {b : (levS A V).M}
    (h : ∀ x, (levS A V).E x (kapL c V hE) → (levS A V).Vl g.1 x b) : ev g = j b := by
  obtain ⟨f, h1, h2⟩ := U.const b
  obtain ⟨u, hu, hu'⟩ := (U.eq g g).mp rfl
  rw [← h2]
  exact (U.eq g f).mpr ⟨u, fun x => (hu x).trans (and_congr_right fun hx => ⟨fun _ => ⟨_, h x hx, h1 x hx⟩, fun _ => ⟨_, h x hx, h x hx⟩⟩), hu'⟩

include H in
/-- **No definable unbounded nondecreasing function on κ_1 over the ultrapower**, if there is one on κ over M. -/
theorem ult_no (acc : Acc V (typeLT A)) (C : CofK c V) {a₀ : A} (pb : ∀ y ∈ Lev V (typeLT A), (∀ z ∈ y, PP c z) → y ∈ Lev V (place a₀))
    (U : (levS A V).IsUlt (kapL c V hE) T j k ev) {r : ℕ} (χ : F (r+2)) (p : Fin r → T.M)
    (k1 : ∀ a, T.E a (j (kapL c V hE)) → ∃ y, Tr T.E T.P χ (Fin.append p ![a, y]))
    (k2 : ∀ a b y z, T.E b (j (kapL c V hE)) → T.E a b → Tr T.E T.P χ (Fin.append p ![a, y]) → Tr T.E T.P χ (Fin.append p ![b, z]) → T.E y z ∨ y = z)
    (k3 : ∀ o (h : o < typeLT A), ∃ a, T.E a (j (kapL c V hE)) ∧ ∃ y, Tr T.E T.P χ (Fin.append p ![a, y]) ∧ (T.E (j ⟨o.toZFSet, (ord_mem _ _).mpr h⟩) y ∨ j ⟨o.toZFSet, (ord_mem _ _).mpr h⟩ = y))
    (k4 : ∀ y, ∃ d < typeLT A, ∀ o (h : o < typeLT A), d ≤ o → ¬ (T.E (j ⟨o.toZFSet, (ord_mem _ _).mpr h⟩) y ∨ j ⟨o.toZFSet, (ord_mem _ _).mpr h⟩ = y))
    (k5 : ∀ a y u w, Tr T.E T.P χ (Fin.append p ![a, y]) → T.E w y → T.E u w → T.E u y) : False := by
  have tr := lev_transitive (V := V) (typeLT A)
  obtain ⟨h, hlt, -, ub, dh⟩ := C
  obtain ⟨x₀, -⟩ := ub 0 (pos_type c)
  let o (x : Iio c) : Lev V (typeLT A) := ⟨(h x).toZFSet, (ord_mem _ _).mpr (hlt x)⟩
  obtain ⟨p, rfl⟩ : ∃ p' : Fin r → _, (fun i => ev (p' i)) = p := ⟨fun i => (U.onto (p i)).choose, funext fun i => (U.onto (p i)).choose_spec⟩
  obtain ⟨fκ, hfκ, eκ⟩ := U.const (kapL c V hE)
  -- f is good for b: [f] < κ_1 and the value at [f] is at least j(b)
  let Good (b f : Lev V (typeLT A)) : Prop := ∃ hf : (levS A V).Fn f (kapL c V hE), T.E (ev ⟨f, hf⟩) (j (kapL c V hE)) ∧
    ∃ y, Tr T.E T.P χ (Fin.append (fun i => ev (p i)) ![ev ⟨f, hf⟩, y]) ∧ (T.E (j b) y ∨ j b = y)
  have dG : DM A V 2 fun v => Good (v 0) (v 1) := by
    have d1 : DM A V 4 fun w => ∀ x : Lev V (typeLT A), x.1 ∈ (place c).toZFSet → (levS A V).Vl (w 3) x (w 0) :=
      Df.all (Q := fun (w : Fin 4 → Lev V (typeLT A)) (x : Lev V (typeLT A)) => x.1 ∈ (place c).toZFSet → (levS A V).Vl (w 3) x (w 0)) ((Dl.memc (lev_kap (c := c) hE) (4 : Fin 5)).imp (dm_vl (3 : Fin 5) 4 0))
    have d2 : DM A V 4 fun w => TU ev (mem' 0 1) ![w 1, fκ.1] := (((tr_ult U 2 (mem' 0 1)).rename (![1, 4] : Fin 2 → Fin 5)).fix (n := 4) fκ.1).congr fun w =>
      iff_of_eq (congrArg (TU ev (mem' 0 1)) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
    have d3 : DM A V 4 fun w => TU ev χ (Fin.append (fun i => (p i).1) ![w 1, w 2] : Fin (r+2) → Lev V (typeLT A)) := by
      refine (((tr_ult U (r+2) χ).rename (Fin.addCases (Fin.natAdd 4) (fun i => Fin.castAdd r (![1, 2] i)) : Fin (r+2) → Fin (4+r))).fixN (fun i => (p i).1)).congr fun w =>
        iff_of_eq (congrArg (TU ev χ) (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · rw [Fin.append_right, Function.comp_apply, Fin.addCases_right, Fin.append_left]
        revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    refine (Df.exN (n := 2) (k := 2) (R := fun w : Fin 4 → Lev V (typeLT A) => ((levS A V).Fn (w 3) (kapL c V hE) ∧ ∀ x : Lev V (typeLT A), x.1 ∈ (place c).toZFSet → (levS A V).Vl (w 3) x (w 0)) ∧
      TU ev (mem' 0 1) ![w 1, fκ.1] ∧ TU ev χ (Fin.append (fun i => (p i).1) ![w 1, w 2] : Fin (r+2) → Lev V (typeLT A)) ∧
        (TU ev (mem' 0 1) (w ∘ ![3, 2]) ∨ TU ev (eq' 0 1) (w ∘ ![3, 2])))
      (((dm_fn hE 3).and d1).and (d2.and (d3.and (((tr_ult U 2 (mem' 0 1)).rename _).or ((tr_ult U 2 (eq' 0 1)).rename _)))))).congr fun v => ?_
    constructor
    · rintro ⟨hf, m, y, hy, hb⟩
      obtain ⟨⟨g, hg⟩, rfl⟩ := U.onto y
      obtain ⟨⟨b, hb'⟩, b1, b2⟩ := U.const (v 0)
      refine ⟨![g, b], ⟨hb', b1⟩, tu_mem.mpr ⟨hf, fκ.2, by rw [← eκ] at m; exact m⟩, (tu_two χ p).mpr ⟨hf, hg, hy⟩, ?_⟩
      rw [← b2] at hb
      exact hb.imp (fun l => tu_mem.mpr ⟨hb', hg, l⟩) fun l => tu_eq.mpr ⟨hb', hg, l⟩
    · rintro ⟨w, ⟨hb', b1⟩, m, y, hb⟩
      obtain ⟨hf, hκ, m⟩ := tu_mem.mp m
      obtain ⟨hf', hg, y⟩ := (tu_two χ p).mp y
      have b2 : ev ⟨w 1, hb'⟩ = j (v 0) := ev_const U b1
      refine ⟨hf, by rw [← eκ]; exact m, _, y, ?_⟩
      rw [← b2]
      exact hb.imp (fun l => by obtain ⟨_, _, l⟩ := tu_mem.mp l; exact l) fun l => by obtain ⟨_, _, l⟩ := tu_eq.mp l; exact l
  -- the part of a good function in κ × κ
  let D (x : Iio c) (u : ZFSet.{u}) : Prop := ∃ f, Good (o x) f ∧ ∀ w : Lev V (typeLT A), w.1 ∈ u ↔ w.1 ∈ f.1 ∧ PP c w.1
  have dD : DR A c V D := by
    refine (Df.exN (n := 2) (k := 2) (R := fun w : Fin 4 → Lev V (typeLT A) => (∃ x : Iio c, (w 0).1 = (place x.1).toZFSet ∧ (w 2).1 = (h x).toZFSet) ∧ Good (w 2) (w 3) ∧
      ∀ z : Lev V (typeLT A), z.1 ∈ (w 1).1 ↔ z.1 ∈ (w 3).1 ∧ PP c z.1)
      ((dh.rename (![0, 2] : Fin 2 → Fin 4)).and ((dG.rename (![2, 3] : Fin 2 → Fin 4)).and (Df.all (Q := fun (w : Fin 4 → Lev V (typeLT A)) (z : Lev V (typeLT A)) => z.1 ∈ (w 1).1 ↔ z.1 ∈ (w 3).1 ∧ PP c z.1)
        ((((Dl.mem (4 : Fin 5) 1).imp ((Dl.mem (4 : Fin 5) 3).and ((dm_pp hE).rename (![4] : Fin 1 → Fin 5)))).and
          (((Dl.mem (4 : Fin 5) 3).and ((dm_pp hE).rename (![4] : Fin 1 → Fin 5))).imp (Dl.mem (4 : Fin 5) 1))).congr fun w => iff_iff_implies_and_implies))))).congr fun v => ?_
    constructor
    · rintro ⟨x, e, f, g, l⟩; exact ⟨![o x, f], ⟨x, e, rfl⟩, g, l⟩
    · rintro ⟨w, ⟨x, e1, e2⟩, g, l⟩
      have e2 : w 0 = o x := Subtype.ext e2
      have g : Good (w 0) (w 1) := g
      exact ⟨x, e1, w 1, e2 ▸ g, l⟩
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨d₁, h1, h2, h3⟩ := hE.lt_closed (typein_lt_type (α := A) (· < ·) c)
  have ppd {z : ZFSet.{u}} (hz : PP c z) : z ∈ Lev V d₁ := by
    obtain ⟨x, y, rfl⟩ := hz
    exact pair_lim h3.limit ((ord_mem _ _).mpr ((place_lt.mpr x.2).trans h1)) ((ord_mem _ _).mpr ((place_lt.mpr y.2).trans h1))
  have exD (x : Iio c) : ∃ u ∈ Lev V (place a₀), D x u := by
    obtain ⟨a, m, y, hy, l⟩ := k3 _ (hlt x)
    obtain ⟨⟨f, hf⟩, rfl⟩ := U.onto a
    obtain ⟨u, hu, ku⟩ := Dl.cut (V := V) (a := typeLT A) (Q := fun z => z ∈ f.1 ∧ PP c z) ((Dl.memc f.2 _).and (dm_pp hE))
    have uM := acc d₁ h2 u hu fun z hz => ppd ((ku z).mp hz).2.2
    exact ⟨u, pb u uM fun z hz => ((ku z).mp hz).2.2, f, ⟨hf, m, y, hy, l⟩, fun w => (ku w.1).trans (and_iff_right w.2)⟩
  obtain ⟨G, -, dGr, kG⟩ := choose_one hE H acc dD a₀
  have GM (x) : G x ∈ Lev V (typeLT A) := lev_mono (typein_lt_type (α := A) (· < ·) a₀).le (kG x (exD x)).1
  have kG (x) := (kG x (exD x)).2
  choose f good part using kG
  -- a bound for the values at s of the functions before s
  have bd (s : Iio c) : ∃ b : Iio c, ∀ x < s, ∀ y : Iio c, ZFSet.pair (place s.1).toZFSet (place y.1).toZFSet ∈ G x → y < b := by
    refine reg_bound hE H acc (F := fun x y => ZFSet.pair (place s.1).toZFSet (place y.1).toZFSet ∈ G x) (fun x y y' l l' => ?_) ?_
    · obtain ⟨hf, -⟩ := good x
      have mm {y : Iio c} (l : ZFSet.pair (place s.1).toZFSet (place y.1).toZFSet ∈ G x) : ZFSet.pair (place s.1).toZFSet (place y.1).toZFSet ∈ (f x).1 := ((part x ⟨_, tr _ (GM x) _ l⟩).mp l).1
      exact zpl_inj (((fnL hE).mp hf).1 s |>.unique (mm l) (mm l'))
    · refine ((Df.exN (n := 2) (k := 1) (R := fun w : Fin 3 → Lev V (typeLT A) => (∃ x : Iio c, (w 0).1 = (place x.1).toZFSet ∧ (w 2).1 = G x) ∧ (w 1).1 ∈ (place c).toZFSet ∧
        ZFSet.pair (place s.1).toZFSet (w 1).1 ∈ (w 2).1) ((dGr.rename (![0, 2] : Fin 2 → Fin 3)).and ((Dl.memc (lev_kap (c := c) hE) _).and
          (((Dl.at tr (2 : Fin 4) 3 1).fix (n := 3) (⟨_, plM s⟩ : Lev V (typeLT A))).congr fun w => Iff.rfl))))).congr fun v => ?_
      constructor
      · rintro ⟨x, e, y, e', l⟩; exact ⟨![⟨_, GM x⟩], ⟨x, e, rfl⟩, mem_kap.mpr ⟨y, e'⟩, by change ZFSet.pair _ (v 1).1 ∈ G x; rw [e']; exact l⟩
      · rintro ⟨w, ⟨x, e, e1⟩, m, l⟩
        obtain ⟨y, e'⟩ := mem_kap.mp m
        have e1 : (w 0).1 = G x := e1
        have e' : (v 1).1 = _ := e'
        have l : ZFSet.pair _ (v 1).1 ∈ (w 0).1 := l
        exact ⟨x, e, y, e', by rw [← e1, ← e']; exact l⟩
  -- the bound as a function of M
  have dB : DR A c V fun s b => ∃ b' : Iio c, b = (place b'.1).toZFSet ∧ ∀ x < s, ∀ y : Iio c, ZFSet.pair (place s.1).toZFSet (place y.1).toZFSet ∈ G x → y < b' := by
    refine ((Dl.memc (lev_kap (c := c) hE) (0 : Fin 2)).and ((Dl.memc (lev_kap (c := c) hE) (1 : Fin 2)).and (Df.all (Q := fun (v : Fin 2 → Lev V (typeLT A)) (x : Lev V (typeLT A)) =>
      x.1 ∈ (v 0).1 → ∀ u : Lev V (typeLT A), (∃ x' : Iio c, x.1 = (place x'.1).toZFSet ∧ u.1 = G x') → ∀ y : Lev V (typeLT A), y.1 ∈ (place c).toZFSet → ZFSet.pair (v 0).1 y.1 ∈ u.1 → y.1 ∈ (v 1).1)
      ((Dl.mem (2 : Fin 3) 0).imp (Df.all (Q := fun (v : Fin 3 → Lev V (typeLT A)) (u : Lev V (typeLT A)) =>
        (∃ x' : Iio c, (v 2).1 = (place x'.1).toZFSet ∧ u.1 = G x') → ∀ y : Lev V (typeLT A), y.1 ∈ (place c).toZFSet → ZFSet.pair (v 0).1 y.1 ∈ u.1 → y.1 ∈ (v 1).1)
        ((dGr.rename (![2, 3] : Fin 2 → Fin 4)).imp (Df.all (Q := fun (v : Fin 4 → Lev V (typeLT A)) (y : Lev V (typeLT A)) => y.1 ∈ (place c).toZFSet → ZFSet.pair (v 0).1 y.1 ∈ (v 3).1 → y.1 ∈ (v 1).1)
          ((Dl.memc (lev_kap (c := c) hE) (4 : Fin 5)).imp ((Dl.at tr (3 : Fin 5) 0 4).imp (Dl.mem (4 : Fin 5) 1)))))))))).congr fun v => ?_
    constructor
    · rintro ⟨s, e, b, e', l⟩
      refine ⟨mem_kap.mpr ⟨s, e⟩, mem_kap.mpr ⟨b, e'⟩, ?_⟩
      rintro x hx u ⟨x', e1, e2⟩ y hy m
      obtain ⟨y', e3⟩ := mem_kap.mp hy
      rw [e, e1] at hx
      rw [e, e3, e2] at m
      rw [e3, e']
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((place_lt (A := A)).mpr (l x' ((place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hx)) y' m))
    · rintro ⟨m1, m2, l⟩
      obtain ⟨s, e⟩ := mem_kap.mp m1
      obtain ⟨b, e'⟩ := mem_kap.mp m2
      refine ⟨s, e, b, e', fun x hx y m => ?_⟩
      have := l ⟨_, plM x⟩ (by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((place_lt (A := A)).mpr hx)) ⟨_, GM x⟩ ⟨x, rfl, rfl⟩ ⟨_, plM y⟩ (mem_kap.mpr ⟨y, rfl⟩) (by rw [e]; exact m)
      rw [e'] at this
      exact (place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp this)
  obtain ⟨g₀, -, dg, kg⟩ := choose_one hE H acc dB c
  have kg (s) := (kg s (by obtain ⟨b, hb⟩ := bd s; exact ⟨_, place_lev' b, b, rfl, hb⟩)).2
  choose g eg lg using kg
  obtain ⟨gs, hgs, kgs⟩ := graph_set hE H acc (g := g) (dg.congr fun v => exists_congr fun x => and_congr_right fun _ => iff_of_eq (congrArg (fun q => (v 1).1 = q) (eg x).symm))
  have fg : (levS A V).Fn (⟨gs, hgs⟩ : Lev V (typeLT A)) (kapL c V hE) := (fnL hE).mpr ⟨fun x => ⟨_, (kgs _).mpr ⟨x, rfl⟩, fun y hy => by
    obtain ⟨x', e⟩ := (kgs _).mp hy
    obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
    rw [zpl_inj e1]; exact e2⟩, fun p hp => by obtain ⟨x, e⟩ := (kgs _).mp hp; exact ⟨x, _, e⟩⟩
  have vg (x : Iio c) : (levS A V).Vl (⟨gs, hgs⟩ : Lev V (typeLT A)) ⟨_, plM x⟩ ⟨_, plM (g x)⟩ := vlL.mpr ((kgs _).mpr ⟨x, rfl⟩)
  -- [g] < κ_1
  have gκ : T.E (ev ⟨_, fg⟩) (j (kapL c V hE)) := by
    rw [← eκ]
    refine (U.mem _ _).mpr (large_up hE H acc ((U.eq ⟨_, fg⟩ ⟨_, fg⟩).mp rfl) (dm_lt _ _) x₀ fun x _ _ => ⟨_, vg x, _, hfκ _ (mem_kap.mpr ⟨x, rfl⟩), mem_kap.mpr ⟨g x, rfl⟩⟩)
  -- [f_ξ] < [g]
  have fl (x : Iio c) (hf : (levS A V).Fn (f x) (kapL c V hE)) (m : T.E (ev ⟨f x, hf⟩) (j (kapL c V hE))) : T.E (ev ⟨f x, hf⟩) (ev ⟨_, fg⟩) := by
    rw [← eκ] at m
    refine (U.mem _ _).mpr (large_up hE H acc ((U.mem _ _).mp m) (dm_lt _ _) x fun s l ⟨y, h1, z, h2, h3⟩ => ⟨y, h1, _, vg s, ?_⟩)
    have e : z = kapL c V hE := Subtype.ext (((fnL hE).mp fκ.2).1 s |>.unique (vlL.mp h2) (vlL.mp (hfκ ⟨_, plM s⟩ (mem_kap.mpr ⟨s, rfl⟩))))
    obtain ⟨y', e'⟩ := mem_kap.mp (show y.1 ∈ (place c).toZFSet by rw [e] at h3; exact h3)
    have h1 := vlL.mp h1
    rw [e'] at h1
    have : y' < g s := lg s x l y' ((part x ⟨_, tr _ (f x).2 _ h1⟩).mpr ⟨h1, s, y', rfl⟩)
    change y.1 ∈ (place (g s).1).toZFSet
    rw [e']; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((place_lt (A := A)).mpr this)
  obtain ⟨y, hy⟩ := k1 _ gκ
  obtain ⟨d, hd, kd⟩ := k4 y
  obtain ⟨x, hx⟩ := ub d hd
  obtain ⟨hf, m, y', hy', l⟩ := good x
  refine kd _ (hlt x) hx ?_
  rcases k2 _ _ _ _ gκ (fl x hf m) hy' hy with q | q
  · exact .inl (l.elim (fun l => k5 _ _ _ _ hy q l) fun l => l ▸ q)
  · exact q ▸ l

end Later
end LogicUnity.CrossRepo.MainCoitPart
