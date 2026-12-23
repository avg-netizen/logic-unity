import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepFm

/-!
# Definable functions κⁿ → L_δ[V] are elements of L_δ[V]

`sfun_def`: G(s) is the only y with Q(F₀(s), …, F_{k-1}(s), y), Q is given by a bounded formula, the F_i are functions in L_δ[V] and the values
of G are in one level below δ. Then G is a function in L_δ[V]. `sfun_const`, `sfun_coord`, `sfun_tup`: constants, coordinates and the tuple itself.
`sfun_skolem`: a function in L_δ[V] that chooses, for each s, some y in a fixed level with R(F(s), y), if there is one.

The proof of `sfun_const₀` is from audit 27.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- T(a, y) for some, or for all, pairs (a, y) in N. -/
def Str.So (S : Str.{u}) (N : S.M) (T : S.M → S.M → Prop) : Prop := ∃ p, S.E p N ∧ ∃ b, S.E b p ∧ ∃ a, S.E a b ∧ ∃ y, S.E y b ∧ S.Pr p a y ∧ T a y
def Str.Al (S : Str.{u}) (N : S.M) (T : S.M → S.M → Prop) : Prop := ¬ S.So N fun a y => ¬ T a y

theorem Str.Pr.both {S : Str.{u}} {p x y : S.M} (k : S.Pr p x y) : ∃ b, S.E b p ∧ S.E x b ∧ S.E y b := by
  obtain ⟨a, _, b, hb, _, _, hx, hy, _⟩ := k; exact ⟨b, hb, hx, hy⟩

theorem Str.so_iff {S : Str.{u}} {N : S.M} {T : S.M → S.M → Prop} : S.So N T ↔ ∃ a y, S.Vl N a y ∧ T a y := by
  constructor
  · rintro ⟨p, hp, b, -, a, -, y, -, q, h⟩; exact ⟨a, y, ⟨p, hp, q⟩, h⟩
  · rintro ⟨a, y, ⟨p, hp, q⟩, h⟩
    obtain ⟨b, hb, h1, h2⟩ := q.both
    exact ⟨p, hp, b, hb, a, h1, y, h2, q, h⟩
theorem Str.al_iff {S : Str.{u}} {N : S.M} {T : S.M → S.M → Prop} : S.Al N T ↔ ∀ a y, S.Vl N a y → T a y := by
  unfold Str.Al
  rw [Str.so_iff]
  push Not
  rfl

theorem bd_so {n : ℕ} {f : ∀ S : Str.{u}, (Fin n → S.M) → S.M} (hf : Vr n f) {T : ∀ S : Str.{u}, (Fin n → S.M) → S.M → S.M → Prop}
    (hT : Bd (n+4) fun S x => T S (fun i => x (Fin.castAdd 4 i)) (x (Fin.natAdd n 2)) (x (Fin.natAdd n 3))) :
    Bd n fun S x => S.So (f S x) (T S x) := by
  unfold Str.So
  refine Bd.ex hf (Bd.ex ⟨_, fun _ _ => rfl⟩ (Bd.ex ⟨_, fun _ _ => rfl⟩ (Bd.ex ⟨(Fin.last (n+1)).castSucc, fun _ _ => rfl⟩ (Bd.and ?_ hT))))
  exact bd_pr ⟨(Fin.last n).castSucc.castSucc.castSucc, fun _ _ => rfl⟩ ⟨(Fin.last (n+2)).castSucc, fun _ _ => rfl⟩ ⟨Fin.last (n+3), fun _ _ => rfl⟩
theorem bd_al {n : ℕ} {f : ∀ S : Str.{u}, (Fin n → S.M) → S.M} (hf : Vr n f) {T : ∀ S : Str.{u}, (Fin n → S.M) → S.M → S.M → Prop}
    (hT : Bd (n+4) fun S x => T S (fun i => x (Fin.castAdd 4 i)) (x (Fin.natAdd n 2)) (x (Fin.natAdd n 3))) :
    Bd n fun S x => S.Al (f S x) (T S x) := (bd_so hf (T := fun S x a y => ¬ T S x a y) hT.not).not

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ}
variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))

include hE in
/-- **Definable functions.** -/
theorem sfun_def {k : ℕ} {F : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {G : (Fin n → Iio c) → ZFSet.{u}} {d : A}
    (hG : ∀ s, G s ∈ Lev V (place d)) {Q : ∀ S : Str.{u+1}, (Fin (k+2) → S.M) → Prop} (hQ : Bd (k+2) Q)
    (e : ∀ s y, Q (ZV V) (Fin.snoc (fun i => F i s) y : Fin (k+2) → ZFSet.{u}) ↔ y = G s) : SFun V G := by
  choose y hy ky using hF
  obtain ⟨b, hb, cb, hdb, my⟩ := lev_below (V := V) hE y hy d
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  let P (z : ZFSet.{u}) : Prop := ∃ (x : Fin (k+1) → Lev V b) (w : Fin 2 → Lev V b), z = ZFSet.pair (w 0).1 (w 1).1 ∧
    (∀ i, ZFSet.pair (w 0).1 (x i).1 ∈ y i) ∧ Q (ZV V) (Fin.snoc (fun i => (x i).1) (w 1).1 : Fin (k+2) → ZFSet.{u})
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := k+1) (R := fun v => ∃ w : Fin 2 → Lev V b, (v (Fin.castAdd (k+1) 0)).1 = ZFSet.pair (w 0).1 (w 1).1 ∧
      (∀ i, ZFSet.pair (w 0).1 (v (Fin.natAdd 1 i)).1 ∈ y i) ∧
        Q (ZV V) (Fin.snoc (fun i => (v (Fin.natAdd 1 i)).1) (w 1).1 : Fin (k+2) → ZFSet.{u})) ?_).congr fun v => ?_
    · refine (Df.exN (n := 1+(k+1)) (k := 2) (R := fun v => (v (Fin.castAdd 2 (Fin.castAdd (k+1) 0))).1 =
          ZFSet.pair (v (Fin.natAdd (1+(k+1)) 0)).1 (v (Fin.natAdd (1+(k+1)) 1)).1 ∧
        (∀ i, ZFSet.pair (v (Fin.natAdd (1+(k+1)) 0)).1 (v (Fin.castAdd 2 (Fin.natAdd 1 i))).1 ∈ y i) ∧
          Q (ZV V) (Fin.snoc (fun i => (v (Fin.castAdd 2 (Fin.natAdd 1 i))).1) (v (Fin.natAdd (1+(k+1)) 1)).1 : Fin (k+2) → ZFSet.{u})) ?_).congr fun v => ?_
      · refine (Dl.pair t _ _ _).and ((Df.allFin fun i => ?_).and ?_)
        · exact (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc (Fin.natAdd (1+(k+1)) 0)) (Fin.castSucc (Fin.castAdd 2 (Fin.natAdd 1 i))))
            (⟨y i, my i⟩ : Lev V b)).congr fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]
        · refine ((hQ.dl (V := V) b).rename (Fin.snoc (fun i => Fin.castAdd 2 (Fin.natAdd 1 i)) (Fin.natAdd (1+(k+1)) 1) : Fin (k+2) → _)).congr
            fun v => iff_of_eq (congrArg _ (funext fun i => ?_))
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [Fin.snoc_last, Function.comp_apply]
          · simp only [Fin.snoc_castSucc, Function.comp_apply]
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  constructor
  · rintro ⟨-, x, w, rfl, h1, h2⟩
    obtain ⟨s, es⟩ := (ky 0 _).mp (h1 0)
    have e0 := (ZFSet.pair_inj.mp es).1
    have ex : (fun i => (x i).1) = fun i => F i s := by
      funext i
      obtain ⟨s', e'⟩ := (ky i _).mp (h1 i)
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e'
      rw [e0] at e1
      have : s = s' := funext fun j => Subtype.ext (place_inj (congrFun (otup_inj e1) j))
      rw [e2, this]
    rw [ex] at h2
    exact ⟨s, by rw [e0, (e s _).mp h2]⟩
  · rintro ⟨s, rfl⟩
    have h1 (i) := (ky i _).mpr ⟨s, rfl⟩
    have h2 (i) := t _ (my i) _ (h1 i)
    have h3 : otup (pl c s) ∈ Lev V b := by
      refine t {otup (pl c s)} (t _ (h2 0) _ ?_) _ (ZFSet.mem_singleton.mpr rfl)
      rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
    have h4 : G s ∈ Lev V b := lev_mono hdb.le (hG s)
    exact ⟨pair_lim lim h3 h4, fun i => ⟨_, right_mem t (h2 i)⟩, ![⟨_, h3⟩, ⟨_, h4⟩], rfl, h1, (e s _).mpr rfl⟩

include hE in
/-- A level at an element d of A that contains given elements. -/
theorem lev_place {k : ℕ} (y : Fin k → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) (a : A) :
    ∃ d : A, Closed (place d) ∧ place a < place d ∧ ∀ i, y i ∈ Lev V (place d) := by
  obtain ⟨b, hb, h⟩ := lev_below (V := V) hE y hy a
  obtain ⟨d, rfl⟩ := place_onto hb
  exact ⟨d, h⟩

include hE in
/-- A constant without coordinates is a function in L_δ[V]. -/
theorem sfun_const₀ {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) : SFun V fun _ : Fin 0 → Iio c => y := by
  have lim : Order.IsSuccLimit (typeLT A) := Closed.limit (hE.closed (pos_type c))
  have t := lev_transitive (V := V) (typeLT A)
  have h0 : otup (pl c (Fin.elim0 : Fin 0 → Iio c)) ∈ Lev V (typeLT A) := ztup_mem lim fun i => i.elim0
  have p := pair_lim lim h0 hy
  refine ⟨{ZFSet.pair (otup (pl c (Fin.elim0 : Fin 0 → Iio c))) y}, ?_, fun z => ?_⟩
  · have := pair_lim lim p p
    refine t _ this _ ?_
    rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
  · rw [ZFSet.mem_singleton]
    constructor
    · rintro rfl; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩; rw [Subsingleton.elim s Fin.elim0]

include hE in
theorem lev_kap : (place c).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ c)

include hV hE m

/-- Constants. -/
theorem sfun_const {x : ZFSet.{u}} (hx : x ∈ Lev V (typeLT A)) : SFun V fun _ : Fin n → Iio c => x :=
  (sfun_const₀ hE hx).reindex hV hE m Fin.elim0

/-- Coordinates. -/
theorem sfun_coord (i : Fin n) : SFun V fun s : Fin n → Iio c => (place (s i).1).toZFSet :=
  sfun_ord hV hE ((inner (hE.limC (pos_type c)) m).coord i)

/-- The tuple itself. -/
theorem sfun_tup (n : ℕ) : SFun V fun s : Fin n → Iio c => otup (pl c s) := by
  induction n with
  | zero =>
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V (typeLT A) := by
      have := (ord_mem (V := V) (typeLT A) 0).mpr (pos_type c)
      rwa [Ordinal.toZFSet_zero] at this
    exact sfun_const hV hE m h0
  | succ n ih =>
    cases n with
    | zero => exact sfun_coord hV hE m 0
    | succ n =>
      obtain ⟨d, cd, hd, -⟩ := lev_place (V := V) hE (k := 0) Fin.elim0 (fun i => i.elim0) c
      have h1 := ih.reindex hV hE m Fin.castSucc
      have h2 := sfun_coord hV hE m (Fin.last (n+1))
      have h3 : ∀ i, SFun V ((![fun s => otup (pl c (s ∘ Fin.castSucc)), fun s => (place (s (Fin.last (n+1))).1).toZFSet] : Fin 2 → (Fin (n+2) → Iio c) → ZFSet.{u}) i) := Fin.forall_fin_two.mpr ⟨h1, h2⟩
      have h4 (s : Fin (n+2) → Iio c) : otup (pl c s) ∈ Lev V (place d) := ztup_mem cd.limit fun i => place_lev hd (s i)
      refine sfun_def (k := 1) hE h3 h4 (Q := fun S x => S.Pr (x 2) (x 0) (x 1)) (bd_pr ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) fun s y => ?_
      exact prZ

/-- **Choice.** R is given by a bounded formula, the F_i are functions in L_δ[V]. There is a function G in L_δ[V] such that for every s:
if some y in the level at d₀ satisfies R(F(s), y), then G(s) does. -/
theorem sfun_skolem {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) (d₀ : A)
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ G : (Fin n → Iio c) → ZFSet.{u}, SFun V G ∧ ∀ s, (∃ y ∈ Lev V (place d₀), R (ZV V) (Fin.snoc (fun i => F i s) y : Fin (k+1) → ZFSet.{u})) →
      R (ZV V) (Fin.snoc (fun i => F i s) (G s) : Fin (k+1) → ZFSet.{u}) := by
  classical
  obtain ⟨t, d, o, had, g⟩ := exists_rdy (c := c) (U := low (place c) V) hE d₀
  obtain ⟨N, hN, kN⟩ := g.graph hV hE
  let nm (a : Ordinal.{u}) := nam (lift c (low (place c) V)) (place d) (place o) a
  let R' (s) (y : ZFSet.{u}) : Prop := R (ZV V) (Fin.snoc (fun i => F i s) y : Fin (k+1) → ZFSet.{u})
  have inN (x y : ZFSet.{u}) : (ZV V).Vl N x y ↔ ∃ a < place d, x = a.toZFSet ∧ y = nm a := by
    rw [vlZ, kN]
    exact exists_congr fun a => and_congr_right fun _ => ZFSet.pair_inj
  have ex (s) : ∃ y ∈ Lev V (place d), (∃ a < place d, y = nm a ∧ R' s y ∧ ∀ a' < a, ¬ R' s (nm a')) ∨
      (∀ a < place d, ¬ R' s (nm a)) ∧ y = ∅ := by
    by_cases h : ∃ a < place d, R' s (nm a)
    · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {a | a < place d ∧ R' s (nm a)} h
      exact ⟨nm a, (g.lev hV).mpr ⟨a, h1, rfl⟩, .inl ⟨a, h1, rfl, h2, fun a' l k => h3 a' ⟨l.trans h1, k⟩ l⟩⟩
    · refine ⟨∅, ?_, .inr ⟨fun a ha k => h ⟨a, ha, k⟩, rfl⟩⟩
      have := (ord_mem (V := V) (place d) 0).mpr ((zero_le).trans_lt (place_lt.mpr had))
      rwa [Ordinal.toZFSet_zero] at this
  choose G hG kG using ex
  refine ⟨G, ?_, fun s ⟨y, hy, h⟩ => ?_⟩
  · have hF' : ∀ i : Fin (k+1), SFun V ((Fin.snoc F fun _ => N : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}) i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact sfun_const hV hE m hN
      · rw [Fin.snoc_castSucc]; exact hF i
    let R1 (S : Str.{u+1}) (x : Fin (k+2) → S.M) (y : S.M) : Prop := R S (Fin.snoc (fun i => x i.castSucc.castSucc) y : Fin (k+1) → S.M)
    let Q (S : Str.{u+1}) (x : Fin (k+2) → S.M) : Prop :=
      S.So (x (Fin.last k).castSucc) (fun a y => y = x (Fin.last _) ∧ R1 S x y ∧ S.Al (x (Fin.last k).castSucc) fun a' y' => S.E a' a → ¬ R1 S x y') ∨
      S.Al (x (Fin.last k).castSucc) (fun _ y' => ¬ R1 S x y') ∧ ∀ z, S.E z (x (Fin.last _)) → False
    have hQ : Bd (k+2) Q := by
      refine Bd.or (bd_so ⟨_, fun _ _ => rfl⟩ (Bd.and ?_ (Bd.and ?_ ?_))) (Bd.and (bd_al ⟨_, fun _ _ => rfl⟩ (Bd.not ?_)) (Bd.all ⟨_, fun _ _ => rfl⟩ .false))
      · exact Bd.eq ⟨_, fun _ _ => rfl⟩ ⟨Fin.castAdd 4 (Fin.last _), fun _ _ => rfl⟩
      · exact hR.sub_snoc (fun i => ⟨Fin.castAdd 4 i.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩
      · refine bd_al ⟨Fin.castAdd 4 (Fin.last k).castSucc, fun _ _ => rfl⟩ (Bd.imp (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨Fin.castAdd 4 (Fin.natAdd (k+2) (2 : Fin 4)), fun _ _ => rfl⟩) (Bd.not ?_))
        exact hR.sub_snoc (fun i => ⟨Fin.castAdd 4 (Fin.castAdd 4 i.castSucc.castSucc), fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩
      · exact hR.sub_snoc (fun i => ⟨Fin.castAdd 4 i.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩
    refine sfun_def hE hF' hG hQ fun s y => ?_
    let x : Fin (k+2) → ZFSet.{u} := Fin.snoc (fun i => (Fin.snoc F fun _ => N : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}) i s) y
    have xl : x (Fin.last _) = y := Fin.snoc_last ..
    have xN : x (Fin.last k).castSucc = N := by simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
    have xR (z : ZFSet.{u}) : R1 (ZV V) x z ↔ R' s z := by
      refine iff_of_eq (congrArg (R (ZV V)) (congrArg (fun w => (Fin.snoc w z : Fin (k+1) → ZFSet.{u})) (funext fun i => ?_)))
      simp only [x, Fin.snoc_castSucc]
    have all_iff {T : ZFSet.{u} → ZFSet.{u} → Prop} : (ZV V).Al N T ↔ ∀ a < place d, T a.toZFSet (nm a) := by
      rw [Str.al_iff]
      exact ⟨fun h a ha => h _ _ ((inN _ _).mpr ⟨a, ha, rfl, rfl⟩), fun h x y k => by obtain ⟨a, ha, rfl, rfl⟩ := (inN x y).mp k; exact h a ha⟩
    have key : Q (ZV V) x ↔ (∃ a < place d, y = nm a ∧ R' s y ∧ ∀ a' < a, ¬ R' s (nm a')) ∨ (∀ a < place d, ¬ R' s (nm a)) ∧ y = ∅ := by
      change ((ZV V).So (x (Fin.last k).castSucc) (fun a y => y = x (Fin.last _) ∧ R1 (ZV V) x y ∧
        (ZV V).Al (x (Fin.last k).castSucc) fun a' y' => (ZV V).E a' a → ¬ R1 (ZV V) x y') ∨
        (ZV V).Al (x (Fin.last k).castSucc) (fun _ y' => ¬ R1 (ZV V) x y') ∧ ∀ z, (ZV V).E z (x (Fin.last _)) → False) ↔ _
      rw [xN, xl]
      refine or_congr ?_ (and_congr ?_ ?_)
      · rw [Str.so_iff]
        constructor
        · rintro ⟨a, y', h, rfl, h1, h2⟩
          obtain ⟨a, ha, rfl, e⟩ := (inN _ _).mp h
          exact ⟨a, ha, e, (xR _).mp h1, fun a' l h => all_iff.mp h2 a' (l.trans ha) (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) ((xR _).mpr h)⟩
        · rintro ⟨a, ha, e, h1, h2⟩
          exact ⟨a.toZFSet, y, (inN _ _).mpr ⟨a, ha, rfl, e⟩, rfl, (xR _).mpr h1,
            all_iff.mpr fun a' _ l h => h2 a' (Ordinal.toZFSet_mem_toZFSet_iff.mp l) ((xR _).mp h)⟩
      · exact all_iff.trans (forall_congr' fun a => imp_congr_right fun _ => not_congr (xR _))
      · exact ⟨fun h => (ZFSet.eq_empty _).mpr fun z hz => h z hz, fun h z hz => (ZFSet.eq_empty _).mp h z hz⟩
    refine key.trans ⟨fun h => ?_, fun h => h ▸ kG s⟩
    rcases h with ⟨a, ha, rfl, h1, h2⟩ | ⟨h1, rfl⟩ <;> rcases kG s with ⟨a', ha', e', h1', h2'⟩ | ⟨h1', e'⟩
    · rw [e'] at h1' ⊢
      rcases lt_trichotomy a a' with l | l | l
      · exact absurd h1 (h2' a l)
      · rw [l]
      · exact absurd h1' (h2 a' l)
    · exact absurd h1 (h1' a ha)
    · exact absurd (e' ▸ h1') (h1 a' ha')
    · exact e'.symm
  · obtain ⟨a, ha, e⟩ := (g.lev hV).mp (lev_mono (place_lt.mpr had).le hy)
    rcases kG s with ⟨a', _, _, h1, _⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (show R' s (nm a) by rw [show nm a = y from e]; exact h) (h1 a ha)

end LogicUnity.CrossRepo.MainCoitPart
