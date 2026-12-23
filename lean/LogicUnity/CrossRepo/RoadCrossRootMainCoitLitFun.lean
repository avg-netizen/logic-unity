import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitGraph

/-!
# Functions κⁿ → L_δ[V] that are elements of L_δ[V]

`SFun V c f`: the graph of f, as a set of ordered pairs, is an element of L_δ[V]. `sfun_of_num`: a function to ordinals with a number
below δ gives such a function through the names. `num_of_sfun`: each such function comes from a function to names.
`sfun_rel`: for two such functions f, g the relation f(s) ∈ g(s) is an element of L_δ[V], and also f(s) = g(s) and f(s) ∈ V.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ}

variable (V) in
/-- **The function f is an element of L_δ[V]**, for δ the type of A and κ the place of c. -/
def SFun (f : (Fin n → Iio c) → ZFSet.{u}) : Prop :=
  ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ s, z = ZFSet.pair (otup (pl c s)) (f s)

variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A))

include hE in
/-- An element of level δ is in the level at a closed ordinal below δ, above any given one. -/
theorem lev_below {k : ℕ} (y : Fin k → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) (a : A) :
    ∃ b < typeLT A, Closed b ∧ place a < b ∧ ∀ i, y i ∈ Lev V b := by
  have LE := (hE.closed (pos_type a)).limit
  induction k with
  | zero =>
    obtain ⟨b, h1, h2, h3⟩ := hE.lt_closed (typein_lt_type (α := A) (· < ·) a)
    exact ⟨b, h2, h3, h1, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨b, h1, -, h3, h4⟩ := ih (fun i => y i.castSucc) fun i => hy _
    have := hy (Fin.last k)
    rw [Rel.lev_limit LE] at this
    simp only [mem_iUnion, mem_Iio, exists_prop] at this
    obtain ⟨b', hb', h5⟩ := this
    obtain ⟨d, h6, h7, h8⟩ := hE.lt_closed (max_lt h1 hb')
    refine ⟨d, h7, h8, h3.trans ((le_max_left _ _).trans_lt h6), Fin.forall_fin_succ'.mpr ⟨fun i => ?_, ?_⟩⟩
    · exact lev_mono ((le_max_left _ _).trans h6.le) (h4 i)
    · exact lev_mono ((le_max_right _ _).trans h6.le) h5

theorem SFun.into {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) (s : Fin n → Iio c) : f s ∈ Lev V (typeLT A) := by
  obtain ⟨y, hy, k⟩ := h
  have t := lev_transitive (V := V) (typeLT A)
  exact right_mem t (t _ hy _ ((k _).mpr ⟨s, rfl⟩))

theorem place_lev {b : Ordinal.{u}} (hb : place c < b) (x : Iio c) : (place x.1).toZFSet ∈ Lev V b :=
  (ord_mem _ _).mpr ((place_lt.mpr x.2).trans hb)

variable {N : Set (Set Ordinal.{u})} {D eo : Ordinal.{u}}

include hV hE in
/-- **From names to sets.** -/
theorem sfun_of_num {G : ZFSet.{u}} (hG : G ∈ Lev V (typeLT A)) (kG : ∀ z, z ∈ G ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D eo a)) {g : (Fin n → Iio c) → A}
    (hg : NumF c (low (place c) V) g) :
    ∃ f : (Fin n → Iio c) → ZFSet.{u}, SFun V f ∧ ∀ s, place (g s) < D → f s = nam N D eo (place (g s)) := by
  classical
  let f : (Fin n → Iio c) → ZFSet.{u} := fun s => if place (g s) < D then nam N D eo (place (g s)) else ∅
  refine ⟨f, ?_, fun s h => if_pos h⟩
  obtain ⟨y, hy, ky⟩ := (numF_lev hV hE g).mp hg
  obtain ⟨b, hb, cb, hcb, m⟩ := lev_below (V := V) hE ![G, y] (Fin.forall_fin_two.mpr ⟨hG, hy⟩) c
  have mG : G ∈ Lev V b := m 0
  have my : y ∈ Lev V b := m 1
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  let P (z : ZFSet.{u}) : Prop := ∃ (v : Fin n → Lev V b) (x : Fin 4 → Lev V b), z = ZFSet.pair (x 0).1 (x 1).1 ∧
    (x 0).1 = ztup (fun i => (v i).1) ∧ (x 3).1 = ztup (Fin.snoc (fun i => (v i).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧ (x 3).1 ∈ y ∧
      (ZFSet.pair (x 2).1 (x 1).1 ∈ G ∨ (∀ w : Lev V b, ZFSet.pair (x 2).1 w.1 ∉ G) ∧ (x 1).1 = ∅)
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin 4 → Lev V b, (w (Fin.castAdd n 0)).1 = ZFSet.pair (x 0).1 (x 1).1 ∧
      (x 0).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧ (x 3).1 = ztup (Fin.snoc (fun i => (w (Fin.natAdd 1 i)).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧
      (x 3).1 ∈ y ∧ (ZFSet.pair (x 2).1 (x 1).1 ∈ G ∨ (∀ w : Lev V b, ZFSet.pair (x 2).1 w.1 ∉ G) ∧ (x 1).1 = ∅)) ?_).congr
        fun v => ?_
    · refine (Df.exN (n := 1+n) (k := 4) (R := fun w => (w (Fin.castAdd 4 (Fin.castAdd n 0))).1 = ZFSet.pair (w (Fin.natAdd (1+n) 0)).1 (w (Fin.natAdd (1+n) 1)).1 ∧
        (w (Fin.natAdd (1+n) 0)).1 = ztup (fun i => (w (Fin.castAdd 4 (Fin.natAdd 1 i))).1) ∧
        (w (Fin.natAdd (1+n) 3)).1 = ztup (Fin.snoc (fun i => (w (Fin.castAdd 4 (Fin.natAdd 1 i))).1) (w (Fin.natAdd (1+n) 2)).1 : Fin (n+1) → ZFSet.{u}) ∧
        (w (Fin.natAdd (1+n) 3)).1 ∈ y ∧ (ZFSet.pair (w (Fin.natAdd (1+n) 2)).1 (w (Fin.natAdd (1+n) 1)).1 ∈ G ∨
          (∀ x : Lev V b, ZFSet.pair (w (Fin.natAdd (1+n) 2)).1 x.1 ∉ G) ∧ (w (Fin.natAdd (1+n) 1)).1 = ∅)) ?_).congr fun v => ?_
      · refine (Dl.pair t _ _ _).and ((Dl.tup lim _ _).and (Df.and ?_ ((Dl.memc my _).and (Df.or ?_ (Df.and ?_ (Dl.eqc ?_ _))))))
        · refine (Dl.tup lim (n := n+1) (Fin.natAdd (1+n) 3) (Fin.snoc (fun i => Fin.castAdd 4 (Fin.natAdd 1 i)) (Fin.natAdd (1+n) 2))).congr
            fun v => iff_of_eq (congrArg _ (congrArg ztup ?_))
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        · exact (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc (Fin.natAdd (1+n) 2)) (Fin.castSucc (Fin.natAdd (1+n) 1))) (⟨G, mG⟩ : Lev V b)).congr
            fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]
        · refine Df.all (Q := fun (v : Fin (1+n+4) → Lev V b) (x : Lev V b) => ZFSet.pair (v (Fin.natAdd (1+n) 2)).1 x.1 ∉ G) (Df.not ?_)
          exact (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc (Fin.castSucc (Fin.natAdd (1+n) 2))) (Fin.castSucc (Fin.last _))) (⟨G, mG⟩ : Lev V b)).congr
            fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Iff.rfl
        · have := (ord_mem (V := V) b 0).mpr cb.zero
          rwa [Ordinal.toZFSet_zero] at this
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  have sn (s : Fin n → Iio c) (a : Ordinal.{u}) : otup (Fin.snoc (pl c s) a : Fin (n+1) → Ordinal.{u}) =
      ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a.toZFSet : Fin (n+1) → ZFSet.{u}) := by
    refine congrArg ztup (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl]
  constructor
  · rintro ⟨-, v, x, e, e0, e3, hx, h⟩
    obtain ⟨s, es⟩ := (ky _).mp hx
    rw [e3, sn] at es
    have es := ztup_inj es
    have ev : (fun i => (v i).1) = fun i => (place (s i).1).toZFSet := by
      funext i; have := congrFun es i.castSucc; simpa using this
    have ea : (x 2).1 = (place (g s)).toZFSet := by have := congrFun es (Fin.last n); simpa using this
    refine ⟨s, ?_⟩
    rw [e, e0, ev]
    refine congrArg (ZFSet.pair _) ?_
    rw [ea] at h
    by_cases l : place (g s) < D
    · rw [show f s = _ from if_pos l]
      rcases h with h | ⟨h, -⟩
      · obtain ⟨a, ha, e⟩ := (kG _).mp h
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
        rw [e2, Ordinal.toZFSet_injective e1]
      · have p := (kG _).mpr ⟨_, l, rfl⟩
        exact absurd p (h ⟨_, right_mem t (t _ mG _ p)⟩)
    · rw [show f s = _ from if_neg l]
      rcases h with h | ⟨-, h⟩
      · obtain ⟨a, ha, e⟩ := (kG _).mp h
        exact absurd (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp e).1 ▸ ha) l
      · exact h
  · rintro ⟨s, rfl⟩
    have h1 : otup (Fin.snoc (pl c s) (place (g s)) : Fin (n+1) → Ordinal.{u}) ∈ y := (ky _).mpr ⟨s, rfl⟩
    have h2 := t _ my _ h1
    have gb : place (g s) < b := by have := otup_lt h2 (Fin.last n); simpa using this
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V b := by
      have := (ord_mem (V := V) b 0).mpr cb.zero
      rwa [Ordinal.toZFSet_zero] at this
    have fb : f s ∈ Lev V b := by
      by_cases l : place (g s) < D
      · rw [show f s = _ from if_pos l]
        exact right_mem t (t _ mG _ ((kG _).mpr ⟨_, l, rfl⟩))
      · rw [show f s = _ from if_neg l]; exact h0
    have h3 : otup (pl c s) ∈ Lev V b := ztup_mem lim fun i => place_lev hcb _
    refine ⟨pair_lim lim h3 fb, fun i => ⟨_, place_lev hcb (s i)⟩, ![⟨_, h3⟩, ⟨_, fb⟩, ⟨_, (ord_mem _ _).mpr gb⟩, ⟨_, h2⟩], rfl, rfl, sn _ _, h1, ?_⟩
    by_cases l : place (g s) < D
    · exact .inl ((kG _).mpr ⟨_, l, by rw [← show f s = _ from if_pos l]; rfl⟩)
    · refine .inr ⟨fun w hw => l ?_, if_neg l⟩
      obtain ⟨a, ha, e⟩ := (kG _).mp hw
      exact Ordinal.toZFSet_injective (ZFSet.pair_inj.mp e).1 ▸ ha

include hV hE in
/-- **From sets to names.** -/
theorem num_of_sfun {G : ZFSet.{u}} (hG : G ∈ Lev V (typeLT A)) (kG : ∀ z, z ∈ G ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D eo a))
    (hD : D < typeLT A) {f : (Fin n → Iio c) → ZFSet.{u}} (hf : SFun V f) :
    ∃ g : (Fin n → Iio c) → A, NumF c (low (place c) V) g ∧ ∀ s, (∃ a < D, nam N D eo a = f s) →
      place (g s) < D ∧ nam N D eo (place (g s)) = f s := by
  classical
  obtain ⟨y, hy, ky⟩ := hf
  have ex (s : Fin n → Iio c) : ∃ x : A, ((∃ a < D, nam N D eo a = f s) → (place x < D ∧ nam N D eo (place x) = f s) ∧
      ∀ a < place x, nam N D eo a ≠ f s) ∧ ((¬ ∃ a < D, nam N D eo a = f s) → place x = 0) := by
    by_cases h : ∃ a < D, nam N D eo a = f s
    · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {a | a < D ∧ nam N D eo a = f s} h
      obtain ⟨x, rfl⟩ := place_onto (h1.trans hD)
      exact ⟨x, fun _ => ⟨⟨h1, h2⟩, fun a ha e => h3 a ⟨ha.trans h1, e⟩ ha⟩, fun k => absurd h k⟩
    · obtain ⟨x, hx⟩ := place_onto (A := A) (pos_type c)
      exact ⟨x, fun k => absurd k h, fun _ => hx⟩
  choose g hg hg' using ex
  refine ⟨g, (numF_lev hV hE g).mpr ?_, fun s h => (hg s h).1⟩
  obtain ⟨b, hb, cb, hcb, m⟩ := lev_below (V := V) hE ![G, y] (Fin.forall_fin_two.mpr ⟨hG, hy⟩) c
  have mG : G ∈ Lev V b := m 0
  have my : y ∈ Lev V b := m 1
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  let P (z : ZFSet.{u}) : Prop := ∃ (v : Fin n → Lev V b) (x : Fin 3 → Lev V b),
    z = ztup (Fin.snoc (fun i => (v i).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧ (x 0).1 = ztup (fun i => (v i).1) ∧
      ZFSet.pair (x 0).1 (x 1).1 ∈ y ∧ ((ZFSet.pair (x 2).1 (x 1).1 ∈ G ∧ ∀ w : Lev V b, w.1 ∈ (x 2).1 → ZFSet.pair w.1 (x 1).1 ∉ G) ∨
        (∀ w : Lev V b, ZFSet.pair w.1 (x 1).1 ∉ G) ∧ (x 2).1 = ∅)
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin 3 → Lev V b,
      (w (Fin.castAdd n 0)).1 = ztup (Fin.snoc (fun i => (w (Fin.natAdd 1 i)).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧
      (x 0).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧
      ZFSet.pair (x 0).1 (x 1).1 ∈ y ∧ ((ZFSet.pair (x 2).1 (x 1).1 ∈ G ∧ ∀ w : Lev V b, w.1 ∈ (x 2).1 → ZFSet.pair w.1 (x 1).1 ∉ G) ∨
        (∀ w : Lev V b, ZFSet.pair w.1 (x 1).1 ∉ G) ∧ (x 2).1 = ∅)) ?_).congr fun v => ?_
    · refine (Df.exN (n := 1+n) (k := 3) (R := fun w =>
        (w (Fin.castAdd 3 (Fin.castAdd n 0))).1 = ztup (Fin.snoc (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) (w (Fin.natAdd (1+n) 2)).1 : Fin (n+1) → ZFSet.{u}) ∧
        (w (Fin.natAdd (1+n) 0)).1 = ztup (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) ∧
        ZFSet.pair (w (Fin.natAdd (1+n) 0)).1 (w (Fin.natAdd (1+n) 1)).1 ∈ y ∧
        ((ZFSet.pair (w (Fin.natAdd (1+n) 2)).1 (w (Fin.natAdd (1+n) 1)).1 ∈ G ∧
          ∀ x : Lev V b, x.1 ∈ (w (Fin.natAdd (1+n) 2)).1 → ZFSet.pair x.1 (w (Fin.natAdd (1+n) 1)).1 ∉ G) ∨
          (∀ x : Lev V b, ZFSet.pair x.1 (w (Fin.natAdd (1+n) 1)).1 ∉ G) ∧ (w (Fin.natAdd (1+n) 2)).1 = ∅)) ?_).congr fun v => ?_
      · have atc {k : ℕ} {q : ZFSet.{u}} (hq : q ∈ Lev V b) (i j : Fin k) :
            Dl V (Lev V b) k fun v => ZFSet.pair (v i).1 (v j).1 ∈ q :=
          (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc i) (Fin.castSucc j)) (⟨q, hq⟩ : Lev V b)).congr
            fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have no : Dl V (Lev V b) (1+n+3+1) fun w => ZFSet.pair (w (Fin.last _)).1 (w (Fin.castSucc (Fin.natAdd (1+n) 1))).1 ∉ G :=
          Df.not (atc mG _ _)
        refine Df.and ?_ ((Dl.tup lim _ _).and ((atc my _ _).and (Df.or (Df.and (atc mG _ _) ?_) (Df.and ?_ (Dl.eqc ?_ _)))))
        · refine (Dl.tup lim (n := n+1) (Fin.castAdd 3 (Fin.castAdd n 0)) (Fin.snoc (fun i => Fin.castAdd 3 (Fin.natAdd 1 i)) (Fin.natAdd (1+n) 2))).congr
            fun v => iff_of_eq (congrArg _ (congrArg ztup ?_))
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        · exact Df.all (Q := fun (v : Fin (1+n+3) → Lev V b) (x : Lev V b) => x.1 ∈ (v (Fin.natAdd (1+n) 2)).1 →
            ZFSet.pair x.1 (v (Fin.natAdd (1+n) 1)).1 ∉ G) (Df.imp (Dl.mem (Fin.last _) (Fin.castSucc (Fin.natAdd (1+n) 2))) no)
        · exact Df.all (Q := fun (v : Fin (1+n+3) → Lev V b) (x : Lev V b) => ZFSet.pair x.1 (v (Fin.natAdd (1+n) 1)).1 ∉ G) no
        · have := (ord_mem (V := V) b 0).mpr cb.zero
          rwa [Ordinal.toZFSet_zero] at this
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  have sn (s : Fin n → Iio c) (a : Ordinal.{u}) : otup (Fin.snoc (pl c s) a : Fin (n+1) → Ordinal.{u}) =
      ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a.toZFSet : Fin (n+1) → ZFSet.{u}) := by
    refine congrArg ztup (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl]
  have inG (a : Ordinal.{u}) (w : ZFSet.{u}) : ZFSet.pair a.toZFSet w ∈ G ↔ a < D ∧ nam N D eo a = w := by
    rw [kG]
    constructor
    · rintro ⟨a', ha, e⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rw [Ordinal.toZFSet_injective e1]; exact ⟨ha, e2.symm⟩
    · rintro ⟨ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have ob {a : Ordinal.{u}} (ha : a < D) (h : nam N D eo a ∈ Lev V b) : a.toZFSet ∈ Lev V b := by
    have h1 := t _ mG _ ((inG a _).mpr ⟨ha, rfl⟩)
    refine t {a.toZFSet} (t _ h1 _ ?_) _ (ZFSet.mem_singleton.mpr rfl)
    rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
  constructor
  · rintro ⟨-, v, x, rfl, e0, hx, h⟩
    obtain ⟨s, es⟩ := (ky _).mp hx
    obtain ⟨es, e1⟩ := ZFSet.pair_inj.mp es
    rw [e0] at es
    have ev : (fun i => (v i).1) = fun i => (place (s i).1).toZFSet := ztup_inj es
    refine ⟨s, ?_⟩
    rw [sn, ev]
    refine congrArg (fun a => ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a : Fin (n+1) → ZFSet.{u})) ?_
    rw [e1] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha, e⟩ := (kG _).mp h1
      obtain ⟨e3, e4⟩ := ZFSet.pair_inj.mp e
      rw [e3]
      obtain ⟨⟨k1, k2⟩, k3⟩ := hg s ⟨a, ha, e4.symm⟩
      refine congrArg _ (le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => k3 a l e4.symm))
      have p := (inG _ _).mpr ⟨k1, k2⟩
      exact h2 ⟨_, ob k1 (k2 ▸ e1 ▸ (x 1).2)⟩ (e3 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l) p
    · rw [h2, hg' s ?_, Ordinal.toZFSet_zero]
      rintro ⟨a, ha, e⟩
      exact h1 ⟨_, ob ha (e ▸ e1 ▸ (x 1).2)⟩ ((inG _ _).mpr ⟨ha, e⟩)
  · rintro ⟨s, rfl⟩
    have h1 := (ky _).mpr ⟨s, rfl⟩
    have h2 := t _ my _ h1
    have fb : f s ∈ Lev V b := right_mem t h2
    have h3 : otup (pl c s) ∈ Lev V b := ztup_mem lim fun i => place_lev hcb _
    have gb : (place (g s)).toZFSet ∈ Lev V b := by
      by_cases h : ∃ a < D, nam N D eo a = f s
      · obtain ⟨⟨k1, k2⟩, -⟩ := hg s h
        exact ob k1 (k2 ▸ fb)
      · rw [hg' s h]; exact (ord_mem _ _).mpr cb.zero
    rw [sn]
    refine ⟨ztup_mem lim fun i => ?_, fun i => ⟨_, place_lev hcb (s i)⟩, ![⟨_, h3⟩, ⟨_, fb⟩, ⟨_, gb⟩], rfl, rfl, h1, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact gb
      · rw [Fin.snoc_castSucc]; exact place_lev hcb _
    by_cases h : ∃ a < D, nam N D eo a = f s
    · obtain ⟨k1, k3⟩ := hg s h
      refine .inl ⟨(inG _ _).mpr k1, fun w hw hw' => ?_⟩
      obtain ⟨a, ha, e⟩ := (kG _).mp hw'
      obtain ⟨e3, e4⟩ := ZFSet.pair_inj.mp e
      have hw : w.1 ∈ (place (g s)).toZFSet := hw
      rw [e3] at hw
      exact k3 a (Ordinal.toZFSet_mem_toZFSet_iff.mp hw) e4.symm
    · refine .inr ⟨fun w hw' => ?_, ?_⟩
      · obtain ⟨a, ha, e⟩ := (kG _).mp hw'
        exact h ⟨a, ha, (ZFSet.pair_inj.mp e).2.symm⟩
      · change (place (g s)).toZFSet = ∅
        rw [hg' s h, Ordinal.toZFSet_zero]

include hV hE in
/-- A function to ordinals with a number below δ, as a function to sets. -/
theorem sfun_ord {g : (Fin n → Iio c) → A} (hg : NumF c (low (place c) V) g) : SFun V fun s => (place (g s)).toZFSet := by
  obtain ⟨y, hy, ky⟩ := (numF_lev hV hE g).mp hg
  obtain ⟨b, hb, cb, hcb, m⟩ := lev_below (V := V) hE (k := 1) (fun _ => y) (fun _ => hy) c
  have my : y ∈ Lev V b := m 0
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  let P (z : ZFSet.{u}) : Prop := ∃ (v : Fin n → Lev V b) (x : Fin 3 → Lev V b), z = ZFSet.pair (x 0).1 (x 1).1 ∧
    (x 0).1 = ztup (fun i => (v i).1) ∧ (x 2).1 = ztup (Fin.snoc (fun i => (v i).1) (x 1).1 : Fin (n+1) → ZFSet.{u}) ∧ (x 2).1 ∈ y
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin 3 → Lev V b, (w (Fin.castAdd n 0)).1 = ZFSet.pair (x 0).1 (x 1).1 ∧
      (x 0).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧ (x 2).1 = ztup (Fin.snoc (fun i => (w (Fin.natAdd 1 i)).1) (x 1).1 : Fin (n+1) → ZFSet.{u}) ∧
      (x 2).1 ∈ y) ?_).congr fun v => ?_
    · refine (Df.exN (n := 1+n) (k := 3) (R := fun w => (w (Fin.castAdd 3 (Fin.castAdd n 0))).1 = ZFSet.pair (w (Fin.natAdd (1+n) 0)).1 (w (Fin.natAdd (1+n) 1)).1 ∧
        (w (Fin.natAdd (1+n) 0)).1 = ztup (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) ∧
        (w (Fin.natAdd (1+n) 2)).1 = ztup (Fin.snoc (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) (w (Fin.natAdd (1+n) 1)).1 : Fin (n+1) → ZFSet.{u}) ∧
        (w (Fin.natAdd (1+n) 2)).1 ∈ y) ?_).congr fun v => ?_
      · refine (Dl.pair t _ _ _).and ((Dl.tup lim _ _).and (Df.and ?_ (Dl.memc my _)))
        refine (Dl.tup lim (n := n+1) (Fin.natAdd (1+n) 2) (Fin.snoc (fun i => Fin.castAdd 3 (Fin.natAdd 1 i)) (Fin.natAdd (1+n) 1))).congr
          fun v => iff_of_eq (congrArg _ (congrArg ztup ?_))
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  have sn (s : Fin n → Iio c) (a : Ordinal.{u}) : otup (Fin.snoc (pl c s) a : Fin (n+1) → Ordinal.{u}) =
      ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a.toZFSet : Fin (n+1) → ZFSet.{u}) := by
    refine congrArg ztup (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl]
  constructor
  · rintro ⟨-, v, x, e, e0, e3, hx⟩
    obtain ⟨s, es⟩ := (ky _).mp hx
    rw [e3, sn] at es
    have es := ztup_inj es
    have ev : (fun i => (v i).1) = fun i => (place (s i).1).toZFSet := by
      funext i; have := congrFun es i.castSucc; simpa using this
    have ea : (x 1).1 = (place (g s)).toZFSet := by have := congrFun es (Fin.last n); simpa using this
    exact ⟨s, by rw [e, e0, ev, ea]; rfl⟩
  · rintro ⟨s, rfl⟩
    have h1 : otup (Fin.snoc (pl c s) (place (g s)) : Fin (n+1) → Ordinal.{u}) ∈ y := (ky _).mpr ⟨s, rfl⟩
    have h2 := t _ my _ h1
    have gb : place (g s) < b := by have := otup_lt h2 (Fin.last n); simpa using this
    have h3 : otup (pl c s) ∈ Lev V b := ztup_mem lim fun i => place_lev hcb _
    have h4 := (ord_mem (V := V) _ _).mpr gb
    exact ⟨pair_lim lim h3 h4, fun i => ⟨_, place_lev hcb (s i)⟩, ![⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h2⟩], rfl, rfl, sn _ _, h1⟩

include hV hE in
/-- The ordinal values of such a function, as a function with a number below δ. -/
theorem num_ord {f : (Fin n → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ g : (Fin n → Iio c) → A, NumF c (low (place c) V) g ∧
    ∀ s, (f s).IsOrdinal → f s = (place (g s)).toZFSet := by
  classical
  obtain ⟨y, hy, ky⟩ := id hf
  have ex (s : Fin n → Iio c) : ∃ x : A, ((f s).IsOrdinal → f s = (place x).toZFSet) ∧ (¬ (f s).IsOrdinal → place x = 0) := by
    by_cases h : (f s).IsOrdinal
    · have e := h.toZFSet_rank_eq
      obtain ⟨x, hx⟩ := place_onto (rank_lt (hf.into s))
      exact ⟨x, fun _ => by rw [hx, e], fun k => absurd h k⟩
    · obtain ⟨x, hx⟩ := place_onto (A := A) (pos_type c)
      exact ⟨x, fun k => absurd k h, fun _ => hx⟩
  choose g hg hg' using ex
  refine ⟨g, (numF_lev hV hE g).mpr ?_, hg⟩
  obtain ⟨b, hb, cb, hcb, m⟩ := lev_below (V := V) hE (k := 1) (fun _ => y) (fun _ => hy) c
  have my : y ∈ Lev V b := m 0
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  have h0 : (∅ : ZFSet.{u}) ∈ Lev V b := by
    have := (ord_mem (V := V) b 0).mpr cb.zero
    rwa [Ordinal.toZFSet_zero] at this
  let P (z : ZFSet.{u}) : Prop := ∃ (v : Fin n → Lev V b) (x : Fin 3 → Lev V b),
    z = ztup (Fin.snoc (fun i => (v i).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧ (x 0).1 = ztup (fun i => (v i).1) ∧
      ZFSet.pair (x 0).1 (x 1).1 ∈ y ∧ (((x 1).1.IsOrdinal ∧ (x 2).1 = (x 1).1) ∨ ¬ (x 1).1.IsOrdinal ∧ (x 2).1 = ∅)
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin 3 → Lev V b,
      (w (Fin.castAdd n 0)).1 = ztup (Fin.snoc (fun i => (w (Fin.natAdd 1 i)).1) (x 2).1 : Fin (n+1) → ZFSet.{u}) ∧
      (x 0).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧ ZFSet.pair (x 0).1 (x 1).1 ∈ y ∧
        (((x 1).1.IsOrdinal ∧ (x 2).1 = (x 1).1) ∨ ¬ (x 1).1.IsOrdinal ∧ (x 2).1 = ∅)) ?_).congr fun v => ?_
    · refine (Df.exN (n := 1+n) (k := 3) (R := fun w =>
        (w (Fin.castAdd 3 (Fin.castAdd n 0))).1 = ztup (Fin.snoc (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) (w (Fin.natAdd (1+n) 2)).1 : Fin (n+1) → ZFSet.{u}) ∧
        (w (Fin.natAdd (1+n) 0)).1 = ztup (fun i => (w (Fin.castAdd 3 (Fin.natAdd 1 i))).1) ∧
        ZFSet.pair (w (Fin.natAdd (1+n) 0)).1 (w (Fin.natAdd (1+n) 1)).1 ∈ y ∧
        (((w (Fin.natAdd (1+n) 1)).1.IsOrdinal ∧ (w (Fin.natAdd (1+n) 2)).1 = (w (Fin.natAdd (1+n) 1)).1) ∨
          ¬ (w (Fin.natAdd (1+n) 1)).1.IsOrdinal ∧ (w (Fin.natAdd (1+n) 2)).1 = ∅)) ?_).congr fun v => ?_
      · refine Df.and ?_ ((Dl.tup lim _ _).and (Df.and ?_ (Df.or (Df.and (Dl.ord t _) (Dl.eq _ _)) (Df.and (Df.not (Dl.ord t _)) (Dl.eqc h0 _)))))
        · refine (Dl.tup lim (n := n+1) (Fin.castAdd 3 (Fin.castAdd n 0)) (Fin.snoc (fun i => Fin.castAdd 3 (Fin.natAdd 1 i)) (Fin.natAdd (1+n) 2))).congr
            fun v => iff_of_eq (congrArg _ (congrArg ztup ?_))
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        · exact (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc (Fin.natAdd (1+n) 0)) (Fin.castSucc (Fin.natAdd (1+n) 1))) (⟨y, my⟩ : Lev V b)).congr
            fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  have sn (s : Fin n → Iio c) (a : Ordinal.{u}) : otup (Fin.snoc (pl c s) a : Fin (n+1) → Ordinal.{u}) =
      ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a.toZFSet : Fin (n+1) → ZFSet.{u}) := by
    refine congrArg ztup (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl]
  constructor
  · rintro ⟨-, v, x, rfl, e0, hx, h⟩
    obtain ⟨s, es⟩ := (ky _).mp hx
    obtain ⟨es, e1⟩ := ZFSet.pair_inj.mp es
    rw [e0] at es
    have ev : (fun i => (v i).1) = fun i => (place (s i).1).toZFSet := ztup_inj es
    refine ⟨s, ?_⟩
    rw [sn, ev]
    refine congrArg (fun a => ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) a : Fin (n+1) → ZFSet.{u})) ?_
    rw [e1] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, hg s h1]
    · rw [h2, hg' s h1, Ordinal.toZFSet_zero]
  · rintro ⟨s, rfl⟩
    have h1 := (ky _).mpr ⟨s, rfl⟩
    have h2 := t _ my _ h1
    have fb : f s ∈ Lev V b := right_mem t h2
    have h3 : otup (pl c s) ∈ Lev V b := ztup_mem lim fun i => place_lev hcb _
    have gb : (place (g s)).toZFSet ∈ Lev V b := by
      by_cases h : (f s).IsOrdinal
      · rw [← hg s h]; exact fb
      · rw [hg' s h]; exact (ord_mem _ _).mpr cb.zero
    rw [sn]
    refine ⟨ztup_mem lim fun i => ?_, fun i => ⟨_, place_lev hcb (s i)⟩, ![⟨_, h3⟩, ⟨_, fb⟩, ⟨_, gb⟩], rfl, rfl, h1, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact gb
      · rw [Fin.snoc_castSucc]; exact place_lev hcb _
    by_cases h : (f s).IsOrdinal
    · exact .inl ⟨h, (hg s h).symm⟩
    · refine .inr ⟨h, ?_⟩
      change (place (g s)).toZFSet = ∅
      rw [hg' s h, Ordinal.toZFSet_zero]

include hV hE in
/-- **Relations between such functions are elements of L_δ[V].** Q is a relation that is definable over the levels. -/
theorem sfun_rel {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {Q : (Fin k → ZFSet.{u}) → Prop}
    (hQ : ∀ b, Dl V (Lev V b) k fun v => Q fun i => (v i).1) : NumR c (low (place c) V) {s | Q fun i => F i s} := by
  refine (numR_lev hV hE _).mpr ?_
  choose y hy ky using hF
  obtain ⟨b, hb, cb, hcb, my⟩ := lev_below (V := V) hE y hy c
  have lim := Closed.limit cb
  have t := lev_transitive (V := V) b
  let P (z : ZFSet.{u}) : Prop := ∃ (v : Fin n → Lev V b) (x : Fin k → Lev V b), z = ztup (fun i => (v i).1) ∧
    (∀ i, (v i).1 ∈ (place c).toZFSet) ∧ (∀ i, ZFSet.pair z (x i).1 ∈ y i) ∧ Q fun i => (x i).1
  have hP : Dl V (Lev V b) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin k → Lev V b, (w (Fin.castAdd n 0)).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧
      (∀ i, (w (Fin.natAdd 1 i)).1 ∈ (place c).toZFSet) ∧ (∀ i, ZFSet.pair (w (Fin.castAdd n 0)).1 (x i).1 ∈ y i) ∧ Q fun i => (x i).1) ?_).congr
        fun v => ?_
    · refine (Df.exN (n := 1+n) (k := k) (R := fun w => (w (Fin.castAdd k (Fin.castAdd n 0))).1 = ztup (fun i => (w (Fin.castAdd k (Fin.natAdd 1 i))).1) ∧
        (∀ i, (w (Fin.castAdd k (Fin.natAdd 1 i))).1 ∈ (place c).toZFSet) ∧
          (∀ i, ZFSet.pair (w (Fin.castAdd k (Fin.castAdd n 0))).1 (w (Fin.natAdd (1+n) i)).1 ∈ y i) ∧ Q fun i => (w (Fin.natAdd (1+n) i)).1) ?_).congr
            fun v => ?_
      · refine (Dl.tup lim _ _).and ((Df.allFin fun i => Dl.memc ((ord_mem _ _).mpr hcb) _).and ((Df.allFin fun i => ?_).and ((hQ b).rename (Fin.natAdd (1+n)))))
        exact (Df.fix (Dl.at t (Fin.last _) (Fin.castSucc (Fin.castAdd k (Fin.castAdd n 0))) (Fin.castSucc (Fin.natAdd (1+n) i)))
          (⟨y i, my i⟩ : Lev V b)).congr
          fun v => by simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
      exact Iff.rfl
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := P) hP
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨q, lev_mono (LE.succ_lt hb).le hq, fun z => (kq z).trans ?_⟩
  constructor
  · rintro ⟨-, v, x, rfl, h1, h2, h3⟩
    choose s hs using fun i => mem_kap.mp (h1 i)
    have ev : ztup (fun i => (v i).1) = otup (pl c s) := congrArg ztup (funext hs)
    refine ⟨s, ?_, ev⟩
    have : (fun i => (x i).1) = fun i => F i s := by
      funext i
      obtain ⟨s', e⟩ := (ky i _).mp (h2 i)
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rw [ev] at e1
      have : s = s' := funext fun j => Subtype.ext (place_inj (congrFun (otup_inj e1) j))
      rw [e2, this]
    change Q _
    rwa [← this]
  · rintro ⟨s, hs, rfl⟩
    have fb (i) : F i s ∈ Lev V b := right_mem t (t _ (my i) _ ((ky i _).mpr ⟨s, rfl⟩))
    exact ⟨ztup_mem lim fun i => place_lev hcb _, fun i => ⟨_, place_lev hcb (s i)⟩, fun i => ⟨_, fb i⟩, rfl,
      fun i => mem_kap.mpr ⟨s i, rfl⟩, fun i => (ky i _).mpr ⟨s, rfl⟩, hs⟩

end LogicUnity.CrossRepo.MainCoitPart
