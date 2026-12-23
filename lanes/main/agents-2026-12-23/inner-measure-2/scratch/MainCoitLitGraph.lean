import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitBin

/-!
# The function from names to sets is an element of the levels

`nam_graph`: for an ample E and D < E, the function that sends each name below D to its set is an element of L_E[N], as a set of
ordered pairs. It is built by recursion on the level of the names, inside L_E[N].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Rec
variable {V S : Set ZFSet.{u}} (JJ : ZFSet.{u} → ZFSet.{u} → Prop)

/-- x is the set of the values of f at the J-predecessors of a, for quantifiers over S. -/
def Loc (S : Set ZFSet.{u}) (f a x : ZFSet.{u}) : Prop :=
  (∀ u : S, u.1 ∈ x → ∃ c : S, JJ a c ∧ ZFSet.pair c u ∈ f) ∧ ∀ c : S, JJ a c → ∃ u : S, u.1 ∈ x ∧ ZFSet.pair c u ∈ f

/-- f is a part of the recursion. -/
def Att (S : Set ZFSet.{u}) (f : ZFSet.{u}) : Prop := ∀ a x : S, ZFSet.pair a x ∈ f → Loc JJ S f a x

variable {JJ} {n : ℕ}

theorem dl_loc (t : Trans' S) (hJ : Dl V S 2 fun v => JJ (v 0).1 (v 1).1) (f a x : Fin n) :
    Dl V S n fun v => Loc JJ S (v f).1 (v a).1 (v x).1 := by
  refine Df.and ?_ ?_
  · refine Df.all (Q := fun (v : Fin n → S) (u : S) => u.1 ∈ (v x).1 → ∃ c : S, JJ (v a).1 c ∧ ZFSet.pair c u ∈ (v f).1) ?_
    refine Df.imp (Dl.mem (Fin.last n) x.castSucc) ?_
    refine Df.ex (Q := fun (v : Fin (n+1) → S) (c : S) => JJ (v a.castSucc).1 c ∧ ZFSet.pair c (v (Fin.last n)).1 ∈ (v f.castSucc).1) ?_
    exact Df.and (hJ.rename ![a.castSucc.castSucc, Fin.last (n+1)]) (Dl.at t f.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)
  · refine Df.all (Q := fun (v : Fin n → S) (c : S) => JJ (v a).1 c → ∃ u : S, u.1 ∈ (v x).1 ∧ ZFSet.pair c u ∈ (v f).1) ?_
    refine Df.imp (hJ.rename ![a.castSucc, Fin.last n]) ?_
    refine Df.ex (Q := fun (v : Fin (n+1) → S) (u : S) => u.1 ∈ (v x.castSucc).1 ∧ ZFSet.pair (v (Fin.last n)).1 u ∈ (v f.castSucc).1) ?_
    exact Df.and (Dl.mem (Fin.last (n+1)) x.castSucc.castSucc) (Dl.at t f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))

theorem dl_att (t : Trans' S) (hJ : Dl V S 2 fun v => JJ (v 0).1 (v 1).1) (f : Fin n) : Dl V S n fun v => Att JJ S (v f).1 := by
  refine Df.all (Q := fun (v : Fin n → S) (a : S) => ∀ x : S, ZFSet.pair a x ∈ (v f).1 → Loc JJ S (v f).1 a x) ?_
  refine Df.all (Q := fun (v : Fin (n+1) → S) (x : S) => ZFSet.pair (v (Fin.last n)).1 x ∈ (v f.castSucc).1 →
    Loc JJ S (v f.castSucc).1 (v (Fin.last n)).1 x) ?_
  exact Df.imp (Dl.at t f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (dl_loc t hJ f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))

end Rec

/-- Pairs in a limit level. -/
theorem pair_lim {V : Set ZFSet.{u}} {a : Ordinal.{u}} (lim : Order.IsSuccLimit a) {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) :
    ZFSet.pair x y ∈ Lev V a := by
  have := ztup_mem (V := V) lim (w := ![x, y]) (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  rwa [ztup_two] at this

section Names
variable {N : Set (Set Ordinal.{u})} {d D eo : Ordinal.{u}}

variable (N D eo) in
/-- The set with the name c is put into the set with the name a. -/
def JN (a c : ZFSet.{u}) : Prop := ∃ a' c' : Ordinal.{u}, a = a'.toZFSet ∧ c = c'.toZFSet ∧ a' < D ∧ c' < D ∧ pi1 c' < pi1 a' ∧
  In1 (Tru N D eo) a' c'

theorem dl_jn (hd : LimC d) (hDd : D < d) (G : Ready N d D eo) {b : Ordinal.{u}} (hb : d + 2 ≤ b) :
    Dl (cls N) (Lev (cls N) b) 2 fun v => JN N D eo (v 0).1 (v 1).1 := by
  have U : Uni LimC.{u} 4 fun N d v => (v 0 < v 2 ∧ v 1 < v 2 ∧ pi1 (v 1) < pi1 (v 0)) ∧
      TR N d (v 2) (v 3) (pi1 (v 0)) (pi1 (pi2 (v 0))) (pr (pi2 (pi2 (v 0))) (v 1)) := by
    refine Ut.and ?_ ?_
    · ufn hd'
    · refine (Ut.sub (R := fun (ξ : Fam LimC) v => TR ξ.1.1 ξ.1.2 (v 0) (v 1) (v 2) (v 3) (v 4)) uni_tr
        (F := ![fun _ v => (v 2).1, fun _ v => (v 3).1, fun _ v => pi1 (v 0).1, fun _ v => pi1 (pi2 (v 0).1),
          fun _ v => pr (pi2 (pi2 (v 0).1)) (v 1).1]) fun i => ?_).congr fun ξ v => Iff.rfl
      match i with
      | 0 => exact .proj 2 fun _ _ => rfl
      | 1 => exact .proj 3 fun _ _ => rfl
      | 2 => exact .pi1 (lims hd') (.proj 0 fun _ _ => rfl)
      | 3 => exact .pi1 (lims hd') (.pi2 (lims hd') (.proj 0 fun _ _ => rfl))
      | 4 => exact .pr hd' (.pi2 (lims hd') (.pi2 (lims hd') (.proj 0 fun _ _ => rfl))) (.proj 1 fun _ _ => rfl)
  have U' := Df.fixN (n := 2) (k := 2) (U.dt ⟨(N, d), hd⟩) ![⟨D, hDd⟩, ⟨eo, G.1.2.trans hDd⟩]
  refine (dt_dl hd.1 hb U').congr fun v => ?_
  constructor
  · rintro ⟨a, c, e1, e2, ha, hc, l, k⟩
    refine ⟨![⟨a, ha.trans hDd⟩, ⟨c, hc.trans hDd⟩], Fin.forall_fin_two.mpr ⟨e1, e2⟩, ⟨ha, hc, l⟩, ?_⟩
    exact (G.tr (pi1_bd ha) (pi1_bd (pi2_bd ha))).mpr k
  · rintro ⟨v', e, ⟨ha, hc, l⟩, k⟩
    exact ⟨_, _, e 0, e 1, ha, hc, l, (G.tr (pi1_bd ha) (pi1_bd (pi2_bd ha))).mp k⟩

theorem jn_ord {a c : Ordinal.{u}} : JN N D eo a.toZFSet c.toZFSet ↔ a < D ∧ c < D ∧ pi1 c < pi1 a ∧ In1 (Tru N D eo) a c := by
  constructor
  · rintro ⟨a', c', e1, e2, k⟩
    rwa [Ordinal.toZFSet_injective e1, Ordinal.toZFSet_injective e2]
  · exact fun k => ⟨a, c, rfl, rfl, k⟩

/-- Uniqueness of the recursion. -/
theorem att_unique {b : Ordinal.{u}} (hDb : D ≤ b) {f : ZFSet.{u}}
    (hf : Att (JN N D eo) (Lev (cls N) b) f) : ∀ (a : Ordinal.{u}) (x : ZFSet.{u}), a < D → x ∈ Lev (cls N) b →
      Loc (JN N D eo) (Lev (cls N) b) f a.toZFSet x → x = nam N D eo a := by
  have t := lev_transitive (V := cls N) b
  have o {c : Ordinal.{u}} (hc : c < D) : c.toZFSet ∈ Lev (cls N) b := (ord_mem _ _).mpr (hc.trans_le hDb)
  intro a
  induction h : pi1 a using WellFoundedLT.induction generalizing a with
  | ind l ih =>
    subst h
    intro x ha hx ⟨h1, h2⟩
    ext u
    rw [mem_nam]
    constructor
    · intro hu
      have hu' := t _ hx _ hu
      obtain ⟨⟨_, hc⟩, ⟨a', c, e1, rfl, k1, k2, k3, k4⟩, p⟩ := h1 ⟨u, hu'⟩ hu
      obtain rfl := Ordinal.toZFSet_injective e1
      exact ⟨c, k2, k3, k4, (ih _ k3 c rfl u k2 hu' (hf ⟨_, hc⟩ ⟨u, hu'⟩ p)).symm⟩
    · rintro ⟨c, k2, k3, k4, rfl⟩
      obtain ⟨⟨u, hu⟩, m, p⟩ := h2 ⟨_, o k2⟩ (jn_ord.mpr ⟨ha, k2, k3, k4⟩)
      rw [← ih _ k3 c rfl u k2 hu (hf ⟨_, o k2⟩ ⟨u, hu⟩ p)]
      exact m

/-- The graph up to level b, over any large enough limit. -/
theorem att_graph {b e : Ordinal.{u}} (hDb : D ≤ b) (into : ∀ a < D, nam N D eo a ∈ Lev (cls N) b) {f : ZFSet.{u}}
    (hf : ∀ z, z ∈ f ↔ ∃ a < D, pi1 a < e ∧ z = ZFSet.pair a.toZFSet (nam N D eo a)) (a : Ordinal.{u}) (ha : a < D) (hae : pi1 a ≤ e) :
    Loc (JN N D eo) (Lev (cls N) b) f a.toZFSet (nam N D eo a) := by
  have o {c : Ordinal.{u}} (hc : c < D) : c.toZFSet ∈ Lev (cls N) b := (ord_mem _ _).mpr (hc.trans_le hDb)
  constructor
  · rintro ⟨u, hu⟩ k
    obtain ⟨c, k2, k3, k4, rfl⟩ := mem_nam.mp k
    exact ⟨⟨_, o k2⟩, jn_ord.mpr ⟨ha, k2, k3, k4⟩, (hf _).mpr ⟨c, k2, k3.trans_le hae, rfl⟩⟩
  · rintro ⟨_, hc⟩ ⟨a', c, e1, rfl, k1, k2, k3, k4⟩
    obtain rfl := Ordinal.toZFSet_injective e1
    exact ⟨⟨_, into c k2⟩, mem_nam.mpr ⟨c, k2, k3, k4, rfl⟩, (hf _).mpr ⟨c, k2, k3.trans_le hae, rfl⟩⟩

/-- **The function from names to sets is an element of L_E[N].** -/
theorem nam_graph {E : Ordinal.{u}} (hE : Ample E) (hd : LimC d) (hdE : d < E) (hDd : D < d) (G : Ready N d D eo) :
    ∃ g ∈ Lev (cls N) E, ∀ z, z ∈ g ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D eo a) := by
  obtain ⟨s, R⟩ := hE d hdE
  have d1 : (1 : Ordinal.{u}) ≤ d := by simpa using (hd.1.nat hd.1.zero 1).le
  have dd : D ≤ d * d := hDd.le.trans (by simpa using mul_le_mul' (le_refl d) d1)
  have main : ∀ b, b ≤ D → ∃ g ∈ Lev (cls N) (Order.succ (s b)), ∀ z, z ∈ g ↔
      ∃ a < D, pi1 a < b ∧ z = ZFSet.pair a.toZFSet (nam N D eo a) := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      have hbd := hb.trans dd
      have lC := (R.lim b hbd).1
      have lim := Closed.limit lC
      have ds := R.lo b hbd
      have Ds := hDd.trans ds
      have t := lev_transitive (V := cls N) (s b)
      have hJ := dl_jn hd hDd G (N := N) (b := s b) (by exact_mod_cast (lC.nat ds 2).le)
      have into (a) (ha : a < D) : nam N D eo a ∈ Lev (cls N) (s b) := lev_mono Ds.le (G.into ha)
      have o {c : Ordinal.{u}} (hc : c < D) : c.toZFSet ∈ Lev (cls N) (s b) := (ord_mem _ _).mpr (hc.trans Ds)
      have hB : Dl (cls N) (Lev (cls N) (s b)) 1 fun v => ∃ a, (v 0).1 = a.toZFSet ∧ a < D ∧ pi1 a < b := by
        have : Dt N d 1 fun v => (v 0).1 < D ∧ pi1 (v 0).1 < b :=
          (Dt.lt (.proj 0 fun _ => rfl) (.const hDd)).and (Dt.lt (.pi1 hd.1 (.proj 0 fun _ => rfl)) (.const (hb.trans_lt hDd)))
        refine (dt_dl hd.1 (by exact_mod_cast (lC.nat ds 2).le) this).congr fun v => ?_
        constructor
        · rintro ⟨a, e, h1, h2⟩
          exact ⟨fun _ => ⟨a, h1.trans hDd⟩, fun i => by rw [Subsingleton.elim i 0]; exact e, h1, h2⟩
        · rintro ⟨a, e, h1, h2⟩
          exact ⟨_, e 0, h1, h2⟩
      have Q : Dl (cls N) (Lev (cls N) (s b)) 1 fun v => ∃ a x f : Lev (cls N) (s b), (v 0).1 = ZFSet.pair a.1 x.1 ∧
          (∃ a', a.1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (s b)) f.1 ∧
            Loc (JN N D eo) (Lev (cls N) (s b)) f.1 a.1 x.1 := by
        have := Df.exN (n := 1) (k := 3) (R := fun v : Fin 4 → Lev (cls N) (s b) => (v 0).1 = ZFSet.pair (v 1).1 (v 2).1 ∧
          (∃ a', (v 1).1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (s b)) (v 3).1 ∧
            Loc (JN N D eo) (Lev (cls N) (s b)) (v 3).1 (v 1).1 (v 2).1)
          ((Dl.pair t 0 1 2).and ((hB.rename fun _ => 1).and ((dl_att t hJ 3).and (dl_loc t hJ 3 1 2))))
        refine this.congr fun v => ⟨fun ⟨a, x, f, k⟩ => ⟨![a, x, f], k⟩, fun ⟨y, k⟩ => ⟨y 0, y 1, y 2, k⟩⟩
      obtain ⟨g, hg, k⟩ := Dl.cut (Q := fun z => ∃ a x f : Lev (cls N) (s b), z = ZFSet.pair a.1 x.1 ∧
          (∃ a', a.1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (s b)) f.1 ∧
            Loc (JN N D eo) (Lev (cls N) (s b)) f.1 a.1 x.1) Q
      refine ⟨g, hg, fun z => (k z).trans ?_⟩
      constructor
      · rintro ⟨-, ⟨_, _⟩, ⟨x, hx⟩, ⟨f, hf⟩, rfl, ⟨a, rfl, h1, h2⟩, h3, h4⟩
        exact ⟨a, h1, h2, congrArg (ZFSet.pair a.toZFSet) (att_unique Ds.le h3 a x h1 hx h4)⟩
      · rintro ⟨a, h1, h2, rfl⟩
        obtain ⟨f, hf, kf⟩ := ih _ h2 (h2.le.trans hb)
        have hf := lev_mono (Order.succ_le_of_lt (R.mono _ _ h2 hbd)) hf
        refine ⟨pair_lim lim (o h1) (into a h1), ⟨_, o h1⟩, ⟨_, into a h1⟩, ⟨f, hf⟩, rfl, ⟨a, rfl, h1, h2⟩, ?_,
          att_graph Ds.le into kf a h1 le_rfl⟩
        rintro ⟨a1, _⟩ ⟨x1, _⟩ p
        obtain ⟨a2, h5, h6, e⟩ := (kf _).mp p
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
        exact att_graph Ds.le into kf a2 h5 h6.le
  obtain ⟨g, hg, k⟩ := main D le_rfl
  refine ⟨g, lev_mono (Order.succ_le_of_lt (R.hi _ dd)) hg, fun z => (k z).trans ?_⟩
  exact ⟨fun ⟨a, h1, _, e⟩ => ⟨a, h1, e⟩, fun ⟨a, h1, e⟩ => ⟨a, h1, pi1_bd h1, e⟩⟩

end Names
end LogicUnity.CrossRepo.MainCoitPart
