import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirUd

/-!
# A transitive set with truth and names for D contains L_D[V]

`Tw`: what truth Tr and names n say with the sets themselves, not their names. `Tw.unique`: **there is only one pair (Tr, n)** for a closed D, the one
of `CoitLevStep`. `np_closed`: the set P with `NpX` numbers the pairs below D as `pr` does, and D is closed. `sm_level`: **if X is transitive
and `NpX`, `SmX` hold in X, then B is the set of the elements of L_D[V]**, and d = D.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Truth with sets -/

section Sem
variable (W : ZFSet.{u} → Prop) (D : Ordinal.{u}) (Rl : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop) (n : Ordinal.{u} → ZFSet.{u})

/-- The step of the recursion for truth, with the sets in place of their names. -/
def SC (b e w : Ordinal.{u}) : Prop :=
  (pi2 e = 1 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ n (pi2 (pi1 w)) ∈ n (pi2 w)) ∨
  (pi2 e = 2 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ n (pi2 w) ∈ n (pi2 (pi1 w))) ∨
  (pi2 e = 3 ∧ pi1 (pi2 (pi1 w)) < b ∧ pi1 (pi2 w) < b ∧ n (pi2 (pi1 w)) = n (pi2 w)) ∨
  (pi2 e = 4 ∧ pi1 (pi2 w) < b ∧ W (n (pi2 w))) ∨
  (pi2 e = 5 ∧ (Rl b (pi1 (pi1 e)) w → Rl b (pi2 (pi1 e)) w)) ∨
  (pi2 e = 6 ∧ ∀ a, a < D → pi1 a < b → Rl b (pi1 (pi1 e)) (pr w a)) ∨
  (pi2 e = 7 ∧ Rl b (pi1 (pi1 e)) (pi1 w)) ∨
  (pi2 e = 8 ∧ Rl b (pi1 (pi1 e)) (pr (pi1 (pi1 w)) (pi2 w)))

/-- Truth and names for D. -/
structure Tw : Prop where
  nm : ∀ a < D, ∀ y, y ∈ n a ↔ ∃ c < D, pi1 c < pi1 a ∧ In1 Rl a c ∧ n c = y
  tr : ∀ b < D, ∀ e < D, ∀ w < D, Rl b e w ↔ Lim e ∧ SC W D Rl n b e w
end Sem

section Unique
variable {N : Set (Set Ordinal.{u})} {D eo : Ordinal.{u}}

theorem clause_iff {b e w : Ordinal.{u}} (L : Lvl N D eo b) (hw : w < D) :
    Clause N D eo (Tru N D eo) b e w ↔ SC (· ∈ cls N) D (Tru N D eo) (nam N D eo) b e w := by
  have w2 := pi2_bd hw
  have w3 := pi2_bd (pi1_bd hw)
  unfold Clause SC
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ Iff.rfl)))
  · exact and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => L.mem ⟨_, w3, h1⟩ ⟨_, w2, h2⟩
  · exact and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => L.mem ⟨_, w2, h2⟩ ⟨_, w3, h1⟩
  · exact and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => L.eq ⟨_, w3, h1⟩ ⟨_, w2, h2⟩
  · exact and_congr_right fun _ => and_congr_right fun h1 => L.big ⟨_, w2, h1⟩

/-- **Truth and names as in `CoitLevStep` have the property.** -/
theorem tw_tru (hc : Closed D) (he : eo < D) (hE : Eo N D eo) : Tw (· ∈ cls N) D (Tru N D eo) (nam N D eo) where
  nm a _ y := mem_nam.trans (exists_congr fun _ => Iff.rfl)
  tr b hb e h w hw := by
    by_cases l : Lim e
    · rw [tru_iff hc he hb h l hw, clause_iff (all_levels hc he hE b hb) hw]; exact (and_iff_right l).symm
    · exact ⟨fun k => absurd k (no_code e w l), fun k => absurd k.1 l⟩

variable {W : ZFSet.{u} → Prop} {Rl : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop} {n : Ordinal.{u} → ZFSet.{u}}

/-- **There is only one such pair.** -/
theorem Tw.unique (hW : ∀ x, W x ↔ x ∈ cls N) (hc : Closed D) (he : eo < D) (hE : Eo N D eo) (h : Tw W D Rl n) : ∀ a < D, n a = nam N D eo a := by
  have k := tw_tru hc he hE
  have main : ∀ b < D, (∀ a < D, pi1 a < b → n a = nam N D eo a) ∧ ∀ e < D, ∀ w < D, Rl b e w ↔ Tru N D eo b e w := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      have h1 : ∀ a < D, pi1 a < b → n a = nam N D eo a := by
        intro a ha l
        obtain ⟨i1, i2⟩ := ih _ l (l.trans hb)
        ext y
        rw [h.nm a ha, k.nm a ha]
        refine exists_congr fun c => and_congr_right fun hc' => and_congr_right fun lc => and_congr ?_ (by rw [i1 c hc' lc])
        exact i2 _ (pi1_bd (pi2_bd ha)) _ (hc.pr (pi2_bd (pi2_bd ha)) hc')
      refine ⟨h1, fun e => ?_⟩
      induction e using WellFoundedLT.induction with
      | ind e ie =>
        intro h2 w hw
        rw [h.tr b hb e h2 w hw, k.tr b hb e h2 w hw]
        refine and_congr_right fun l => ?_
        have e2 : pi1 (pi1 e) < e := (pi1_le _).trans_lt (pi1_lt l)
        have e3 : pi2 (pi1 e) < e := (pi2_le _).trans_lt (pi1_lt l)
        have r1 := ie _ e2 (e2.trans h2)
        have r2 := ie _ e3 (e3.trans h2)
        have w1 := pi1_bd hw
        have w2 := pi2_bd hw
        have w3 := pi2_bd w1
        unfold SC
        refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))))
        · exact and_congr_right fun _ => and_congr_right fun l1 => and_congr_right fun l2 => by rw [h1 _ w3 l1, h1 _ w2 l2]
        · exact and_congr_right fun _ => and_congr_right fun l1 => and_congr_right fun l2 => by rw [h1 _ w3 l1, h1 _ w2 l2]
        · exact and_congr_right fun _ => and_congr_right fun l1 => and_congr_right fun l2 => by rw [h1 _ w3 l1, h1 _ w2 l2]
        · exact and_congr_right fun _ => and_congr_right fun l1 => by rw [h1 _ w2 l1]; exact hW _
        · exact and_congr_right fun _ => imp_congr (r1 w hw) (r2 w hw)
        · exact and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun ha => imp_congr_right fun _ => r1 _ (hc.pr hw ha)
        · exact and_congr_right fun _ => r1 _ w1
        · exact and_congr_right fun _ => r1 _ (hc.pr (pi1_bd w1) w2)
  intro a ha
  have : pi1 a + 1 < D := by simpa using hc.nat (pi1_bd ha) 1
  exact (main _ this).1 a ha (lt_add_of_pos_right _ one_pos)
end Unique

/-! ### Pairs of ordinals in X -/

section Pairs
variable {X : Set ZFSet.{u}} {D : Ordinal.{u}} {P : X}

/-- P is the numbering of the pairs below D. -/
def Par (P : X) (D : Ordinal.{u}) : Prop := ∀ z, z ∈ P.1 ↔ ∃ x < D, ∃ y < D, z = ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (pr x y).toZFSet

theorem g_pr (x y : Ordinal.{u}) : g (pr x y) = (x, y) := by
  have h1 := pi1_pr x y
  have h2 := pi2_pr x y
  rw [pi1, if_pos (lim_pr x y)] at h1
  rw [pi2, if_pos (lim_pr x y)] at h2
  exact Prod.ext h1 h2

variable (t : Trans' X)
include t

theorem fst_mem {a b : ZFSet.{u}} {G : X} (h : ZFSet.pair a b ∈ G.1) : a ∈ X := by
  refine t {a} (t _ (t _ G.2 _ h) _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)) _ (ZFSet.mem_singleton.mpr rfl)

/-- **`NpX` says that D is closed and that P is the numbering by `pr`.** -/
theorem np_closed {d : X} (h : NpX X P d) : ∃ D : Ordinal.{u}, d.1 = D.toZFSet ∧ Closed D ∧ Par P D := by
  obtain ⟨h1, h2, h3, h4, h6, h5⟩ := h
  obtain ⟨D, e, hD⟩ := ClX.closed t d.2 ⟨h1, h2, P, h3⟩
  refine ⟨D, e, hD, ?_⟩
  rw [e] at h3 h4 h5
  obtain ⟨k1, k2⟩ := h3
  have dX : D.toZFSet ∈ X := e ▸ d.2
  have oX {x : Ordinal.{u}} (hx : x < D) : x.toZFSet ∈ X := ord_in t dX hx
  -- the numbering of P
  have ex (p : Ordinal.{u} × Ordinal.{u}) (h1 : p.1 < D) (h2 : p.2 < D) : ∃ q < D, Lim q ∧ ZFSet.pair (ZFSet.pair p.1.toZFSet p.2.toZFSet) q.toZFSet ∈ P.1 := by
    obtain ⟨⟨q, hq⟩, e1, e2, ⟨r, hr⟩, e3, e4⟩ := k1 ⟨_, oX h1⟩ (zmem.mpr h1) ⟨_, oX h2⟩ (zmem.mpr h2)
    obtain ⟨q', e5, rfl⟩ := Ordinal.mem_toZFSet_iff.mp e1
    obtain rfl : r = _ := e3
    exact ⟨q', e5, (limX_iff t hq).mp e2, e4⟩
  have mono {p p' : Ordinal.{u} × Ordinal.{u}} (h1 : p.1 < D) (h2 : p.2 < D) (h1' : p'.1 < D) (h2' : p'.2 < D) {q q' : Ordinal.{u}} (hq : q < D) (hq' : q' < D)
      (e : ZFSet.pair (ZFSet.pair p.1.toZFSet p.2.toZFSet) q.toZFSet ∈ P.1) (e' : ZFSet.pair (ZFSet.pair p'.1.toZFSet p'.2.toZFSet) q'.toZFSet ∈ P.1)
      (l : key p < key p') : q < q' :=
    zmem.mp (k2 ⟨_, oX h1⟩ ⟨_, oX h2⟩ ⟨_, oX h1'⟩ ⟨_, oX h2'⟩ ⟨_, oX hq⟩ ⟨_, oX hq'⟩ ⟨_, fst_mem t e⟩ ⟨_, fst_mem t e'⟩ rfl rfl e e' (gz_iff.mpr ((key_lt _ _).mp l)))
  have on (p : Ordinal.{u}) (hp : p < D) (l : Lim p) : ∃ a < D, ∃ b < D, ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) p.toZFSet ∈ P.1 := by
    obtain ⟨⟨a, _⟩, ha, ⟨b, _⟩, hb, ⟨q, _⟩, e1, e2⟩ := h4 ⟨_, oX hp⟩ (zmem.mpr hp) ((limX_iff t (oX hp)).mpr l)
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    obtain rfl : q = _ := e1
    exact ⟨a, ha', b, hb', e2⟩
  have fn {a b p p' : Ordinal.{u}} (ha : a < D) (hb : b < D) (hp : p < D) (hp' : p' < D) (e : ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) p.toZFSet ∈ P.1)
      (e' : ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) p'.toZFSet ∈ P.1) : p = p' :=
    Ordinal.toZFSet_injective (congrArg Subtype.val (h6 ⟨_, oX ha⟩ ⟨_, oX hb⟩ ⟨_, oX hp⟩ ⟨_, oX hp'⟩ ⟨⟨_, fst_mem t e⟩, rfl, e⟩ ⟨⟨_, fst_mem t e'⟩, rfl, e'⟩))
  have key' (p : Ordinal.{u}) : p < D → Lim p → ∀ a < D, ∀ b < D, ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) p.toZFSet ∈ P.1 → g p = (a, b) := by
    induction p using WellFoundedLT.induction with
    | ind p ih =>
      intro hp lp a ha b hb e
      rcases lt_trichotomy (key (g p)) (key (a, b)) with l | l | l
      · have b1 := (g_le p).1.trans_lt hp
        have b2 := (g_le p).2.trans_lt hp
        obtain ⟨q, q1, q2, q3⟩ := ex (g p) b1 b2
        have q4 := mono (p := g p) (p' := (a, b)) b1 b2 ha hb q1 hp q3 e l
        have q5 : g q = g p := (ih q q4 q1 q2 (g p).1 b1 (g p).2 b2 q3).trans Prod.mk.eta
        exact absurd (g_inj q2 lp q5) q4.ne
      · exact key_inj l
      · obtain ⟨m, m1, m2, m3⟩ := g_min l
        obtain ⟨x, hx, y, hy, m4⟩ := on m (m1.trans hp) m2
        have m5 := ih m m1 (m1.trans hp) m2 x hx y hy m4
        rw [m3] at m5
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj m5
        exact absurd (fn ha hb (m1.trans hp) hp m4 e) m1.ne
  have num {a b : Ordinal.{u}} (ha : a < D) (hb : b < D) : ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) (pr a b).toZFSet ∈ P.1 := by
    obtain ⟨q, q1, q2, q3⟩ := ex (a, b) ha hb
    have := g_inj q2 (lim_pr a b) ((key' q q1 q2 a ha b hb q3).trans (g_pr a b).symm)
    rw [← this]; exact q3
  intro z
  constructor
  · intro hz
    obtain ⟨⟨a, _⟩, ha, ⟨b, _⟩, hb, ⟨p, hp⟩, hp', lp, ⟨q, _⟩, e1, e2⟩ := h5 ⟨z, t _ P.2 z hz⟩ hz
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    obtain ⟨p, hp'', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hp'
    obtain rfl : q = _ := e1
    obtain rfl : z = _ := e2
    refine ⟨a, ha', b, hb', ?_⟩
    exact congrArg (fun q : Ordinal.{u} => ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) q.toZFSet) (fn ha' hb' hp'' (hD.pr ha' hb') hz (num ha' hb'))
  · rintro ⟨x, hx, y, hy, rfl⟩; exact num hx hy
end Pairs

/-! ### The relations on X as relations between ordinals -/

section Read
variable {V X : Set ZFSet.{u}} (t : Trans' X) {D : Ordinal.{u}} (hc : Closed D) {P A G d : X} (e : d.1 = D.toZFSet) (hP : Par P D)

theorem nux {k : ℕ} {x : Ordinal.{u}} {h : x.toZFSet ∈ X} : NuX X k ⟨_, h⟩ ↔ x = k := Ordinal.toZFSet_injective.eq_iff

include t e in
theorem oin {x : Ordinal.{u}} (h : x < D) : x.toZFSet ∈ X := ord_in t (e ▸ d.2) h

include t hP in
theorem prx {a b p : X} : PrX X P a b p ↔ ∃ x < D, ∃ y < D, a.1 = x.toZFSet ∧ b.1 = y.toZFSet ∧ p.1 = (pr x y).toZFSet := by
  constructor
  · rintro ⟨q, e, h⟩
    obtain ⟨x, hx, y, hy, h⟩ := (hP _).mp h
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
    rw [e] at h1
    obtain ⟨h3, h4⟩ := ZFSet.pair_inj.mp h1
    exact ⟨x, hx, y, hy, h3, h4, h2⟩
  · rintro ⟨x, hx, y, hy, h1, h2, h3⟩
    have m := (hP _).mpr ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, fst_mem t m⟩, by rw [h1, h2], by rw [h3]; exact m⟩

include t hP in
theorem prx' {a b : Ordinal.{u}} (ha : a < D) (hb : b < D) {h h' : _} {p : X} : PrX X P ⟨a.toZFSet, h⟩ ⟨b.toZFSet, h'⟩ p ↔ p.1 = (pr a b).toZFSet := by
  rw [prx t hP]
  constructor
  · rintro ⟨x, _, y, _, h1, h2, h3⟩
    rw [h3, Ordinal.toZFSet_injective h1, Ordinal.toZFSet_injective h2]
  · intro k; exact ⟨a, ha, b, hb, rfl, rfl, k⟩

include t hP hc e in
theorem p1x {c : Ordinal.{u}} (hc' : c < D) {h : _} {z : X} : P1X X P ⟨c.toZFSet, h⟩ z ↔ z.1 = (pi1 c).toZFSet := by
  rw [P1X, limX_iff t h]
  by_cases l : Lim c
  · have ec : c = pr (pi1 c) (pi2 c) := pr_unique l rfl rfl
    constructor
    · rintro (⟨m, k⟩ | k)
      · obtain ⟨x, _, y, _, h1, _, h3⟩ := (prx t hP).mp k
        rw [h1, Ordinal.toZFSet_injective h3, pi1_pr]
      · exact absurd l k.1
    · intro k
      exact .inl ⟨⟨_, oin t e (pi2_bd hc')⟩, (prx t hP).mpr ⟨_, pi1_bd hc', _, pi2_bd hc', k, rfl, congrArg Ordinal.toZFSet ec⟩⟩
  · constructor
    · rintro (⟨m, k⟩ | k)
      · obtain ⟨x, _, y, _, _, _, h3⟩ := (prx t hP).mp k
        exact absurd (Ordinal.toZFSet_injective h3 ▸ lim_pr x y) l
      · rw [pi1, if_neg l]; simpa [NuX] using k.2
    · intro k; refine .inr ⟨l, ?_⟩
      rw [pi1, if_neg l] at k; simpa [NuX] using k

include t hP hc e in
theorem p2x {c : Ordinal.{u}} (hc' : c < D) {h : _} {z : X} : P2X X P ⟨c.toZFSet, h⟩ z ↔ z.1 = (pi2 c).toZFSet := by
  rw [P2X, limX_iff t h]
  by_cases l : Lim c
  · have ec : c = pr (pi1 c) (pi2 c) := pr_unique l rfl rfl
    constructor
    · rintro (⟨m, k⟩ | k)
      · obtain ⟨x, _, y, _, _, h2, h3⟩ := (prx t hP).mp k
        rw [h2, Ordinal.toZFSet_injective h3, pi2_pr]
      · exact absurd l k.1
    · intro k
      exact .inl ⟨⟨_, oin t e (pi1_bd hc')⟩, (prx t hP).mpr ⟨_, pi1_bd hc', _, pi2_bd hc', rfl, k, congrArg Ordinal.toZFSet ec⟩⟩
  · constructor
    · rintro (⟨m, k⟩ | k)
      · obtain ⟨x, _, y, _, _, _, h3⟩ := (prx t hP).mp k
        exact absurd (Ordinal.toZFSet_injective h3 ▸ lim_pr x y) l
      · rw [pi2, if_neg l]; simpa [NuX] using k.2
    · intro k; refine .inr ⟨l, ?_⟩
      rw [pi2, if_neg l] at k; simpa [NuX] using k

/-- A quantifier over X with one value. -/
theorem ex1 {x : ZFSet.{u}} (h : x ∈ X) {R : X → Prop} : (∃ y : X, y.1 = x ∧ R y) ↔ R ⟨x, h⟩ :=
  ⟨fun ⟨y, k, r⟩ => by have : y = ⟨x, h⟩ := Subtype.ext k; rwa [← this], fun r => ⟨_, rfl, r⟩⟩

/-- The relation of truth of A. -/
def rl (A : X) (b e w : Ordinal.{u}) : Prop := (pr (pr b e) w).toZFSet ∈ A.1

include t hP hc e in
theorem trx {b c w : Ordinal.{u}} (h1 : b < D) (h2 : c < D) (h3 : w < D) {k1 k2 k3 : _} : TrX X P A ⟨b.toZFSet, k1⟩ ⟨c.toZFSet, k2⟩ ⟨w.toZFSet, k3⟩ ↔ rl A b c w := by
  unfold TrX
  simp only [prx' t hP h1 h2]
  rw [ex1 (oin t e (hc.pr h1 h2))]
  simp only [prx' t hP (hc.pr h1 h2) h3]
  rw [ex1 (oin t e (hc.pr (hc.pr h1 h2) h3))]
  exact Iff.rfl

include t hP hc e in
theorem inx {a c : Ordinal.{u}} (h1 : a < D) (h2 : c < D) {k1 k2 : _} : InX X P A ⟨a.toZFSet, k1⟩ ⟨c.toZFSet, k2⟩ ↔ In1 (rl A) a c := by
  unfold InX
  have a1 := pi1_bd h1
  have a2 := pi2_bd h1
  have a3 := pi1_bd a2
  have a4 := pi2_bd a2
  simp only [p1x t hc e hP h1, p2x t hc e hP h1]
  rw [ex1 (oin t e a1), ex1 (oin t e a2)]
  simp only [p1x t hc e hP a2, p2x t hc e hP a2]
  rw [ex1 (oin t e a3), ex1 (oin t e a4)]
  simp only [prx' t hP a4 h2]
  rw [ex1 (oin t e (hc.pr a4 h2)), trx t hc e hP a1 a3 (hc.pr a4 h2)]
  exact Iff.rfl

include t hP hc e in
theorem lbx {a b : Ordinal.{u}} (h1 : a < D) {k1 k2 : _} : LbX X P ⟨b.toZFSet, k1⟩ ⟨a.toZFSet, k2⟩ ↔ pi1 a < b := by
  unfold LbX
  simp only [p1x t hc e hP h1]
  rw [ex1 (oin t e (pi1_bd h1))]
  exact zmem

include t in
/-- The predicate for the sets of ordinals whose part below k is in V. -/
theorem bgx {κ : Ordinal.{u}} {k x : X} (hk : k.1 = κ.toZFSet) (h : ∃ y : X, ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ x.1 ∧ z.1 ∈ k.1) :
    BgX V X k x ↔ x.1 ∈ cls (low κ V) := by
  have key (o : ∀ z ∈ x.1, ∃ a : Ordinal.{u}, a.toZFSet = z) (y : X) (hy : ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ x.1 ∧ z.1 ∈ k.1) : os κ {a : Ordinal.{u} | a.toZFSet ∈ x.1} = y.1 :=
    os_part o fun w => ⟨fun h => by have := (hy ⟨w, t _ y.2 w h⟩).mp h; rwa [hk] at this, fun h => (hy ⟨w, t _ x.2 w h.1⟩).mpr (by rw [hk]; exact h)⟩
  constructor
  · rintro ⟨h1, y, h2, h3⟩
    have o : ∀ z ∈ x.1, ∃ a : Ordinal.{u}, a.toZFSet = z := fun z hz => ⟨z.rank, (h1 ⟨z, t _ x.2 z hz⟩ hz).toZFSet_rank_eq⟩
    refine ⟨?_, o⟩
    change os κ _ ∈ V
    rw [key o y h2]; exact h3
  · rintro ⟨h1, o⟩
    obtain ⟨y, hy⟩ := h
    refine ⟨fun z hz => ?_, y, hy, by rw [← key o y hy]; exact h1⟩
    obtain ⟨a, ha⟩ := o z.1 hz
    rw [← ha]; exact ZFSet.isOrdinal_toZFSet a

variable {n : Ordinal.{u} → ZFSet.{u}} (hG : ∀ a < D, n a ∈ X ∧ ∀ x : X, ZFSet.pair a.toZFSet x.1 ∈ G.1 ↔ x.1 = n a)
variable {κ : Ordinal.{u}} {k : X} (hk : k.1 = κ.toZFSet) (hy : ∀ a < D, ∃ y : X, ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ n a ∧ z.1 ∈ k.1)

include t hP hc e hG hk hy in
theorem scx {b c w : Ordinal.{u}} (h1 : b < D) (h2 : c < D) (h3 : w < D) {k1 k2 k3 : _} : ScX V X P A G d k ⟨b.toZFSet, k1⟩ ⟨c.toZFSet, k2⟩ ⟨w.toZFSet, k3⟩ ↔
    SC (· ∈ cls (low κ V)) D (rl A) n b c w := by
  have c1 := pi1_bd h2
  have c2 := pi2_bd h2
  have c3 := pi1_bd c1
  have c4 := pi2_bd c1
  have w1 := pi1_bd h3
  have w2 := pi2_bd h3
  have w3 := pi1_bd w1
  have w4 := pi2_bd w1
  unfold ScX
  simp only [p1x t hc e hP h2, p2x t hc e hP h2]
  rw [ex1 (oin t e c1), ex1 (oin t e c2)]
  simp only [p1x t hc e hP c1, p2x t hc e hP c1]
  rw [ex1 (oin t e c3), ex1 (oin t e c4)]
  simp only [p1x t hc e hP h3, p2x t hc e hP h3]
  rw [ex1 (oin t e w1), ex1 (oin t e w2)]
  simp only [p1x t hc e hP w1, p2x t hc e hP w1]
  rw [ex1 (oin t e w3), ex1 (oin t e w4)]
  have two {R : ZFSet.{u} → ZFSet.{u} → Prop} : (∃ x y : X, ZFSet.pair (pi2 (pi1 w)).toZFSet x.1 ∈ G.1 ∧ ZFSet.pair (pi2 w).toZFSet y.1 ∈ G.1 ∧ R x.1 y.1) ↔
      R (n (pi2 (pi1 w))) (n (pi2 w)) := by
    constructor
    · rintro ⟨x, y, h1, h2, h3⟩
      rw [((hG _ w4).2 x).mp h1, ((hG _ w2).2 y).mp h2] at h3; exact h3
    · intro h
      exact ⟨⟨_, (hG _ w4).1⟩, ⟨_, (hG _ w2).1⟩, ((hG _ w4).2 _).mpr rfl, ((hG _ w2).2 _).mpr rfl, h⟩
  unfold SC
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))))
  · exact and_congr (nux.trans (by norm_num)) (and_congr (lbx t hc e hP w4) (and_congr (lbx t hc e hP w2) (two (R := fun x y => x ∈ y))))
  · exact and_congr (nux.trans (by norm_num)) (and_congr (lbx t hc e hP w4) (and_congr (lbx t hc e hP w2) (two (R := fun x y => y ∈ x))))
  · exact and_congr (nux.trans (by norm_num)) (and_congr (lbx t hc e hP w4) (and_congr (lbx t hc e hP w2) (two (R := fun x y => x = y))))
  · refine and_congr (nux.trans (by norm_num)) (and_congr (lbx t hc e hP w2) ?_)
    constructor
    · rintro ⟨y, h1, h2⟩
      have h1 := ((hG _ w2).2 y).mp h1
      rw [← h1]
      refine (bgx t hk ?_).mp h2
      rw [h1]; exact hy _ w2
    · intro h
      exact ⟨⟨_, (hG _ w2).1⟩, ((hG _ w2).2 _).mpr rfl, (bgx t hk (hy _ w2)).mpr h⟩
  · exact and_congr (nux.trans (by norm_num)) (imp_congr (trx t hc e hP h1 c3 h3) (trx t hc e hP h1 c4 h3))
  · refine and_congr (nux.trans (by norm_num)) ?_
    constructor
    · intro h a ha l
      obtain ⟨s, h4, h5⟩ := h ⟨_, oin t e ha⟩ (by rw [e]; exact zmem.mpr ha) ((lbx t hc e hP ha).mpr l)
      obtain ⟨s, hs⟩ := s
      obtain rfl : s = _ := (prx' t hP h3 ha).mp h4
      exact (trx t hc e hP h1 c3 (hc.pr h3 ha)).mp h5
    · rintro h ⟨a, h4⟩ h5 l
      rw [e] at h5
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h5
      exact ⟨⟨_, oin t e (hc.pr h3 ha)⟩, (prx' t hP h3 ha).mpr rfl, (trx t hc e hP h1 c3 (hc.pr h3 ha)).mpr (h a ha ((lbx t hc e hP ha).mp l))⟩
  · exact and_congr (nux.trans (by norm_num)) (trx t hc e hP h1 c3 w1)
  · refine and_congr (nux.trans (by norm_num)) ?_
    simp only [prx' t hP w3 w2]
    rw [ex1 (oin t e (hc.pr w3 w2)), trx t hc e hP h1 c3 (hc.pr w3 w2)]

/-- **`SmX` in terms of ordinals.** -/
theorem smx {B : X} (t : Trans' X) (hc : Closed D) (e : d.1 = D.toZFSet) (hP : Par P D) (hk : k.1 = κ.toZFSet) : SmX V X P A G d B k ↔
    ∃ n : Ordinal.{u} → ZFSet.{u}, (∀ a < D, n a ∈ X ∧ ∀ x : X, ZFSet.pair a.toZFSet x.1 ∈ G.1 ↔ x.1 = n a) ∧ (∀ a < D, ∃ y : X, ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ n a ∧ z.1 ∈ k.1) ∧
      Tw (· ∈ cls (low κ V)) D (rl A) n ∧ ∀ y, y ∈ B.1 ↔ ∃ a < D, n a = y := by
  have od {R : X → Prop} : (∀ a : X, a.1 ∈ d.1 → R a) ↔ ∀ (a : Ordinal.{u}) (h : a < D), R ⟨a.toZFSet, oin t e h⟩ := by
    constructor
    · intro k a h; exact k _ (by rw [e]; exact zmem.mpr h)
    · rintro k ⟨a, h1⟩ h2
      rw [e] at h2; obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2; exact k a ha
  have oe {R : X → Prop} : (∃ a : X, a.1 ∈ d.1 ∧ R a) ↔ ∃ (a : Ordinal.{u}) (h : a < D), R ⟨a.toZFSet, oin t e h⟩ := by
    constructor
    · rintro ⟨⟨a, h1⟩, h2, k⟩
      rw [e] at h2; obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2; exact ⟨a, ha, k⟩
    · rintro ⟨a, h, k⟩; exact ⟨_, by rw [e]; exact zmem.mpr h, k⟩
  -- the clauses for names
  have names {n : Ordinal.{u} → ZFSet.{u}} (hG : ∀ a < D, n a ∈ X ∧ ∀ x : X, ZFSet.pair a.toZFSet x.1 ∈ G.1 ↔ x.1 = n a) (a : Ordinal.{u}) (ha : a < D) (y : X) :
      (∃ c : X, c.1 ∈ d.1 ∧ (∃ z : X, P1X X P ⟨a.toZFSet, oin t e ha⟩ z ∧ LbX X P z c) ∧ InX X P A ⟨a.toZFSet, oin t e ha⟩ c ∧ ZFSet.pair c.1 y.1 ∈ G.1) ↔
        ∃ c < D, pi1 c < pi1 a ∧ In1 (rl A) a c ∧ n c = y.1 := by
    rw [oe]
    refine exists_congr fun c => ⟨fun ⟨hc', h1, h2, h3⟩ => ⟨hc', ?_, (inx t hc e hP ha hc').mp h2, (((hG c hc').2 y).mp h3).symm⟩,
      fun ⟨hc', h1, h2, h3⟩ => ⟨hc', ?_, (inx t hc e hP ha hc').mpr h2, ((hG c hc').2 y).mpr h3.symm⟩⟩
    · simp only [p1x t hc e hP ha] at h1
      rw [ex1 (oin t e (pi1_bd ha))] at h1
      exact (lbx t hc e hP hc').mp h1
    · simp only [p1x t hc e hP ha]
      rw [ex1 (oin t e (pi1_bd ha))]
      exact (lbx t hc e hP hc').mpr h1
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [od] at h1 h2 h3 h4
    choose x hx ux using h1
    let n (a : Ordinal.{u}) : ZFSet.{u} := if h : a < D then (x a h).1 else ∅
    have hn {a} (h : a < D) : n a = (x a h).1 := dif_pos h
    have hG : ∀ a < D, n a ∈ X ∧ ∀ y : X, ZFSet.pair a.toZFSet y.1 ∈ G.1 ↔ y.1 = n a := by
      intro a ha
      rw [hn ha]
      exact ⟨(x a ha).2, fun y => ⟨fun h => congrArg _ (ux a ha y h), fun h => by rw [h]; exact hx a ha⟩⟩
    have hy : ∀ a < D, ∃ y : X, ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ n a ∧ z.1 ∈ k.1 := fun a ha => by rw [hn ha]; exact h4 a ha _ (hx a ha)
    refine ⟨n, hG, hy, ⟨fun a ha y => ?_, fun b hb c hc' w hw => ?_⟩, fun y => ?_⟩
    · constructor
      · intro h
        have hX : y ∈ X := t _ (hG a ha).1 y h
        rw [hn ha] at h
        exact (names hG a ha ⟨y, hX⟩).mp ((h2 a ha _ (hx a ha) ⟨y, hX⟩).mp h)
      · intro h
        have hX : y ∈ X := by obtain ⟨c, h6, -, -, rfl⟩ := h; exact (hG c h6).1
        rw [hn ha]
        exact (h2 a ha _ (hx a ha) ⟨y, hX⟩).mpr ((names hG a ha ⟨y, hX⟩).mpr h)
    · have := h3 b hb ⟨_, oin t e hc'⟩ (by rw [e]; exact zmem.mpr hc') ⟨_, oin t e hw⟩ (by rw [e]; exact zmem.mpr hw)
      rw [trx t hc e hP hb hc' hw, scx t hc e hP hG hk hy hb hc' hw, limX_iff t (oin t e hc')] at this
      exact this
    · constructor
      · intro h
        obtain ⟨a, ha, h6⟩ := oe.mp ((h5 ⟨y, t _ B.2 y h⟩).mp h)
        exact ⟨a, ha, (((hG a ha).2 _).mp h6).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact (h5 ⟨_, (hG a ha).1⟩).mpr (oe.mpr ⟨a, ha, ((hG a ha).2 _).mpr rfl⟩)
  · rintro ⟨n, hG, hy, tw, hB⟩
    refine ⟨od.mpr fun a ha => ?_, od.mpr fun a ha x hx y => ?_, od.mpr fun b hb => od.mpr fun c hc' => od.mpr fun w hw => ?_, od.mpr fun a ha x hx => ?_, fun y => ?_⟩
    · exact ⟨⟨_, (hG a ha).1⟩, ((hG a ha).2 _).mpr rfl, fun x' h => Subtype.ext (((hG a ha).2 _).mp h)⟩
    · rw [names hG a ha y, ((hG a ha).2 x).mp hx]; exact tw.nm a ha y.1
    · rw [trx t hc e hP hb hc' hw, scx t hc e hP hG hk hy hb hc' hw, limX_iff t (oin t e hc')]
      exact tw.tr b hb c hc' w hw
    · rw [((hG a ha).2 x).mp hx]; exact hy a ha
    · rw [hB, oe]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, ((hG a ha).2 y).mpr h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, (((hG a ha).2 y).mp h).symm⟩⟩

/-- **If `NpX` and `SmX` hold in X, then B is L_D[V]** for the closed D = d. -/
theorem sm_level (t : Trans' X) (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {P A G d B k : X} (hk : k.1 = κ.toZFSet) (h : NpX X P d) (h' : SmX V X P A G d B k) :
    ∃ D : Ordinal.{u}, d.1 = D.toZFSet ∧ Closed D ∧ ∀ y, y ∈ B.1 ↔ y ∈ Lev V D := by
  obtain ⟨D, e, hc, hP⟩ := np_closed t h
  obtain ⟨n, -, -, tw, hB⟩ := (smx t hc e hP hk).mp h'
  refine ⟨D, e, hc, fun y => ?_⟩
  obtain ⟨eo, he, hE⟩ := exists_eo (N := low κ V) hc
  have u := tw.unique (fun _ => Iff.rfl) hc he hE
  rw [hB, ← lev_low hV, nam_onto hc he hE le_rfl]
  exact exists_congr fun a => ⟨fun ⟨h1, h2⟩ => ⟨h1, pi1_bd h1, by rw [← u a h1]; exact h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, by rw [u a h1]; exact h2⟩⟩
end Read
end Dir
end LogicUnity.CrossRepo.MainCoitPart
