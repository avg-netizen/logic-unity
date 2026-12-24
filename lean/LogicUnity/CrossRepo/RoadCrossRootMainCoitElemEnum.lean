import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemCert

/-!
# Enumerations of definable classes of ordinals are elements of the levels

C is an unbounded class of limit ordinals that is given by one formula in the levels L_σ[V], σ a limit. `enum_mem`: the increasing enumeration of C,
restricted to x, is an element of level σ+1 for each limit σ above its values.

`fixC κ`: the closed limits e of closed ordinals with κ < e that are closed under the enumeration of all these ordinals. `fixC_ample`: they are ample.
`fixC_unbounded`. `FxX.fixC`, `fxX_lev`: the class is given by a certificate, in the same way as in the last module.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Cert
local postfix:max "↟" => Fin.castSucc

theorem in_sub {V X : Set ZFSet.{u}} {n m : ℕ} (φ : F n) (ρ : Fin n → Fin m) (w : Fin m → X) : In' V X (Rel.sub.{u+1} φ ρ) w ↔ In' V X φ (w ∘ ρ) :=
  tr_sub (fun x y : X => x.1 ∈ y.1) (fun x : X => x.1 ∈ V) φ ρ w

section Enum
variable {V : Set ZFSet.{u}} {C : Set Ordinal.{u}} (hC : ¬ BddAbove C) (hl : ∀ c ∈ C, Order.IsSuccLimit c) {p : ZFSet.{u}} (hp : ∀ c ∈ C, p ∈ Lev V c)
  (γ : F 2) (hγ : ∀ σ, Order.IsSuccLimit σ → ∀ v : Fin 2 → Lev V σ, (v 0).1 = p → (In' V (Lev V σ) γ v ↔ ∃ o ∈ C, (v 1).1 = o.toZFSet))

/-- h is the enumeration of C below the place a, and e is the next element. -/
noncomputable def goodF {n : ℕ} (p h a e : Fin n) : F n :=
  and' (ordF a) (and' (Rel.sub.{u+1} γ ![p, e]) (and'
    (all' fun x => imp' (mem' x a↟) (ex' fun y => and' (mem' y e↟↟) (and' (atF h↟↟ x↟ y) (Rel.sub.{u+1} γ ![p↟↟, y])))) (and'
    (all' fun x => all' fun x' => all' fun y => all' fun y' => imp' (atF h↟↟↟↟ x↟↟↟ y↟) (imp' (atF h↟↟↟↟ x'↟↟ y') (and'
      (imp' (mem' x↟↟↟ x'↟↟) (mem' y↟ y')) (imp' (eq' x↟↟↟ x'↟↟) (eq' y↟ y')))))
    (all' fun y => imp' (mem' y e↟) (imp' (Rel.sub.{u+1} γ ![p↟, y]) (ex' fun x => and' (mem' x a↟↟) (atF h↟↟ x y↟)))))))

/-- z = (a, e), and a set h of the level shows that e is the element of C at the place a. -/
noncomputable def entF {n : ℕ} (p z : Fin n) (θ : F (n+1)) : F n :=
  ex' fun a => and' θ (ex' fun e => ex' fun h => and' (pairF z↟↟↟ a↟↟ e↟) (goodF.{u} γ p↟↟↟ h a↟↟ e↟))

/-- The graph of the enumeration below x. -/
def IsGr (C : Set Ordinal.{u}) (h : ZFSet.{u}) (x : Ordinal.{u}) : Prop := ∀ z, z ∈ h ↔ ∃ y < x, z = ZFSet.pair y.toZFSet (enumOrd C y).toZFSet

def Good (V : Set ZFSet.{u}) (C : Set Ordinal.{u}) (σ : Ordinal.{u}) (h a e : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ (∃ o ∈ C, e = o.toZFSet) ∧
    (∀ x : Lev V σ, x.1 ∈ a → ∃ y : Lev V σ, y.1 ∈ e ∧ ZFSet.pair x.1 y.1 ∈ h ∧ ∃ o ∈ C, y.1 = o.toZFSet) ∧
    (∀ x x' y y' : Lev V σ, ZFSet.pair x.1 y.1 ∈ h → ZFSet.pair x'.1 y'.1 ∈ h → (x.1 ∈ x'.1 → y.1 ∈ y'.1) ∧ (x.1 = x'.1 → y.1 = y'.1)) ∧
    ∀ y : Lev V σ, y.1 ∈ e → (∃ o ∈ C, y.1 = o.toZFSet) → ∃ x : Lev V σ, x.1 ∈ a ∧ ZFSet.pair x.1 y.1 ∈ h

include hγ in
theorem tr_goodF {σ : Ordinal.{u}} (hσ : Order.IsSuccLimit σ) {n : ℕ} (i h a e : Fin n) (v : Fin n → Lev V σ) (hv : (v i).1 = p) :
    In' V (Lev V σ) (goodF.{u} γ i h a e) v ↔ Good V C σ (v h).1 (v a).1 (v e).1 := by
  have t := lev_transitive (V := V) σ
  have key {m : ℕ} (w : Fin m → Lev V σ) (i j : Fin m) (hw : (w i).1 = p) : In' V (Lev V σ) (Rel.sub.{u+1} γ ![i, j]) w ↔ ∃ o ∈ C, (w j).1 = o.toZFSet :=
    (in_sub _ _ _).trans (hγ σ hσ _ hw)
  simp only [goodF, Good, in_and, in_ex, in_all, in_imp, in_mem, in_eq, tr_ordF t, tr_atF t, key, hv, Fin.snoc_last, Fin.snoc_castSucc]

include hC in
theorem Good.eq {σ : Ordinal.{u}} {h a e : ZFSet.{u}} (ha : a ∈ Lev V σ) (he : e ∈ Lev V σ) (g : Good V C σ h a e) :
    ∃ o < σ, a = o.toZFSet ∧ e = (enumOrd C o).toZFSet := by
  have t := lev_transitive (V := V) σ
  obtain ⟨g1, ⟨e, eC, rfl⟩, g3, g4, g5⟩ := g
  obtain ⟨a, rfl⟩ : ∃ o : Ordinal.{u}, a = o.toZFSet := ⟨a.rank, g1.toZFSet_rank_eq.symm⟩
  have up {x : Ordinal.{u}} (hx : x < a) : x.toZFSet ∈ Lev V σ := ord_in t ha hx
  have ue {x : Ordinal.{u}} (hx : x < e) : x.toZFSet ∈ Lev V σ := ord_in t he hx
  refine ⟨a, (ord_mem _ _).mp ha, rfl, congrArg _ (le_antisymm (not_lt.mp fun l => ?_) ?_)⟩
  · -- an entry of h is at most the true value
    have low : ∀ b < a, ∀ x < e, ZFSet.pair b.toZFSet x.toZFSet ∈ h → x ≤ enumOrd C b := by
      intro b
      induction b using WellFoundedLT.induction with
      | ind b ih =>
      intro hb x hx m
      by_contra c
      have c := not_le.mp c
      obtain ⟨⟨b', _⟩, h1, h2⟩ := g5 ⟨_, ue (c.trans hx)⟩ (zmem.mpr (c.trans hx)) ⟨_, enumOrd_mem hC b, rfl⟩
      obtain ⟨b', h3, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      rcases lt_trichotomy b' b with k | k | k
      · exact absurd (ih b' k h3 _ (c.trans hx) h2) (not_le.mpr (enumOrd_strictMono hC k))
      · subst k
        have := (g4 ⟨_, up hb⟩ ⟨_, up hb⟩ ⟨_, ue (c.trans hx)⟩ ⟨_, ue hx⟩ h2 m).2 rfl
        exact c.ne (Ordinal.toZFSet_injective this)
      · exact lt_asymm c (zmem.mp ((g4 ⟨_, up hb⟩ ⟨_, up h3⟩ ⟨_, ue hx⟩ ⟨_, ue (c.trans hx)⟩ m h2).1 (zmem.mpr k)))
    obtain ⟨⟨b, _⟩, h1, h2⟩ := g5 ⟨_, ue l⟩ (zmem.mpr l) ⟨_, enumOrd_mem hC a, rfl⟩
    obtain ⟨b, h3, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
    exact absurd (low b h3 _ l h2) (not_le.mpr (enumOrd_strictMono hC h3))
  · have ex (b : Ordinal.{u}) (hb : b < a) : ∃ y < e, y ∈ C ∧ ZFSet.pair b.toZFSet y.toZFSet ∈ h := by
      obtain ⟨y, h1, h2, o, oC, h3⟩ := g3 ⟨_, up hb⟩ (zmem.mpr hb)
      rw [h3] at h1 h2
      exact ⟨o, zmem.mp h1, oC, h2⟩
    have low : ∀ b < a, ∀ y < e, y ∈ C → ZFSet.pair b.toZFSet y.toZFSet ∈ h → enumOrd C b ≤ y := by
      intro b
      induction b using WellFoundedLT.induction with
      | ind b ih =>
      intro hb y hy yC m
      refine enumOrd_le_of_forall_lt yC fun b' hb' => ?_
      obtain ⟨y', h1, h2, h3⟩ := ex b' (hb'.trans hb)
      exact (ih b' hb' (hb'.trans hb) y' h1 h2 h3).trans_lt
        (zmem.mp ((g4 ⟨_, up (hb'.trans hb)⟩ ⟨_, up hb⟩ ⟨_, ue h1⟩ ⟨_, ue hy⟩ h3 m).1 (zmem.mpr hb')))
    refine enumOrd_le_of_forall_lt eC fun b hb => ?_
    obtain ⟨y, h1, h2, h3⟩ := ex b hb
    exact (low b hb y h1 h2 h3).trans_lt h1

include hC in
theorem IsGr.good {σ : Ordinal.{u}} {h : ZFSet.{u}} {a : Ordinal.{u}} (g : IsGr C h a) (he : enumOrd C a < σ) :
    Good V C σ h a.toZFSet (enumOrd C a).toZFSet := by
  have sm := enumOrd_strictMono hC
  refine ⟨ZFSet.isOrdinal_toZFSet a, ⟨_, enumOrd_mem hC a, rfl⟩, fun ⟨x, _⟩ hx => ?_, fun x x' y y' m m' => ?_, fun ⟨y, _⟩ hy ⟨o, oC, e⟩ => ?_⟩
  · obtain ⟨x, h1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨⟨_, (ord_mem _ _).mpr ((sm h1).trans he)⟩, zmem.mpr (sm h1), (g _).mpr ⟨x, h1, rfl⟩, _, enumOrd_mem hC x, rfl⟩
  · obtain ⟨b, -, e⟩ := (g _).mp m
    obtain ⟨b', -, e'⟩ := (g _).mp m'
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨h3, h4⟩ := ZFSet.pair_inj.mp e'
    rw [h1, h2, h3, h4]
    exact ⟨fun k => zmem.mpr (sm (zmem.mp k)), fun k => by rw [Ordinal.toZFSet_injective k]⟩
  · obtain rfl : y = _ := e
    obtain ⟨b, rfl⟩ := enumOrd_surjective hC oC
    have h1 : b < a := sm.lt_iff_lt.mp (zmem.mp hy)
    exact ⟨⟨b.toZFSet, (ord_mem _ _).mpr (((le_enumOrd_self hC).trans_lt (sm h1)).trans he)⟩, zmem.mpr h1, (g _).mpr ⟨b, h1, rfl⟩⟩

include hC hl hp hγ in
/-- **The enumeration below x is in level σ+1**, for each limit σ above its values that has the parameter in its level. -/
theorem enum_mem (x : Ordinal.{u}) : ∀ σ, Order.IsSuccLimit σ → p ∈ Lev V σ → (∀ y < x, enumOrd C y < σ) → ∃ h ∈ Lev V (Order.succ σ), IsGr C h x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro σ hσ pσ hx
  have t := lev_transitive (V := V) σ
  have sm := enumOrd_strictMono hC
  -- the condition a < x
  obtain ⟨X, θ, hθ⟩ : ∃ (X : Lev V σ) (θ : ∀ n : ℕ, Fin n → Fin n → F n), ∀ (n : ℕ) (i j : Fin n) (v : Fin n → Lev V σ) (b : Ordinal.{u}),
      v j = X → (v i).1 = b.toZFSet → (In' V (Lev V σ) (θ n i j) v ↔ b < x) := by
    rcases lt_or_ge x σ with l | l
    · refine ⟨⟨x.toZFSet, (ord_mem _ _).mpr l⟩, fun n i j => mem' i j, fun n i j v b h1 h2 => ?_⟩
      rw [in_mem, h1, h2, zmem]
    · refine ⟨⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr hσ.bot_lt⟩, fun n i j => not' (mem' i j), fun n i j v b h1 h2 => ?_⟩
      have : b < σ := (ord_mem (V := V) _ _).mp (h2 ▸ (v i).2)
      rw [in_not, in_mem, h1, h2, zmem]
      exact ⟨fun _ => this.trans_le l, fun _ => not_lt_zero⟩
  let φ : F 3 := entF.{u} γ (0 : Fin 3) (2 : Fin 3) (θ 4 3 1)
  obtain ⟨h, hh, kh⟩ := lev_cut (V := V) (a := σ) φ ![⟨p, pσ⟩, X]
  refine ⟨h, hh, fun z => (kh z).trans ?_⟩
  have key (hz : z ∈ Lev V σ) : In' V (Lev V σ) φ (Fin.snoc ![⟨p, pσ⟩, X] ⟨z, hz⟩) ↔ ∃ a : Lev V σ,
      In' V (Lev V σ) (θ 4 3 1) (Fin.snoc (Fin.snoc ![⟨p, pσ⟩, X] ⟨z, hz⟩ : Fin 3 → Lev V σ) a) ∧
        ∃ e h : Lev V σ, z = ZFSet.pair a.1 e.1 ∧ Good V C σ h.1 a.1 e.1 := by
    have g {n : ℕ} (i h a e : Fin n) (v : Fin n → Lev V σ) (hv : (v i).1 = p) := tr_goodF γ hγ hσ i h a e v hv
    simp only [φ, entF, in_and, in_ex, tr_pairF t]
    refine exists_congr fun a => and_congr_right fun _ => exists_congr fun e => exists_congr fun h => and_congr ?_ ?_
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl
    · rw [g _ _ _ _ _ (by simp only [Fin.snoc_castSucc]; rfl)]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hz, q⟩
    obtain ⟨a, q1, e, h, rfl, q2⟩ := (key hz).mp q
    obtain ⟨o, -, e1, e2⟩ := q2.eq hC a.2 e.2
    exact ⟨o, (hθ 4 3 1 _ o rfl e1).mp q1, by rw [e1, e2]⟩
  · rintro ⟨y, hy, rfl⟩
    have cC := enumOrd_mem hC y
    obtain ⟨h, h1, h2⟩ := ih y hy _ (hl _ cC) (hp _ cC) fun y' l => sm l
    have h3 := hx y hy
    have m1 : y.toZFSet ∈ Lev V σ := (ord_mem _ _).mpr ((le_enumOrd_self hC).trans_lt h3)
    have m2 : (enumOrd C y).toZFSet ∈ Lev V σ := (ord_mem _ _).mpr h3
    refine ⟨pair_lim hσ m1 m2, (key _).mpr ⟨⟨_, m1⟩, (hθ 4 3 1 _ y rfl rfl).mpr hy, ⟨_, m2⟩, ⟨h, lev_mono (Order.succ_le_of_lt h3) h1⟩, rfl, h2.good hC h3⟩⟩

end Enum

/-! ### Closed limits of closed ordinals, and the ordinals closed under their enumeration -/

theorem limC_unbounded : ¬ BddAbove {d : Ordinal.{u} | LimC d} := by
  rintro ⟨a, ha⟩
  obtain ⟨d, d1, -, d3⟩ := exists_closed (κ := Order.succ (max a.card ℵ₀)) (isRegular_succ (le_max_right _ _)) ((le_max_right _ _).trans_lt (Order.lt_succ _))
    (a := a) (lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _)))
  exact absurd (ha (show LimC d from d3)) (not_le.mpr d1)

/-- The enumeration of the closed limits of closed ordinals. -/
noncomputable def lam : Ordinal.{u} → Ordinal.{u} := enumOrd {d | LimC d}

theorem lam_mem (x : Ordinal.{u}) : LimC (lam x) := enumOrd_mem limC_unbounded x
theorem lam_mono : StrictMono lam.{u} := enumOrd_strictMono limC_unbounded
theorem le_lam (x : Ordinal.{u}) : x ≤ lam x := le_enumOrd_self limC_unbounded

/-- **The closed limits e > κ of closed ordinals that are closed under this enumeration.** -/
def fixC (κ : Ordinal.{u}) : Set Ordinal.{u} := {e | LimC e ∧ κ < e ∧ ∀ x < e, lam x < e}

theorem fixC_regular {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {κ : Ordinal.{u}} (hκ : κ < θ.ord) : θ.ord ∈ fixC κ := by
  refine ⟨⟨closed_card h, fun x hx => ?_⟩, hκ, fun x => ?_⟩
  · obtain ⟨d, d1, d2, d3⟩ := exists_closed r h hx
    exact ⟨d, d1, d2, (show LimC d from d3).1⟩
  · induction x using WellFoundedLT.induction with
    | ind x ih =>
    intro hx
    obtain ⟨s, s1, s2⟩ := bound r hx lam fun y hy => ih y hy (hy.trans hx)
    obtain ⟨d, d1, d2, d3⟩ := exists_closed r h s1
    exact (enumOrd_le_of_forall_lt (s := {d | LimC d}) (show LimC d from d3) fun b hb => (s2 b hb).trans_lt d1).trans_lt d2

theorem fixC_unbounded (κ : Ordinal.{u}) : ¬ BddAbove (fixC κ) := by
  rintro ⟨a, ha⟩
  let θ := Order.succ (max (max a κ).card ℵ₀)
  have r : θ.IsRegular := isRegular_succ (le_max_right _ _)
  have h : ℵ₀ < θ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have l : max a κ < θ.ord := lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))
  exact absurd (ha (fixC_regular r h ((le_max_right _ _).trans_lt l))) (not_le.mpr ((le_max_left _ _).trans_lt l))

/-- The numbers of D·D + 1 pairs in lexicographic order, below each closed ordinal above D. -/
theorem lex_numbers {D c : Ordinal.{u}} (h0 : 0 < D) (hc : Closed c) (h : D < c) : ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ x ≤ D * D, D < f x ∧ f x < c) ∧
    ∀ x y, x < y → y ≤ D * D → f x < f y := by
  have gp (x y : Ordinal.{u}) : g (pr x y) = (x, y) := by
    have h1 := pi1_pr x y
    have h2 := pi2_pr x y
    rw [pi1, if_pos (lim_pr x y)] at h1
    rw [pi2, if_pos (lim_pr x y)] at h2
    exact Prod.ext h1 h2
  have mono {x y x' y' : Ordinal.{u}} (l : Ged x y x' y') : pr x y < pr x' y' := by
    have l := (key_lt (x, y) (x', y')).mpr l
    rw [← gp x y, ← gp x' y'] at l
    refine not_le.mp fun k => ?_
    rcases k.lt_or_eq with k | k
    · exact lt_asymm l (g_mono (lim_pr x' y') k)
    · rw [k] at l; exact lt_irrefl _ l
  have dm {x y : Ordinal.{u}} (h : x ≤ y) : x / D ≤ y / D := (Ordinal.mul_le_iff_le_div h0.ne').mp ((Ordinal.mul_div_le x D).trans h)
  have div {x : Ordinal.{u}} (hx : x ≤ D * D) : x / D ≤ D := (dm hx).trans_eq (Ordinal.mul_div_cancel _ h0.ne')
  have md (x : Ordinal.{u}) : x % D < D := Ordinal.mod_lt x h0.ne'
  -- the maximum is the first entry
  have step {q q' r r' : Ordinal.{u}} (hr : r < D) (l : pr D q < pr D q') : pr (pr D q) r < pr (pr D q') r' := by
    refine mono (.inl ((ml_iff _ _ _ _).mpr ?_))
    rw [max_eq_left (hr.trans (pr_left D q)).le]
    exact l.trans_le (le_max_left _ _)
  refine ⟨fun x => pr (pr D (x / D)) (x % D), fun x hx => ⟨(pr_left _ _).trans (pr_left _ _), hc.pr (hc.pr h ((div hx).trans_lt h)) ((md x).trans h)⟩, fun x y l hy => ?_⟩
  rcases (dm l.le).lt_or_eq with k | k
  · refine step (md x) (mono (.inr ⟨?_, .inr ⟨rfl, k⟩⟩))
    rw [ml_iff, max_eq_left (div (l.le.trans hy)), max_eq_left (div hy)]
    exact lt_irrefl _
  · change pr (pr D (x / D)) (x % D) < pr (pr D (y / D)) (y % D)
    rw [k]
    have : x % D < y % D := by
      have h1 := Ordinal.div_add_mod x D
      have h2 := Ordinal.div_add_mod y D
      rw [← h1, ← h2, k] at l
      exact lt_of_add_lt_add_left l
    refine mono (.inr ⟨?_, .inr ⟨rfl, this⟩⟩)
    rw [ml_iff, max_eq_left ((md x).trans (pr_left D _)).le, max_eq_left ((md y).trans (pr_left D _)).le]
    exact lt_irrefl _

/-- **They are ample.** -/
theorem fixC_ample {κ e : Ordinal.{u}} (h : e ∈ fixC κ) : Ample e := by
  obtain ⟨h1, -, h2⟩ := h
  intro D hD
  let D' := Order.succ D
  have hD' : D' < e := h1.1.limit.succ_lt hD
  obtain ⟨c, c1, c2, c3⟩ := h1.2 D' hD'
  obtain ⟨f, f1, f2⟩ := lex_numbers (Order.bot_lt_succ D) c3 c1
  have le : D * D ≤ D' * D' := mul_le_mul' (Order.le_succ D) (Order.le_succ D)
  exact ⟨fun x => lam (f x), fun x hx => (Order.lt_succ D).trans ((f1 x (hx.trans le)).1.trans_le (le_lam _)),
    fun x hx => h2 _ ((f1 x (hx.trans le)).2.trans c2), fun x _ => lam_mem _, fun x y l hy => lam_mono (f2 x y l (hy.trans le))⟩

/-! ### The certificate -/

/-- h is a strictly increasing relation. -/
def MonX (X : Set ZFSet.{u}) (h : ZFSet.{u}) : Prop := ∀ x x' y y' : X, ZFSet.pair x.1 y.1 ∈ h → ZFSet.pair x'.1 y'.1 ∈ h → x.1 ∈ x'.1 → y.1 ∈ y'.1

/-- X has certificates that e is in `fixC κ`. -/
def FxX (X : Set ZFSet.{u}) (k e : ZFSet.{u}) : Prop := LcX X e ∧ k ∈ e ∧ ∀ x : X, x.1 ∈ e → ∃ h : X,
  (∀ a : X, (a.1 ∈ x.1 ∨ a.1 = x.1) → ∃ z : X, ZFSet.pair a.1 z.1 ∈ h.1 ∧ z.1 ∈ e ∧ LcX X z.1) ∧ MonX X h.1

/-- **X has a strictly increasing function from α to `fixC κ`, with all certificates.** -/
def SeqX (X : Set ZFSet.{u}) (k α : ZFSet.{u}) : Prop := ∃ h : X, (∀ a : X, a.1 ∈ α → ∃ z : X, ZFSet.pair a.1 z.1 ∈ h.1 ∧ FxX X k z.1) ∧ MonX X h.1

section Formulas
variable {n : ℕ}

def monF (h : Fin n) : F n := all' fun x => all' fun x' => all' fun y => all' fun y' => imp' (atF h↟↟↟↟ x↟↟↟ y↟) (imp' (atF h↟↟↟↟ x'↟↟ y')
  (imp' (mem' x↟↟↟ x'↟↟) (mem' y↟ y')))
def fxF (k e : Fin n) : F n := and' (lcF e) (and' (mem' k e) (all' fun x => imp' (mem' x e↟) (ex' fun h => and'
  (all' fun a => imp' (or' (mem' a x↟↟) (eq' a x↟↟)) (ex' fun z => and' (atF h↟↟ a↟ z) (and' (mem' z e↟↟↟↟) (lcF z)))) (monF h))))
def seqF (k α : Fin n) : F n := ex' fun h => and' (all' fun a => imp' (mem' a α↟↟) (ex' fun z => and' (atF h↟↟ a↟ z) (fxF k↟↟↟ z))) (monF h)

variable {V X : Set ZFSet.{u}} (t : Trans' X)
include t

theorem tr_monF (h : Fin n) (v : Fin n → X) : In' V X (monF h) v ↔ MonX X (v h).1 := by
  simp only [monF, MonX, in_all, in_imp, in_mem, tr_atF t, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_fxF (k e : Fin n) (v : Fin n → X) : In' V X (fxF k e) v ↔ FxX X (v k).1 (v e).1 := by
  simp only [fxF, FxX, in_and, in_ex, in_all, in_imp, in_or, in_mem, in_eq, tr_atF t, tr_lcF t, tr_monF t, Fin.snoc_last, Fin.snoc_castSucc]
theorem tr_seqF (k α : Fin n) (v : Fin n → X) : In' V X (seqF k α) v ↔ SeqX X (v k).1 (v α).1 := by
  simp only [seqF, SeqX, in_and, in_ex, in_all, in_imp, in_mem, tr_atF t, tr_fxF t, tr_monF t, Fin.snoc_last, Fin.snoc_castSucc]

end Formulas

section Sound
variable {X : Set ZFSet.{u}} (t : Trans' X)
include t

/-- A strictly increasing relation of ordinals bounds the enumeration. -/
theorem enum_le {C : Set Ordinal.{u}} {h : ZFSet.{u}} (m : MonX X h) {o : Ordinal.{u}}
    (ex : ∀ a < o, ∃ z ∈ C, ZFSet.pair a.toZFSet z.toZFSet ∈ h ∧ a.toZFSet ∈ X ∧ z.toZFSet ∈ X) : ∀ a < o, ∀ z ∈ C, z.toZFSet ∈ X →
      ZFSet.pair a.toZFSet z.toZFSet ∈ h → enumOrd C a ≤ z := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro ha z hz zX p
  refine enumOrd_le_of_forall_lt hz fun b hb => ?_
  obtain ⟨y, y1, y2, y3, y4⟩ := ex b (hb.trans ha)
  obtain ⟨-, -, -, a3, -⟩ := ex a ha
  exact (ih b hb (hb.trans ha) y y1 y4 y2).trans_lt (zmem.mp (m ⟨_, y3⟩ ⟨_, a3⟩ ⟨_, y4⟩ ⟨_, zX⟩ y2 p (zmem.mpr hb)))

theorem FxX.fixC {κ : Ordinal.{u}} {e : ZFSet.{u}} (he : e ∈ X) (h : FxX X κ.toZFSet e) : ∃ o : Ordinal.{u}, e = o.toZFSet ∧ o ∈ fixC κ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨o, rfl, h4⟩ := h1.limC t he
  refine ⟨o, rfl, h4, zmem.mp h2, fun x hx => ?_⟩
  obtain ⟨⟨h, _⟩, k1, k2⟩ := h3 ⟨_, ord_in t he hx⟩ (zmem.mpr hx)
  have ex : ∀ a < Order.succ x, ∃ z ∈ {d : Ordinal.{u} | LimC d}, z < o ∧ ZFSet.pair a.toZFSet z.toZFSet ∈ h ∧ a.toZFSet ∈ X ∧ z.toZFSet ∈ X := by
    intro a ha
    have aX := ord_in t he ((Order.lt_succ_iff.mp ha).trans_lt hx)
    obtain ⟨⟨z, zX⟩, z1, z2, z3⟩ := k1 ⟨_, aX⟩ ((Order.lt_succ_iff.mp ha).lt_or_eq.imp zmem.mpr fun e => congrArg Ordinal.toZFSet e)
    obtain ⟨z, rfl, z4⟩ := z3.limC t zX
    exact ⟨z, z4, zmem.mp z2, z1, aX, zX⟩
  obtain ⟨z, z1, z2, z3, -, z4⟩ := ex x (Order.lt_succ x)
  exact (enum_le t k2 (fun a ha => by obtain ⟨z, h1, -, h2⟩ := ex a ha; exact ⟨z, h1, h2⟩) x (Order.lt_succ x) z z1 z4 z3).trans_lt z2

/-- **If X has such a function, then the true enumeration below α is bounded by the ordinals of X.** -/
theorem SeqX.bound {κ α : Ordinal.{u}} (hα : α.toZFSet ∈ X) (h : SeqX X κ.toZFSet α.toZFSet) : ∀ a < α, ∃ z : Ordinal.{u}, z.toZFSet ∈ X ∧ enumOrd (fixC κ) a ≤ z := by
  obtain ⟨⟨h, _⟩, k1, k2⟩ := h
  have ex : ∀ a < α, ∃ z ∈ fixC κ, ZFSet.pair a.toZFSet z.toZFSet ∈ h ∧ a.toZFSet ∈ X ∧ z.toZFSet ∈ X := by
    intro a ha
    have aX := ord_in t hα ha
    obtain ⟨⟨z, zX⟩, z1, z2⟩ := k1 ⟨_, aX⟩ (zmem.mpr ha)
    obtain ⟨z, rfl, z3⟩ := z2.fixC t zX
    exact ⟨z, z3, z1, aX, zX⟩
  intro a ha
  obtain ⟨z, z1, z2, -, z3⟩ := ex a ha
  exact ⟨z, z3, enum_le t k2 ex a ha z z1 z3 z2⟩

end Sound

section Complete
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {σ : Ordinal.{u}} (hσ : Order.IsSuccLimit σ)

theorem IsGr.mon {C : Set Ordinal.{u}} (hC : ¬ BddAbove C) {h : ZFSet.{u}} {a : Ordinal.{u}} (g : IsGr C h a) (X : Set ZFSet.{u}) : MonX X h := by
  intro x x' y y' m m' l
  obtain ⟨b, -, e⟩ := (g _).mp m
  obtain ⟨b', -, e'⟩ := (g _).mp m'
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp e
  obtain ⟨h3, h4⟩ := ZFSet.pair_inj.mp e'
  rw [h1, h3] at l
  rw [h2, h4]
  exact zmem.mpr (enumOrd_strictMono hC (zmem.mp l))

include hV

/-- The enumeration of the closed limits of closed ordinals is in the levels. -/
theorem lam_graph {x : Ordinal.{u}} {τ : Ordinal.{u}} (hτ : Order.IsSuccLimit τ) (hx : ∀ y < x, lam y < τ) : ∃ h ∈ Lev V (Order.succ τ), IsGr {d | LimC d} h x := by
  refine enum_mem limC_unbounded (fun c hc => hc.1.limit) (p := (0 : Ordinal.{u}).toZFSet) (fun c hc => (ord_mem _ _).mpr hc.1.zero) (lcF 1) ?_ x τ hτ
    ((ord_mem _ _).mpr hτ.bot_lt) hx
  intro σ hσ v _
  refine (tr_lcF (lev_transitive (V := V) σ) 1 v).trans ⟨fun h => ?_, fun ⟨o, h1, h2⟩ => ?_⟩
  · obtain ⟨o, h1, h2⟩ := h.limC (lev_transitive (V := V) σ) (v 1).2; exact ⟨o, h2, h1⟩
  · have := (v 1).2
    rw [h2] at this ⊢
    exact lcX_lev hV hσ h1 ((ord_mem _ _).mp this)

include hσ

/-- **The members of `fixC κ` below a limit σ have certificates in L_σ[V].** -/
theorem fxX_lev {e : Ordinal.{u}} (he : e ∈ fixC κ) (h : e < σ) : FxX (Lev V σ) κ.toZFSet e.toZFSet := by
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨lcX_lev hV hσ h1 h, zmem.mpr h2, fun ⟨x, _⟩ hx => ?_⟩
  obtain ⟨x, h4, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  replace hx := h4
  have hx' := h1.1.limit.succ_lt hx
  obtain ⟨G, G1, G2⟩ := lam_graph hV (x := Order.succ x) (lam_mem (Order.succ x)).1.limit fun y hy => lam_mono hy
  refine ⟨⟨G, lev_mono ((Order.succ_le_of_lt (h3 _ hx')).trans h.le) G1⟩, fun ⟨a, _⟩ ha => ?_, G2.mon limC_unbounded _⟩
  have ha : a ∈ x.toZFSet ∨ a = x.toZFSet := ha
  obtain ⟨a, l, rfl⟩ : ∃ b ≤ x, a = b.toZFSet := by
    rcases ha with ha | rfl
    · obtain ⟨b, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha; exact ⟨b, l.le, rfl⟩
    · exact ⟨x, le_rfl, rfl⟩
  have la := h3 a (l.trans_lt hx)
  exact ⟨⟨_, (ord_mem _ _).mpr (la.trans h)⟩, (G2 _).mpr ⟨a, Order.lt_succ_iff.mpr l, rfl⟩, zmem.mpr la, lcX_lev hV hσ (lam_mem a) (la.trans h)⟩

/-- **The enumeration of `fixC κ` below α is in L_σ[V]**, with all certificates, for each limit σ above the value at α. -/
theorem seqX_lev {α : Ordinal.{u}} (h : enumOrd (fixC κ) α < σ) : SeqX (Lev V σ) κ.toZFSet α.toZFSet := by
  have nb := fixC_unbounded κ
  obtain ⟨G, G1, G2⟩ := enum_mem (V := V) nb (fun c hc => hc.1.1.limit) (p := κ.toZFSet) (fun c hc => (ord_mem _ _).mpr hc.2.1) (fxF 0 1) (by
    intro σ hσ v hv
    have t := lev_transitive (V := V) σ
    refine (tr_fxF t 0 1 v).trans ⟨fun h => ?_, fun ⟨o, h1, h2⟩ => ?_⟩
    · rw [hv] at h
      obtain ⟨o, h1, h2⟩ := h.fixC t (v 1).2; exact ⟨o, h2, h1⟩
    · have := (v 1).2
      rw [h2] at this
      rw [hv, h2]
      exact fxX_lev hV hσ h1 ((ord_mem _ _).mp this)) α _ (enumOrd_mem nb α).1.1.limit ((ord_mem _ _).mpr (enumOrd_mem nb α).2.1) fun y hy => enumOrd_strictMono nb hy
  refine ⟨⟨G, lev_mono (Order.succ_le_of_lt h) G1⟩, fun ⟨a, _⟩ ha => ?_, G2.mon nb _⟩
  obtain ⟨a, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have la := (enumOrd_strictMono nb l).trans h
  exact ⟨⟨_, (ord_mem _ _).mpr la⟩, (G2 _).mpr ⟨a, l, rfl⟩, fxX_lev hV hσ (enumOrd_mem nb a) la⟩

end Complete
end Cert
end LogicUnity.CrossRepo.MainCoitPart
