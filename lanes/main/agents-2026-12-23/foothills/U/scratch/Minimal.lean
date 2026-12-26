import LogicUnity.CrossRepo.RoadFoothillBaseRegion
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Family

/-!
# Order 1: a least covering is an exact copy

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

A finite pattern `ι` has an order and a relation `r` with four laws: reflexive, contained in `≤`,
transitive, and `r x y` for `x ≤ y ≤ z` if `r x z`. `R` is the relation `≤₁` over a base `P`.

* `exact`: let `𝓕` be a set of increasing maps from `ι` to a well-order that allows to put a copy
  below `f p` in the place of a piece of `f`. A least map in `𝓕` that keeps `r` in one direction keeps
  it in both.
* `order_alone`: over the order alone every finite pattern has an exact copy among the ordinals. So the
  four laws prove every true universal statement about `<` and `≤₁`, and copying says nothing more.
* `order_few`: if `≤₁` is weakened so that only sets with at most `N` points above the cut have to be
  copied, every pattern with at most `N + 1` points still has an exact copy.
* `universal`: over every base there are ordinals `κ`, beyond every ordinal and closed under a given
  function, with `κ ≤₁ β` for all `β ≥ κ`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsMinimal
open RoadFoothillBase.Jump RoadFoothillBase.Region

/-- The four laws of `≤₁`. -/
structure Laws {ι : Type*} [LinearOrder ι] (r : ι → ι → Prop) : Prop where
  refl : ∀ x, r x x
  le : ∀ x y, r x y → x ≤ y
  trans : ∀ x y z, r x y → r y z → r x z
  mid : ∀ x y z, r x z → x ≤ y → y ≤ z → r x y

variable {ι : Type*} [Finite ι] [LinearOrder ι] {r : ι → ι → Prop}
variable {M : Type*} [LinearOrder M] [WellFoundedLT M] {P : M → M → M → Prop} {R : M → M → Prop}

/-- What the main argument needs of `R`: three laws, and copies for sets of at most `N` points. -/
structure Cop (N : ℕ) (P : M → M → M → Prop) (R : M → M → Prop) : Prop where
  refl : ∀ α, R α α
  le : ∀ α β, R α β → α ≤ β
  mid : ∀ α β γ, R α β → α ≤ γ → γ ≤ β → R α γ
  copy : ∀ α β, R α β → ∀ n ≤ N, ∀ z : Fin n → M, (∀ a, z a < β) → ∃ w, Cp P R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

/-- `R` is the relation `≤₁` with copies only for sets with at most `N` points above the cut. -/
def ResN (N : ℕ) (P : M → M → M → Prop) (R : M → M → Prop) : Prop := ∀ α β, R α β ↔ α ≤ β ∧ ∀ (n : ℕ) (z : Fin n → M),
  Nat.card {a // α ≤ z a} ≤ N → (∀ a, z a < β) → ∃ w, Cp P R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

omit [WellFoundedLT M] in
theorem cop (h : ResP P R) (N : ℕ) : Cop N P R :=
  ⟨refl h, fun _ _ => le h, fun _ _ _ => h.mid, fun α β k n _ z hz => ((h α β).1 k).2 (Fin n) z hz⟩

omit [WellFoundedLT M] in
theorem copN {N : ℕ} (h : ResN N P R) : Cop N P R := by
  refine ⟨fun α => (h α α).2 ⟨le_rfl, fun n z _ hz => ⟨z, ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, hz, fun _ _ => rfl⟩⟩,
    fun α β k => ((h α β).1 k).1, fun α β γ k h1 h2 => (h α γ).2 ⟨h1, fun n z c hz => ((h α β).1 k).2 n z c fun a => (hz a).trans_le h2⟩,
    fun α β k n hn z hz => ((h α β).1 k).2 n z ?_ hz⟩
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simpa using hn)

/-- There is such a relation `≤₁` over every base. -/
theorem exists_resP : ∃ R, ResP P R := by
  classical
  let F : ∀ β : M, (∀ γ, γ < β → M → Prop) → M → Prop := fun β ih α => α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M), (∀ a, z a < β) →
    ∃ w, Cp P (fun x y => ∃ h : y < β, ih y h x) z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a
  let G : M → M → Prop := (wellFounded_lt (α := M)).fix F
  have hG : ∀ β, G β = F β fun γ _ => G γ := fun β => WellFounded.fix_eq _ _ _
  refine ⟨fun α β => G β α, fun α β => ?_⟩
  show G β α ↔ _
  rw [hG]
  refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun hz =>
    exists_congr fun w => and_congr_left fun h2 => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => ?_
  have e1 : (∃ h : z b < β, G (z b) (z a)) ↔ G (z b) (z a) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz b, h⟩⟩
  have e2 : (∃ h : w b < β, G (w b) (w a)) ↔ G (w b) (w a) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(h2.1 b).trans_le l, h⟩⟩
  exact iff_congr e1 e2

/-- There is such a relation for bounded copying, too. -/
theorem exists_resN (N : ℕ) : ∃ R, ResN N P R := by
  classical
  let F : ∀ β : M, (∀ γ, γ < β → M → Prop) → M → Prop := fun β ih α => α ≤ β ∧ ∀ (n : ℕ) (z : Fin n → M), Nat.card {a // α ≤ z a} ≤ N → (∀ a, z a < β) →
    ∃ w, Cp P (fun x y => ∃ h : y < β, ih y h x) z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a
  let G : M → M → Prop := (wellFounded_lt (α := M)).fix F
  have hG : ∀ β, G β = F β fun γ _ => G γ := fun β => WellFounded.fix_eq _ _ _
  refine ⟨fun α β => G β α, fun α β => ?_⟩
  show G β α ↔ _
  rw [hG]
  refine and_congr_right fun l => forall_congr' fun n => forall_congr' fun z => forall_congr' fun _ => forall_congr' fun hz =>
    exists_congr fun w => and_congr_left fun h2 => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b => ?_
  have e1 : (∃ h : z b < β, G (z b) (z a)) ↔ G (z b) (z a) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz b, h⟩⟩
  have e2 : (∃ h : w b < β, G (w b) (w a)) ↔ G (w b) (w a) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(h2.1 b).trans_le l, h⟩⟩
  exact iff_congr e1 e2

/-- **A least covering is exact.** Copies for sets with fewer points than the pattern are enough. -/
theorem exactN {N : ℕ} (hN : Nat.card ι ≤ N + 1) (hr : Laws r) (gen : ι → Prop) (h : Cop N P R) (𝓕 : Set (ι → M))
    (mono : ∀ f ∈ 𝓕, StrictMono f)
    (start : ∀ f ∈ 𝓕, ∀ p y, p < y → R (f p) (f y) → gen p)
    (swap : ∀ f ∈ 𝓕, ∀ p y, gen p → p < y → ∀ w : ι → M, (∀ a < y, ∀ b < y, f a < f b ↔ w a < w b) →
      (∀ a < y, ∀ b < y, ∀ d < y, P (f a) (f b) (f d) ↔ P (w a) (w b) (w d)) →
      (∀ z < y, w z < f p) → (∀ z < p, w z = f z) →
      ∃ g ∈ 𝓕, (∀ z < y, g z = w z) ∧ (∀ z, y ≤ z → gen z → g z = f z) ∧ ∀ z, g z ≤ f z)
    (f₀ : ι → M) (h0 : f₀ ∈ 𝓕) (hc : ∀ p y, r p y → R (f₀ p) (f₀ y)) :
    ∃ f ∈ 𝓕, (∀ z, f z ≤ f₀ z) ∧ ∀ p y, r p y ↔ R (f p) (f y) := by
  classical
  let S : Set (ι → M) := {f | f ∈ 𝓕 ∧ (∀ z, f z ≤ f₀ z) ∧ ∀ p y, r p y → R (f p) (f y)}
  obtain ⟨f, ⟨hf, hle, hcov⟩, hmin⟩ := (wellFounded_lt (α := ι → M)).has_min S ⟨f₀, h0, fun _ => le_rfl, hc⟩
  refine ⟨f, hf, hle, fun p y => ⟨hcov p y, fun hR => ?_⟩⟩
  by_contra hn
  have hpy : p < y := lt_of_le_of_ne ((mono f hf).le_iff_le.1 (h.le _ _ hR)) fun e => hn (e ▸ hr.refl p)
  -- the first point that `p` should not reach
  obtain ⟨u, ⟨pu, hu⟩, umin⟩ := (wellFounded_lt (α := ι)).has_min {u | p < u ∧ ¬ r p u} ⟨y, hpy, hn⟩
  have uy : u ≤ y := not_lt.1 (umin y ⟨hpy, hn⟩)
  have hRu : R (f p) (f u) := h.mid _ _ _ hR ((mono f hf) pu).le ((mono f hf).monotone uy)
  have hp : gen p := start f hf p u pu hRu
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {z // z < u}
  have hn : n ≤ N := by
    have h1 : Nat.card {z // z < u} = n := by rw [Nat.card_congr e]; simp
    have h2 : Nat.card {z // z < u} < Nat.card ι :=
      Finite.card_subtype_lt (x := u) (lt_irrefl u)
    omega
  obtain ⟨w', w1, w2, w3⟩ := h.copy _ _ hRu n hn (fun i => f (e.symm i).1) fun i => mono f hf (e.symm i).2
  let w : ι → M := fun z => if hz : z < u then w' (e ⟨z, hz⟩) else f z
  have hw : ∀ z (hz : z < u), w z = w' (e ⟨z, hz⟩) := fun z hz => dif_pos hz
  have v1 : ∀ a < u, ∀ b < u, f a < f b ↔ w a < w b := fun a ha b hb => by
    rw [hw a ha, hw b hb]; simpa using w1.1 (e ⟨a, ha⟩) (e ⟨b, hb⟩)
  have v2 : ∀ a < u, ∀ b < u, ∀ d < u, P (f a) (f b) (f d) ↔ P (w a) (w b) (w d) := fun a ha b hb d hd => by
    rw [hw a ha, hw b hb, hw d hd]; simpa using w1.2.1 (e ⟨a, ha⟩) (e ⟨b, hb⟩) (e ⟨d, hd⟩)
  have v3 : ∀ a < u, ∀ b < u, R (f a) (f b) ↔ R (w a) (w b) := fun a ha b hb => by
    rw [hw a ha, hw b hb]; simpa using w1.2.2 (e ⟨a, ha⟩) (e ⟨b, hb⟩)
  have v4 : ∀ a < u, w a < f p := fun a ha => by rw [hw a ha]; exact w2 _
  have v5 : ∀ a < p, w a = f a := fun a ha => by
    rw [hw a (ha.trans pu)]; simpa using w3 (e ⟨a, ha.trans pu⟩) (by simpa using mono f hf ha)
  obtain ⟨g, hg, g1, g2, g3⟩ := swap f hf p u hp pu w v1 v2 v4 v5
  have hgS : g ∈ S := by
    refine ⟨hg, fun z => (g3 z).trans (hle z), fun a b hab => ?_⟩
    rcases (hr.le _ _ hab).eq_or_lt with rfl | lab
    · exact h.refl _
    have hab' := hcov a b hab
    have ga : gen a := start f hf a b lab hab'
    rcases lt_or_ge a u with au | ua
    · rcases lt_or_ge b u with bu | ub
      · rw [g1 a au, g1 b bu]; exact (v3 a au b bu).1 hab'
      · rcases lt_or_ge a p with ap | pa
        · have e : g a = f a := (g1 a au).trans (v5 a ap)
          rw [e]; exact h.mid _ _ _ hab' (e ▸ (mono g hg lab).le) (g3 b)
        · refine absurd ?_ hu
          have h1 : r p a := by
            by_contra hh
            rcases pa.eq_or_lt with rfl | pa
            · exact hh (hr.refl _)
            · exact umin a ⟨pa, hh⟩ au
          exact hr.mid _ _ _ (hr.trans _ _ _ h1 hab) pu.le ub
    · have e := g2 a ua ga
      rw [e]; exact h.mid _ _ _ hab' (e ▸ (mono g hg lab).le) (g3 b)
  refine hmin g hgS (Pi.lt_def.2 ⟨g3, p, ?_⟩)
  rw [g1 p pu]; exact v4 p pu

theorem exact (hr : Laws r) (gen : ι → Prop) (h : ResP P R) (𝓕 : Set (ι → M))
    (mono : ∀ f ∈ 𝓕, StrictMono f)
    (start : ∀ f ∈ 𝓕, ∀ p y, p < y → R (f p) (f y) → gen p)
    (swap : ∀ f ∈ 𝓕, ∀ p y, gen p → p < y → ∀ w : ι → M, (∀ a < y, ∀ b < y, f a < f b ↔ w a < w b) →
      (∀ a < y, ∀ b < y, ∀ d < y, P (f a) (f b) (f d) ↔ P (w a) (w b) (w d)) →
      (∀ z < y, w z < f p) → (∀ z < p, w z = f z) →
      ∃ g ∈ 𝓕, (∀ z < y, g z = w z) ∧ (∀ z, y ≤ z → gen z → g z = f z) ∧ ∀ z, g z ≤ f z)
    (f₀ : ι → M) (h0 : f₀ ∈ 𝓕) (hc : ∀ p y, r p y → R (f₀ p) (f₀ y)) :
    ∃ f ∈ 𝓕, (∀ z, f z ≤ f₀ z) ∧ ∀ p y, r p y ↔ R (f p) (f y) :=
  exactN (Nat.le_succ _) hr gen (cop h _) 𝓕 mono start swap f₀ h0 hc

/-! ### Points that reach everything -/

open Ordinal in
/-- Over every base there are such points beyond every ordinal and closed under a given function. -/
theorem universal' {P : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop} {R : Ordinal.{0} → Ordinal.{0} → Prop}
    (h : ∀ α β, α ≤ β → (∀ (n : ℕ) (z : Fin n → Ordinal.{0}), (∀ a, z a < β) →
      ∃ w, Cp P R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a) → R α β) (g : Ordinal.{0} → Ordinal.{0}) (ξ : Ordinal.{0}) :
    ∃ κ, ξ < κ ∧ (∀ x < κ, g x < κ) ∧ ∀ β, κ ≤ β → R κ β := by
  classical
  -- one step: all diagrams over points below `α` that occur at all occur below `α'`
  have step : ∀ α : Ordinal.{0}, ∃ α', α < α' ∧ (∀ x < α, g x < α') ∧
      ∀ (n : ℕ) (z : Fin n → Ordinal.{0}), ∃ w, Cp P R z w ∧ (∀ a, w a < α') ∧ ∀ a, z a < α → w a = z a := by
    intro α
    let J : Type := Σ n : ℕ, (Fin n → Option α.ToType) × (Fin n → Fin n → Prop) × (Fin n → Fin n → Fin n → Prop) ×
      (Fin n → Fin n → Prop)
    let code : ∀ n : ℕ, (Fin n → Ordinal.{0}) → J := fun n z => ⟨n, fun a =>
      if hz : z a < α then some (Ordinal.ToType.mk ⟨z a, hz⟩) else none, fun a b => z a < z b, fun a b c => P (z a) (z b) (z c),
      fun a b => R (z a) (z b)⟩
    let pick : ∀ j : J, Fin j.1 → Ordinal.{0} := fun j => if hj : ∃ z, code j.1 z = j then hj.choose else fun _ => 0
    let F : (Σ j : J, Fin j.1) → Ordinal.{0} := fun q => Order.succ (pick q.1 q.2)
    let G : α.ToType → Ordinal.{0} := fun x => Order.succ (g (Ordinal.ToType.mk.symm x).1)
    refine ⟨max (Order.succ α) (max (iSup F) (iSup G)), (Order.lt_succ α).trans_le (le_max_left _ _), fun x hx => ?_, fun n z => ?_⟩
    · refine lt_of_lt_of_le ?_ ((le_max_right _ _).trans (le_max_right _ _))
      refine lt_of_lt_of_le (Order.lt_succ (g x)) ?_
      have := le_ciSup (Ordinal.bddAbove_of_small (s := Set.range G)) (Ordinal.ToType.mk ⟨x, hx⟩)
      simpa [G] using this
    · have hj : ∃ z', code n z' = code n z := ⟨z, rfl⟩
      have e1 : pick (code n z) = hj.choose := dif_pos hj
      have e2 := hj.choose_spec
      refine ⟨hj.choose, ?_, fun a => ?_, fun a ha => ?_⟩
      · generalize hj.choose = w at e2
        obtain ⟨-, h⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e2).2)
        obtain ⟨h1, h⟩ := Prod.mk.inj h
        obtain ⟨h2, h3⟩ := Prod.mk.inj h
        exact ⟨fun a b => (iff_of_eq (congrFun (congrFun h1 a) b)).symm,
          fun a b d => (iff_of_eq (congrFun (congrFun (congrFun h2 a) b) d)).symm,
          fun a b => (iff_of_eq (congrFun (congrFun h3 a) b)).symm⟩
      · refine lt_of_lt_of_le ?_ ((le_max_left _ _).trans (le_max_right _ _))
        have := le_ciSup (Ordinal.bddAbove_of_small (s := Set.range F)) ⟨code n z, a⟩
        refine lt_of_lt_of_le ?_ this
        simp only [F]; rw [e1]; exact Order.lt_succ _
      · generalize hj.choose = w at e2
        have h1 := congrFun (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e2).2)).1 a
        simp only [ha, dif_pos] at h1
        split_ifs at h1 with h2
        · simpa using h1
  choose s s1 s2 s3 using step
  let t : ℕ → Ordinal.{0} := fun n => s^[n] (Order.succ ξ)
  have t1 : ∀ n, t (n + 1) = s (t n) := fun n => Function.iterate_succ_apply' _ _ _
  have tm : StrictMono t := strictMono_nat_of_lt_succ fun n => by rw [t1]; exact s1 _
  have lt_iff : ∀ x, x < iSup t ↔ ∃ n, x < t n := fun x => Ordinal.lt_iSup_iff
  have tl : ∀ n, t n < iSup t := fun n => (lt_iff _).2 ⟨n + 1, tm (Nat.lt_succ_self n)⟩
  refine ⟨iSup t, (Order.lt_succ ξ).trans (tl 0), fun x hx => ?_, fun β hβ => h _ _ hβ fun m z hz => ?_⟩
  · obtain ⟨n, hn⟩ := (lt_iff x).1 hx
    exact ((s2 _ x hn).trans_eq (t1 n).symm).trans (tl _)
  · have : ∃ n, ∀ a, z a < iSup t → z a < t n := by
      have hh : ∀ a, ∃ n, z a < iSup t → z a < t n := fun a => by
        by_cases k : z a < iSup t
        · obtain ⟨n, hn⟩ := (lt_iff _).1 k; exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h k⟩
      choose n hn using hh
      obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
      exact ⟨N, fun a ha => (hn a ha).trans_le (tm.monotone (hN ⟨a, rfl⟩))⟩
    obtain ⟨n, hn⟩ := this
    obtain ⟨w, w1, w2, w3⟩ := s3 (t n) m z
    exact ⟨w, w1, fun a => ((w2 _).trans_eq (t1 n).symm).trans (tl _), fun a ha => w3 a (hn a ha)⟩

theorem universal {P : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop} {R : Ordinal.{0} → Ordinal.{0} → Prop}
    (h : ResP P R) (g : Ordinal.{0} → Ordinal.{0}) (ξ : Ordinal.{0}) :
    ∃ κ, ξ < κ ∧ (∀ x < κ, g x < κ) ∧ ∀ β, κ ≤ β → R κ β := by
  refine universal' (P := P) (fun α β l H => (h α β).2 ⟨l, fun A _ z hz => ?_⟩) g ξ
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨w, w1, w2, w3⟩ := H m (z ∘ e.symm) fun a => hz _
  refine ⟨w ∘ e, ?_, fun a => w2 _, fun a ha => ?_⟩
  · have := w1.comp e
    simpa [Function.comp_assoc] using this
  · have := w3 (e a) (by simpa using ha)
    simpa using this

/-! ### The order alone -/

theorem order_aux {N : ℕ} (hN : Nat.card ι ≤ N + 1) (hr : Laws r) {R : Ordinal.{0} → Ordinal.{0} → Prop}
    (h : Cop N (fun _ _ _ => False) R) (hu : ∀ ξ : Ordinal.{0}, ∃ κ, ξ < κ ∧ ∀ β, κ ≤ β → R κ β) :
    ∃ f : ι → Ordinal.{0}, StrictMono f ∧ ∀ p y, r p y ↔ R (f p) (f y) := by
  classical
  -- a chain of points that reach everything
  choose k k1 k3 using hu
  let c : ℕ → Ordinal.{0} := fun n => k^[n + 1] 0
  have c1 : ∀ n, c (n + 1) = k (c n) := fun n => Function.iterate_succ_apply' _ _ _
  have cm : StrictMono c := strictMono_nat_of_lt_succ fun n => by rw [c1]; exact k1 _
  have cr : ∀ n β, c n ≤ β → R (c n) β := fun n β hb => by
    cases n with
    | zero => exact k3 0 β hb
    | succ n => rw [c1] at hb ⊢; exact k3 _ β hb
  have := Fintype.ofFinite ι
  let q : ι → ℕ := fun z => (Finset.univ.filter (· < z)).card
  have qm : StrictMono q := fun a b hab => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.trans hab).2 ⟨a, by simpa using hab, by simp⟩)
  obtain ⟨f, hf, -, hf'⟩ := exactN hN hr (fun _ => True) h {f | StrictMono f} (fun f hf => hf) (fun _ _ _ _ _ _ => trivial)
    (fun f hf p y _ py w w1 _ w2 w3 => by
      refine ⟨fun z => if z < y then w z else f z, fun a b hab => ?_, fun z hz => by simp [hz],
        fun z hz _ => by simp [not_lt.2 hz], fun z => ?_⟩
      · by_cases hb : b < y
        · simp only [hb, hab.trans hb, if_true]; exact (w1 a (hab.trans hb) b hb).1 (hf hab)
        · by_cases ha : a < y
          · simp only [ha, hb, if_true, if_false]
            exact (w2 a ha).trans (hf (py.trans_le (not_lt.1 hb)))
          · simp only [ha, hb, if_false]; exact hf hab
      · by_cases hz : z < y
        · simp only [hz, if_true]
          rcases lt_or_ge z p with zp | pz
          · exact (w3 z zp).le
          · exact (w2 z hz).le.trans (StrictMono.monotone hf pz)
        · simp [hz])
    (c ∘ q) (cm.comp qm) fun p y hpy => cr _ _ ((cm.comp qm).monotone (hr.le _ _ hpy))
  exact ⟨f, hf, hf'⟩

/-- **Over the order alone every finite pattern with the four laws has an exact copy.** -/
theorem order_alone (hr : Laws r) {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP (fun _ _ _ => False) R) :
    ∃ f : ι → Ordinal.{0}, StrictMono f ∧ ∀ p y, r p y ↔ R (f p) (f y) :=
  order_aux (Nat.le_succ _) hr (cop h _) fun ξ => (universal h id ξ).imp fun _ k => ⟨k.1, k.2.2⟩

/-- **Copying `N` points is enough for patterns with `N + 1` points.** -/
theorem order_few {N : ℕ} (hN : Nat.card ι ≤ N + 1) (hr : Laws r) {R : Ordinal.{0} → Ordinal.{0} → Prop}
    (h : ResN N (fun _ _ _ => False) R) :
    ∃ f : ι → Ordinal.{0}, StrictMono f ∧ ∀ p y, r p y ↔ R (f p) (f y) :=
  order_aux hN hr (copN h) fun ξ => (universal' (fun α β l H => (h α β).2 ⟨l, fun n z _ hz => H n z hz⟩) id ξ).imp
    fun _ k => ⟨k.1, k.2.2⟩

omit [Finite ι] [WellFoundedLT M] in
/-- The relation `≤₁` over any base has the four laws, on every set of points. -/
theorem laws_of (h : ResP P R) (f : ι → M) (hf : StrictMono f) : Laws fun x y => R (f x) (f y) :=
  ⟨fun _ => refl h _, fun _ _ k => hf.le_iff_le.1 (le h k), fun _ _ _ => trans h,
    fun _ _ _ k h1 h2 => h.mid k (hf.monotone h1) (hf.monotone h2)⟩

#print axioms order_alone
#print axioms order_few
#print axioms exact
#print axioms universal
end LogicUnity.CrossRepo.RoadFoothillsMinimal
