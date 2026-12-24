import LogicUnity.CrossRepo.RoadCrossRootMainPlainJCert

/-!
# Recursion inside a hierarchy

`Sys F K`: K is an increasing sequence of sets with K (α+1) = F (K α) and unions at limits. M is a hierarchy as in `Hi`, for which the relation y ∈ F u is definable over M γ, γ a limit of
limits, and F u ⊆ M γ for u ∈ M γ. `rec_sub`: **then K δ ⊆ M δ for every δ with ω·δ = δ.**

For the proof let Y α be the set of all K β, β < α. `Good`: a condition on Y without ordinals that holds exactly for the sets Y α (`good_sound`, `good_init`, `isY_good`). By induction Y α is an
element of M (ω²·(α+1)) (`exists_Y`); at a limit it is defined over M (ω²·α) as the union of the good sets, if necessary cut off at K α.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal
open MainCoitPart (Df)
open MainCoitPart.Rel (Dl Trans')

set_option autoImplicit false

universe u

variable {V : Set ZFSet.{u}} {n : ℕ}

structure Sys (F : ZFSet.{u} → Set ZFSet.{u}) (K : Ordinal.{u} → Set ZFSet.{u}) : Prop where
  sets : ∀ β, ∃ u, S u (K β)
  succ : ∀ {β u}, S u (K β) → ∀ y, y ∈ F u ↔ y ∈ K (Order.succ β)
  mem : ∀ {α y}, y ∈ K α ↔ ∃ β < α, y ∈ K (Order.succ β)
  self : ∀ {β u}, S u (K β) → u ∈ K (Order.succ β)

namespace Sys
variable {F : ZFSet.{u} → Set ZFSet.{u}} {K : Ordinal.{u} → Set ZFSet.{u}} (Q : Sys F K)
include Q

theorem mono {α β : Ordinal.{u}} (h : α ≤ β) : K α ⊆ K β := fun y hy => by
  obtain ⟨b, hb, k⟩ := Q.mem.mp hy; exact Q.mem.mpr ⟨b, hb.trans_le h, k⟩

/-- K β ∈ K α iff β < α. -/
theorem mem_iff {α β : Ordinal.{u}} {u : ZFSet.{u}} (h : S u (K β)) : u ∈ K α ↔ β < α := by
  refine ⟨fun k => not_le.mp fun l => ?_, fun l => Q.mono (Order.succ_le_of_lt l) (Q.self h)⟩
  exact ZFSet.mem_irrefl u ((h u).mpr (Q.mono l k))

theorem inj {α β : Ordinal.{u}} {u : ZFSet.{u}} (h : S u (K α)) (k : S u (K β)) : α = β := by
  refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
  · exact ZFSet.mem_irrefl u ((h u).mpr ((Q.mem_iff k).mpr l))
  · exact ZFSet.mem_irrefl u ((k u).mpr ((Q.mem_iff h).mpr l))

theorem le_rank (β : Ordinal.{u}) : ∀ u, S u (K β) → β ≤ u.rank := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    refine fun u h => le_of_forall_lt fun b hb => ?_
    obtain ⟨w, hw⟩ := Q.sets b
    exact (ih b hb w hw).trans_lt (ZFSet.rank_lt_of_mem ((h w).mpr ((Q.mem_iff hw).mpr hb)))
end Sys

/-- The set Y consists of levels K β, for an initial segment of ordinals β; said without ordinals, with all quantifiers over X. -/
def Good (F : ZFSet.{u} → Set ZFSet.{u}) (X : Set ZFSet.{u}) (Y : ZFSet.{u}) : Prop := ∀ z : X, z.1 ∈ Y →
  (∀ w : X, w.1 ∈ Y → w.1 ∈ z.1 → ∀ x : X, x.1 ∈ F w.1 → x.1 ∈ z.1) ∧ ∀ x : X, x.1 ∈ z.1 → ∃ w : X, w.1 ∈ Y ∧ w.1 ∈ z.1 ∧ x.1 ∈ F w.1

/-- Y is the set of all K β, β < α. -/
def IsY (K : Ordinal.{u} → Set ZFSet.{u}) (Y : ZFSet.{u}) (α : Ordinal.{u}) : Prop := ∀ u, u ∈ Y ↔ ∃ β < α, S u (K β)

/-- What M γ must know about F. -/
structure Knows (V : Set ZFSet.{u}) (F : ZFSet.{u} → Set ZFSet.{u}) (X : Set ZFSet.{u}) : Prop where
  sub : ∀ u ∈ X, F u ⊆ X
  df : Dl V X 2 fun v => (v 0).1 ∈ F (v 1).1

section One
variable {F : ZFSet.{u} → Set ZFSet.{u}} {K : Ordinal.{u} → Set ZFSet.{u}} (Q : Sys F K) {X : Set ZFSet.{u}} (N : Nice V X) (k : Knows V F X)

include k in
theorem Knows.at {a b : (Fin n → X) → X} (ha : ∃ i, ∀ v, a v = v i) (hb : ∃ i, ∀ v, b v = v i) : Dl V X n fun v => (a v).1 ∈ F (b v).1 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact (Df.rename k.df ![i, j]).congr fun v => by rw [hi, hj]; rfl

include k in
theorem df_good (i : Fin n) : Dl V X n fun v => Good F X (v i).1 := by
  unfold Good
  dl k
  all_goals exact k.at ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩

include Q N k in
theorem good_sound {Y : ZFSet.{u}} (hY : Y ∈ X) (g : Good F X Y) (z : ZFSet.{u}) : z ∈ Y → ∃ α, S z (K α) := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro hz
    have zX := N.tr _ hY _ hz
    obtain ⟨g1, g2⟩ := g ⟨z, zX⟩ hz
    let I : Set Ordinal.{u} := {β | ∃ w ∈ z, w ∈ Y ∧ S w (K β)}
    let α := sInf {a | ∀ β ∈ I, β < a}
    have hα : ∀ β ∈ I, β < α := csInf_mem (s := {a | ∀ β ∈ I, β < a}) ⟨z.rank, fun β ⟨w, h1, _, h3⟩ => (Q.le_rank β w h3).trans_lt (ZFSet.rank_lt_of_mem h1)⟩
    refine ⟨α, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨w, h1, h2, h3⟩ := g2 ⟨x, N.tr _ zX _ hx⟩ hx
      obtain ⟨β, hβ⟩ := ih w.1 h2 h1
      exact Q.mem.mpr ⟨β, hα β ⟨w.1, h2, h1, hβ⟩, (Q.succ hβ x).mp h3⟩
    · obtain ⟨β, hβ, hx⟩ := Q.mem.mp hx
      have : ∃ β' ∈ I, β ≤ β' := by
        by_contra no; push Not at no
        exact not_lt.mpr (csInf_le' (s := {a | ∀ β ∈ I, β < a}) no) hβ
      obtain ⟨β', ⟨w, h1, h2, h3⟩, l⟩ := this
      have wX := N.tr _ hY _ h2
      have xw : x ∈ F w := (Q.succ h3 x).mpr (Q.mono (Order.succ_le_succ l) hx)
      exact g1 ⟨w, wX⟩ h2 h1 ⟨x, k.sub w wX xw⟩ xw

include Q N k in
theorem good_init {Y : ZFSet.{u}} (hY : Y ∈ X) (g : Good F X Y) (α : Ordinal.{u}) : ∀ z ∈ Y, S z (K α) → ∀ β < α, ∀ u, S u (K β) → u ∈ Y := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro z hz hα β hβ u hu
    have zX := N.tr _ hY _ hz
    have uz : u ∈ z := (hα u).mpr ((Q.mem_iff hu).mpr hβ)
    obtain ⟨w, h1, h2, h3⟩ := (g ⟨z, zX⟩ hz).2 ⟨u, N.tr _ zX _ uz⟩ uz
    obtain ⟨β', hw⟩ := good_sound Q N k hY g w.1 h1
    have l1 : β ≤ β' := Order.lt_succ_iff.mp ((Q.mem_iff hu).mp ((Q.succ hw u).mp h3))
    have l2 : β' < α := (Q.mem_iff hw).mp ((hα _).mp h2)
    rcases l1.eq_or_lt with rfl | l
    · exact S.uniq hu hw ▸ h1
    · exact ih β' l2 w.1 h1 hw β l u hu

include Q in
theorem isY_good {Y : ZFSet.{u}} (tX : Trans' X) (hY : Y ∈ X) {α : Ordinal.{u}} (h : IsY K Y α) : Good F X Y := by
  intro z hz
  obtain ⟨β, hβ, kz⟩ := (h _).mp hz
  refine ⟨fun w hw wz x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨β', -, kw⟩ := (h _).mp hw
    exact (kz _).mpr (Q.mono (Order.succ_le_of_lt ((Q.mem_iff kw).mp ((kz _).mp wz))) ((Q.succ kw _).mp hx))
  · obtain ⟨β', l, k⟩ := Q.mem.mp ((kz _).mp hx)
    obtain ⟨w, kw⟩ := Q.sets β'
    have wY : w ∈ Y := (h _).mpr ⟨β', l.trans hβ, kw⟩
    exact ⟨⟨w, tX _ hY _ wY⟩, wY, (kz _).mpr ((Q.mem_iff kw).mpr l), (Q.succ kw _).mpr k⟩
end One

/-! ### Ordinals -/

theorem LL_mul {a : Ordinal.{u}} (h : 0 < a) : LL (ω * ω * a) := by
  have l : Order.IsSuccLimit (ω * a : Ordinal.{u}) := isSuccLimit_mul_left isSuccLimit_omega0 h
  rw [mul_assoc]
  refine ⟨isSuccLimit_mul_left isSuccLimit_omega0 l.bot_lt, fun b hb => ?_⟩
  obtain ⟨c, hc, k⟩ := (lt_mul_iff_of_isSuccLimit l).mp hb
  calc b + ω ≤ ω * c + ω := by gcongr
    _ = ω * Order.succ c := (mul_succ _ _).symm
    _ < ω * (ω * a) := (mul_lt_mul_iff_right₀ omega0_pos).mpr (l.succ_lt hc)

section Two
variable {F : ZFSet.{u} → Set ZFSet.{u}} {K M : Ordinal.{u} → Set ZFSet.{u}} (Q : Sys F K) (H : Hi V M) (kn : ∀ γ, LL γ → Knows V F (M γ))
include Q H kn

theorem exists_Y (α : Ordinal.{u}) : ∃ Y ∈ M (ω * ω * Order.succ α), IsY K Y α := by
  have w0 : (0 : Ordinal.{u}) < ω * ω := mul_pos omega0_pos omega0_pos
  have lt {a b : Ordinal.{u}} (h : a < b) : ω * ω * a < ω * ω * b := (mul_lt_mul_iff_right₀ w0).mpr h
  have pos (a : Ordinal.{u}) : 0 < Order.succ a := Order.bot_lt_succ a
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨∅, (H.nice (LL_mul (pos _)).lim).emp, fun u => ⟨fun h => absurd h (ZFSet.notMem_empty u), fun ⟨b, hb, _⟩ => absurd hb not_lt_zero⟩⟩
  | add_one α ih =>
    rw [← Order.succ_eq_add_one]
    obtain ⟨Y, hY, k⟩ := ih
    have g := LL_mul (pos α)
    have N := H.nice g.lim
    have kn := kn _ g
    obtain ⟨u, hu⟩ := Q.sets α
    obtain ⟨u', hu', k'⟩ := H.cut (ω * ω * Order.succ α) (fun x => ∃ w : M (ω * ω * Order.succ α), w.1 ∈ Y ∧ x ∈ F w.1) (by
      dl N
      all_goals exact kn.at ⟨0, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩)
    have e : u' = u := by
      ext x
      rw [k', hu x, Q.mem]
      constructor
      · rintro ⟨-, w, h1, h2⟩
        obtain ⟨β, hβ, kw⟩ := (k _).mp h1
        exact ⟨β, hβ, (Q.succ kw x).mp h2⟩
      · rintro ⟨β, hβ, h⟩
        obtain ⟨w, kw⟩ := Q.sets β
        have wY := (k _).mpr ⟨β, hβ, kw⟩
        have wX := N.tr _ hY _ wY
        have := (Q.succ kw x).mpr h
        exact ⟨kn.sub w wX this, ⟨w, wX⟩, wY, this⟩
    rw [e] at hu'
    have l := lt (Order.lt_succ (Order.succ α))
    have N' := H.nice (LL_mul (pos (Order.succ α))).lim
    obtain ⟨Y', hY', c⟩ := H.uni (LL_mul (pos (Order.succ α))).lim (H.mono l.le hY) (N'.sing (H.mono (Order.succ_le_of_lt l) hu'))
    refine ⟨Y', hY', fun x => (c x).trans ?_⟩
    rw [k x, ZFSet.mem_singleton]
    constructor
    · rintro (⟨β, hβ, h⟩ | rfl); exacts [⟨β, hβ.trans (Order.lt_succ α), h⟩, ⟨α, Order.lt_succ α, hu⟩]
    · rintro ⟨β, hβ, h⟩
      rcases (Order.lt_succ_iff.mp hβ).eq_or_lt with rfl | l
      · exact .inr (S.uniq h hu)
      · exact .inl ⟨β, l, h⟩
  | limit α lα ih =>
    have g := LL_mul lα.bot_lt
    have N := H.nice g.lim
    have kn := kn _ g
    have l := lt (Order.lt_succ α)
    have g' := LL_mul (pos α)
    have N' := H.nice g'.lim
    obtain ⟨Y, hY, k⟩ := H.cut (ω * ω * α) (fun z => ∃ Y' : M (ω * ω * α), Good F (M (ω * ω * α)) Y'.1 ∧ z ∈ Y'.1) (Df.ex (Df.and (df_good kn _) (by dl N)))
    have hY := H.mono (Order.succ_le_of_lt l) hY
    have low (β) (hβ : β < α) (u) (hu : S u (K β)) : u ∈ Y := by
      obtain ⟨Y', hY', k'⟩ := ih (Order.succ β) (lα.succ_lt hβ)
      have hY' := H.mono (show ω * ω * Order.succ (Order.succ β) ≤ ω * ω * α from mul_le_mul_right (Order.succ_le_of_lt (lα.succ_lt hβ)) _) hY'
      have uY : u ∈ Y' := (k' u).mpr ⟨β, Order.lt_succ β, hu⟩
      exact (k u).mpr ⟨N.tr _ hY' _ uY, ⟨Y', hY'⟩, isY_good Q N.tr hY' k', uY⟩
    by_cases c : ∀ z ∈ Y, ∃ β < α, S z (K β)
    · exact ⟨Y, hY, fun u => ⟨c u, fun ⟨β, hβ, h⟩ => low β hβ u h⟩⟩
    push Not at c
    obtain ⟨z, hz, no⟩ := c
    obtain ⟨-, Y', g1, h1⟩ := (k z).mp hz
    obtain ⟨β, hβ⟩ := good_sound Q N kn Y'.2 g1 z h1
    have αβ : α ≤ β := not_lt.mp fun l => no β l hβ
    obtain ⟨u, hu⟩ := Q.sets α
    have uY : u ∈ Y'.1 := by
      rcases αβ.eq_or_lt with rfl | l
      · exact S.uniq hβ hu ▸ h1
      · exact good_init Q N kn Y'.2 g1 β z h1 hβ α l u hu
    have uM : u ∈ M (ω * ω * Order.succ α) := H.mono l.le (N.tr _ Y'.2 _ uY)
    refine ⟨Y \ (Y \ u), N'.dif hY (N'.dif hY uM), fun x => ?_⟩
    rw [ZFSet.mem_sdiff, ZFSet.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      have xu : x ∈ u := by_contra fun h => h2 ⟨h1, h⟩
      obtain ⟨-, Y', g1, h1⟩ := (k x).mp h1
      obtain ⟨β, hβ⟩ := good_sound Q N kn Y'.2 g1 x h1
      exact ⟨β, (Q.mem_iff hβ).mp ((hu x).mp xu), hβ⟩
    · rintro ⟨β, hβ, h⟩
      exact ⟨low β hβ x h, fun k => k.2 ((hu x).mpr ((Q.mem_iff h).mpr hβ))⟩

/-- **K δ ⊆ M δ if ω·δ = δ.** -/
theorem rec_sub {δ : Ordinal.{u}} (hδ : ω * δ = δ) : K δ ⊆ M δ := by
  intro y hy
  obtain ⟨β, hβ, h⟩ := Q.mem.mp hy
  obtain ⟨u, hu⟩ := Q.sets β
  have p : 0 < δ := bot_lt_of_lt hβ
  have L : Order.IsSuccLimit δ := by rw [← hδ]; exact isSuccLimit_mul_left isSuccLimit_omega0 p
  obtain ⟨Y, hY, k⟩ := exists_Y Q H kn (Order.succ β)
  have g := LL_mul (Order.bot_lt_succ (Order.succ β))
  have uM := (H.nice g.lim).tr _ hY _ ((k u).mpr ⟨β, Order.lt_succ β, hu⟩)
  refine H.mono ?_ ((kn _ g).sub u uM ((Q.succ hu y).mpr h))
  calc ω * ω * Order.succ (Order.succ β) ≤ ω * ω * δ := by gcongr; exact Order.succ_le_of_lt (L.succ_lt hβ)
    _ = δ := by rw [mul_assoc, hδ, hδ]
end Two

end LogicUnity.CrossRepo.PlainMeas.Jh
