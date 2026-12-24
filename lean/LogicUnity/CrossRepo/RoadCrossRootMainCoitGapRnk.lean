import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapCalc

/-!
# Two recursions in L[V]

`exists_rnk`: D a definable relation D x r x' between elements x, x' of X and r of Q; X, Q in L[V]. Say that x **has a rank** if there is r such that all x' with D x r x' have smaller ranks. There is a set ρ in L[V] of pairs (x, o) that gives such ranks to all x that can have one:
if x has no rank in ρ, then for each r there is x' with D x r x' and without a rank.

`exists_ord`: a relation R in L[V] that is well-founded on X has a rank function in L[V].

`exists_diag`: **for a definable relation B there is S ⊆ κ in L[V] with ξ ∈ S iff not B ξ (S ∩ ξ), for all ξ < κ.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap
variable {V : Set ZFSet.{u}}

/-- ρ gives ranks below β. -/
def Rkg (D : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (X Q β ρ : ZFSet.{u}) : Prop :=
  ∀ w ∈ ρ, ∃ x ∈ X, ∃ o ∈ β, w = ZFSet.pair x o ∧ ∃ r ∈ Q, ∀ x' ∈ X, D x r x' → ∃ o' ∈ o, ZFSet.pair x' o' ∈ ρ

theorem Rkg.mono {D : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {X Q β β' ρ : ZFSet.{u}} (h : Rkg D X Q β ρ) (l : β ⊆ β') : Rkg D X Q β' ρ := fun w hw => by
  obtain ⟨x, hx, o, ho, k⟩ := h w hw; exact ⟨x, hx, o, l ho, k⟩

theorem ord_sub {a b : Ordinal.{u}} (h : a ≤ b) : (a.toZFSet : ZFSet.{u}) ⊆ b.toZFSet := fun z hz => by
  obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hc.trans_le h)

theorem exists_rnk {D : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hD : Ev V 3 fun v => D (v 0) (v 1) (v 2)) {X Q : ZFSet.{u}} (hX : InL V X) (hQ : InL V Q) :
    ∃ ρ β, InL V ρ ∧ Rkg D X Q (Ordinal.toZFSet β) ρ ∧ ∀ x ∈ X, (∀ o, ZFSet.pair x o ∉ ρ) → ∀ r ∈ Q, ∃ x' ∈ X, D x r x' ∧ ∀ o, ZFSet.pair x' o ∉ ρ := by
  classical
  let Ok (x : ZFSet.{u}) (β : Ordinal.{u}) : Prop := ∃ ρ ∈ Lev V β, Rkg D X Q β.toZFSet ρ ∧ ∃ o, ZFSet.pair x o ∈ ρ
  have okm {x} {β β' : Ordinal.{u}} (l : β ≤ β') (h : Ok x β) : Ok x β' := by
    obtain ⟨ρ, h1, h2, h3⟩ := h; exact ⟨ρ, lev_mono l h1, h2.mono (ord_sub l), h3⟩
  let f (x : {x // x ∈ X}) : Ordinal.{u} := if h : ∃ β, Ok x.1 β then h.choose else 0
  have sm : Small.{u} {x // x ∈ X} := inferInstance
  let β := ⨆ x, f x
  have fb {x : ZFSet.{u}} (hx : x ∈ X) (h : ∃ β, Ok x β) : Ok x β := by
    refine okm (le_ciSup (f := f) (Ordinal.bddAbove_of_small) ⟨x, hx⟩) ?_
    simp only [f, dif_pos h]; exact h.choose_spec
  have dR {β : Ordinal.{u}} : Ev V 1 fun v => Rkg D X Q β.toZFSet (v 0) := by
    unfold Rkg
    evt
    refine hD.sub3 ?_ ?_ ?_ <;> evt
  obtain ⟨ρ, hρ, e, form⟩ := Ev.graph (P := fun x o => ∃ ρ ∈ lz V β, Rkg D X Q β.toZFSet ρ ∧ ZFSet.pair x o ∈ ρ) (by evt; exact dR.sub1 (Tm.var _)) hX (inl_ord β)
  have el {ρ' : ZFSet.{u}} (h1 : ρ' ∈ Lev V β) (h2 : Rkg D X Q β.toZFSet ρ') {x o} (h : ZFSet.pair x o ∈ ρ') : ZFSet.pair x o ∈ ρ := by
    obtain ⟨x', hx', o', ho', e', -⟩ := h2 _ h
    obtain ⟨rfl, rfl⟩ := pair_iff.mp e'
    exact (e _ _).mpr ⟨hx', ho', ρ', (mem_lz _ _).mpr h1, h2, h⟩
  have R : Rkg D X Q β.toZFSet ρ := by
    intro w hw
    obtain ⟨x, hx, o, ho, rfl⟩ := form w hw
    obtain ⟨-, -, ρ', h1, h2, h3⟩ := (e _ _).mp hw
    obtain ⟨x', -, o', -, e', r, hr, k⟩ := h2 _ h3
    obtain ⟨rfl, rfl⟩ := pair_iff.mp e'
    refine ⟨x, hx, o, ho, rfl, r, hr, fun x' hx' d => ?_⟩
    obtain ⟨o', ho', m⟩ := k x' hx' d
    exact ⟨o', ho', el ((mem_lz _ _).mp h1) h2 m⟩
  refine ⟨ρ, β, hρ, R, fun x hx no r hr => ?_⟩
  by_contra all
  push Not at all
  have hx0 := hX.up hx
  -- one more pair
  obtain ⟨ρ', hρ', e', form'⟩ := Ev.graph (V := V) (P := fun x' o => ZFSet.pair x' o ∈ ρ ∨ x' = x ∧ o = β.toZFSet) (by evt) hX (inl_ord (Order.succ β))
  have up {x' o} (h : ZFSet.pair x' o ∈ ρ) : ZFSet.pair x' o ∈ ρ' := (e' _ _).mpr ⟨((e _ _).mp h).1, ord_sub (Order.le_succ β) ((e _ _).mp h).2.1, .inl h⟩
  have R' : Rkg D X Q (Order.succ β).toZFSet ρ' := by
    intro w hw
    obtain ⟨x', hx', o, ho, rfl⟩ := form' w hw
    rcases ((e' _ _).mp hw).2.2 with h | ⟨rfl, rfl⟩
    · obtain ⟨x1, -, o1, -, e1, r, hr, k⟩ := R _ h
      obtain ⟨rfl, rfl⟩ := pair_iff.mp e1
      exact ⟨x', hx', o, ho, rfl, r, hr, fun z hz d => (k z hz d).imp fun _ h => ⟨h.1, up h.2⟩⟩
    · refine ⟨x', hx', _, ho, rfl, r, hr, fun z hz d => ?_⟩
      obtain ⟨o, h⟩ := all z hz d
      exact ⟨o, ((e _ _).mp h).2.1, up h⟩
  obtain ⟨a, ha⟩ := hρ'
  have : Ok x (max a (Order.succ β)) := ⟨ρ', lev_mono (le_max_left _ _) ha, R'.mono (ord_sub (le_max_right _ _)), β.toZFSet,
    (e' _ _).mpr ⟨hx, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ β), .inr ⟨rfl, rfl⟩⟩⟩
  obtain ⟨ρ1, h1, h2, o, h3⟩ := fb hx ⟨_, this⟩
  exact no o (el h1 h2 h3)

/-- F gives ordinals to all elements of X, and smaller ones to R-smaller elements. -/
def OrF (X R F : ZFSet.{u}) : Prop := (∀ x ∈ X, ∃ o, ZFSet.pair x o ∈ F) ∧ ∀ x o, ZFSet.pair x o ∈ F → x ∈ X ∧ o.IsOrdinal ∧ ∀ y ∈ X, ZFSet.pair y x ∈ R → ∃ o' ∈ o, ZFSet.pair y o' ∈ F

/-- **A rank function in L[V]**, or a subset of X in L[V] without a least element. -/
theorem exists_ord {X R : ZFSet.{u}} (hX : InL V X) (hR : InL V R) : (∃ F, InL V F ∧ OrF X R F) ∨ ∃ s, InL V s ∧ s ⊆ X ∧ (∃ x, x ∈ s) ∧ ∀ x ∈ s, ∃ y ∈ s, ZFSet.pair y x ∈ R := by
  have h1 := inl_ord (V := V) (1 : Ordinal.{u})
  obtain ⟨ρ, β, hρ, k, m⟩ := exists_rnk (V := V) (D := fun x _ y => ZFSet.pair y x ∈ R) (by evt) hX h1
  have k' {x o} (h : ZFSet.pair x o ∈ ρ) : x ∈ X ∧ o ∈ β.toZFSet ∧ ∀ y ∈ X, ZFSet.pair y x ∈ R → ∃ o' ∈ o, ZFSet.pair y o' ∈ ρ := by
    obtain ⟨x', hx', o', ho', e', r, -, k⟩ := k _ h
    obtain ⟨rfl, rfl⟩ := pair_iff.mp e'
    exact ⟨hx', ho', k⟩
  by_cases h : ∀ x ∈ X, ∃ o, ZFSet.pair x o ∈ ρ
  · refine .inl ⟨ρ, hρ, h, fun x o hx => ⟨(k' hx).1, ?_, (k' hx).2.2⟩⟩
    obtain ⟨a, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (k' hx).2.1
    exact ZFSet.isOrdinal_toZFSet a
  · push Not at h
    obtain ⟨x0, hx0, no⟩ := h
    obtain ⟨s, hs, es⟩ := Ev.sep (V := V) (P := fun x => ¬ ∃ o ∈ β.toZFSet, ZFSet.pair x o ∈ ρ) (by evt) hX
    refine .inr ⟨s, hs, fun x hx => ((es x).mp hx).1, ⟨x0, (es _).mpr ⟨hx0, fun ⟨o, _, h⟩ => no o h⟩⟩, fun x hx => ?_⟩
    obtain ⟨hx, no⟩ := (es x).mp hx
    obtain ⟨y, hy, d, no'⟩ := m x hx (fun o h => no ⟨o, (k' h).2.1, h⟩) (0 : Ordinal.{u}).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one)
    exact ⟨y, (es y).mpr ⟨hy, fun ⟨o, _, h⟩ => no' o h⟩, d⟩

/-- **The diagonal set.** -/
theorem exists_diag {B : ZFSet.{u} → ZFSet.{u} → Prop} (hB : Ev V 2 fun v => B (v 0) (v 1)) (κ : Ordinal.{u}) :
    ∃ S, InL V S ∧ S ⊆ κ.toZFSet ∧ ∀ ξ < κ, ∀ s : ZFSet.{u}, (∀ z, z ∈ s ↔ z ∈ S ∧ z ∈ ξ.toZFSet) → (ξ.toZFSet ∈ S ↔ ¬ B ξ.toZFSet s) := by
  let P : Ordinal.{u} → Prop := (wellFounded_lt (α := Ordinal.{u})).fix fun ξ r => ¬ B ξ.toZFSet (ZFSet.sep (fun z => ∃ (a : Ordinal.{u}) (h : a < ξ), z = a.toZFSet ∧ r a h) ξ.toZFSet)
  have Pe (ξ) : P ξ = ¬ B ξ.toZFSet (ZFSet.sep (fun z => ∃ (a : Ordinal.{u}) (_ : a < ξ), z = a.toZFSet ∧ P a) ξ.toZFSet) := (wellFounded_lt (α := Ordinal.{u})).fix_eq _ ξ
  let s (ξ : Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (fun z => ∃ (a : Ordinal.{u}) (_ : a < ξ), z = a.toZFSet ∧ P a) ξ.toZFSet
  have ms {ξ : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ s ξ ↔ ∃ a < ξ, z = a.toZFSet ∧ P a := by
    refine ZFSet.mem_sep.trans ⟨fun ⟨_, a, h, k⟩ => ⟨a, h, k⟩, fun ⟨a, h, e, k⟩ => ⟨e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h, a, h, e, k⟩⟩
  have mo {ξ a : Ordinal.{u}} : a.toZFSet ∈ s ξ ↔ a < ξ ∧ P a := by
    rw [ms]; exact ⟨fun ⟨b, h, e, k⟩ => Ordinal.toZFSet_injective e ▸ ⟨h, k⟩, fun ⟨h, k⟩ => ⟨a, h, rfl, k⟩⟩
  have cut {ξ η : Ordinal.{u}} (l : η ≤ ξ) {t : ZFSet.{u}} (h : ∀ z, z ∈ t ↔ z ∈ s ξ ∧ z ∈ η.toZFSet) : t = s η := by
    ext z
    rw [h, ms, ms]
    constructor
    · rintro ⟨⟨a, -, rfl, k⟩, h⟩; exact ⟨a, Ordinal.toZFSet_mem_toZFSet_iff.mp h, rfl, k⟩
    · rintro ⟨a, h, rfl, k⟩; exact ⟨⟨a, h.trans_le l, rfl, k⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩
  -- the part below ξ is in L[V]
  have inl (ξ : Ordinal.{u}) : InL V (s ξ) := by
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
    choose f hf using ih
    let a := ⨆ x : Iio ξ, f x.1 x.2
    have ha (η) (h : η < ξ) : s η ∈ lz V a := (mem_lz _ _).mpr (lev_mono (le_ciSup (f := fun x : Iio ξ => f x.1 x.2) (Ordinal.bddAbove_of_small) ⟨η, h⟩) (hf η h))
    -- t is the part below x
    let Rc (x t : ZFSet.{u}) : Prop := (∀ z ∈ t, z ∈ x) ∧ ∀ y ∈ x, ∀ t' ∈ lz V a, (∀ z ∈ t', z ∈ t ∧ z ∈ y) → (∀ z ∈ t, z ∈ y → z ∈ t') → (y ∈ t ↔ ¬ B y t')
    have dRc : Ev V 2 fun v => Rc (v 0) (v 1) := by
      refine Ev.and ?_ ?_ <;> evt
      refine hB.sub2 ?_ ?_ <;> evt
    have rc1 (η) (h : η < ξ) : Rc η.toZFSet (s η) := by
      refine ⟨fun z hz => ?_, fun y hy t' _ h1 h2 => ?_⟩
      · obtain ⟨b, hb, rfl, -⟩ := ms.mp hz; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
      · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        rw [cut hb.le (t := t') fun z => ⟨h1 z, fun h => h2 z h.1 h.2⟩, mo, Pe]
        exact and_iff_right hb
    have rc2 (η) (h : η < ξ) (t : ZFSet.{u}) (R : Rc η.toZFSet t) : t = s η := by
      have key : ∀ b < η, b.toZFSet ∈ t ↔ P b := by
        intro b
        induction b using WellFoundedLT.induction with
        | ind b ih =>
        intro hb
        rw [R.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) (s b) (ha b (hb.trans h)) (fun z hz => ?_) (fun z hz hz' => ?_), Pe]
        · obtain ⟨c, hc, rfl, k⟩ := ms.mp hz
          exact ⟨(ih c hc (hc.trans hb)).mpr k, Ordinal.toZFSet_mem_toZFSet_iff.mpr hc⟩
        · obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz'
          exact mo.mpr ⟨hc, (ih c hc (hc.trans hb)).mp hz⟩
      ext z
      constructor
      · intro hz
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (R.1 z hz)
        exact mo.mpr ⟨hb, (key b hb).mp hz⟩
      · intro hz
        obtain ⟨b, hb, rfl, k⟩ := ms.mp hz
        exact (key b hb).mpr k
    obtain ⟨y, hy, ey⟩ := Ev.sep (V := V) (P := fun x => ∃ t ∈ lz V a, Rc x t ∧ ¬ B x t) (by evt) (inl_ord ξ)
    have : y = s ξ := by
      ext z
      rw [ey, ms]
      constructor
      · rintro ⟨hz, t, -, h1, h2⟩
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        rw [rc2 b hb t h1] at h2
        exact ⟨b, hb, rfl, by rw [Pe]; exact h2⟩
      · rintro ⟨b, hb, rfl, k⟩
        rw [Pe] at k
        exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, s b, ha b hb, rc1 b hb, k⟩
    exact this ▸ hy
  refine ⟨s κ, inl κ, fun z hz => ?_, fun ξ hξ t ht => ?_⟩
  · obtain ⟨b, hb, rfl, -⟩ := ms.mp hz; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
  · rw [cut hξ.le ht, mo, Pe]; exact and_iff_right hξ

end Gap
end LogicUnity.CrossRepo.MainCoitPart
