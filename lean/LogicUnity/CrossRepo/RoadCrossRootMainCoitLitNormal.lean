import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitTup
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnLong

/-!
# A normal measure of L_δ[V], without numbers

`NormalAt V κ δ`: V is a family of subsets of κ, and for the sets and functions that are elements of L_δ[V] it is a normal measure on
κ. Nothing else is used in the definition.

`normalAt_iff`: for ample δ this is the assumption `IsMeasure` of `CoitInnMeas`. `numF_lev`, `numR_lev`: a function or a relation on κ
has a number below δ iff its graph is an element of L_δ[V]. The module `CoitLitClub` proves that V is κ-complete for sequences in
L_δ[V] (`NormalAt.complete`), and gives examples.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder
open Rel (Lev cls os Dl low)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- The x < κ with f(x) < x. -/
noncomputable def regr (κ : Ordinal.{u}) (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ y ∈ x, ZFSet.pair x y ∈ f) κ.toZFSet

/-- The x < κ with f(x) = a. -/
noncomputable def fiber (κ : Ordinal.{u}) (f : ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ZFSet.pair x a.toZFSet ∈ f) κ.toZFSet

/-- **V is a normal measure on κ for the sets and functions in L_δ[V].** For δ ≤ κ this is a weak condition, because L_δ[V] then has no
function on κ: the sets that contain a final segment of κ satisfy it for each limit κ (`normalAt_tails` in `CoitLitClub`). The words are
meant for κ < δ. -/
structure NormalAt (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}) : Prop where
  sub : ∀ x ∈ V, x ⊆ κ.toZFSet
  empty : ∅ ∉ V
  inter : ∀ x ∈ Lev V δ, ∀ y ∈ Lev V δ, x ∈ V → y ∈ V → x ∩ y ∈ V
  ultra : ∀ x ∈ Lev V δ, x ⊆ κ.toZFSet → x ∈ V ∨ κ.toZFSet \ x ∈ V
  tail : ∀ a < κ, ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet ∈ V
  normal : ∀ f ∈ Lev V δ, ZFSet.IsFunc κ.toZFSet κ.toZFSet f → regr κ f ∈ V → ∃ a < κ, fiber κ f a ∈ V

/-! ### Tuples in a level -/

theorem otup_lt {V : Set ZFSet.{u}} {a : Ordinal.{u}} : ∀ {n : ℕ} {s : Fin n → Ordinal.{u}}, otup s ∈ Lev V a → ∀ i, s i < a
  | 0, _, _, i => i.elim0
  | 1, s, h, i => by rw [Subsingleton.elim i 0]; exact (Rel.ord_mem _ _).mp h
  | n+2, s, h, i => by
    have t := Rel.lev_transitive (V := V) a
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (Rel.ord_mem _ _).mp (Rel.right_mem t h)
    · have : ztup (n := n+1) (fun i => (s i.castSucc).toZFSet) ∈ Lev V a := by
        refine t _ (t _ h {ztup (n := n+1) (fun i => (s i.castSucc).toZFSet)} ?_) _ (ZFSet.mem_singleton.mpr rfl)
        change _ ∈ ZFSet.pair _ _
        rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
      exact otup_lt (n := n+1) (s := fun i => s i.castSucc) this i

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ}

theorem lift_low (c : A) (V : Set ZFSet.{u}) : lift c (low (place c) V) = low (place c) V := by
  ext Y
  have : os (place c) (Y ∩ Iio (place c)) = os (place c) Y := by
    ext z
    rw [Rel.mem_os, Rel.mem_os]
    exact exists_congr fun a => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, h1⟩, h3⟩⟩
  change os (place c) (Y ∩ Iio (place c)) ∈ V ↔ os (place c) Y ∈ V
  rw [this]

variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A))
include hV

theorem lev_lift_low (a : Ordinal.{u}) : Lev (cls (lift c (low (place c) V))) a = Lev V a := by
  rw [lift_low, Rel.lev_low hV]

include hE

/-- **Subsets of κ.** -/
theorem numb_lev (X : Set (Iio c)) : Numb c (low (place c) V) X ↔ os (place c) (im c X) ∈ Lev V (typeLT A) := by
  rw [numb_level hE, lev_lift_low hV]

/-- **Relations on κ.** -/
theorem numR_lev (R : Set (Fin n → Iio c)) : NumR c (low (place c) V) R ↔
    ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ s ∈ R, z = otup (pl c s) := by
  have := tuples (N := lift c (low (place c) V)) hE (typein_lt_type _ c) (pl c '' R) (by
    rintro _ ⟨s, -, rfl⟩ i; exact place_lt.mpr (s i).2)
  simp only [exists_mem_image, lev_lift_low hV] at this
  exact this

/-- **Functions κⁿ → δ.** -/
theorem numF_lev (f : (Fin n → Iio c) → A) : NumF c (low (place c) V) f ↔
    ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ s, z = otup (Fin.snoc (pl c s) (place (f s)) : Fin (n+1) → Ordinal.{u}) := by
  have hc : place c < typeLT A := typein_lt_type _ c
  have LE := (hE.closed (pos_type c)).limit
  have key {e : Ordinal.{u}} (he : e < typeLT A) (h1 : place c ≤ e) (h2 : ∀ s, place (f s) < e) := by
    have := tuples (N := lift c (low (place c) V)) hE he
      (range fun s => (Fin.snoc (pl c s) (place (f s)) : Fin (n+1) → Ordinal.{u})) (by
        rintro _ ⟨s, rfl⟩ i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using h2 s
        · simp only [Fin.snoc_castSucc]
          exact (show place (s i).1 < _ from place_lt.mpr (s i).2).trans_le h1)
    simp only [exists_range_iff, lev_lift_low hV, cod_snoc] at this
    exact this
  constructor
  · rintro ⟨b, hb, e⟩
    refine (key (max_lt hc hb) (le_max_left _ _) fun s => ?_).mp ⟨b, hb, e⟩
    have := T_sub b (show pr (cod (pl c s)) (place (f s)) ∈ T _ b by rw [e]; exact ⟨s, rfl⟩)
    have l := pi2_le (pr (cod (pl c s)) (place (f s)))
    rw [pi2_pr] at l
    exact (l.trans_lt this).trans_le (le_max_right _ _)
  · rintro ⟨y, hy, ey⟩
    have hy' := hy
    rw [Rel.lev_limit LE] at hy'
    simp only [mem_iUnion, mem_Iio, exists_prop] at hy'
    obtain ⟨a, ha, hy'⟩ := hy'
    refine (key (max_lt hc ha) (le_max_left _ _) fun s => ?_).mpr ⟨y, hy, ey⟩
    have := otup_lt (Rel.lev_transitive a _ hy' _ ((ey _).mpr ⟨s, rfl⟩)) (Fin.last n)
    rw [Fin.snoc_last] at this
    exact this.trans_le (le_max_right _ _)
end

/-! ### The two definitions -/

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem mem_oim {X : Set (Iio c)} {z : ZFSet.{u}} : z ∈ os (place c) (im c X) ↔ ∃ x ∈ X, z = (place x.1).toZFSet := by
  rw [Rel.mem_os]
  constructor
  · rintro ⟨_, -, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, place_lt.mpr x.2, ⟨x, hx, rfl⟩, rfl⟩

theorem mem_kap {z : ZFSet.{u}} : z ∈ (place c).toZFSet ↔ ∃ x : Iio c, z = (place x.1).toZFSet := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨x, rfl⟩ := below h
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨_, place_lt.mpr x.2, rfl⟩

theorem zpl_inj {x y : Iio c} (h : (place x.1).toZFSet = (place y.1).toZFSet) : x = y :=
  Subtype.ext (place_inj (Ordinal.toZFSet_injective h))

/-- Each subset of κ is of this form. -/
theorem of_sub {y : ZFSet.{u}} (h : y ⊆ (place c).toZFSet) : os (place c) (im c {x | (place x.1).toZFSet ∈ y}) = y := by
  ext z
  rw [mem_oim]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hz
    obtain ⟨x, rfl⟩ := mem_kap.mp (h hz)
    exact ⟨x, hz, rfl⟩

theorem oim_inter (X Y : Set (Iio c)) : os (place c) (im c (X ∩ Y)) = os (place c) (im c X) ∩ os (place c) (im c Y) := by
  ext z
  rw [ZFSet.mem_inter, mem_oim, mem_oim, mem_oim]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, x, hx.2, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    exact ⟨x, ⟨hx, (zpl_inj e) ▸ hy⟩, rfl⟩

theorem oim_compl (X : Set (Iio c)) : os (place c) (im c Xᶜ) = (place c).toZFSet \ os (place c) (im c X) := by
  ext z
  rw [ZFSet.mem_sdiff, mem_oim, mem_oim, mem_kap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun ⟨y, hy, e⟩ => hx ((zpl_inj e) ▸ hy)⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, fun hx => h ⟨x, hx, rfl⟩, rfl⟩

theorem oim_tail (a : Iio c) : os (place c) (im c (Ioi a)) =
    ZFSet.sep (fun x => (place a.1).toZFSet ∈ x) (place c).toZFSet := by
  ext z
  rw [ZFSet.mem_sep, mem_oim, mem_kap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx)⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h), rfl⟩

/-- F is the graph of f. -/
def Gr (F : ZFSet.{u}) (f : (Fin 1 → Iio c) → Iio c) : Prop :=
  ∀ z, z ∈ F ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (place (f fun _ => x).1).toZFSet

theorem Gr.at {F : ZFSet.{u}} {f : (Fin 1 → Iio c) → Iio c} (h : Gr F f) (x y : Iio c) :
    ZFSet.pair (place x.1).toZFSet (place y.1).toZFSet ∈ F ↔ f (fun _ => x) = y := by
  rw [h]
  constructor
  · rintro ⟨x', e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
    rw [zpl_inj e1, zpl_inj e2]
  · rintro rfl; exact ⟨x, rfl⟩

theorem Gr.func {F : ZFSet.{u}} {f : (Fin 1 → Iio c) → Iio c} (h : Gr F f) :
    ZFSet.IsFunc (place c).toZFSet (place c).toZFSet F := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := (h z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨mem_kap.mpr ⟨x, rfl⟩, mem_kap.mpr ⟨_, rfl⟩⟩
  · obtain ⟨x, rfl⟩ := mem_kap.mp hz
    refine ⟨_, (h.at x _).mpr rfl, fun w hw => ?_⟩
    obtain ⟨x', e⟩ := (h _).mp hw
    obtain ⟨e1, rfl⟩ := ZFSet.pair_injective e
    rw [zpl_inj e1]

theorem exists_gr {F : ZFSet.{u}} (h : ZFSet.IsFunc (place c).toZFSet (place c).toZFSet F) :
    ∃ f : (Fin 1 → Iio c) → Iio c, Gr F f := by
  have ex (x : Iio c) : ∃ y : Iio c, ZFSet.pair (place x.1).toZFSet (place y.1).toZFSet ∈ F := by
    obtain ⟨w, hw, -⟩ := h.2 _ (mem_kap.mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := mem_kap.mp (ZFSet.pair_mem_prod.mp (h.1 hw)).2
    exact ⟨y, hw⟩
  choose g hg using ex
  refine ⟨fun s => g (s 0), fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (h.1 hz)
    obtain ⟨x, rfl⟩ := mem_kap.mp ha
    refine ⟨x, ?_⟩
    rw [(h.2 _ ha).unique hz (hg x)]
  · rintro ⟨x, rfl⟩; exact hg x

theorem Gr.regr {F : ZFSet.{u}} {f : (Fin 1 → Iio c) → Iio c} (h : Gr F f) :
    regr (place c) F = os (place c) (im c {x | f (fun _ => x) < x}) := by
  ext z
  rw [MainCoitPart.regr, ZFSet.mem_sep, mem_oim, mem_kap]
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy, k⟩
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    obtain ⟨y, rfl⟩ := below (hb.trans (place_lt.mpr x.2))
    refine ⟨x, ?_, rfl⟩
    have l : y.1 < x.1 := place_lt.mp hb
    rw [mem_setOf_eq, (h.at x y).mp k]
    exact l
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx), (h.at x _).mpr rfl⟩

theorem Gr.fiber {F : ZFSet.{u}} {f : (Fin 1 → Iio c) → Iio c} (h : Gr F f) (y : Iio c) :
    fiber (place c) F (place y.1) = os (place c) (im c {x | f (fun _ => x) = y}) := by
  ext z
  rw [MainCoitPart.fiber, ZFSet.mem_sep, mem_oim, mem_kap]
  constructor
  · rintro ⟨⟨x, rfl⟩, k⟩; exact ⟨x, (h.at x y).mp k, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, (h.at x y).mpr hx⟩

/-- The graph is in L_δ[V] iff the function has a number below δ. -/
theorem numF_gr (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (f : (Fin 1 → Iio c) → Iio c) :
    NumF c (low (place c) V) (fun s => (f s).1) ↔ ∃ F ∈ Lev V (typeLT A), Gr F f := by
  rw [numF_lev hV hE]
  refine exists_congr fun F => and_congr_right fun _ => forall_congr' fun z => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨s, rfl⟩
    have : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
    exact ⟨s 0, by rw [← this]; rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨fun _ => x, rfl⟩

/-- **The two definitions agree** for ample δ: V is a normal measure on κ for the sets and functions in L_δ[V] iff it consists of
subsets of κ and satisfies `IsMeasure`. Here δ is the type of A and κ the place of c. -/
theorem normalAt_iff (hE : Ample (typeLT A)) : NormalAt V (place c) (typeLT A) ↔
    (∀ x ∈ V, x ⊆ (place c).toZFSet) ∧ IsMeasure c (low (place c) V) := by
  constructor
  · intro h
    refine ⟨h.sub, fun k => h.empty ?_, fun X Y hX hY k k' => ?_, fun X hX => ?_, fun a => ?_, fun f hf k => ?_⟩
    · have : os (place c) ∅ = ∅ := by ext z; simp [Rel.mem_os]
      exact this ▸ k
    · change os _ _ ∈ V
      rw [oim_inter]
      exact h.inter _ ((numb_lev h.sub hE X).mp hX) _ ((numb_lev h.sub hE Y).mp hY) k k'
    · change os _ _ ∈ V ∨ os _ _ ∈ V
      rw [oim_compl]
      refine h.ultra _ ((numb_lev h.sub hE X).mp hX) fun z hz => ?_
      obtain ⟨x, -, rfl⟩ := mem_oim.mp hz
      exact mem_kap.mpr ⟨x, rfl⟩
    · change os _ _ ∈ V
      rw [oim_tail]
      exact h.tail _ (place_lt.mpr a.2)
    · obtain ⟨F, hF, g⟩ := (numF_gr h.sub hE f).mp hf
      obtain ⟨a, ha, r⟩ := h.normal F hF g.func (by rw [g.regr]; exact k)
      obtain ⟨y, rfl⟩ := below ha
      rw [g.fiber] at r
      exact ⟨y, r⟩
  · rintro ⟨hV, m⟩
    refine ⟨hV, fun k => m.empty ?_, fun x hx y hy k k' => ?_, fun x hx s => ?_, fun a ha => ?_, fun F hF hf k => ?_⟩
    · have : os (place c) ∅ = ∅ := by ext z; simp [Rel.mem_os]
      exact show os _ _ ∈ V from this ▸ k
    · rw [← of_sub (hV x k), ← of_sub (hV y k'), ← oim_inter]
      refine m.inter _ _ ((numb_lev hV hE _).mpr ?_) ((numb_lev hV hE _).mpr ?_) ?_ ?_
      · rwa [of_sub (hV x k)]
      · rwa [of_sub (hV y k')]
      · change os _ _ ∈ V; rwa [of_sub (hV x k)]
      · change os _ _ ∈ V; rwa [of_sub (hV y k')]
    · rw [← of_sub s, ← oim_compl]
      exact m.ultra _ ((numb_lev hV hE _).mpr (by rwa [of_sub s]))
    · obtain ⟨a, rfl⟩ := below ha
      rw [← oim_tail]; exact m.tail a
    · obtain ⟨f, g⟩ := exists_gr hf
      rw [g.regr] at k
      obtain ⟨y, hy⟩ := m.normal f ((numF_gr hV hE f).mpr ⟨F, hF, g⟩) k
      exact ⟨_, place_lt.mpr y.2, by rw [g.fiber]; exact hy⟩

end Main
end LogicUnity.CrossRepo.MainCoitPart
