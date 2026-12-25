import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondRec

/-!
# Condensation

V is a family of subsets of κ, δ > κ is ample. `Sub1 V M X`: X ⊆ M contains a witness for each statement ∃y φ(v, y) that is true in M, φ a bounded formula in
∈ and V, v a tuple of elements of X. (So X is an elementary part for the formulas with one unbounded ∃; `sub1_iff`.)

`mos X`: the collapse of X. `mos_sat`: it keeps the truth of the bounded formulas, with **V read as V itself**, if all ordinals ≤ κ are in X.
`condensation`: **the collapse of X is L_d[V] for a limit d ≤ δ**; each subset of κ in X, and more generally each element of a transitive part of X, stays fixed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- **X contains witnesses for the statements ∃y φ, φ bounded, that are true in M.** -/
def Sub1 (V M X : Set ZFSet.{u}) : Prop := X ⊆ M ∧ ∀ (n : ℕ) (φ : Fm (n+1)) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ X) →
  (∃ y ∈ M, φ.Sat (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u})) → ∃ y ∈ X, φ.Sat (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u})

/-- (X, ∈, V). -/
def strX (V X : Set ZFSet.{u}) : Str.{u+1} := ⟨X, fun x y => x.1 ∈ y.1, fun x => x.1 ∈ V⟩

section Sub
variable {V M X : Set ZFSet.{u}}

/-- With a relation given by a bounded formula. -/
theorem Sub1.wit (h : Sub1 V M X) {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ X)
    (ex : ∃ y ∈ M, Q (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u})) : ∃ y ∈ X, Q (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) := by
  obtain ⟨φ, e⟩ := hQ
  simp only [e] at ex ⊢
  exact h.2 n φ v hv ex

/-- In a transitive class the bounded formulas have their usual truth. -/
theorem trans_sat (t : Trans' M) {n : ℕ} (φ : Fm n) (x : Fin n → M) : φ.Sat (strX V M) x ↔ φ.Sat (ZV V) fun i => (x i).1 := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | eq i j => exact Subtype.ext_iff
  | big i => exact Iff.rfl
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | @all n j φ h =>
    have e (y : M) : (fun i => ((Fin.snoc x y : Fin (n+1) → M) i).1) = (Fin.snoc (fun i => (x i).1) y.1 : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro k y hy
      exact (iff_of_eq (congrArg (φ.Sat (ZV V)) (e _))).mp ((h _).mp (k ⟨y, t _ (x j).2 _ hy⟩ hy))
    · intro k y hy
      exact (h _).mpr ((iff_of_eq (congrArg (φ.Sat (ZV V)) (e y))).mpr (k y.1 hy))

/-- X has the same bounded truth. -/
theorem Sub1.sat (t : Trans' M) (h : Sub1 V M X) {n : ℕ} (φ : Fm n) (x : Fin n → X) : φ.Sat (strX V X) x ↔ φ.Sat (ZV V) fun i => (x i).1 := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | eq i j => exact Subtype.ext_iff
  | big i => exact Iff.rfl
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | @all n j φ ih =>
    have e (y : X) : (fun i => ((Fin.snoc x y : Fin (n+1) → X) i).1) = (Fin.snoc (fun i => (x i).1) y.1 : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro k y hy
      by_contra no
      obtain ⟨y', h1, h2, h3⟩ := h.wit (Q := fun S x => S.E (x (Fin.last n)) (x j.castSucc) ∧ ¬ φ.Sat S x)
        ((Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩).and (Bd.not ⟨φ, fun _ _ => Iff.rfl⟩)) (fun i => (x i).1) (fun i => (x i).2)
        ⟨y, t _ (h.1 (x j).2) _ hy, by
          rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hy, no⟩
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h2
      exact h3 ((iff_of_eq (congrArg (φ.Sat (ZV V)) (e _))).mp ((ih _).mp (k ⟨y', h1⟩ h2)))
    · intro k y hy
      exact (ih _).mpr ((iff_of_eq (congrArg (φ.Sat (ZV V)) (e y))).mpr (k y.1 hy))

/-- **`Sub1` says: M and its part X agree on all formulas ∃y φ with φ bounded**, φ without y included. -/
theorem sub1_iff (t : Trans' M) (s : X ⊆ M) : Sub1 V M X ↔ (∀ (n : ℕ) (φ : Fm n) (x : Fin n → X), φ.Sat (strX V X) x ↔ φ.Sat (strX V M) fun i => ⟨(x i).1, s (x i).2⟩) ∧
    ∀ (n : ℕ) (φ : Fm (n+1)) (x : Fin n → X), (∃ y, φ.Sat (strX V X) (Fin.snoc x y : Fin (n+1) → X)) ↔
      ∃ y, φ.Sat (strX V M) (Fin.snoc (fun i => ⟨(x i).1, s (x i).2⟩) y : Fin (n+1) → M) := by
  have eX {n : ℕ} (x : Fin n → X) (y : X) : (fun i => ((Fin.snoc x y : Fin (n+1) → X) i).1) = (Fin.snoc (fun i => (x i).1) y.1 : Fin (n+1) → ZFSet.{u}) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have eM {n : ℕ} (x : Fin n → M) (y : M) : (fun i => ((Fin.snoc x y : Fin (n+1) → M) i).1) = (Fin.snoc (fun i => (x i).1) y.1 : Fin (n+1) → ZFSet.{u}) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  constructor
  · intro h
    refine ⟨fun n φ x => (h.sat t φ x).trans (trans_sat t φ fun i => ⟨(x i).1, s (x i).2⟩).symm, fun n φ x => ⟨fun ⟨y, hy⟩ => ⟨⟨y.1, s y.2⟩, ?_⟩, fun ⟨y, hy⟩ => ?_⟩⟩
    · exact (trans_sat t φ _).mpr ((iff_of_eq (congrArg (φ.Sat (ZV V)) ((eM _ _).trans (eX x y).symm))).mpr ((h.sat t φ _).mp hy))
    · obtain ⟨y', h1, h2⟩ := h.2 n φ (fun i => (x i).1) (fun i => (x i).2) ⟨y.1, y.2, (iff_of_eq (congrArg (φ.Sat (ZV V)) (eM _ y))).mp ((trans_sat t φ _).mp hy)⟩
      exact ⟨⟨y', h1⟩, (h.sat t φ _).mpr ((iff_of_eq (congrArg (φ.Sat (ZV V)) (eX x ⟨y', h1⟩))).mpr h2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨s, fun n φ v hv ⟨y, hy, k⟩ => ?_⟩
    obtain ⟨y', k'⟩ := (h2 n φ fun i => ⟨v i, hv i⟩).mpr ⟨⟨y, hy⟩, (trans_sat t φ _).mpr ((iff_of_eq (congrArg (φ.Sat (ZV V)) (eM _ _))).mpr k)⟩
    refine ⟨y'.1, y'.2, ?_⟩
    exact (iff_of_eq (congrArg (φ.Sat (ZV V)) (eX (fun i => ⟨v i, hv i⟩) y'))).mp ((trans_sat t φ _).mp ((h1 _ φ _).mp k'))

end Sub

/-! ### The collapse -/

instance small_part' (X : Set ZFSet.{u}) (x : ZFSet.{u}) : Small.{u} {y : ZFSet.{u} // y ∈ x ∧ y ∈ X} :=
  small_of_injective (β := {y : ZFSet.{u} // y ∈ x}) (f := fun y => ⟨y.1, y.2.1⟩) fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)

/-- **The collapse of X.** -/
noncomputable def mos (X : Set ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.range fun y : {y : ZFSet.{u} // y ∈ x ∧ y ∈ X} => mos X y.1
termination_by x
decreasing_by exact y.2.1

theorem mem_mos {X : Set ZFSet.{u}} {x z : ZFSet.{u}} : z ∈ mos X x ↔ ∃ y, y ∈ x ∧ y ∈ X ∧ mos X y = z := by
  rw [mos, ZFSet.mem_range]
  exact ⟨fun ⟨y, e⟩ => ⟨y.1, y.2.1, y.2.2, e⟩, fun ⟨y, h1, h2, e⟩ => ⟨⟨y, h1, h2⟩, e⟩⟩

/-- The elements of a transitive part of X do not move. -/
theorem mos_fix {X Y : Set ZFSet.{u}} (t : Trans' Y) (s : Y ⊆ X) : ∀ x ∈ Y, mos X x = x := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    ext z
    rw [mem_mos]
    constructor
    · rintro ⟨y, h1, -, rfl⟩; rw [ih y h1 (t _ hx _ h1)]; exact h1
    · intro hz; exact ⟨z, hz, s (t _ hx _ hz), ih z hz (t _ hx _ hz)⟩

theorem mos_rank (X : Set ZFSet.{u}) (x : ZFSet.{u}) : (mos X x).rank ≤ x.rank := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.rank_le_iff.mpr fun z hz => ?_
    obtain ⟨y, h1, -, rfl⟩ := mem_mos.mp hz
    exact (ih y h1).trans_lt (ZFSet.rank_lt_of_mem h1)

section Condense
variable {V X : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (h : Sub1 V (Lev V δ) X)
include h

/-- The collapse is injective. -/
theorem mos_inj : ∀ x ∈ X, ∀ y ∈ X, mos X x = mos X y → x = y := by
  have t := lev_transitive (V := V) δ
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx y hy e
    -- a witness for a difference
    have wit (a b : ZFSet.{u}) (ha : a ∈ X) (hb : b ∈ X) (no : ¬ a ⊆ b) : ∃ z ∈ X, z ∈ a ∧ z ∉ b := by
      obtain ⟨z, h1, h2⟩ : ∃ z, z ∈ a ∧ z ∉ b := by by_contra k; push Not at k; exact no fun z hz => k z hz
      exact h.wit (Q := fun S x => S.E (x 2) (x 0) ∧ ¬ S.E (x 2) (x 1)) ((Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).and (Bd.not (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)))
        ![a, b] (Fin.forall_fin_two.mpr ⟨ha, hb⟩) ⟨z, t _ (h.1 ha) _ h1, h1, h2⟩
    have s1 : x ⊆ y := by
      by_contra no
      obtain ⟨z, h1, h2, h3⟩ := wit x y hx hy no
      have : mos X z ∈ mos X y := e ▸ mem_mos.mpr ⟨z, h2, h1, rfl⟩
      obtain ⟨z', k1, k2, k3⟩ := mem_mos.mp this
      exact h3 (ih z h2 h1 z' k2 k3.symm ▸ k1)
    have s2 : y ⊆ x := by
      by_contra no
      obtain ⟨z, h1, h2, h3⟩ := wit y x hy hx no
      have : mos X z ∈ mos X x := e ▸ mem_mos.mpr ⟨z, h2, h1, rfl⟩
      obtain ⟨z', k1, k2, k3⟩ := mem_mos.mp this
      exact h3 (ih z' k1 k2 z h1 k3 ▸ k1)
    ext z; exact ⟨fun k => s1 k, fun k => s2 k⟩

theorem mos_mem {x y : ZFSet.{u}} (hx : x ∈ X) (_ : y ∈ X) : mos X x ∈ mos X y ↔ x ∈ y := by
  constructor
  · intro k
    obtain ⟨z, h1, h2, h3⟩ := mem_mos.mp k
    exact mos_inj h z h2 x hx h3 ▸ h1
  · exact fun k => mem_mos.mpr ⟨x, k, hx, rfl⟩

variable (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hκ : ∀ a ≤ κ, a.toZFSet ∈ X)
include hκ

omit h in
/-- Ordinals ≤ κ and subsets of κ do not move. -/
theorem mos_low {x : ZFSet.{u}} (hx : x ∈ X) (s : x ⊆ κ.toZFSet) : mos X x = x := by
  refine mos_fix (Y := {z | z = x ∨ ∃ a < κ, z = a.toZFSet}) ?_ ?_ x (.inl rfl)
  · rintro y (rfl | ⟨a, ha, rfl⟩) z hz
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (s hz); exact .inr ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz; exact .inr ⟨b, hb.trans ha, rfl⟩
  · rintro y (rfl | ⟨a, ha, rfl⟩)
    · exact hx
    · exact hκ a ha.le

/-- If the collapse of x is a subset of κ, then x is. -/
theorem mos_sub {x : ZFSet.{u}} (hx : x ∈ X) (s : mos X x ⊆ κ.toZFSet) : x ⊆ κ.toZFSet := by
  by_contra no
  obtain ⟨z, h1, h2⟩ : ∃ z, z ∈ x ∧ z ∉ κ.toZFSet := by by_contra k; push Not at k; exact no fun z hz => k z hz
  obtain ⟨z, h1, h2, h3⟩ : ∃ z ∈ X, z ∈ x ∧ z ∉ κ.toZFSet :=
    h.wit (Q := fun S x => S.E (x 2) (x 0) ∧ ¬ S.E (x 2) (x 1)) ((Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).and (Bd.not (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)))
      ![x, κ.toZFSet] (Fin.forall_fin_two.mpr ⟨hx, hκ κ le_rfl⟩) ⟨z, lev_transitive δ _ (h.1 hx) _ h1, h1, h2⟩
  have m := s (mem_mos.mpr ⟨z, h2, h1, rfl⟩)
  obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp m
  have ea := mos_low hκ (hκ a ha.le) fun w hw => by obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans ha)
  have := mos_inj h z h1 _ (hκ a ha.le) (e.symm.trans ea.symm)
  exact h3 (this ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)

include hV

/-- **The collapse keeps V**, read as V itself. -/
theorem mos_big {x : ZFSet.{u}} (hx : x ∈ X) : mos X x ∈ V ↔ x ∈ V := by
  constructor
  · intro k; rwa [mos_low hκ hx (mos_sub h hκ hx (hV _ k))] at k
  · intro k; rwa [mos_low hκ hx (hV _ k)]

/-- **The collapse keeps the truth of bounded formulas.** -/
theorem mos_sat {n : ℕ} (φ : Fm n) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ X) : φ.Sat (ZV V) (fun i => mos X (v i)) ↔ φ.Sat (ZV V) v := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact mos_mem h (hv i) (hv j)
  | eq i j => exact ⟨fun k => mos_inj h _ (hv i) _ (hv j) k, fun k => congrArg (mos X) k⟩
  | big i => exact mos_big h hV hκ (hv i)
  | imp φ ψ a b => exact imp_congr (a v hv) (b v hv)
  | @all n j φ ih =>
    have e (y : ZFSet.{u}) : (fun i => mos X ((Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i)) = (Fin.snoc (fun i => mos X (v i)) (mos X y) : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hs (y : ZFSet.{u}) (hy : y ∈ X) : ∀ i, (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i ∈ X := snoc_in hv hy
    constructor
    · intro k y hy
      by_contra no
      obtain ⟨y', h1, h2, h3⟩ := h.wit (Q := fun S x => S.E (x (Fin.last n)) (x j.castSucc) ∧ ¬ φ.Sat S x)
        ((Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩).and (Bd.not ⟨φ, fun _ _ => Iff.rfl⟩)) v hv
        ⟨y, lev_transitive δ _ (h.1 (hv j)) _ hy, by rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hy, no⟩
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h2
      refine h3 ((ih _ (hs y' h1)).mp ?_)
      rw [e]; exact k _ ((mos_mem h h1 (hv j)).mpr h2)
    · intro k z hz
      obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
      have := (ih _ (hs y h2)).mpr (k y h1)
      rw [e] at this; exact this

/-- **Condensation.** The collapse of X is a level L_d[V], d ≤ δ a limit above κ. -/
theorem condensation (hδ : Ample δ) (κδ : κ < δ) : ∃ d ≤ δ, κ < d ∧ Order.IsSuccLimit d ∧ (∀ z, z ∈ Lev V d ↔ ∃ x ∈ X, mos X x = z) ∧
    ∃ i : Str.Iso (strX V X) (levZ V d), (∀ x : X, (i.e x).1 = mos X x.1) ∧ (∀ x : X, x.1 ⊆ κ.toZFSet → (i.e x).1 = x.1) ∧
      ∀ Y, Trans' Y → Y ⊆ X → ∀ x : X, x.1 ∈ Y → (i.e x).1 = x.1 := by
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨so, co⟩ := hΘ V κ hV
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have ek : mos X κ.toZFSet = κ.toZFSet := mos_low hκ (hκ κ le_rfl) fun _ h => h
  have tr {x z : ZFSet.{u}} (hz : z ∈ mos X x) : ∃ y ∈ X, mos X y = z := by obtain ⟨y, -, h1, h2⟩ := mem_mos.mp hz; exact ⟨y, h1, h2⟩
  -- each element of X is recognised inside X
  have rcg (x : ZFSet.{u}) (hx : x ∈ X) : ∃ D T : Ordinal.{u}, D < T ∧ (∃ y ∈ X, mos X y = T.toZFSet) ∧ mos X x ∈ Lev V D ∧ ∀ z ∈ Lev V D, ∃ y ∈ X, mos X y = z := by
    obtain ⟨b, hb, xb⟩ := lev_lt L (h.1 hx)
    obtain ⟨D, h1, h2, w, hw, k⟩ := co δ hδ κδ b hb
    have k := k x (lev_mono h1.le xb)
    obtain ⟨-, D₀, T₀, e0, -, l0, m0, -, s0⟩ := so _ _ _ k
    have Dw : D.toZFSet ∈ w := by
      obtain rfl := Ordinal.toZFSet_injective e0
      exact (so _ _ _ k).1 _ m0 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l0)
    have B : Bd.{u+1} 4 fun S x => Θ.Sat S ![x 0, x 3, x 1, x 2] := (Bd.rename (Q := fun S x => Θ.Sat S x) ⟨Θ, fun _ _ => Iff.rfl⟩ ![0, 3, 1, 2]).congr fun S x =>
      iff_of_eq (congrArg _ (funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩)))
    obtain ⟨w', w1, d', d1, d2⟩ := h.wit (Q := fun S x => ∃ d, S.E d (x 2) ∧ Θ.Sat S ![x 0, d, x 1, x 2]) (Bd.ex (Q := fun S x d => Θ.Sat S ![x 0, d, x 1, x 2]) ⟨2, fun _ _ => rfl⟩ B)
      ![x, κ.toZFSet] (Fin.forall_fin_two.mpr ⟨hx, hκ κ le_rfl⟩) ⟨w, hw, D.toZFSet, Dw, k⟩
    obtain ⟨d', d3, d4, d5⟩ := h.wit (Q := fun S x => S.E (x 3) (x 2) ∧ Θ.Sat S ![x 0, x 3, x 1, x 2]) ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).and B)
      ![x, κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨hκ κ le_rfl, w1⟩⟩) ⟨d', lev_transitive δ _ (h.1 w1) _ d1, d1, d2⟩
    have d5 : Θ.Sat (ZV V) ![x, d', κ.toZFSet, w'] := d5
    have := (mos_sat h hV hκ Θ ![x, d', κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨d3, Fin.forall_fin_two.mpr ⟨hκ κ le_rfl, w1⟩⟩⟩)).mpr d5
    have e : (fun i => mos X (![x, d', κ.toZFSet, w'] i)) = ![mos X x, mos X d', κ.toZFSet, mos X w'] :=
      funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨ek, rfl⟩⟩⟩)
    rw [e] at this
    obtain ⟨-, D', T', -, -, l, m1, m2, m3⟩ := so _ _ _ this
    exact ⟨D', T', l, tr m1, m2, fun z hz => tr (m3 z hz)⟩
  -- the ordinals of the collapse
  let P (o : Ordinal.{u}) : Prop := ∃ y ∈ X, mos X y = o.toZFSet
  have down {a b : Ordinal.{u}} (l : a < b) (hb : P b) : P a := by
    obtain ⟨y, -, e⟩ := hb
    exact tr (x := y) (e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have hP : ¬ P δ := by
    rintro ⟨y, hy, e⟩
    have := (mos_rank X y).trans_lt (rank_lt (h.1 hy))
    rw [e, Ordinal.rank_toZFSet] at this; exact lt_irrefl _ this
  let d := sInf {o | ¬ P o}
  have hd : ¬ P d := csInf_mem (s := {o | ¬ P o}) ⟨δ, hP⟩
  have iff (o : Ordinal.{u}) : P o ↔ o < d := by
    refine ⟨fun k => not_le.mp fun l => hd (l.eq_or_lt.elim (fun e => e ▸ k) fun l => down l k), fun k => ?_⟩
    by_contra no; exact not_lt.mpr (csInf_le' (s := {o | ¬ P o}) no) k
  have κd : κ < d := (iff κ).mp ⟨_, hκ κ le_rfl, ek⟩
  have dδ : d ≤ δ := csInf_le' (s := {o | ¬ P o}) hP
  have step {o : Ordinal.{u}} (ho : o < d) : ∃ D, o < D ∧ D < d ∧ ∀ z ∈ Lev V D, ∃ y ∈ X, mos X y = z := by
    obtain ⟨x, hx, e⟩ := (iff o).mpr ho
    obtain ⟨D, T, l, hT, m, s⟩ := rcg x hx
    rw [e, ord_mem] at m
    exact ⟨D, m, l.trans ((iff T).mp hT), s⟩
  have Ld : Order.IsSuccLimit d := ⟨not_isMin_iff.mpr ⟨κ, κd⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => by
    obtain ⟨D, h1, h2, -⟩ := step ho; exact (Order.succ_le_of_lt h1).trans_lt h2⟩
  have main (z) : z ∈ Lev V d ↔ ∃ x ∈ X, mos X x = z := by
    constructor
    · intro hz
      obtain ⟨b, hb, m⟩ := lev_lt Ld hz
      obtain ⟨D, h1, -, s⟩ := step hb
      exact s z (lev_mono h1.le m)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨D, T, l, hT, m, -⟩ := rcg x hx
      exact lev_mono (l.trans ((iff T).mp hT)).le m
  let e : X ≃ Lev V d := Equiv.ofBijective (fun x => ⟨mos X x.1, (main _).mpr ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun x y k => Subtype.ext (mos_inj h _ x.2 _ y.2 (congrArg Subtype.val k)), fun z => by
      obtain ⟨x, hx, k⟩ := (main _).mp z.2; exact ⟨⟨x, hx⟩, Subtype.ext k⟩⟩
  exact ⟨d, dδ, κd, Ld, main, ⟨e, fun x y => (mos_mem h x.2 y.2).symm, fun x => (mos_big h hV hκ x.2).symm⟩, fun x => rfl,
    fun x s => mos_low hκ x.2 s, fun Y t s x hx => mos_fix t s x.1 hx⟩

end Condense
end Stg
end LogicUnity.CrossRepo.MainCoitPart
