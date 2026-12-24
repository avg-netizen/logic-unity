import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowFull
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondCol
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbCol
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeTail

/-!
# Condensation for all δ with ω·δ = δ

`Wit L V M X`: X contains witnesses for the statements ∃y φ that are true in M, for the bounded formulas φ in the finite list L.

`condensation_low`: **there is one finite list L such that, for each class V, each δ with ω·δ = δ and each X ⊆ L_δ[V] with witnesses for L, the collapse of X is a level L_d[V'], d ≤ δ a limit,
V' the image of V ∩ X.** Nothing is assumed on V, on an ordinal κ, or on which ordinals are in X.

`same_measure`: V consists of subsets of κ, and each ordinal ≤ κ is in X. Then V' and V agree on the collapse, which is **L_d[V]**.

The images of V and of κ are treated in `CoitLowNormal`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld Str Cert
open Stg (Sub1 strX mos mem_mos mos_fix mos_rank imgV)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Witnesses for finitely many formulas -/

/-- X has witnesses in M for the formulas of the list. -/
def Wit (L : List (Σ n, Fm (n+1))) (V M X : Set ZFSet.{u}) : Prop := ∀ p ∈ L, ∀ v : Fin p.1 → ZFSet.{u}, (∀ i, v i ∈ X) →
  (∃ y ∈ M, p.2.Sat (ZV V) (Fin.snoc v y : Fin (p.1+1) → ZFSet.{u})) → ∃ y ∈ X, p.2.Sat (ZV V) (Fin.snoc v y : Fin (p.1+1) → ZFSet.{u})

/-- One formula for each quantifier of φ. -/
def Wl : ∀ {n : ℕ}, Fm n → List (Σ n, Fm (n+1))
  | _, .bot => []
  | _, .mem _ _ => []
  | _, .eq _ _ => []
  | _, .big _ => []
  | _, .imp φ ψ => Wl φ ++ Wl ψ
  | n, .all j φ => ⟨n, .imp (.imp (.mem (Fin.last n) j.castSucc) φ) .bot⟩ :: Wl φ

/-- For a difference of two sets. -/
def Df2 : Σ n, Fm (n+1) := ⟨2, .imp (.imp (.mem 2 0) (.mem 2 1)) .bot⟩

theorem Wit.sub {L L' : List (Σ n, Fm (n+1))} {V M X : Set ZFSet.{u}} (h : Wit L V M X) (s : ∀ p ∈ L', p ∈ L) : Wit L' V M X := fun p hp => h p (s p hp)
theorem wit_sub1 {V M X : Set ZFSet.{u}} (h : Sub1 V M X) (L : List (Σ n, Fm (n+1))) : Wit L V M X := fun p _ => h.2 p.1 p.2

section Collapse
variable {V M X : Set ZFSet.{u}} (t : Trans' M) (s : X ⊆ M) (h : Wit [Df2] V M X)
include t s h

theorem diff_wit {a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) (no : ¬ a ⊆ b) : ∃ z ∈ X, z ∈ a ∧ z ∉ b := by
  obtain ⟨z, h1, h2⟩ : ∃ z, z ∈ a ∧ z ∉ b := by by_contra k; push Not at k; exact no fun z hz => k z hz
  obtain ⟨z, h1, h2⟩ := h Df2 (List.mem_singleton.mpr rfl) ![a, b] (Fin.forall_fin_two.mpr ⟨ha, hb⟩) ⟨z, t _ (s ha) _ h1, fun k => h2 (k h1)⟩
  have h2 : ¬ (z ∈ a → z ∈ b) := h2
  push Not at h2
  exact ⟨z, h1, h2⟩

theorem inj_low : ∀ x ∈ X, ∀ y ∈ X, mos X x = mos X y → x = y := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx y hy e
    have s1 : x ⊆ y := by
      by_contra no
      obtain ⟨z, h1, h2, h3⟩ := diff_wit t s h hx hy no
      obtain ⟨z', k1, k2, k3⟩ := mem_mos.mp (e ▸ mem_mos.mpr ⟨z, h2, h1, rfl⟩ : mos X z ∈ mos X y)
      exact h3 (ih z h2 h1 z' k2 k3.symm ▸ k1)
    have s2 : y ⊆ x := by
      by_contra no
      obtain ⟨z, h1, h2, h3⟩ := diff_wit t s h hy hx no
      obtain ⟨z', k1, k2, k3⟩ := mem_mos.mp (e ▸ mem_mos.mpr ⟨z, h2, h1, rfl⟩ : mos X z ∈ mos X x)
      exact h3 (ih z' k1 k2 z h1 k3 ▸ k1)
    ext z; exact ⟨fun k => s1 k, fun k => s2 k⟩

theorem mem_low {x y : ZFSet.{u}} (hx : x ∈ X) : mos X x ∈ mos X y ↔ x ∈ y := by
  constructor
  · intro k
    obtain ⟨z, h1, h2, h3⟩ := mem_mos.mp k
    exact inj_low t s h z h2 x hx h3 ▸ h1
  · exact fun k => mem_mos.mpr ⟨x, k, hx, rfl⟩

theorem big_low {x : ZFSet.{u}} (hx : x ∈ X) : mos X x ∈ imgV V X ↔ x ∈ V :=
  ⟨fun ⟨_, h1, h2, h3⟩ => inj_low t s h _ h1 x hx h3 ▸ h2, fun k => ⟨x, hx, k, rfl⟩⟩

/-- **The collapse keeps a bounded formula**, V' for V, if X has witnesses for its quantifiers. -/
theorem sat_low {n : ℕ} (φ : Fm n) (w : Wit (Wl φ) V M X) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ X) : φ.Sat (ZV (imgV V X)) (fun i => mos X (v i)) ↔ φ.Sat (ZV V) v := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact mem_low t s h (hv i)
  | eq i j => exact ⟨fun k => inj_low t s h _ (hv i) _ (hv j) k, fun k => congrArg (mos X) k⟩
  | big i => exact big_low t s h (hv i)
  | imp φ ψ a b => exact imp_congr (a (w.sub fun p hp => List.mem_append_left _ hp) v hv) (b (w.sub fun p hp => List.mem_append_right _ hp) v hv)
  | @all n j φ ih =>
    have w' : Wit (Wl φ) V M X := w.sub fun p hp => List.mem_cons_of_mem _ hp
    have e (y : ZFSet.{u}) : (fun i => mos X ((Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i)) = (Fin.snoc (fun i => mos X (v i)) (mos X y) : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro k y hy
      by_contra no
      have hy : y ∈ v j := hy
      obtain ⟨y', h1, h2⟩ := w _ List.mem_cons_self v hv ⟨y, t _ (s (hv j)) _ hy, fun k => no (k (by
        change (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) (Fin.last n) ∈ (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) j.castSucc
        rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hy))⟩
      refine h2 fun m => ?_
      have m : (Fin.snoc v y' : Fin (n+1) → ZFSet.{u}) (Fin.last n) ∈ (Fin.snoc v y' : Fin (n+1) → ZFSet.{u}) j.castSucc := m
      rw [Fin.snoc_last, Fin.snoc_castSucc] at m
      refine (ih w' _ (snoc_in hv h1)).mp ?_
      rw [e]; exact k _ ((mem_low t s h h1).mpr m)
    · intro k z hz
      obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
      have := (ih w' _ (snoc_in hv h2)).mpr (k y h1)
      rw [e] at this; exact this
end Collapse

/-! ### Condensation -/

/-- What condensation gives: the collapse is L_d[V'], and it is an isomorphism. -/
structure Cnd (V X : Set ZFSet.{u}) (δ d : Ordinal.{u}) : Prop where
  le : d ≤ δ
  limit : Order.IsSuccLimit d
  lev : ∀ z, z ∈ Lev (imgV V X) d ↔ ∃ x ∈ X, mos X x = z
  inj : ∀ x ∈ X, ∀ y ∈ X, mos X x = mos X y → x = y
  mem : ∀ x ∈ X, ∀ y ∈ X, (mos X x ∈ mos X y ↔ x ∈ y)
  big : ∀ x ∈ X, (mos X x ∈ imgV V X ↔ x ∈ V)

/-- **Condensation for ω·δ = δ, with one finite list of formulas.** -/
theorem condensation_low : ∃ L : List (Σ n, Fm (n+1)), ∀ (V X : Set ZFSet.{u}) (δ : Ordinal.{u}), Omc δ → X ⊆ Lev V δ → Wit L V (Lev V δ) X → ∃ d, Cnd V X δ d := by
  obtain ⟨Θ, h1, h2, h3⟩ := exists_lvF.{u}
  -- x ∈ z ∈ Y ∈ B with Θ(z, Y, B)
  have B0 : Bd.{u+1} 4 fun S x => S.E (x 0) (x 3) ∧ Θ.Sat S ![x 3, x 2, x 1] := Bd.and (by bdf) ((Bd.rename (Q := fun S x => Θ.Sat S x) ⟨Θ, fun _ _ => Iff.rfl⟩ ![3, 2, 1]).congr fun S x =>
    iff_of_eq (congrArg _ (funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩))))
  have B1 : Bd.{u+1} 3 fun S x => S.E (x 2) (x 1) ∧ ∃ z, S.E z (x 2) ∧ S.E (x 0) z ∧ Θ.Sat S ![z, x 2, x 1] :=
    Bd.and (by bdf) (Bd.ex (Q := fun S x z => S.E (x 0) z ∧ Θ.Sat S ![z, x 2, x 1]) ⟨2, fun _ _ => rfl⟩ B0)
  have B2 : Bd.{u+1} 2 fun S x => ∃ Y, S.E Y (x 1) ∧ S.E Y (x 1) ∧ ∃ z, S.E z Y ∧ S.E (x 0) z ∧ Θ.Sat S ![z, Y, x 1] :=
    Bd.ex (Q := fun S x Y => S.E Y (x 1) ∧ ∃ z, S.E z Y ∧ S.E (x 0) z ∧ Θ.Sat S ![z, Y, x 1]) ⟨1, fun _ _ => rfl⟩ B1
  have B3 : Bd.{u+1} 4 fun S x => S.E (x 3) (x 2) ∧ S.E (x 0) (x 3) ∧ Θ.Sat S ![x 3, x 2, x 1] := Bd.and (by bdf) B0
  obtain ⟨φ1, k1⟩ := B1
  obtain ⟨φ2, k2⟩ := B2
  obtain ⟨φ3, k3⟩ := B3
  refine ⟨Df2 :: ⟨0, .eq 0 0⟩ :: ⟨1, φ2⟩ :: ⟨2, φ1⟩ :: ⟨3, φ3⟩ :: Wl Θ, fun V X δ hδ s w => ?_⟩
  have t := lev_transitive (V := V) δ
  have LE := hδ.limit
  have wd : Wit [Df2] V (Lev V δ) X := w.sub fun p hp => by rw [List.mem_singleton.mp hp]; exact List.mem_cons_self
  have wt : Wit (Wl Θ) V (Lev V δ) X := w.sub fun p hp => by simp [hp]
  -- each element of X is in a level that is in X
  have rcg (x : ZFSet.{u}) (hx : x ∈ X) : ∃ z ∈ X, x ∈ z ∧ ∃ β, ∀ y, y ∈ mos X z ↔ y ∈ Lev (imgV V X) β := by
    obtain ⟨b, hb, xb⟩ := lev_lt LE (s hx)
    obtain ⟨z, hz, Y, hY, B, hB, kz, l⟩ := h3 V δ hδ b hb
    obtain ⟨B', b1, b2⟩ := w ⟨1, φ2⟩ (by simp) ![x] (fun i => by rw [Subsingleton.elim i 0]; exact hx)
      ⟨B, hB, (k2 (ZV V) _).mp ⟨Y, l.2.1, l.2.1, z, l.2.2.1, (kz _).mpr xb, (h1 V z Y B).mpr l⟩⟩
    obtain ⟨Y', -, y1, y2⟩ := (k2 (ZV V) _).mpr b2
    obtain ⟨Y', c1, c2⟩ := w ⟨2, φ1⟩ (by simp) ![x, B'] (Fin.forall_fin_two.mpr ⟨hx, b1⟩) ⟨Y', t _ (s b1) _ y1, (k1 (ZV V) _).mp ⟨y1, y2⟩⟩
    obtain ⟨c3, z', z1, z2⟩ := (k1 (ZV V) _).mpr c2
    obtain ⟨z', d1, d2⟩ := w ⟨3, φ3⟩ (by simp) ![x, B', Y'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨b1, c1⟩⟩) ⟨z', t _ (s c1) _ z1, (k3 (ZV V) _).mp ⟨z1, z2⟩⟩
    obtain ⟨-, d3, d4⟩ := (k3 (ZV V) _).mpr d2
    have d4 : Θ.Sat (ZV V) ![z', Y', B'] := d4
    have := (sat_low t s wd Θ wt ![z', Y', B'] (Fin.forall_fin_succ.mpr ⟨d1, Fin.forall_fin_two.mpr ⟨c1, b1⟩⟩)).mpr d4
    have e : (fun i => mos X (![z', Y', B'] i)) = ![mos X z', mos X Y', mos X B'] := funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
    rw [e] at this
    have this := (h1 _ _ _ _).mp this
    exact ⟨z', d1, d3, h2 _ _ _ _ this⟩
  -- the lengths of the levels in the collapse
  let P (β : Ordinal.{u}) : Prop := ∃ z ∈ X, ∀ y, y ∈ mos X z ↔ y ∈ Lev (imgV V X) β
  have bd {β} (h : P β) : β < δ := by
    obtain ⟨z, hz, k⟩ := h
    have : ∀ o < β, o < z.rank := fun o ho => by
      have := (k o.toZFSet).mpr ((ord_mem _ _).mpr ho)
      have := (ZFSet.rank_lt_of_mem this).trans_le (mos_rank X z)
      rwa [Ordinal.rank_toZFSet] at this
    exact (le_of_forall_lt this).trans_lt (rank_lt (s hz))
  have up {β} (h : P β) : ∃ β' > β, P β' := by
    obtain ⟨z, hz, k⟩ := h
    obtain ⟨z', h1, h2, β', k'⟩ := rcg z hz
    refine ⟨β', not_le.mp fun l => ?_, z', h1, k'⟩
    have : mos X z ∈ mos X z' := mem_mos.mpr ⟨z, h2, hz, rfl⟩
    exact ZFSet.mem_irrefl _ ((k _).mpr (lev_mono l ((k' _).mp this)))
  obtain ⟨x0, hx0, -⟩ := w ⟨0, .eq 0 0⟩ (by simp) Fin.elim0 (fun i => i.elim0) ⟨∅, by
    have := (ord_mem (V := V) δ 0).mpr hδ.1; rwa [Ordinal.toZFSet_zero] at this, rfl⟩
  obtain ⟨z0, hz0, -, β0, kz0⟩ := rcg x0 hx0
  let d := sSup {β | P β}
  have bdd : BddAbove {β | P β} := ⟨δ, fun β h => (bd h).le⟩
  have ne : {β | P β}.Nonempty := ⟨β0, z0, hz0, kz0⟩
  have lt {β} (h : P β) : β < d := by obtain ⟨β', l, h'⟩ := up h; exact l.trans_le (le_csSup bdd h')
  refine ⟨d, csSup_le ne fun β h => (bd h).le, ⟨not_isMin_iff.mpr ⟨β0, lt ⟨z0, hz0, kz0⟩⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => ?_⟩, fun z => ⟨fun hz => ?_, ?_⟩,
    inj_low t s wd, fun x hx y _ => mem_low t s wd hx, fun x hx => big_low t s wd hx⟩
  · obtain ⟨β, hβ, l⟩ := exists_lt_of_lt_csSup ne ho
    exact (Order.succ_le_of_lt l).trans_lt (lt hβ)
  · obtain ⟨b, hb, k⟩ := mem_lev.mp hz
    obtain ⟨β, ⟨y, hy, ky⟩, l⟩ := exists_lt_of_lt_csSup ne hb
    have := (ky z).mpr (lev_mono (Order.succ_le_of_lt l) (by rw [lev_succ]; exact k))
    obtain ⟨x, -, hx, e⟩ := mem_mos.mp this
    exact ⟨x, hx, e⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z', h1, h2, β', k'⟩ := rcg x hx
    exact lev_mono (lt ⟨z', h1, k'⟩).le ((k' _).mp (mem_mos.mpr ⟨x, h2, hx, rfl⟩))

/-! ### The same measure -/

section Same
variable {V X : Set ZFSet.{u}} {κ δ d : Ordinal.{u}} (h : Cnd V X δ d) (s : X ⊆ Lev V δ) (sub : ∀ x ∈ V, x ⊆ κ.toZFSet) (low : ∀ a < κ, a.toZFSet ∈ X)
include sub low

theorem fix_low {x : ZFSet.{u}} (hx : x ∈ X) (k : x ⊆ κ.toZFSet) : mos X x = x := by
  refine mos_fix (Y := {z | z = x ∨ ∃ a < κ, z = a.toZFSet}) ?_ ?_ x (.inl rfl)
  · rintro y (rfl | ⟨a, ha, rfl⟩) z hz
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (k hz); exact .inr ⟨a, ha, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz; exact .inr ⟨b, hb.trans ha, rfl⟩
  · rintro y (rfl | ⟨a, ha, rfl⟩)
    · exact hx
    · exact low a ha

/-- V' is a part of V, and its elements did not move. -/
theorem im_sub : imgV V X ⊆ V := by rintro _ ⟨x, hx, hV, rfl⟩; rw [fix_low sub low hx (sub x hV)]; exact hV

include h s in
/-- **If X contains each ordinal ≤ κ, the collapse is a level of V itself.** -/
theorem same_measure (dw : Wit [Df2] V (Lev V δ) X) (top : κ.toZFSet ∈ X) : (∀ x ∈ Lev (imgV V X) d, x ∈ imgV V X ↔ x ∈ V) ∧ ∀ a ≤ d, Lev (imgV V X) a = Lev V a := by
  have ag : ∀ x ∈ Lev (imgV V X) d, x ∈ imgV V X ↔ x ∈ V := by
    intro x hx
    refine ⟨fun k => im_sub sub low k, fun k => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (h.lev x).mp hx
    have yk : y ⊆ κ.toZFSet := by
      by_contra no
      obtain ⟨z, h1, h2, h3⟩ := diff_wit (lev_transitive δ) s dw hy top no
      obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp (sub _ k (mem_mos.mpr ⟨z, h2, h1, rfl⟩))
      have ea := fix_low sub low (low a ha) fun w hw => by obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans ha)
      exact h3 (h.inj z h1 _ (low a ha) (e.symm.trans ea.symm) ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    exact ⟨y, hy, fix_low sub low hy yk ▸ k, rfl⟩
  exact ⟨ag, fun a ha => Stg.lev_common (V := imgV V X) (V' := V) (fun x hx _ => ag x hx) a ha ha⟩
end Same

end LogicUnity.CrossRepo.MainCoitPart.Low
