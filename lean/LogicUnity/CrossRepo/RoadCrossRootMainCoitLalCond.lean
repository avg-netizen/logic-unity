import LogicUnity.CrossRepo.RoadCrossRootMainCoitLalFull
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowCond

/-!
# Condensation for every limit δ

`condensation_all`: **there is one finite list L of bounded formulas such that, for each class V, each limit δ and each X ⊆ L_δ[V] with witnesses in X for the formulas of L (`Low.Wit`), the collapse of X is a
level L_d[V'], d ≤ δ a limit, V' the image of V ∩ X** (`Low.Cnd`). Nothing is assumed on V, on an ordinal κ, or on which ordinals are in X. δ = κ + ω and δ = ω are allowed.

For δ > ω the proof is that of `CoitLowCond` with the formula of `CoitLalFull`. For δ = ω the levels are the sets V_n, and the collapse is all of L_ω, since X has the empty set and is closed under x ∪ {y}.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Lal
open Set Ordinal FirstOrder Cardinal
open Rel Dir Str Cert
open Stg (Sub1 strX mos mem_mos mos_fix mos_rank imgV)
open Low (Wit Wl Df2 Wit.sub wit_sub1 Cnd sat_low inj_low mem_low big_low)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- Condensation above ω. -/
theorem condensation_above : ∃ L : List (Σ n, Fm (n+1)), ∀ (V X : Set ZFSet.{u}) (δ : Ordinal.{u}), Order.IsSuccLimit δ → ω < δ → X ⊆ Lev V δ → Wit L V (Lev V δ) X → ∃ d, Cnd V X δ d := by
  obtain ⟨Θ, h1, h2, h3⟩ := exists_lvA.{u}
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
  refine ⟨Df2 :: ⟨0, .eq 0 0⟩ :: ⟨1, φ2⟩ :: ⟨2, φ1⟩ :: ⟨3, φ3⟩ :: Wl Θ, fun V X δ LE hω s w => ?_⟩
  have t := lev_transitive (V := V) δ
  have wd : Wit [Df2] V (Lev V δ) X := w.sub fun p hp => by rw [List.mem_singleton.mp hp]; exact List.mem_cons_self
  have wt : Wit (Wl Θ) V (Lev V δ) X := w.sub fun p hp => by simp [hp]
  -- each element of X is in a level that is in X
  have rcg (x : ZFSet.{u}) (hx : x ∈ X) : ∃ z ∈ X, x ∈ z ∧ ∃ β, ∀ y, y ∈ mos X z ↔ y ∈ Lev (imgV V X) β := by
    obtain ⟨b, hb, xb⟩ := lev_lt LE (s hx)
    obtain ⟨z, hz, Y, hY, B, hB, kz, l⟩ := h3 V δ LE hω b hb
    obtain ⟨B', b1, b2⟩ := w ⟨1, φ2⟩ (by simp) ![x] (fun i => by rw [Subsingleton.elim i 0]; exact hx)
      ⟨B, hB, (k2 (ZV V) _).mp ⟨Y, l.1, l.1, z, l.2.1, (kz _).mpr xb, (h1 V z Y B).mpr l⟩⟩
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
    have := (ord_mem (V := V) δ 0).mpr LE.bot_lt; rwa [Ordinal.toZFSet_zero] at this, rfl⟩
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

/-! ### The level ω -/

/-- The empty set. -/
def Em0 : Σ n, Fm (n+1) := ⟨0, .all 0 .bot⟩
theorem em0_iff {V : Set ZFSet.{u}} (v : Fin 0 → ZFSet.{u}) (y : ZFSet.{u}) : Em0.2.Sat (ZV V) (Fin.snoc v y : Fin 1 → ZFSet.{u}) ↔ y = ∅ := by
  rw [ZFSet.eq_empty]; exact Iff.rfl

/-- The set x ∪ {y}. -/
theorem exists_adj : ∃ φ : Fm 3, ∀ (V : Set ZFSet.{u}) (v : Fin 3 → ZFSet.{u}), φ.Sat (ZV V) v ↔ ∀ z, z ∈ v 2 ↔ z ∈ v 0 ∨ z = v 1 := by
  have : Ale.Uf.{u} 3 fun _ v => (∀ z ∈ v 2, z ∈ v 0 ∨ z = v 1) ∧ (∀ z ∈ v 0, z ∈ v 2) ∧ v 1 ∈ v 2 := by uf
  obtain ⟨φ, h⟩ := this
  refine ⟨φ, fun V v => (h V v).symm.trans ⟨fun ⟨h1, h2, h3⟩ z => ⟨h1 z, fun k => k.elim (h2 z) fun e => e ▸ h3⟩, fun k => ⟨fun z => (k z).mp, fun z hz => (k z).mpr (.inl hz), (k _).mpr (.inr rfl)⟩⟩⟩

/-- A class with the empty set that is closed under x ∪ {y} has all elements of L_ω. -/
theorem fin_all {V T : Set ZFSet.{u}} (t0 : ∅ ∈ T) (t1 : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, ∀ w, w ∈ z ↔ w ∈ x ∨ w = y) : ∀ n : ℕ, (Lev V n).Finite ∧ Lev V n ⊆ T := by
  classical
  intro n
  induction n with
  | zero => exact ⟨by rw [Nat.cast_zero, show Lev V 0 = ∅ from Set.eq_empty_of_forall_notMem fun x hx => by obtain ⟨b, hb, -⟩ := mem_lev.mp hx; exact absurd hb not_lt_zero]; exact Set.finite_empty,
      fun x hx => by obtain ⟨b, hb, -⟩ := mem_lev.mp hx; rw [Nat.cast_zero] at hb; exact absurd hb not_lt_zero⟩
  | succ n ih =>
    have e : ((n+1 : ℕ) : Ordinal.{u}) = Order.succ (n : Ordinal.{u}) := by rw [Nat.cast_succ, Order.succ_eq_add_one]
    have sub (x) (hx : x ∈ Lev V ((n+1 : ℕ) : Ordinal.{u})) : ∀ z ∈ x, z ∈ Lev V (n : Ordinal.{u}) := by
      rw [e, lev_succ] at hx
      obtain ⟨m, χ, p, k⟩ := hx
      exact fun z hz => ((k z).mp hz).1
    constructor
    · refine Set.Finite.of_finite_image (f := fun x => {z | z ∈ x}) (ih.1.powerset.subset ?_) fun x _ y _ h => ZFSet.ext fun z => Set.ext_iff.mp h z
      rintro _ ⟨x, hx, rfl⟩; exact sub x hx
    · intro x hx
      have key : ∀ s : Set ZFSet.{u}, s.Finite → s ⊆ Lev V (n : Ordinal.{u}) → ∃ z ∈ T, ∀ w, w ∈ z ↔ w ∈ s := by
        intro s hs
        induction s, hs using Set.Finite.induction_on with
        | empty => exact fun _ => ⟨∅, t0, fun w => iff_of_false (ZFSet.notMem_empty _) (Set.notMem_empty _)⟩
        | @insert y s _ _ ih' =>
          intro h
          obtain ⟨z, hz, k⟩ := ih' fun w hw => h (.inr hw)
          obtain ⟨z', hz', k'⟩ := t1 z hz y (ih.2 (h (.inl rfl)))
          exact ⟨z', hz', fun w => (k' w).trans ⟨fun q => q.elim (fun q => .inr ((k w).mp q)) .inl, fun q => q.elim .inr fun q => .inl ((k w).mpr q)⟩⟩
      obtain ⟨z, hz, k⟩ := key {z | z ∈ x} (ih.1.subset (sub x hx)) (sub x hx)
      exact (ZFSet.ext k : z = x) ▸ hz

/-- **Condensation for every limit δ, with one finite list of formulas.** -/
theorem condensation_all : ∃ L : List (Σ n, Fm (n+1)), ∀ (V X : Set ZFSet.{u}) (δ : Ordinal.{u}), Order.IsSuccLimit δ → X ⊆ Lev V δ → Wit L V (Lev V δ) X → ∃ d, Cnd V X δ d := by
  obtain ⟨L, hL⟩ := condensation_above.{u}
  obtain ⟨φ, hφ⟩ := exists_adj.{u}
  refine ⟨Df2 :: Em0 :: ⟨2, φ⟩ :: Wl φ ++ L, fun V X δ hδ s w => ?_⟩
  rcases (omega0_le_of_isSuccLimit hδ).lt_or_eq with l | rfl
  · exact hL V X δ hδ l s (w.sub fun p hp => List.mem_append_right _ hp)
  have t := lev_transitive (V := V) ω
  have wd : Wit [Df2] V (Lev V ω) X := w.sub fun p hp => by rw [List.mem_singleton.mp hp]; simp
  have wt : Wit (Wl φ) V (Lev V ω) X := w.sub fun p hp => by simp [hp]
  refine ⟨ω, le_rfl, isSuccLimit_omega0, fun z => ?_, inj_low t s wd, fun x hx y _ => mem_low t s wd hx, fun x hx => big_low t s wd hx⟩
  let T : Set ZFSet.{u} := {z | ∃ x ∈ X, mos X x = z}
  have t0 : ∅ ∈ T := by
    obtain ⟨y, hy, k⟩ := w Em0 (by simp) Fin.elim0 (fun i => i.elim0) ⟨∅, by have := (ord_mem (V := V) ω 0).mpr omega0_pos; rwa [Ordinal.toZFSet_zero] at this, (em0_iff _ _).mpr rfl⟩
    obtain rfl := (em0_iff _ _).mp k
    exact ⟨∅, hy, (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨y, h, -⟩ := mem_mos.mp hz; exact ZFSet.notMem_empty _ h⟩
  have t1 : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, ∀ w, w ∈ z ↔ w ∈ x ∨ w = y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have e2 (z : ZFSet.{u}) : (Fin.snoc ![x, y] z : Fin 3 → ZFSet.{u}) = ![x, y, z] := funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
    haveI : Fact (Order.IsSuccLimit (ω : Ordinal.{u})) := ⟨isSuccLimit_omega0⟩
    have m : x ∪ {y} ∈ Lev V ω := (Ale.BF.uni (k := 0) (.cst (s hx)) (Ale.BF.sing (.cst (s hy)))).into (v := Fin.elim0) fun i => i.elim0
    obtain ⟨z, hz, k⟩ := w ⟨2, φ⟩ (by simp) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩) ⟨x ∪ {y}, m, (hφ V _).mpr fun w => by
      simp only [e2]; exact ZFSet.mem_union.trans (or_congr Iff.rfl ZFSet.mem_singleton)⟩
    have k : φ.Sat (ZV V) (Fin.snoc ![x, y] z : Fin 3 → ZFSet.{u}) := k
    rw [e2] at k
    have q := (sat_low t s wd φ wt ![x, y, z] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨hy, hz⟩⟩)).mpr k
    exact ⟨_, ⟨z, hz, rfl⟩, (hφ _ _).mp q⟩
  constructor
  · intro hz
    obtain ⟨b, hb, k⟩ := lev_lt isSuccLimit_omega0 hz
    obtain ⟨n, rfl⟩ := lt_omega0.mp hb
    exact (fin_all (V := imgV V X) t0 t1 n).2 k
  · -- hereditarily finite
    rintro ⟨x, hx, rfl⟩
    have key : ∀ n : ℕ, ∀ x ∈ Lev V (n : Ordinal.{u}), mos X x ∈ Lev (imgV V X) ω := by
      intro n
      induction n with
      | zero => intro x hx; obtain ⟨b, hb, -⟩ := mem_lev.mp hx; rw [Nat.cast_zero] at hb; exact absurd hb not_lt_zero
      | succ n ih =>
        intro x hx
        have e : ((n+1 : ℕ) : Ordinal.{u}) = Order.succ (n : Ordinal.{u}) := by rw [Nat.cast_succ, Order.succ_eq_add_one]
        rw [e, lev_succ] at hx
        obtain ⟨m, χ, p, k⟩ := hx
        have fin : {z | z ∈ mos X x}.Finite := by
          refine ((fin_all (V := V) (T := univ) trivial (fun x _ y _ => ⟨x ∪ {y}, trivial, fun w => ZFSet.mem_union.trans (or_congr Iff.rfl ZFSet.mem_singleton)⟩) n).1.image (mos X)).subset ?_
          intro z hz
          obtain ⟨y, h, -, rfl⟩ := mem_mos.mp hz
          exact ⟨y, ((k y).mp h).1, rfl⟩
        have hin : ∀ z ∈ {z | z ∈ mos X x}, z ∈ Lev (imgV V X) ω := by
          intro z hz
          obtain ⟨y, h, -, rfl⟩ := mem_mos.mp hz
          exact ih y ((k y).mp h).1
        choose! r r1 r2 using fun z (hz : z ∈ {z | z ∈ mos X x}) => lev_lt isSuccLimit_omega0 (hin z hz)
        obtain ⟨B, hB, kB⟩ : ∃ B < (ω : Ordinal.{u}), ∀ z ∈ {z | z ∈ mos X x}, r z ≤ B := by
          rcases {z | z ∈ mos X x}.eq_empty_or_nonempty with e | ne
          · exact ⟨0, omega0_pos, fun z hz => absurd (e ▸ hz : z ∈ (∅ : Set _)) (Set.notMem_empty _)⟩
          · obtain ⟨z, hz, h⟩ := Set.exists_max_image _ r fin ne
            exact ⟨r z, r1 z hz, h⟩
        obtain ⟨y, hy, ky⟩ := Ale.fin_mem (V := imgV V X) (a := B) fin fun z hz => lev_mono (kB z hz) (r2 z hz)
        rw [show mos X x = y from ZFSet.ext fun z => (ky z).symm]
        exact lev_mono (isSuccLimit_omega0.succ_lt hB).le hy
    obtain ⟨b, hb, k⟩ := lev_lt isSuccLimit_omega0 (s hx)
    obtain ⟨n, rfl⟩ := lt_omega0.mp hb
    exact key n x k

end LogicUnity.CrossRepo.MainCoitPart.Lal
