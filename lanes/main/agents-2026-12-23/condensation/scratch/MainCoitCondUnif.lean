import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondElem

/-!
# Łoś's theorem for all formulas: the exact condition

`unif_iff`: let `Acc V δ`. Witnesses can be chosen almost everywhere along I ≠ ∅ iff no nondecreasing function κ → δ with unbounded values is definable
over M = (L_δ[V], ∈, V).

`card_los`, `card_map`, `card_pi`: for a cardinal δ > κ, singular or not, whose cofinality is not the one of κ, the theorem of Łoś holds for all formulas
and all maps are elementary.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **The level of the first witness is bounded almost everywhere.** -/
theorem core_witness (acc : Acc V (typeLT A)) (no : ¬ CofK c V) {k n : ℕ} (φ : F (n+1)) {f : Fin n → (Fin k → Iio c) → ZFSet.{u}} (hf : ∀ i, SFun V (f i))
    {I : Type u} [LinearOrder I] (a : Fin k → I) :
    ∃ b < typeLT A, Lg hE H I {s | (∃ y, TrM A V φ (Fin.snoc (fun i => ⟨f i (s ∘ a), (hf i).into _⟩) y)) →
      ∃ y, y.1 ∈ Lev V b ∧ TrM A V φ (Fin.snoc (fun i => ⟨f i (s ∘ a), (hf i).into _⟩) y)} := by
  classical
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have t := lev_transitive (V := V) (typeLT A)
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  have κM : (place c).toZFSet ∈ Lev V (typeLT A) := lev_kap (c := c) hE
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨Θ1, Θ2⟩ := hΘ V (place c) hV
  let W (s : Fin k → Iio c) (y : Lev V (typeLT A)) : Prop := TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) y)
  let P (s : Fin k → Iio c) (d : ZFSet.{u}) : Prop := ∃ y w : Lev V (typeLT A), W s y ∧ Θ.Sat (ZV V) ![y.1, d, (place c).toZFSet, w.1]
  let l (s : Fin k → Iio c) : Ordinal.{u} := sInf {D | P s D.toZFSet}
  have ex (s) (h : ∃ y, W s y) : ∃ D < typeLT A, P s D.toZFSet := by
    obtain ⟨y, hy⟩ := h
    obtain ⟨b, hb, yb⟩ := lev_lt (hE.closed (pos_type c)).limit y.2
    obtain ⟨D, bD, hD, w, hw, k⟩ := Θ2 _ hE (typein_lt_type _ c) b hb
    exact ⟨D, hD, y, ⟨w, hw⟩, hy, k _ (lev_mono bD.le yb)⟩
  have ordP {s} {d : ZFSet.{u}} (h : P s d) : ∃ D : Ordinal.{u}, d = D.toZFSet := by
    obtain ⟨y, w, -, h⟩ := h
    obtain ⟨-, D, T, e, -⟩ := Θ1 _ _ _ h
    exact ⟨D, e⟩
  have hl (s) : l s < typeLT A := by
    by_cases h : ∃ y, W s y
    · obtain ⟨D, hD, k⟩ := ex s h
      exact (csInf_le' (show D ∈ {D : Ordinal.{u} | P s D.toZFSet} from k)).trans_lt hD
    · have : {D : Ordinal.{u} | P s D.toZFSet} = ∅ := eq_empty_iff_forall_notMem.mpr fun D ⟨y, w, k, _⟩ => h ⟨y, k⟩
      change sInf _ < _
      rw [this, Ordinal.sInf_empty]; exact pos_type c
  have lP (s) (h : ∃ y, W s y) : P s (l s).toZFSet := by
    obtain ⟨D, hD, k⟩ := ex s h
    exact csInf_mem (s := {D : Ordinal.{u} | P s D.toZFSet}) ⟨D, k⟩
  -- the relation P is definable
  have dP : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ P s (v 1).1 := by
    have dT : DM A V 4 fun w => Θ.Sat (ZV V) ![(w 2).1, (w 1).1, (place c).toZFSet, (w 3).1] := by
      refine ((((Fm.dl (V := V) (typeLT A) Θ).rename (![2, 1, 4, 3] : Fin 4 → Fin 5)).fix (⟨_, κM⟩ : Lev V (typeLT A)))).congr fun w => ?_
      refine iff_of_eq (congrArg (Θ.Sat (ZV V)) (funext fun i => ?_))
      fin_cases i <;> rfl
    refine (Df.exN (n := 2) (k := 2) (R := fun w : Fin 4 → Lev V (typeLT A) => (∃ s : Fin k → Iio c, (w 0).1 = otup (pl c s) ∧ W s (w 2)) ∧
      Θ.Sat (ZV V) ![(w 2).1, (w 1).1, (place c).toZFSet, (w 3).1]) (((dm_form hE H φ hf).rename ![0, 2]).and dT)).congr fun v => ?_
    constructor
    · rintro ⟨s, e, y, w, h1, h2⟩
      exact ⟨![y, w], ⟨s, e, h1⟩, h2⟩
    · rintro ⟨x, ⟨s, e, h1⟩, h2⟩
      exact ⟨s, e, x 0, x 1, h1, h2⟩
  have dtup : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) :=
    ((dm_sfun (sfun_tup hV hE m k)).rename (![0, 0] : Fin 2 → Fin 2)).congr fun v => ⟨fun ⟨s, e⟩ => ⟨s, e, e⟩, fun ⟨s, e, _⟩ => ⟨s, e⟩⟩
  have dl : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ (v 1).1 = (l s).toZFSet := by
    have h0 : (∅ : ZFSet.{u}) ∈ Lev V (typeLT A) := by have := ordM (pos_type c); rwa [Ordinal.toZFSet_zero] at this
    refine ((dP.and (Df.all (Q := fun (v : Fin 2 → Lev V (typeLT A)) (d : Lev V (typeLT A)) => d.1 ∈ (v 1).1 → ¬ ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ P s d.1)
        ((Dl.mem (2 : Fin 3) 1).imp (dP.rename (![0, 2] : Fin 2 → Fin 3)).not))).or
      (dtup.and ((Df.all (Q := fun (v : Fin 2 → Lev V (typeLT A)) (d : Lev V (typeLT A)) => ¬ ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ P s d.1)
        (dP.rename (![0, 2] : Fin 2 → Fin 3)).not).and (Dl.eqc h0 (1 : Fin 2))))).congr fun v => ?_
    constructor
    · rintro ⟨s, e1, e2⟩
      by_cases h : ∃ y, W s y
      · refine .inl ⟨⟨s, e1, by rw [e2]; exact lP s h⟩, fun d hd ⟨s', e3, k⟩ => ?_⟩
        obtain rfl := pl_inj (otup_inj (e1.symm.trans e3))
        obtain ⟨D, e⟩ := ordP k
        rw [e2, e] at hd
        rw [e] at k
        exact not_lt.mpr (csInf_le' (show D ∈ {D : Ordinal.{u} | P s D.toZFSet} from k)) (Ordinal.toZFSet_mem_toZFSet_iff.mp hd)
      · refine .inr ⟨⟨s, e1⟩, fun d ⟨s', e3, y, w, k, _⟩ => ?_, ?_⟩
        · obtain rfl := pl_inj (otup_inj (e1.symm.trans e3))
          exact h ⟨y, k⟩
        · have : {D : Ordinal.{u} | P s D.toZFSet} = ∅ := eq_empty_iff_forall_notMem.mpr fun D ⟨y, w, k, _⟩ => h ⟨y, k⟩
          rw [e2]
          change Ordinal.toZFSet (sInf {D : Ordinal.{u} | P s D.toZFSet}) = _
          rw [this, Ordinal.sInf_empty, Ordinal.toZFSet_zero]
    · rintro (⟨⟨s, e1, k⟩, q⟩ | ⟨⟨s, e1⟩, q, e2⟩)
      · have h : ∃ y, W s y := by obtain ⟨y, w, k, _⟩ := k; exact ⟨y, k⟩
        obtain ⟨D, e⟩ := ordP k
        rw [e] at k
        refine ⟨s, e1, e.trans (congrArg _ (le_antisymm (not_lt.mp fun lt => ?_) (csInf_le' (show D ∈ {D : Ordinal.{u} | P s D.toZFSet} from k))))⟩
        exact q ⟨_, ordM (hl s)⟩ (by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) ⟨s, e1, lP s h⟩
      · refine ⟨s, e1, ?_⟩
        have : {D : Ordinal.{u} | P s D.toZFSet} = ∅ := eq_empty_iff_forall_notMem.mpr fun D k => by
          obtain ⟨D', hD', k'⟩ := ex s (by obtain ⟨y, w, k, _⟩ := k; exact ⟨y, k⟩)
          exact q ⟨_, ordM hD'⟩ ⟨s, e1, k'⟩
        change _ = Ordinal.toZFSet (sInf {D : Ordinal.{u} | P s D.toZFSet})
        rw [this, Ordinal.sInf_empty, Ordinal.toZFSet_zero, e2]
  obtain ⟨b, hb, kb⟩ := core_bound hE H acc no hl dl a
  refine ⟨b, hb, AE.mono kb fun s hs h => ?_⟩
  obtain ⟨y, w, k, q⟩ := lP (s ∘ a) h
  obtain ⟨-, D, T, e, -, -, -, yD, -⟩ := Θ1 _ _ _ q
  have e : D = l (s ∘ a) := (Ordinal.toZFSet_injective e).symm
  have hs : l (s ∘ a) ≤ b := hs
  exact ⟨y, lev_mono (e ▸ hs) yD, k⟩

include hE H in
/-- **Witnesses can be chosen, if there is no definable unbounded function κ → δ.** -/
theorem acc_unif (acc : Acc V (typeLT A)) (no : ¬ CofK c V) (I : Type u) [LinearOrder I] : Unif hE H I := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  intro n φ F h
  obtain ⟨k, a, f, hf, e⟩ := sname_common hV hE m (fun i => (F i).1) fun i => (F i).2
  have ev (s : I → Iio c) : (fun i => vat (F i) s) = fun i => (⟨f i (s ∘ a), (hf i).into _⟩ : Lev V (typeLT A)) := funext fun i => Subtype.ext (congrFun (e i) s)
  obtain ⟨b, hb, kb⟩ := core_witness hE H acc no φ hf a
  obtain ⟨b, rfl⟩ := place_onto (A := A) hb
  let R (s : Fin k → Iio c) (z : ZFSet.{u}) : Prop := ∃ hz : z ∈ Lev V (typeLT A), TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) ⟨z, hz⟩)
  obtain ⟨G, hG, kG⟩ := choose_acc acc (R := R) ((dm_form hE H φ hf).congr fun v => exists_congr fun s => and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨(v 1).2, h⟩⟩) b hE H
  refine ⟨⟨fun s => G (s ∘ a), k, G, a, hG, rfl⟩, AE.mono (AE.inter h kb) fun s hs => ?_⟩
  have h1 : ∃ y, TrM A V φ (Fin.snoc (fun i => vat (F i) s) y) := hs.1
  rw [ev] at h1
  obtain ⟨y, yb, hy⟩ := hs.2 h1
  obtain ⟨-, hz, q⟩ := kG (s ∘ a) ⟨y.1, yb, y.2, hy⟩
  change TrM A V φ (Fin.snoc (fun i => vat (F i) s) _)
  rw [ev]; exact q

include hE H in
/-- **A definable unbounded function κ → δ has no name.** -/
theorem cofK_not_unif (h : CofK c V) (I : Type u) [LinearOrder I] [Nonempty I] : ¬ Unif hE H I := by
  intro U
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  obtain ⟨g, g1, g2, g3, r, χ, p, e⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let X : SName c V I := ⟨fun s => (place (s i₀).1).toZFSet, 1, _, fun _ => i₀, sfun_coord hV hE m 0, rfl⟩
  let F' : Fin (r+1) → SName c V I := Fin.snoc (fun i => cname hE (p i)) X
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  have ev (s : I → Iio c) (y : Lev V (typeLT A)) : (Fin.snoc (fun i => vat (F' i) s) y : Fin (r+1+1) → Lev V (typeLT A)) = Fin.append p ![vat X s, y] := by
    funext i
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · rw [Fin.snoc_last]; exact (Fin.append_right p ![vat X s, y] 1).symm
    · rw [Fin.snoc_castSucc]
      refine Eq.trans ?_ (Fin.append_right p ![vat X s, y] 0).symm
      simp only [F', Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc]
      refine Eq.trans ?_ (Fin.append_left p ![vat X s, y] i).symm
      simp only [F', Fin.snoc_castSucc]; rfl
  have key (s : I → Iio c) (y : Lev V (typeLT A)) : TrM A V (χ : F (r+1+1)) (Fin.snoc (fun i => vat (F' i) s) y) ↔ y.1 = (g (s i₀)).toZFSet := by
    rw [ev]
    refine (e ![vat X s, y]).symm.trans ⟨?_, fun q => ⟨s i₀, rfl, q⟩⟩
    rintro ⟨x, e1, e2⟩
    obtain rfl : s i₀ = x := Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))
    exact e2
  obtain ⟨G, hG⟩ := U _ (χ : F (r+1+1)) F' (ae_of_forall _ fun s => ⟨⟨_, ordM (g1 (s i₀))⟩, (key s _).mpr rfl⟩)
  obtain ⟨n, q, a, hq, eG⟩ := id G.2
  obtain ⟨b, hb⟩ := hq.bounded hV hE
  obtain ⟨x, hx⟩ := g3 _ (typein_lt_type (α := A) (· < ·) b)
  have h2 : M.ae {s : I → Iio c | x < s i₀} := M.ae_snoc (a := (Fin.elim0 : Fin 0 → I)) (fun k => k.elim0) (fun _ => Ioi x) (ae_of_forall _ fun _ => M.tail _)
  obtain ⟨s, s1, s2⟩ := M.ae_ne (AE.inter hG h2)
  have s1 : G.1 s = (g (s i₀)).toZFSet := (key s _).mp s1
  have s3 : G.1 s ∈ Lev V (place b) := by rw [eG]; exact hb _
  rw [s1] at s3
  exact absurd ((ord_mem _ _).mp s3) (not_lt.mpr (hx.trans (g2 (le_of_lt s2))))

/-- **The exact condition**, for a level δ with `Acc V δ` and an order I ≠ ∅. -/
theorem unif_iff (acc : Acc V (typeLT A)) (I : Type u) [LinearOrder I] [Nonempty I] : Unif hE H I ↔ ¬ CofK c V :=
  ⟨fun U h => cofK_not_unif hE H h I U, fun no => acc_unif hE H acc no I⟩

/-! ### Cardinals δ -/

include hE H in
/-- **An unbounded nondecreasing function κ → δ gives the same cofinality.** -/
theorem CofK.cof (h : CofK c V) : (typeLT A).cof = (place c).cof := by
  obtain ⟨g, g1, g2, g3, -⟩ := h
  have LE := (hE.closed (pos_type c)).limit
  choose f hf using fun x => place_onto (A := A) (g1 x)
  have mono : Monotone f := fun x y l => not_lt.mp fun k => by
    have := place_lt.mpr k
    rw [hf, hf] at this
    exact not_lt.mpr (g2 l) this
  have big (a : A) : ∃ x, a < f x := by
    obtain ⟨x, hx⟩ := g3 _ (LE.succ_lt (typein_lt_type (α := A) (· < ·) a))
    exact ⟨x, place_lt.mp (by rw [hf]; exact Order.succ_le_iff.mp hx)⟩
  rw [Ordinal.cof_type, show (place c).cof = Order.cof (Iio c) from (Order.cof_Iio c).symm]
  apply le_antisymm
  · refine Order.le_cof_iff.mpr fun S hS => (Order.cof_le (s := f '' S) fun a => ?_).trans Cardinal.mk_image_le
    obtain ⟨x, hx⟩ := big a
    obtain ⟨y, hy, l⟩ := hS x
    exact ⟨f y, ⟨y, hy, rfl⟩, hx.le.trans (mono l)⟩
  · choose q hq using big
    refine Order.le_cof_iff.mpr fun S hS => (Order.cof_le (s := q '' S) fun x => ?_).trans Cardinal.mk_image_le
    obtain ⟨a, ha, l⟩ := hS (f x)
    refine ⟨q a, ⟨a, ha, rfl⟩, not_lt.mp fun k => ?_⟩
    exact absurd ((hq a).trans_le (mono k.le)) (not_lt.mpr l)

section Card
variable {μ : Cardinal.{u}} (h : ℵ₀ < μ) (e : typeLT A = μ.ord)
include h e

include hE H in
/-- For a cardinal δ > κ the condition `Acc` holds. -/
theorem card_acc : Acc V (typeLT A) := by
  rw [e]
  exact acc_card ((normalAt_iff hE).mp H).1 h (e ▸ typein_lt_type (α := A) (· < ·) c)

/-- **The exact condition for a cardinal δ > κ**, singular or regular. -/
theorem card_unif_iff (I : Type u) [LinearOrder I] [Nonempty I] : Unif hE H I ↔ ¬ CofK c V := unif_iff hE H (card_acc hE H h e) I

/-- **For a cardinal δ > κ whose cofinality is not the one of κ** witnesses can be chosen. -/
theorem card_unif (ne : (typeLT A).cof ≠ (place c).cof) (I : Type u) [LinearOrder I] : Unif hE H I :=
  acc_unif hE H (card_acc hE H h e) (fun k => ne (k.cof hE H)) I

/-- **Łoś's theorem for all formulas**, for a cardinal δ > κ with cof δ ≠ cof κ. -/
theorem card_los (ne : (typeLT A).cof ≠ (place c).cof) (I : Type u) [LinearOrder I] : LosAll hE H I := (los_all_iff hE H).mpr (card_unif hE H h e ne I)

/-- **The maps between the iterates are elementary**, for a cardinal δ > κ with cof δ ≠ cof κ. -/
theorem card_map (ne : (typeLT A).cof ≠ (place c).cof) {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) {n : ℕ} (φ : F n)
    (x : Fin n → SIter hE H I) : TrI hE H J φ (fun i => SIter.map hE H hσ (x i)) ↔ TrI hE H I φ x :=
  map_elem hE H hσ (card_unif hE H h e ne I) (card_unif hE H h e ne J) φ x

/-- **The map from M into the iterate is elementary**, for a cardinal δ > κ with cof δ ≠ cof κ. -/
theorem card_cst (ne : (typeLT A).cof ≠ (place c).cof) (I : Type u) [LinearOrder I] {n : ℕ} (φ : F n) (x : Fin n → Lev V (typeLT A)) :
    TrI hE H I φ (fun i => SIter.cst hE H I (x i)) ↔ TrM A V φ x := cst_elem hE H (card_unif hE H h e ne I) φ x

/-- **The maps between the well-founded stages are elementary**, for a cardinal δ > κ with cof δ ≠ cof κ. -/
theorem card_pi (ne : (typeLT A).cof ≠ (place c).cof) {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]
    {a b : W} (l : a ≤ b) {n : ℕ} (φ : F n) (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    In' (vv hE H b) (Lev (vv hE H b) (dl hE H b)) φ (fun i => pi hE H l (x i)) ↔ In' (vv hE H a) (Lev (vv hE H a) (dl hE H a)) φ x :=
  pi_elem hE H l (card_unif hE H h e ne _) (card_unif hE H h e ne _) φ x

end Card

end LogicUnity.CrossRepo.MainCoitPart
