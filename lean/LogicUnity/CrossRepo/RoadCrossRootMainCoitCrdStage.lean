import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdLater
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisLev

/-!
# After the first step all maps are elementary

δ = μ.ord > κ a cardinal, V normal at δ, M = (L_δ[V], ∈, V), M_1 = the iterate along one point, well-founded, N_1 = (L_δ1[V_1], ∈, V_1) ≅ M_1.

* `stage_height`: if a nondecreasing unbounded function κ → δ is definable over M, then δ is a limit cardinal and δ_1 = δ. So `Acc V_1 δ_1` holds.
* `stage_no`: then **no nondecreasing unbounded function κ_1 → δ_1 is definable over N_1**.
* `later_los`: Łoś's theorem holds for all formulas along each order over N_1.
* `later_elem`: **for a cardinal δ > κ all maps M_{1+a} → M_{1+b}, a ≤ b, are elementary for all formulas.** So at a cardinal only the first map, M → M_1, can fail to be elementary.
* `measure_first`: a normal measure on all subsets of κ, and every set in some L_d[V]. Then at δ = ℵ_{α+κ}, α ≥ κ, the maps M → M_J, J ≠ ∅, are not elementary and all maps after the first
  step are.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Stage
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {μ : Cardinal.{u}} (h : ℵ₀ < μ) (e : typeLT A = μ.ord)

include hE H h e in
/-- A cardinal δ > κ with a definable unbounded function κ → δ is a limit cardinal. -/
theorem cofK_limit (C : CofK c V) {ν : Cardinal.{u}} (l : ν < μ) : Order.succ ν < μ := by
  refine (Order.succ_le_of_lt l).lt_of_ne fun q => ?_
  have cc : place c < μ.ord := e ▸ typein_lt_type (α := A) (· < ·) c
  have ν0 : ℵ₀ ≤ ν := Order.lt_succ_iff.mp (q ▸ h)
  have r : μ.IsRegular := q ▸ Cardinal.isRegular_succ ν0
  have h1 := C.cof hE H
  rw [e, r.cof_ord] at h1
  exact absurd ((h1.trans_le (Ordinal.cof_le_card _))) (not_le.mpr (lt_ord.mp cc))

variable {T : Str.{u+1}} {j : (levS A V).M → T.M} {k : T.M} {ev : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)} → T.M}

include H in
/-- **The elements of a set j(B)**: at most |β|⁺ many, if κ × B is a part of L_β[V]. -/
theorem ult_count (acc : Acc V (typeLT A)) (U : (levS A V).IsUlt (kapL c V hE) T j k ev) (B : Lev V (typeLT A)) {β : Ordinal.{u}} (inf : ω ≤ β) (κβ : place c ≤ β)
    (hB : ∀ (x : Iio c), ∀ y ∈ B.1, ZFSet.pair (place x.1).toZFSet y ∈ Lev V β) : #{y : T.M // T.E y (j B)} ≤ Cardinal.lift.{u+1} (Order.succ β.card) := by
  have hV := ((normalAt_iff hE).mp H).1
  have tr := lev_transitive (V := V) (typeLT A)
  obtain ⟨fB, h1, h2⟩ := U.const B
  choose f hf using fun y : {y : T.M // T.E y (j B)} => U.onto y.1
  have dQ (g : Lev V (typeLT A)) : DM A V 1 fun v => (v 0).1 ∈ g.1 ∧ ∃ x y : Lev V (typeLT A), y.1 ∈ B.1 ∧ (v 0).1 = ZFSet.pair x.1 y.1 :=
    (Dl.memc g.2 _).and ((Df.exN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => (w 2).1 ∈ B.1 ∧ (w 0).1 = ZFSet.pair (w 1).1 (w 2).1) ((Dl.memc B.2 _).and (Dl.pair tr 0 1 2))).congr fun v =>
      ⟨fun ⟨x, y, k⟩ => ⟨![x, y], k⟩, fun ⟨w, k⟩ => ⟨w 0, w 1, k⟩⟩)
  choose u hu ku using fun y => Dl.cut (V := V) (a := typeLT A) (Q := fun z => z ∈ (f y).1.1 ∧ ∃ x y : Lev V (typeLT A), y.1 ∈ B.1 ∧ z = ZFSet.pair x.1 y.1) (dQ (f y).1)
  have low (y) : ∀ z ∈ u y, z ∈ Lev V β := fun z hz => by
    obtain ⟨-, l, x, b, hb, e⟩ := (ku y z).mp hz
    obtain ⟨x', y', e'⟩ := ((fnL hE).mp (f y).2).2 z l
    rw [e'] at e ⊢
    exact hB _ _ (by rw [(ZFSet.pair_injective e).2]; exact hb)
  refine le_trans (Cardinal.mk_le_of_injective (f := fun y => (⟨u y, ⟨_, hu y⟩, low y⟩ : {y : ZFSet.{u} // (∃ E, y ∈ Lev V E) ∧ ∀ z ∈ y, z ∈ Lev V β})) fun y y' q => ?_) (small_count hV inf κβ)
  have q : u y = u y' := congrArg Subtype.val q
  refine Subtype.ext ((hf y).symm.trans (Eq.trans ?_ (hf y')))
  have m : T.E (ev (f y)) (ev fB) := by rw [hf, h2]; exact y.2
  have x₀ : Nonempty (Iio c) := Filter.nonempty_of_neBot (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D
  obtain ⟨x₀⟩ := x₀
  have d : DM A V 1 fun v => ∃ z, (levS A V).Vl (f y).1 (v 0) z ∧ (levS A V).Vl (f y').1 (v 0) z := by
    refine (Df.fixN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => ∃ z, (levS A V).Vl (w 1) (w 0) z ∧ (levS A V).Vl (w 2) (w 0) z) ?_ ![(f y).1, (f y').1]).congr fun v => Iff.rfl
    exact Df.ex (Q := fun (w : Fin 3 → Lev V (typeLT A)) z => (levS A V).Vl (w 1) (w 0) z ∧ (levS A V).Vl (w 2) (w 0) z) ((dm_vl (1 : Fin 4) 0 3).and (dm_vl (2 : Fin 4) 0 3))
  refine (U.eq _ _).mpr (large_up hE H acc ((U.mem _ _).mp m) d x₀ fun x _ ⟨z, l1, b, l2, l3⟩ => ⟨z, l1, ?_⟩)
  have eb : b = B := Subtype.ext (((fnL hE).mp fB.2).1 x |>.unique (vlL.mp l2) (vlL.mp (h1 ⟨_, plM x⟩ (mem_kap.mpr ⟨x, rfl⟩))))
  have l3 : z.1 ∈ B.1 := eb ▸ l3
  have : ZFSet.pair (place x.1).toZFSet z.1 ∈ u y := (ku y _).mpr ⟨tr _ (f y).1.2 _ (vlL.mp l1), vlL.mp l1, ⟨_, plM x⟩, z, l3, rfl⟩
  rw [q] at this
  exact vlL.mpr ((ku y' _).mp this).2.1

variable (I : Type u) [LinearOrder I] [Unique I] [WellFoundedLT (OI hE H I)]

include h e in
/-- **The first iterate has the same height**, if a nondecreasing unbounded function κ → δ is definable over M. -/
theorem stage_height (C : CofK c V) : typeLT (OI hE H I) = μ.ord := by
  have hδ := hE.limC (pos_type c)
  let m := ((normalAt_iff hE).mp H).2
  have acc := card_acc hE H h e
  obtain ⟨ev, U⟩ := one_ult hE H I
  refine le_antisymm (not_lt.mp fun l => ?_) ?_
  · -- each jc a is below μ
    obtain ⟨q, hq⟩ := place_onto (A := OI hE H I) l
    obtain ⟨a, qa, -⟩ := exists_jc hδ m I q
    have big : μ.ord < place (jc hδ m I a) := hq ▸ place_lt.mpr qa
    have la : place a < typeLT A := typein_lt_type (α := A) (· < ·) a
    obtain ⟨d, d1, d2, d3⟩ := hE.lt_closed (max_lt (max_lt la (typein_lt_type (α := A) (· < ·) c)) (show ω < typeLT A by rw [e, ← ord_aleph0]; exact ord_lt_ord.mpr h))
    have cnt := ult_count hE H acc U ⟨(place a).toZFSet, (ord_mem _ _).mpr la⟩ (β := d) ((le_max_right _ _).trans d1.le) (((le_max_right _ _).trans (le_max_left _ _)).trans d1.le) fun x y hy => by
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      exact pair_lim d3.limit ((ord_mem _ _).mpr ((place_lt.mpr x.2).trans (((le_max_right _ _).trans (le_max_left _ _)).trans_lt d1)))
        ((ord_mem _ _).mpr (ho.trans (((le_max_left _ _).trans (le_max_left _ _)).trans_lt d1)))
    -- the ordinals below jc a are classes
    have inj : Cardinal.lift.{u+1} (place (jc hδ m I a)).card ≤ #{y : SIter hE H I // SIter.mem hE H I y (SIter.cst hE H I ⟨(place a).toZFSet, (ord_mem _ _).mpr la⟩)} := by
      have ex (o : Iio (place (jc hδ m I a))) : ∃ y : SIter hE H I, ((col hE H I).e y).1 = o.1.toZFSet := by
        obtain ⟨y, hy⟩ := (col hE H I).e.surjective ⟨o.1.toZFSet, (ord_mem _ _).mpr (lt_trans o.2 (typein_lt_type _ _))⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      choose g hg using ex
      rw [← Cardinal.mk_Iio_ordinal]
      refine Cardinal.mk_le_of_injective (f := fun o => ⟨g o, ((col hE H I).mem _ _).mpr (by change ((col hE H I).e (g o)).1 ∈ ((col hE H I).e _).1; rw [hg, col_cst]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr o.2)⟩) fun o o' q => ?_
      have q : g o = g o' := congrArg Subtype.val q
      exact Subtype.ext (Ordinal.toZFSet_injective ((hg o).symm.trans ((congrArg (fun y => ((col hE H I).e y).1) q).trans (hg o'))))
    have := Cardinal.lift_le.mp (inj.trans cnt)
    have dμ : d.card < μ := lt_ord.mp (e ▸ d2)
    exact absurd (big.le) (not_le.mpr (lt_ord.mpr (this.trans_lt (cofK_limit hE H h e C dμ))))
  · rw [← e]
    exact Ordinal.type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono (jc hδ m I) fun _ _ l => jc_lt hδ m I l).ltEmbedding⟩

include h e in
/-- `Acc` for the first iterate. -/
theorem stage_acc (C : CofK c V) : Acc (VI hE H I) (typeLT (OI hE H I)) :=
  card_acc (ampI hE H I) (norI hE H I) h (stage_height hE H h e I C)

include h e in
/-- **Over the first iterate no nondecreasing unbounded function κ_1 → δ_1 is definable.** -/
theorem stage_no (C : CofK c V) : ¬ CofK (cI hE H I) (VI hE H I) := by
  have hV := ((normalAt_iff hE).mp H).1
  have acc := card_acc hE H h e
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  obtain ⟨ev, U⟩ := one_ult hE H I
  rintro ⟨k, klt, km, kub, r, χ, p', ek⟩
  let i := col hE H I
  let p : Fin r → SIter hE H I := fun n => i.e.symm (p' n)
  have R (a y : SIter hE H I) : TrI hE H I (χ : F (r+2)) (Fin.append p ![a, y]) ↔ ∃ x : Iio (cI hE H I), (i.e a).1 = (place x.1).toZFSet ∧ (i.e y).1 = (k x).toZFSet := by
    refine (tr_equiv i.e i.mem i.big _ (χ : F (r+2)) _).trans (Iff.trans (iff_of_eq (congrArg _ ?_)) (ek ![i.e a, i.e y]).symm)
    funext n
    refine Fin.addCases (fun n => ?_) (fun n => ?_) n
    · rw [Function.comp_apply, Fin.append_left, Fin.append_left]; exact i.e.apply_symm_apply _
    · rw [Function.comp_apply, Fin.append_right, Fin.append_right]
      revert n; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have kap {a : SIter hE H I} (l : SIter.mem hE H I a (SIter.cst hE H I (kapL c V hE))) : ∃ x : Iio (cI hE H I), (i.e a).1 = (place x.1).toZFSet := by
    have : (i.e a).1 ∈ (i.e (SIter.kap hE H I)).1 := (i.mem _ _).mp l
    rw [show i.e (SIter.kap hE H I) = _ from col_kap hE H I] at this
    exact mem_kap.mp this
  -- a level for the subsets of κ × κ
  obtain ⟨a₀, pb⟩ : ∃ a₀ : A, ∀ y ∈ Lev V (typeLT A), (∀ z ∈ y, PP c z) → y ∈ Lev V (place a₀) := by
    obtain ⟨d, d1, d2, d3⟩ := hE.lt_closed (max_lt (typein_lt_type (α := A) (· < ·) c) (show ω < typeLT A by rw [e, ← ord_aleph0]; exact ord_lt_ord.mpr h))
    have dμ : d.card < μ := lt_ord.mp (e ▸ d2)
    obtain ⟨a₀, ha⟩ := place_onto (A := A) (o := (Order.succ d.card).ord) (by rw [e]; exact ord_lt_ord.mpr (cofK_limit hE H h e C dμ))
    refine ⟨a₀, fun y hy k => ?_⟩
    rw [ha]
    refine small_part hV ((le_max_right _ _).trans d1.le) ((le_max_left _ _).trans d1.le) hy fun z hz => ?_
    obtain ⟨x, x', rfl⟩ := k z hz
    exact pair_lim d3.limit ((ord_mem _ _).mpr ((place_lt.mpr x.2).trans ((le_max_left _ _).trans_lt d1))) ((ord_mem _ _).mpr ((place_lt.mpr x'.2).trans ((le_max_left _ _).trans_lt d1)))
  refine ult_no H acc C pb U (χ : F (r+2)) p (fun a l => ?_) (fun a b y z lb l ha hb => ?_) (fun o ho => ?_) (fun y => ?_) fun a y u w ha l l' => ?_
  · obtain ⟨x, hx⟩ := kap l
    refine ⟨i.e.symm ⟨(k x).toZFSet, (ord_mem _ _).mpr (klt x)⟩, (R _ _).mpr ⟨x, hx, ?_⟩⟩
    rw [i.e.apply_symm_apply]
  · obtain ⟨x, e1, e2⟩ := (R _ _).mp ha
    obtain ⟨x', e3, e4⟩ := (R _ _).mp hb
    have l : (i.e a).1 ∈ (i.e b).1 := (i.mem _ _).mp l
    rw [e1, e3, Ordinal.toZFSet_mem_toZFSet_iff] at l
    rcases (km (show x ≤ x' from ((place_lt (A := OI hE H I)).mp l).le)).lt_or_eq with q | q
    · exact .inl ((i.mem _ _).mpr (by change (i.e y).1 ∈ (i.e z).1; rw [e2, e4]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr q))
    · exact .inr (i.e.injective (Subtype.ext (by rw [e2, e4, q])))
  · obtain ⟨a, rfl⟩ := place_onto (A := A) ho
    obtain ⟨x, hx⟩ := kub _ (typein_lt_type (α := OI hE H I) (· < ·) (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 I a))
    have e1 := col_cst hE H I a
    refine ⟨i.e.symm ⟨(place x.1).toZFSet, (ord_mem _ _).mpr (typein_lt_type _ _)⟩, (i.mem _ _).mpr ?_, i.e.symm ⟨(k x).toZFSet, (ord_mem _ _).mpr (klt x)⟩, (R _ _).mpr ⟨x, ?_, ?_⟩, ?_⟩
    · change (i.e _).1 ∈ (i.e (SIter.kap hE H I)).1
      rw [i.e.apply_symm_apply, show i.e (SIter.kap hE H I) = _ from col_kap hE H I]
      exact mem_kap.mpr ⟨x, rfl⟩
    · rw [i.e.apply_symm_apply]
    · rw [i.e.apply_symm_apply]
    · refine hx.lt_or_eq.imp (fun q => (i.mem _ _).mpr ?_) fun q => i.e.injective (Subtype.ext ?_)
      · change (i.e _).1 ∈ (i.e _).1
        rw [i.e.apply_symm_apply]; exact e1 ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr q
      · rw [i.e.apply_symm_apply]; exact e1.trans (congrArg _ q)
  · obtain ⟨G, rfl⟩ := exists_cl hE H y
    obtain ⟨n, f, a, hf, eF⟩ := id G.2
    obtain ⟨d, hd⟩ := hf.bounded hV hE
    have hF (s) : G.1 s ∈ Lev V (place d) := by rw [eF]; exact hd _
    refine ⟨place d, typein_lt_type (α := A) (· < ·) d, fun o ho l => ?_⟩
    rintro (q | q)
    · have q : Lg hE H I {s | o.toZFSet ∈ G.1 s} := q
      obtain ⟨s, hs⟩ := M.ae_ne q
      exact absurd ((ord_mem _ _).mp (lev_transitive (V := V) _ _ (hF s) _ hs)) (not_lt.mpr l)
    · obtain ⟨s, hs⟩ := M.ae_ne ((cl_eq hE H).mp q)
      have hs : o.toZFSet = G.1 s := hs
      exact absurd ((ord_mem _ _).mp (hs ▸ hF s)) (not_lt.mpr l)
  · obtain ⟨x, -, e2⟩ := (R _ _).mp ha
    have l : (i.e w).1 ∈ (i.e y).1 := (i.mem _ _).mp l
    have l' : (i.e u).1 ∈ (i.e w).1 := (i.mem _ _).mp l'
    refine (i.mem _ _).mpr ?_
    change (i.e u).1 ∈ (i.e y).1
    rw [e2] at l ⊢
    exact (ZFSet.isOrdinal_toZFSet _).isTransitive _ l l'

end Stage

/-! ### The maps after a stage -/

section Tail
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **If witnesses can be chosen over a well-founded stage N_I, then all maps M_{I+a} → M_{I+b} are elementary.** -/
theorem tail_elem (I : Type u) [LinearOrder I] [WellFoundedLT (OI hE H I)] (hU : ∀ (J : Type u) [LinearOrder J], Unif (ampI hE H I) (norI hE H I) J) (W : Type u) [LinearOrder W] [WellFoundedLT W]
    {a b : W} (l : a ≤ b) {n : ℕ} (φ : F n) (x : Fin n → SIter hE H (I ⊕ₗ Iio a)) :
    TrI hE H (I ⊕ₗ Iio b) φ (fun i => SIter.map hE H (sm_mono I (incl_mono l)) (x i)) ↔ TrI hE H (I ⊕ₗ Iio a) φ x := by
  obtain ⟨q, q1, -, -⟩ := iter_unique (siter_isIter (ampI hE H I) (norI hE H I) W) (tail_isIter hE H I W)
  choose y hy using fun i => (q a).e.surjective (x i)
  obtain rfl : (fun i => (q a).e (y i)) = x := funext hy
  have h1 := tr_equiv (q b).e (q b).mem (q b).big _ φ fun i => SIter.map (ampI hE H I) (norI hE H I) (incl_mono l) (y i)
  have h2 := tr_equiv (q a).e (q a).mem (q a).big _ φ y
  refine Iff.trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => (q1 a b l (y i)).symm))) h1.symm) (Iff.trans ?_ h2)
  exact map_elem (ampI hE H I) (norI hE H I) (incl_mono l) (hU _) (hU _) φ y

variable {μ : Cardinal.{u}} (h : ℵ₀ < μ) (e : typeLT A = μ.ord) (I : Type u) [LinearOrder I] [Unique I] [WellFoundedLT (OI hE H I)]

include h e in
/-- **After the first step witnesses can be chosen**, if they cannot over M. -/
theorem later_unif (C : CofK c V) (J : Type u) [LinearOrder J] : Unif (ampI hE H I) (norI hE H I) J :=
  acc_unif (ampI hE H I) (norI hE H I) (stage_acc hE H h e I C) (stage_no hE H h e I C) J

include h e in
/-- **Łoś's theorem for all formulas over the first iterate.** -/
theorem later_los (C : CofK c V) (J : Type u) [LinearOrder J] : LosAll (ampI hE H I) (norI hE H I) J :=
  (los_all_iff (ampI hE H I) (norI hE H I)).mpr (later_unif hE H h e I C J)

include h e in
/-- **At a cardinal δ > κ all maps after the first step are elementary**: M_{1+a} → M_{1+b} for a ≤ b in a well-order W, for all formulas in ∈ and V. -/
theorem later_elem (W : Type u) [LinearOrder W] [WellFoundedLT W] {a b : W} (l : a ≤ b) {n : ℕ} (φ : F n) (x : Fin n → SIter hE H (I ⊕ₗ Iio a)) :
    TrI hE H (I ⊕ₗ Iio b) φ (fun i => SIter.map hE H (sm_mono I (incl_mono l)) (x i)) ↔ TrI hE H (I ⊕ₗ Iio a) φ x := by
  by_cases C : CofK c V
  · exact tail_elem hE H I (fun J _ => later_unif hE H h e I C J) W l φ x
  · have acc := card_acc hE H h e
    exact map_elem hE H _ (acc_unif hE H acc C _) (acc_unif hE H acc C _) φ x

include h e in
/-- **One step and no more**: if Łoś's theorem fails over M at the cardinal δ, then M → M_J is not elementary for any J ≠ ∅, and all maps after the first step are elementary. -/
theorem one_step (C : CofK c V) : (∀ (J : Type u) [LinearOrder J] [Nonempty J], ¬ CstElem hE H J) ∧
    ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (a b : W) (l : a ≤ b) (n : ℕ) (φ : F n) (x : Fin n → SIter hE H (I ⊕ₗ Iio a)),
      TrI hE H (I ⊕ₗ Iio b) φ (fun i => SIter.map hE H (sm_mono I (incl_mono l)) (x i)) ↔ TrI hE H (I ⊕ₗ Iio a) φ x :=
  ⟨fun J _ _ => cofK_not_elem hE H C J, fun W _ _ _ _ l _ φ x => later_elem hE H h e I W l φ x⟩

end Tail

/-! ### A normal measure on all subsets of κ -/

open Sam (fam)
open Dis (amb fam_normal fam_card)

/-- **The first step fails, the later ones do not.** U is a normal measure on κ, V = `fam U` the family of its elements, every set is in some L_d[V], α ≥ κ and δ = ℵ_{α+κ}. All iterates
along well-orders are well-founded. No map M → M_J, J ≠ ∅, is elementary; all maps M_{1+a} → M_{1+b}, a ≤ b, are elementary, for all formulas in ∈ and V. -/
theorem measure_first {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) (all : ∀ x : ZFSet.{u}, ∃ d, x ∈ Lev (fam U) d) {α : Ordinal.{u}} (κα : typeLT Ω ≤ α) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (H : NormalAt (fam U) (place c) (typeLT A)),
      place c = typeLT Ω ∧ typeLT A = (ℵ_ (α + typeLT Ω)).ord ∧ (∀ (J : Type u) [LinearOrder J] [WellFoundedLT J], WellFoundedLT (OI hE H J)) ∧
        (∀ (J : Type u) [LinearOrder J] [Nonempty J], ¬ LosAll hE H J ∧ ¬ CstElem hE H J) ∧
          ∀ (I : Type u) [LinearOrder I] [Unique I] (W : Type u) [LinearOrder W] [WellFoundedLT W] (a b : W) (l : a ≤ b) (n : ℕ) (φ : F n) (x : Fin n → SIter hE H (I ⊕ₗ Iio a)),
            TrI hE H (I ⊕ₗ Iio b) φ (fun i => SIter.map hE H (sm_mono I (incl_mono l)) (x i)) ↔ TrI hE H (I ⊕ₗ Iio a) φ x := by
  obtain ⟨θ, -, θ0, eθ⟩ := fam_card U
  have κ0 : 0 < typeLT Ω := by rw [← eθ]; exact (ord_pos.mpr (aleph0_pos.trans θ0))
  have hμ : ℵ₀ < ℵ_ (α + typeLT Ω) := aleph0_lt_aleph.mpr (κ0.trans_le le_add_self)
  have l : typeLT Ω < (ℵ_ (α + typeLT Ω)).ord := (κα.trans_lt (lt_add_of_pos_right _ κ0)).trans_le ((le_omega_self _).trans_eq (ord_aleph _).symm)
  obtain ⟨A, _, _, c, U', tA, hc, hV⟩ := amb U l
  have hE : Ample (typeLT A) := by rw [tA]; exact ample_card hμ
  have H : NormalAt (fam U) (place c) (typeLT A) := by rw [hc]; exact fam_normal U _
  have wf (J : Type u) [LinearOrder J] [WellFoundedLT J] : WellFoundedLT (OI hE H J) := by
    clear all
    revert H; rw [← hV]; intro H; exact ofZ_wf hE U' J
  have C : CofK c (fam U) := aleph_cofK hE H (α := α) (by rw [tA, hc]) (by rw [tA]; exact correct_all (fam_normal U 0).sub all hμ l _)
  refine ⟨A, inferInstance, inferInstance, c, hE, H, hc, tA, wf, fun J _ _ => ⟨fun L => cofK_not_unif hE H C J ((los_all_iff hE H).mp L), cofK_not_elem hE H C J⟩, fun I _ _ W _ _ a b l n φ x => ?_⟩
  have : WellFoundedLT I := ⟨Finite.wellFounded_of_trans_of_irrefl _⟩
  have := wf I
  exact later_elem hE H hμ tA I W l φ x

end LogicUnity.CrossRepo.MainCoitPart
