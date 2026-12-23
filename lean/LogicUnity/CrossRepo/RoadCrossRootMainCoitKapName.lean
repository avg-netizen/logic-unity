import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapTree

/-!
# Each name has a tree in L_δ[V]

`exists_tree`: R is a relation on κⁿ in L_δ[V] that is large in the product, a₀ < … < a_{n-1} are indices. There is a set Z ∈ L_δ[V] of functions from initial parts of {a₀, …, a_{n-1}} to κ,
closed under large sets of extensions, and the functions in Z on all of {a₀, …, a_{n-1}} are given by the tuples in R.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Sets
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {n : ℕ}

include hE in
/-- The image of a relation under a function. -/
theorem img {F : (Fin n → Iio c) → ZFSet.{u}} (hF : SFun V F) {R : Set (Fin n → Iio c)} (hR : NumR c (low (place c) V) R) (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) :
    ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ t ∈ R, z = F t := by
  obtain ⟨yR, hyR, kR⟩ := (numR_lev hV hE R).mp hR
  obtain ⟨yF, hyF, kF⟩ := id hF
  obtain ⟨d, B, hB, -, h1, kB⟩ := lev_set (V := V) hE ![yF] (Fin.forall_fin_one.mpr hyF) c
  have td := lev_transitive (V := V) (place d)
  have inB (t) : F t ∈ B := (kB _).mpr (lev_mono (Order.le_succ _) (right_mem td (td _ (h1 0) _ ((kF _).mpr ⟨t, rfl⟩))))
  have b : Bd.{u+1} 3 fun S x => S.So (x 0) fun w q => S.E w (x 1) ∧ q = x 2 :=
    bd_so (T := fun S x w q => S.E w (x 1) ∧ q = x 2) ⟨0, fun _ _ => rfl⟩ ((Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and (Bd.eq ⟨6, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
  obtain ⟨y, hy, ky⟩ := sep_lev (c := c) hE ![yF, yR] (Fin.forall_fin_two.mpr ⟨hyF, hyR⟩) hB b
  refine ⟨y, hy, fun z => (ky z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨w, q, h2, h3, rfl⟩ := Str.so_iff.mp h
    obtain ⟨t, e⟩ := (kF _).mp (vlZ.mp h2)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨t', ht', e'⟩ := (kR _).mp h3
    exact ⟨t, by rwa [pl_inj (otup_inj e')], rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨inB t, Str.so_iff.mpr ⟨_, _, vlZ.mpr ((kF _).mpr ⟨t, rfl⟩), (kR _).mpr ⟨t, ht, rfl⟩, rfl⟩⟩

include hE H in
/-- A section of a relation. -/
theorem section_lev {R : Set (Fin (n+1) → Iio c)} (hR : NumR c (low (place c) V) R) (t : Fin n → Iio c) : os (place c) (im c {x | sn t x ∈ R}) ∈ Lev V (typeLT A) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  have con (y : Iio c) : (fun _ => y) ∈ M.fn 1 := by
    obtain ⟨g, hg, kg⟩ := num_ord hV hE (sfun_const (n := 1) hV hE m ((ord_mem (V := V) (typeLT A) (place y.1)).mpr (typein_lt_type _ _)))
    have : g = fun _ => y.1 := funext fun s => (place_inj (Ordinal.toZFSet_injective (kg s (ZFSet.isOrdinal_toZFSet _)))).symm
    change NumF c _ fun _ => y.1
    exact this ▸ hg
  have hg : ∀ k, (fun s : Fin 1 → Iio c => sn t (s 0) k) ∈ M.fn 1 := by
    refine Fin.lastCases ?_ fun k => ?_
    · simp only [Fin.snoc_last]; exact M.coord 0
    · simp only [Fin.snoc_castSucc]; exact con _
  have k : NumR c (low (place c) V) {s : Fin 1 → Iio c | (fun k => sn t (s 0) k) ∈ R} := M.pull hR hg
  obtain ⟨y, hy, ky⟩ := (numR_lev hV hE _).mp k
  have : y = os (place c) (im c {x | sn t x ∈ R}) := by
    ext z
    rw [ky, mem_oim]
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s 0, hs, e⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, e⟩⟩
  exact this ▸ hy

include hE c in
theorem lev_union {y z : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) (hz : z ∈ Lev V (typeLT A)) : y ∪ z ∈ Lev V (typeLT A) := by
  obtain ⟨d, B, hB, -, h1, kB⟩ := lev_set (V := V) hE ![y, z] (Fin.forall_fin_two.mpr ⟨hy, hz⟩) c
  have td := lev_transitive (V := V) (place d)
  obtain ⟨w, hw, kw⟩ := sep_lev (c := c) hE ![y, z] (Fin.forall_fin_two.mpr ⟨hy, hz⟩) hB (R := fun S x => S.E (x 2) (x 0) ∨ S.E (x 2) (x 1))
    ((Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).or (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩))
  have : w = y ∪ z := by
    ext x
    rw [kw, ZFSet.mem_union]
    refine ⟨fun h => h.2, fun h => ⟨(kB x).mpr (lev_mono (Order.le_succ _) ?_), h⟩⟩
    rcases h with h | h
    · exact td _ (h1 0) _ h
    · exact td _ (h1 1) _ h
  exact this ▸ hw

include hE H in
/-- The pair of two functions. -/
theorem sfun_pair {F G : (Fin n → Iio c) → ZFSet.{u}} (hF : SFun V F) (hG : SFun V G) : SFun V fun t => ZFSet.pair (F t) (G t) := by
  have k : ∀ i, SFun V ((![F, G] : Fin 2 → (Fin n → Iio c) → ZFSet.{u}) i) := Fin.forall_fin_two.mpr ⟨hF, hG⟩
  obtain ⟨d, hd, -, h1⟩ := sfun_bound (V := V) hE k c
  exact sfun_def (k := 1) hE k (G := fun t => ZFSet.pair (F t) (G t)) (d := d) (fun t => pair_lim hd.limit (h1 0 t) (h1 1 t)) (Q := fun S x => S.Pr (x 2) (x 0) (x 1))
    (bd_pr ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) fun s y => prZ

variable {J : Type u} [LinearOrder J] [WellFoundedLT J]

/-- The finite function a_i ↦ t_i. -/
noncomputable def pm (a : Fin n → J) (t : Fin n → Iio c) : ZFSet.{u} := ZFSet.range fun i : Fin n => ZFSet.pair (place (a i)).toZFSet (place (t i).1).toZFSet

theorem mem_pm {a : Fin n → J} {t : Fin n → Iio c} {z : ZFSet.{u}} : z ∈ pm a t ↔ ∃ i, z = ZFSet.pair (place (a i)).toZFSet (place (t i).1).toZFSet := by
  rw [pm, ZFSet.mem_range]; exact exists_congr fun i => eq_comm

theorem pair_pm {a : Fin n → J} {t : Fin n → Iio c} {x y : ZFSet.{u}} : ZFSet.pair x y ∈ pm a t ↔ ∃ i, x = (place (a i)).toZFSet ∧ y = (place (t i).1).toZFSet := by
  rw [mem_pm]; exact exists_congr fun i => ZFSet.pair_inj

theorem mem_pm_sn {a : Fin (n+1) → J} {t : Fin n → Iio c} {x : Iio c} {z : ZFSet.{u}} :
    z ∈ pm a (sn t x) ↔ z ∈ pm (a ∘ Fin.castSucc) t ∨ z = ZFSet.pair (place (a (Fin.last n))).toZFSet (place x.1).toZFSet := by
  rw [mem_pm, mem_pm, Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]

/-- The domain. -/
noncomputable def dm (a : Fin n → J) : ZFSet.{u} := ZFSet.range fun i : Fin n => (place (a i)).toZFSet
theorem mem_dm {a : Fin n → J} {z : ZFSet.{u}} : z ∈ dm a ↔ ∃ i, z = (place (a i)).toZFSet := by
  rw [dm, ZFSet.mem_range]; exact exists_congr fun i => eq_comm

variable (hJ : typeLT J < typeLT A)
include hE H hJ

theorem pm_sfun : ∀ {n : ℕ} (a : Fin n → J), SFun V fun t : Fin n → Iio c => pm a t := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  intro n
  induction n with
  | zero =>
    intro a
    have e : (fun t : Fin 0 → Iio c => pm a t) = fun _ => ∅ := by
      funext t; rw [ZFSet.eq_empty]; intro z hz; obtain ⟨i, -⟩ := mem_pm.mp hz; exact i.elim0
    rw [e]
    refine sfun_const hV hE m ?_
    have := (ord_mem (V := V) (typeLT A) 0).mpr (pos_type c)
    rwa [Ordinal.toZFSet_zero] at this
  | succ n ih =>
    intro a
    have k1 := (ih (a ∘ Fin.castSucc)).reindex hV hE m (Fin.castSucc (n := n))
    have oa (i) : (place (a i)).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr ((typein_lt_type _ _).trans hJ)
    obtain ⟨D, hD, kD⟩ := lev_sq (c := c) hE ((ord_mem (V := V) _ _).mpr hJ) (lev_kap (c := c) (V := V) hE)
    have inD (i) (y : Iio c) : ZFSet.pair (place (a i)).toZFSet (place y.1).toZFSet ∈ D :=
      kD _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ _)) _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr y.2))
    have k : ∀ i, SFun V ((![fun s => pm (a ∘ Fin.castSucc) (s ∘ Fin.castSucc), fun _ => (place (a (Fin.last n))).toZFSet, fun s => (place (s (Fin.last n)).1).toZFSet] :
        Fin 3 → (Fin (n+1) → Iio c) → ZFSet.{u}) i) :=
      Fin.forall_fin_succ.mpr ⟨k1, Fin.forall_fin_two.mpr ⟨sfun_const hV hE m (oa _), sfun_coord hV hE m _⟩⟩
    obtain ⟨g, hg, kg⟩ := sfun_sep hE k (sfun_const hV hE m hD) (R := fun S x => S.E (x 3) (x 0) ∨ S.Pr (x 3) (x 1) (x 2))
      ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).or (bd_pr ⟨3, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
    have e : g = fun t => pm a t := by
      funext s
      ext z
      have es : sn (s ∘ Fin.castSucc) (s (Fin.last n)) = s := sn_comp s id
      refine (kg s z).trans ?_
      rw [show pm a s = pm a (sn (s ∘ Fin.castSucc) (s (Fin.last n))) by rw [es], mem_pm_sn]
      refine ⟨fun h => h.2.imp (fun h => h) fun h => prZ.mp h, fun h => ⟨?_, h.imp (fun h => h) fun h => prZ.mpr h⟩⟩
      rcases h with h | rfl
      · obtain ⟨i, rfl⟩ := mem_pm.mp h; exact inD _ _
      · exact inD _ _
    exact e ▸ hg

theorem dm_lev (a : Fin n → J) (x₀ : Iio c) : dm a ∈ Lev V (typeLT A) := by
  have h1 := (pm_sfun hE H hJ a).into fun _ => x₀
  obtain ⟨y, hy, ky⟩ := sep_lev (c := c) hE ![pm a fun _ => x₀, (place c).toZFSet] (Fin.forall_fin_two.mpr ⟨h1, lev_kap hE⟩) ((ord_mem (V := V) _ _).mpr hJ)
    (R := fun S x => ∃ ξ, S.E ξ (x 1) ∧ S.Vl (x 0) (x 2) ξ) (Bd.ex ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩))
  have : y = dm a := by
    ext z
    rw [ky, mem_dm]
    constructor
    · rintro ⟨-, ξ, -, h⟩; obtain ⟨i, e, -⟩ := pair_pm.mp (vlZ.mp h); exact ⟨i, e⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ _), (place x₀.1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x₀.2), vlZ.mpr (pair_pm.mpr ⟨i, rfl, rfl⟩)⟩
  exact this ▸ hy

omit hE H hJ in
/-- The domain is finite. -/
theorem dm_fnt (a : Fin n → J) : Fnt (dm a) := by
  have mx (T : Set (Fin n)) (hT : T.Nonempty) : ∃ i ∈ T, ∀ k ∈ T, a k ≤ a i := by
    obtain ⟨i, hi, h⟩ := T.toFinite.exists_maximalFor a T hT
    exact ⟨i, hi, fun k hk => (le_total (a k) (a i)).elim id fun l => h hk l⟩
  have cv {k i : Fin n} (h : a k ≤ a i) : (place (a k)).toZFSet = (place (a i)).toZFSet ∨ (place (a k)).toZFSet ∈ (place (a i)).toZFSet := by
    rcases h.eq_or_lt with e | l
    · exact .inl (by rw [e])
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l))
  constructor
  · intro j _ ⟨i, hi, ij⟩
    obtain ⟨i, rfl⟩ := mem_dm.mp hi
    obtain ⟨i', h1, h2⟩ := mx {k | (place (a k)).toZFSet ∈ j} ⟨i, ij⟩
    refine ⟨_, mem_dm.mpr ⟨i', rfl⟩, h1, fun k hk kj => ?_⟩
    obtain ⟨k, rfl⟩ := mem_dm.mp hk
    exact cv (h2 k kj)
  · rintro ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := mem_dm.mp hi
    obtain ⟨i', -, h2⟩ := mx univ ⟨i, trivial⟩
    refine ⟨_, mem_dm.mpr ⟨i', rfl⟩, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := mem_dm.mp hk
    exact cv (h2 k trivial)

variable {μ : Cardinal.{u}} (r : μ.IsRegular) (tA : typeLT A = μ.ord)
include r tA

/-- **A large relation has a tree.** -/
theorem exists_tree : ∀ {n : ℕ} {R : Set (Fin n → Iio c)} (_ : NumR c (low (place c) V) R) {a : Fin n → J} (_ : StrictMono a)
    (_ : (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae {s : J → Iio c | s ∘ a ∈ R}),
    ∃ Z ∈ Lev V (typeLT A), ∃ d : A, ∅ ∈ Z ∧ (∀ q ∈ Z, ∀ i ξ, ZFSet.pair i ξ ∈ q → i ∈ dm a) ∧
      (∀ q ∈ Z, ∀ j ∈ dm a, Dm q (dm a) j → ∃ X ∈ Lev V (place d), X ∈ V ∧ ∀ ξ ∈ X, ∃ q' ∈ Z, Ex q' q j ξ) ∧
      ∀ q ∈ Z, (∀ i ∈ dm a, ∃ ξ, ZFSet.pair i ξ ∈ q) → ∃ t ∈ R, q = pm a t := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  have inf := kap_inf hE H
  have cc : #(Iio c) < μ := by rw [card_place]; exact lt_ord.mp ((typein_lt_type _ c).trans_eq tA)
  intro n
  induction n with
  | zero =>
    intro R hR a ha l
    obtain ⟨s, hs⟩ := M.ae_ne l
    obtain ⟨Z, hZ, kZ⟩ := img hE (pm_sfun hE H hJ a) hR hV
    have p0 (t : Fin 0 → Iio c) : pm a t = ∅ := by rw [ZFSet.eq_empty]; intro z hz; obtain ⟨i, -⟩ := mem_pm.mp hz; exact i.elim0
    refine ⟨Z, hZ, c, (kZ _).mpr ⟨_, hs, (p0 _).symm⟩, fun q hq i ξ h => ?_, fun q hq j hj => ?_, fun q hq _ => (kZ q).mp hq⟩
    · obtain ⟨t, -, rfl⟩ := (kZ q).mp hq
      rw [p0] at h; exact absurd h (ZFSet.notMem_empty _)
    · obtain ⟨i, -⟩ := mem_dm.mp hj; exact i.elim0
  | succ n ih =>
    intro R hR a ha l
    have lt : ∀ k, (a ∘ Fin.castSucc) k < a (Fin.last n) := fun k => ha (Fin.castSucc_lt_last k)
    let R' : Set (Fin n → Iio c) := {s | {x | sn s x ∈ R} ∈ M.D}
    have hR' : NumR c (low (place c) V) R' := M.amen hR
    have l' : M.ae {s : J → Iio c | s ∘ (a ∘ Fin.castSucc) ∈ R'} := by
      refine (M.ae_last hR (a := a ∘ Fin.castSucc) (i := a (Fin.last n)) lt).mp (AE.mono l fun s hs => ?_)
      change sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) ∈ R
      rw [sn_comp]; exact hs
    obtain ⟨Z', hZ', d', z1, z2, z3, z4⟩ := ih hR' (ha.comp Fin.strictMono_castSucc) l'
    -- the new functions
    let R'' : Set (Fin (n+1) → Iio c) := R ∩ {t | t ∘ Fin.castSucc ∈ R'}
    have hR'' : NumR c (low (place c) V) R'' := M.inter hR (M.pull (g := fun k t => t k.castSucc) hR' fun k => M.coord _)
    obtain ⟨Y, hY, kY⟩ := img hE (pm_sfun hE H hJ a) hR'' hV
    -- the sections
    let sec (t : Fin n → Iio c) : ZFSet.{u} := os (place c) (im c {x | sn t x ∈ R})
    have sec_lev (t) : sec t ∈ Lev V (typeLT A) := by
      exact section_lev hE H hR t
    have sm : #(Fin n → Iio c) < μ := by
      simp only [mk_pi, Cardinal.prod_const, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.power_natCast]
      exact (Cardinal.power_nat_le inf).trans_lt cc
    obtain ⟨d, hd⟩ := small_lev r tA sm sec sec_lev
    have dd : ∃ e : A, place d ≤ place e ∧ place d' ≤ place e := (le_total (place d) (place d')).elim (fun h => ⟨d', h, le_rfl⟩) fun h => ⟨d, le_rfl, h⟩
    obtain ⟨e, h1, h2⟩ := dd
    have dml (i : ZFSet.{u}) : i ∈ dm a ↔ i ∈ dm (a ∘ Fin.castSucc) ∨ i = (place (a (Fin.last n))).toZFSet := by
      rw [mem_dm, mem_dm, Fin.exists_fin_succ']; rfl
    have top (i : ZFSet.{u}) (hi : i ∈ dm (a ∘ Fin.castSucc)) : i ∈ (place (a (Fin.last n))).toZFSet := by
      obtain ⟨k, rfl⟩ := mem_dm.mp hi
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (lt k))
    -- functions in Y have the last index in their domain
    have Yl (q) (hq : q ∈ Y) : ∃ ξ, ZFSet.pair (place (a (Fin.last n))).toZFSet ξ ∈ q := by
      obtain ⟨t, -, rfl⟩ := (kY q).mp hq
      exact ⟨_, pair_pm.mpr ⟨Fin.last n, rfl, rfl⟩⟩
    refine ⟨Z' ∪ Y, lev_union (c := c) hE hZ' hY, e, ZFSet.mem_union.mpr (.inl z1), fun q hq i ξ hi => ?_, fun q hq j hj dq => ?_, fun q hq fu => ?_⟩
    · rcases ZFSet.mem_union.mp hq with hq | hq
      · exact (dml i).mpr (.inl (z2 q hq i ξ hi))
      · obtain ⟨t, -, rfl⟩ := (kY q).mp hq
        obtain ⟨k, e, -⟩ := pair_pm.mp hi
        exact mem_dm.mpr ⟨k, e⟩
    · -- q is not in Y
      have jl : j ∈ dm (a ∘ Fin.castSucc) ∨ j = (place (a (Fin.last n))).toZFSet := (dml j).mp hj
      have nl : (place (a (Fin.last n))).toZFSet ∉ j := by
        rcases jl with h | rfl
        · exact fun k => ZFSet.mem_asymm k (top j h)
        · exact ZFSet.mem_irrefl _
      have hq : q ∈ Z' := (ZFSet.mem_union.mp hq).resolve_right fun k => by
        obtain ⟨ξ, hξ⟩ := Yl q k; exact nl (dq.2 _ _ hξ).2
      have dq' : Dm q (dm (a ∘ Fin.castSucc)) j := by
        refine ⟨fun i hi => dq.1 i ((dml i).mpr (.inl hi)), fun i ξ h => ⟨?_, (dq.2 i ξ h).2⟩⟩
        exact z2 q hq i ξ h
      rcases jl with h | rfl
      · obtain ⟨X, hX, pX, kX⟩ := z3 q hq j h dq'
        exact ⟨X, lev_mono h2 hX, pX, fun ξ hξ => (kX ξ hξ).imp fun q' h => ⟨ZFSet.mem_union.mpr (.inl h.1), h.2⟩⟩
      · obtain ⟨t, ht, rfl⟩ := z4 q hq fun i hi => dq'.1 i hi (top i hi)
        refine ⟨sec t, lev_mono h1 (hd t), ?_, fun ξ hξ => ?_⟩
        · exact (sec_mem hV hE m (sec_lev t) (X := {x | sn t x ∈ R}) fun z => mem_oim).mp ht
        · obtain ⟨x, hx, rfl⟩ := mem_oim.mp hξ
          have hx : sn t x ∈ R := hx
          have st : sn t x ∘ Fin.castSucc = t := by funext k; exact Fin.snoc_castSucc (α := fun _ => Iio c) ..
          refine ⟨pm a (sn t x), ZFSet.mem_union.mpr (.inr ((kY _).mpr ⟨_, ⟨hx, ?_⟩, rfl⟩)), fun i ζ h => ?_, mem_pm_sn.mpr (.inr rfl), fun i ζ h => mem_pm_sn.mpr (.inl h)⟩
          · change sn t x ∘ Fin.castSucc ∈ R'; rw [st]; exact ht
          · exact (mem_pm_sn.mp h).imp_right ZFSet.pair_inj.mp
    · rcases ZFSet.mem_union.mp hq with hq | hq
      · obtain ⟨ξ, hξ⟩ := fu _ ((dml _).mpr (.inr rfl))
        exact absurd (top _ (z2 q hq _ ξ hξ)) (ZFSet.mem_irrefl _)
      · obtain ⟨t, ht, rfl⟩ := (kY q).mp hq; exact ⟨t, ht.1, rfl⟩

end Sets
end Stg
end LogicUnity.CrossRepo.MainCoitPart
