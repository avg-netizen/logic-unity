import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruSame
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbExample

/-!
# The whole picture for a small level

`normal_succ`: J : L_d[W] → L_δ[V] elementary, δ closed for definable parts (`Acc`, for example a cardinal): L_{d+1}[W] has no new parts of elements of L_d[W], so **W is normal on κ' at d + 1**.
`no_map_below`: κ not countable: L_{d+1}[W] has no map from ω onto κ'.

`small_level_exact`: from a normal measure on all subsets of one set there are a countable d and W, normal on κ at d and at d + 1, with well-founded iterates, such that **L_{d+2}[W] has a map from ω onto κ and L_{d+1}[W] has none; no W' ⊇ W is
normal on κ at any e ≥ d + 2; and (d, W) is the only such level with this κ**.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

section Below
variable {W V : Set ZFSet.{u}} {κ κ' d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) (kd : κ' < d)
include h hd hδ

/-- **No new parts at d + 1.** -/
theorem no_new_part (acc : Acc V δ) {y b : ZFSet.{u}} (hy : y ∈ Lev W (Order.succ d)) (hb : b ∈ Lev W d) (s : y ⊆ b) : y ∈ Lev W d := by
  rw [lev_succ] at hy
  obtain ⟨n, φ, p, e⟩ := hy
  have U : UF.{u} n fun V δ v => ∀ b : Lev V δ, ∃ y : Lev V δ, ∀ z : Lev V δ, z.1 ∈ y.1 ↔ z.1 ∈ b.1 ∧ In' V (Lev V δ) φ (Fin.snoc v z : Fin (n+1) → Lev V δ) := by
    refine UF.all (Q := fun V δ (v : Fin n → Lev V δ) (b : Lev V δ) => ∃ y : Lev V δ, ∀ z : Lev V δ, z.1 ∈ y.1 ↔ z.1 ∈ b.1 ∧ In' V (Lev V δ) φ (Fin.snoc v z : Fin (n+1) → Lev V δ))
      (UF.ex (Q := fun V δ (v : Fin (n+1) → Lev V δ) (y : Lev V δ) => ∀ z : Lev V δ, z.1 ∈ y.1 ↔ z.1 ∈ (v (Fin.last n)).1 ∧ In' V (Lev V δ) φ (Fin.snoc (Fin.init v) z : Fin (n+1) → Lev V δ))
        (UF.all (Q := fun V δ (v : Fin (n+2) → Lev V δ) (z : Lev V δ) => z.1 ∈ (v (Fin.last (n+1))).1 ↔ z.1 ∈ (v (Fin.last n)↟).1 ∧ In' V (Lev V δ) φ (Fin.snoc (Fin.init (Fin.init v)) z : Fin (n+1) → Lev V δ))
          ((UF.mem (Fin.last (n+2)) (Fin.last (n+1))↟).iff ((UF.mem (Fin.last (n+2)) (Fin.last n)↟↟).and (((UF.of φ).rename (Fin.snoc (fun i => i↟↟↟) (Fin.last (n+2)) : Fin (n+1) → Fin (n+3))).congr
            fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_)))))))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.init]
  have top := (h.uf hd hδ U p).mpr fun b => by
    obtain ⟨b0, h1, h2⟩ : ∃ b0 < δ, b.1 ∈ Lev V b0 := by
      have gen : ∀ x ∈ Lev V δ, ∃ b0 < δ, x ∈ Lev V b0 := fun x hx => by
        rw [lev_limit hδ] at hx
        simpa only [mem_iUnion, mem_Iio, exists_prop] using hx
      exact gen _ b.2
    have D : Dl V (Lev V δ) 1 fun v => (v 0).1 ∈ b.1 ∧ ∃ hz : (v 0).1 ∈ Lev V δ, In' V (Lev V δ) φ (Fin.snoc (fun i => J (p i)) ⟨(v 0).1, hz⟩ : Fin (n+1) → Lev V δ) := by
      refine (Dl.memc b.2 0).and ((Df.fixN (n := 1) (k := n) ((Dl.form φ).rename (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) fun i => J (p i)).congr fun v => ⟨fun ⟨_, k⟩ => ?_, fun k => ⟨(v 0).2, ?_⟩⟩)
      · refine Eq.mp (congrArg _ (funext fun i => ?_)) k
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · refine Eq.mp (congrArg _ (funext fun i => ?_)) k
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨y, hy, ey⟩ := Dl.cut (V := V) (a := δ) (Q := fun z => z ∈ b.1 ∧ ∃ hz : z ∈ Lev V δ, In' V (Lev V δ) φ (Fin.snoc (fun i => J (p i)) ⟨z, hz⟩ : Fin (n+1) → Lev V δ)) D
    refine ⟨⟨y, acc b0 h1 y hy fun z hz => lev_transitive _ _ h2 _ ((ey z).mp hz).2.1⟩, fun z => (ey z.1).trans ⟨fun k => ⟨k.2.1, k.2.2.2⟩, fun k => ⟨z.2, k.1, z.2, k.2⟩⟩⟩
  obtain ⟨y', hy'⟩ := top ⟨b, hb⟩
  have t := lev_transitive (V := W) d
  have : y = y'.1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨k1, k2⟩ := (e z).mp hz
      exact (hy' ⟨z, k1⟩).mpr ⟨s hz, k2⟩
    · intro hz
      have k1 := t _ y'.2 _ hz
      exact (e z).mpr ⟨k1, ((hy' ⟨z, k1⟩).mp hz).2⟩
  rw [this]; exact y'.2

include kd in
/-- **Normal one level further.** -/
theorem normal_succ (acc : Acc V δ) (H : NormalAt W κ' d) : NormalAt W κ' (Order.succ d) := by
  have dn {x : ZFSet.{u}} (hx : x ∈ Lev W (Order.succ d)) (s : x ⊆ κ'.toZFSet) : x ∈ Lev W d := no_new_part h hd hδ acc hx ((ord_mem _ _).mpr kd) s
  refine ⟨H.sub, H.empty, fun x hx y hy a b => H.inter x (dn hx (H.sub x a)) y (dn hy (H.sub y b)) a b, fun x hx s => H.ultra x (dn hx s) s, H.tail, fun f hf fu => H.normal f ?_ fu⟩
  have k2 : Order.succ (Order.succ (Order.succ κ')) < d := hd.succ_lt (hd.succ_lt (hd.succ_lt kd))
  refine no_new_part h hd hδ acc hf (lev_mono k2.le (lz_mem W _)) fun z hz => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (fu.1 hz)
  have up {a : ZFSet.{u}} (ha : a ∈ κ'.toZFSet) : a ∈ Lev W κ' := by
    obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha; exact (ord_mem _ _).mpr hx
  exact (mem_lz W _).mpr (lev_pair (up ha) (up hb))

omit h hd hδ in
/-- "x is a number." -/
theorem uf_nat {n : ℕ} (i : Fin n) : UF.{u} n fun _ _ v => ∃ k : ℕ, (v i).1 = nu k := by
  refine ((uf_ord i).and (UF.all (Q := fun V δ (v : Fin n → Lev V δ) (m : Lev V δ) => (m.1 ∈ (v i).1 ∨ m.1 = (v i).1) → m.1 = ∅ ∨ ∃ k : Lev V δ, Sc (ZV V) m.1 k.1)
    (((UF.mem (Fin.last n) i↟).or (UF.eq (Fin.last n) i↟)).imp ((UF.empty (Fin.last n)).or (UF.ex (Q := fun V δ (v : Fin (n+1) → Lev V δ) (k : Lev V δ) => Sc (ZV V) (v (Fin.last n)).1 k.1)
      ((UF.bd bd_sc).rename ![(Fin.last n)↟, Fin.last (n+1)])))))).congr fun V δ hδ v => ?_
  have t := lev_transitive (V := V) δ
  constructor
  · rintro ⟨k, e⟩
    refine ⟨by rw [e]; exact ZFSet.isOrdinal_toZFSet _, fun m hm => ?_⟩
    obtain ⟨j, ej⟩ : ∃ j, m.1 = nu j := by
      rcases hm with hm | hm
      · rw [e] at hm; obtain ⟨j, -, h⟩ := mem_nu.mp hm; exact ⟨j, h⟩
      · exact ⟨k, hm.trans e⟩
    cases j with
    | zero => exact .inl (by rw [ej, nu]; simp)
    | succ j => exact .inr ⟨⟨nu j, nu_lev hδ j⟩, by rw [ej]; exact scZ.mpr rfl⟩
  · rintro ⟨o, k⟩
    obtain ⟨a, ea⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp o
    rcases lt_or_ge a ω with l | l
    · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp l; exact ⟨j, ea.symm⟩
    · have m : (ω : Ordinal.{u}).toZFSet ∈ (v i).1 ∨ (ω : Ordinal.{u}).toZFSet = (v i).1 := by
        rw [← ea]
        rcases l.lt_or_eq with l | l
        · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
        · exact .inr (by rw [l])
      have mL : (ω : Ordinal.{u}).toZFSet ∈ Lev V δ := by
        rcases m with m | m
        · exact t _ (v i).2 _ m
        · rw [m]; exact (v i).2
      rcases k ⟨_, mL⟩ m with k | ⟨⟨x, hx⟩, k⟩
      · have : (nu 0 : ZFSet.{u}) ∈ (∅ : ZFSet.{u}) := by rw [← show _ = ∅ from k]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
        exact absurd this (ZFSet.notMem_empty _)
      · obtain ⟨b, hb, eb⟩ := Ordinal.mem_toZFSet_iff.mp (show x ∈ (ω : Ordinal.{u}).toZFSet from k.1)
        obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hb
        obtain rfl : nu j = x := eb
        have := scZ.mp k
        exact absurd (Ordinal.toZFSet_injective this) (Ordinal.natCast_lt_omega0 _).ne'

/-- **No map from ω onto κ' at d + 1**, if κ is not countable. -/
theorem no_map_below (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet) (unc : ¬ (Iio κ).Countable) {g : ZFSet.{u}} (hg : g ∈ Lev W (Order.succ d))
    (fu : ∀ n x x', ZFSet.pair (nu n) x ∈ g → ZFSet.pair (nu n) x' ∈ g → x = x') : ¬ ∀ x < κ', ∃ n, ZFSet.pair (nu n) x.toZFSet ∈ g := by
  intro on
  rw [lev_succ] at hg
  obtain ⟨n, φ, p, e⟩ := hg
  let P : LvR.{u} (n+2) := fun V δ v => ∃ z : Lev V δ, z.1 = ZFSet.pair (v (Fin.last n)↟).1 (v (Fin.last (n+1))).1 ∧ In' V (Lev V δ) φ (Fin.snoc (Fin.init (Fin.init v)) z : Fin (n+1) → Lev V δ)
  have uP : UF (n+2) P := by
    refine UF.ex (Q := fun V δ (v : Fin (n+2) → Lev V δ) (z : Lev V δ) => z.1 = ZFSet.pair (v (Fin.last n)↟).1 (v (Fin.last (n+1))).1 ∧ In' V (Lev V δ) φ (Fin.snoc (Fin.init (Fin.init v)) z : Fin (n+1) → Lev V δ))
      ((UF.pair (Fin.last (n+2)) (Fin.last n)↟↟ (Fin.last (n+1))↟).and (((UF.of φ).rename (Fin.snoc (fun i => i↟↟↟) (Fin.last (n+2)) : Fin (n+1) → Fin (n+3))).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_))))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.init]
  -- P at a tuple, a number and an element
  let P' : ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), (Fin n → Lev V δ) → Lev V δ → Lev V δ → Prop := fun V δ v a b => P V δ (Fin.snoc (Fin.snoc v a : Fin (n+1) → Lev V δ) b)
  have uP' {m : ℕ} (r : Fin n → Fin m) (a b : Fin m) : UF.{u} m fun V δ v => P' V δ (fun i => v (r i)) (v a) (v b) :=
    (uP.rename (Fin.snoc (Fin.snoc r a : Fin (n+1) → Fin m) b : Fin (n+2) → Fin m)).congr fun V δ _ v => iff_of_eq (congrArg (P V δ) (funext fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]))
  have pW (a b : Lev W d) : P' W d p a b ↔ ZFSet.pair a.1 b.1 ∈ g := by
    simp only [P', P, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
    rw [e]
    constructor
    · rintro ⟨z, ez, k⟩
      refine ⟨ez ▸ z.2, ?_⟩
      rwa [show z = ⟨ZFSet.pair a.1 b.1, ez ▸ z.2⟩ from Subtype.ext ez] at k
    · rintro ⟨hz, k⟩; exact ⟨⟨_, hz⟩, rfl, k⟩
  have U : UF.{u} (n+1) fun V δ v => (∀ x : Lev V δ, x.1 ∈ (v (Fin.last n)).1 → ∃ a : Lev V δ, (∃ k : ℕ, a.1 = nu k) ∧ P' V δ (Fin.init v) a x) ∧
      ∀ a x y : Lev V δ, (∃ k : ℕ, a.1 = nu k) → P' V δ (Fin.init v) a x → P' V δ (Fin.init v) a y → x.1 = y.1 :=
    (UF.all (Q := fun V δ (v : Fin (n+1) → Lev V δ) (x : Lev V δ) => x.1 ∈ (v (Fin.last n)).1 → ∃ a : Lev V δ, (∃ k : ℕ, a.1 = nu k) ∧ P' V δ (Fin.init v) a x) ((UF.mem _ _).imp
      (UF.ex (Q := fun V δ (v : Fin (n+2) → Lev V δ) (a : Lev V δ) => (∃ k : ℕ, a.1 = nu k) ∧ P' V δ (Fin.init (Fin.init v)) a (v (Fin.last (n+1)))) ((uf_nat (Fin.last (n+2))).and (uP' (fun i => i↟↟↟) (Fin.last (n+2)) (Fin.last (n+1))↟))))).and
    (UF.all (Q := fun V δ (v : Fin (n+1) → Lev V δ) (a : Lev V δ) => ∀ x y : Lev V δ, (∃ k : ℕ, a.1 = nu k) → P' V δ (Fin.init v) a x → P' V δ (Fin.init v) a y → x.1 = y.1)
      (UF.all (Q := fun V δ (v : Fin (n+2) → Lev V δ) (x : Lev V δ) => ∀ y : Lev V δ, (∃ k : ℕ, (v (Fin.last (n+1))).1 = nu k) → P' V δ (Fin.init (Fin.init v)) (v (Fin.last (n+1))) x → P' V δ (Fin.init (Fin.init v)) (v (Fin.last (n+1))) y → x.1 = y.1)
        (UF.all (Q := fun V δ (v : Fin (n+3) → Lev V δ) (y : Lev V δ) => (∃ k : ℕ, (v (Fin.last (n+1))↟).1 = nu k) → P' V δ (Fin.init (Fin.init (Fin.init v))) (v (Fin.last (n+1))↟) (v (Fin.last (n+2))) →
            P' V δ (Fin.init (Fin.init (Fin.init v))) (v (Fin.last (n+1))↟) y → (v (Fin.last (n+2))).1 = y.1)
          ((uf_nat (Fin.last (n+1))↟↟).imp ((uP' (fun i => i↟↟↟↟) (Fin.last (n+1))↟↟ (Fin.last (n+2))↟).imp ((uP' (fun i => i↟↟↟↟) (Fin.last (n+1))↟↟ (Fin.last (n+3))).imp (UF.eq _ _)))))))
  let k0 : Lev W d := ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩
  have top := (h.uf hd hδ U (Fin.snoc p k0)).mp (by
    simp only [Fin.init_snoc, Fin.snoc_last]
    refine ⟨fun x hx => ?_, fun a x y ⟨k, ea⟩ h1 h2 => ?_⟩
    · obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp (show x.1 ∈ κ'.toZFSet from hx)
      obtain ⟨m, hm⟩ := on o ho
      exact ⟨⟨nu m, nu_lev hd m⟩, ⟨m, rfl⟩, (pW _ _).mpr (by rw [← eo]; exact hm)⟩
    · have h1 := (pW _ _).mp h1
      have h2 := (pW _ _).mp h2
      rw [ea] at h1 h2
      exact fu k _ _ h1 h2)
  have e1 : (fun i => J ((Fin.snoc p k0 : Fin (n+1) → Lev W d) i)) = Fin.snoc (fun i => J (p i)) (J k0) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  rw [e1] at top
  simp only [Fin.init_snoc, Fin.snoc_last] at top
  obtain ⟨t1, t2⟩ := top
  have κL : κ.toZFSet ∈ Lev V δ := by rw [← hk]; exact (J k0).2
  have ex (x : Iio κ) : ∃ k : ℕ, P' V δ (fun i => J (p i)) ⟨nu k, nu_lev hδ k⟩ ⟨x.1.toZFSet, lev_transitive _ _ κL _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr x.2)⟩ := by
    obtain ⟨⟨a, ha⟩, ⟨k, ea⟩, h1⟩ := t1 ⟨x.1.toZFSet, lev_transitive _ _ κL _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr x.2)⟩ (by rw [show (J k0).1 = κ.toZFSet from hk]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr x.2)
    obtain rfl : a = nu k := ea
    exact ⟨k, h1⟩
  choose f hf using ex
  refine unc (Set.countable_coe_iff.mp (Function.Injective.countable (f := f) fun x y e => ?_))
  have h1 := hf x
  rw [e] at h1
  exact Subtype.ext (Ordinal.toZFSet_injective (t2 _ _ _ ⟨_, rfl⟩ h1 (hf y)))

end Below

/-! ### The example -/

/-- Witnesses can be chosen by functions in L_d[W], almost everywhere, along all linear orders; W is normal on κ at d. This is Łoś's theorem for all formulas. -/
def UniAll (W : Set ZFSet.{u}) (κ d : Ordinal.{u}) : Prop := ∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A) (hE : Ample (typeLT A)) (H : NormalAt W (place c) (typeLT A)), typeLT A = d → place c = κ →
  ∀ (I : Type u) [LinearOrder I], Unif hE H I

/-- **At most one countable level for each κ.** -/
theorem countable_unique {W W' : Set ZFSet.{u}} {κ d d' : Ordinal.{u}} (kd : κ < d) (kd' : κ < d') (cd : d.card ≤ ℵ₀) (cd' : d'.card ≤ ℵ₀) (a : Ample d) (a' : Ample d') (H : NormalAt W κ d) (H' : NormalAt W' κ d')
    (wf : WfAll W κ d) (wf' : WfAll W' κ d') (un : UniAll W κ d) (un' : UniAll W' κ d') {m m' : ℕ} {q : Fin m → Lev W d} {q' : Fin m' → Lev W' d'} (P : Ptw W d q) (P' : Ptw W' d' q') :
    d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  obtain ⟨A, _, _, rfl⟩ : ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A), typeLT A = d := ⟨d.ToType, inferInstance, inferInstance, Ordinal.type_toType d⟩
  obtain ⟨B, _, _, rfl⟩ : ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A), typeLT A = d' := ⟨d'.ToType, inferInstance, inferInstance, Ordinal.type_toType d'⟩
  obtain ⟨c, rfl⟩ := place_onto kd
  obtain ⟨c', ec⟩ := place_onto kd'
  have H'' : NormalAt W' (place c') (typeLT B) := ec ▸ H'
  have r : (Order.succ (ℵ₀ : Cardinal.{u})).IsRegular := isRegular_succ le_rfl
  have w1 (a' : Stage (Order.succ (ℵ₀ : Cardinal.{u}))) : WellFoundedLT (OI a H (Iio a')) := wf_ord a H _ (wf A c a H rfl rfl _)
  have w2 (b : Stage (Order.succ (ℵ₀ : Cardinal.{u}))) : WellFoundedLT (OI a' H'' (Iio b)) := wf_ord a' H'' _ (wf' B c' a' H'' rfl ec _)
  exact ptw_kap_unique a H a' H'' r (Order.lt_succ _) (Order.lt_succ_of_le (by simpa using cd)) (Order.lt_succ_of_le (by simpa using cd')) ec.symm (fun x => un A c a H rfl rfl _) (fun x => un' B c' a' H'' rfl ec _) P P'

/-- A limit cardinal of countable cofinality above each cardinal. -/
theorem exists_limit_cof (ν : Cardinal.{u}) : ∃ μ : Cardinal.{u}, ν < μ ∧ (∀ x < μ, Order.succ x < μ) ∧ μ.ord.cof ≤ ℵ₀ := by
  let f : ℕ → Cardinal.{u} := fun n => (Order.succ)^[n] ν
  have fs (n) : f (n+1) = Order.succ (f n) := Function.iterate_succ_apply' _ _ _
  have bd : BddAbove (range f) := Cardinal.bddAbove_of_small
  have lt (n) : f n < ⨆ n, f n := (Order.lt_succ (f n)).trans_le (fs n ▸ le_ciSup bd (n+1))
  refine ⟨⨆ n, f n, lt 0, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hx
    exact (Order.succ_le_of_lt hn).trans_lt (lt n)
  · refine not_lt.mp fun k => ?_
    exact lt_irrefl _ (Cardinal.lift_iSup_lt_of_lt_cof_ord (f := f) (a := ⨆ n, f n) (by simpa using k) lt)

/-- **The whole picture.** The only hypothesis is a normal measure on all subsets of one well-ordered set. -/
theorem small_level_exact {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U0 : NormalMeasure Ω) : ∃ (W : Set ZFSet.{u}) (κ d : Ordinal.{u}), ω ≤ κ ∧ κ < d ∧ d.card ≤ ℵ₀ ∧ Ample d ∧ Ptw W d (Fin.elim0 : Fin 0 → _) ∧ WfAll W κ d ∧ UniAll W κ d ∧
    -- normal at d and at d + 1
    NormalAt W κ d ∧ NormalAt W κ (Order.succ d) ∧
    -- a map from ω onto κ in L_{d+2}[W], none in L_{d+1}[W]
    (∃ g ∈ Lev W (Order.succ (Order.succ d)), ∃ f : ℕ → Iio κ, Function.Bijective f ∧ ∀ z, z ∈ g ↔ ∃ n, z = ZFSet.pair (nu n) (f n).1.toZFSet) ∧
    (¬ ∃ g ∈ Lev W (Order.succ d), (∀ n x x', ZFSet.pair (nu n) x ∈ g → ZFSet.pair (nu n) x' ∈ g → x = x') ∧ ∀ x < κ, ∃ n, ZFSet.pair (nu n) x.toZFSet ∈ g) ∧
    -- no extension is normal at d + 2
    (∀ W' : Set ZFSet.{u}, W ⊆ W' → ∀ e, Order.succ (Order.succ d) ≤ e → ¬ NormalAt W' κ e) ∧
    -- the only one with this κ
    ∀ (W' : Set ZFSet.{u}) (d' : Ordinal.{u}) (m : ℕ) (q : Fin m → Lev W' d'), κ < d' → d'.card ≤ ℵ₀ → Ample d' → NormalAt W' κ d' → WfAll W' κ d' → UniAll W' κ d' → Ptw W' d' q →
      d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_limit_cof (max #Ω ℵ₀)
  let A := μ.ord.ToType
  have tA : typeLT A = μ.ord := Ordinal.type_toType _
  have hΩ : typeLT Ω < μ.ord := Cardinal.lt_ord.mpr (by rw [Ordinal.card_type]; exact (le_max_left _ _).trans_lt h1)
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by rw [tA]; exact hΩ)
  obtain ⟨r0⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm.trans (type_below c).symm)
  let U : NormalMeasure (Iio c) := U0.along (OrderIso.ofRelIsoLT r0)
  have l : LongC (place c) (typeLT A) := by rw [tA]; exact long_card ((le_max_right _ _).trans_lt h1) h2 (hc ▸ hΩ)
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨θ, r, hθ, eθ⟩ := nm_card U
  have unc : ¬ (Iio (place c)).Countable := fun k => by
    have k1 : (place c).card ≤ ℵ₀ := by
      have : #(Iio (place c)) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr k
      rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u+1, u}] at this
      exact Cardinal.lift_le.mp this
    rw [← eθ, Cardinal.card_ord] at k1
    exact absurd hθ (not_lt.mpr k1)
  have ne : (typeLT A).cof ≠ (place c).cof := by
    rw [tA, ← eθ, r.cof_ord]
    exact (h3.trans_lt hθ).ne
  have acc : Acc (ofZ U) (typeLT A) := card_acc hE H ((le_max_right _ _).trans_lt h1) tA
  obtain ⟨W, κ, d, J, q, h, -, -, Ld, cL, N, WL, ⟨kd, hk⟩, -, P, -⟩ := exists_ptw hE (typein_lt_type _ c) H (Fin.elim0 : Fin 0 → _)
  obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
  have aD := (h.long Ld LE H.sub kd hk l).ample
  have cd := card_level cL
  have wa : WfAll W κ d := fun A' _ _ c' hE' H' eA ec I _ _ => by
    subst eA ec
    exact wf_down hE H hE' H' h (Subtype.ext hk) I (siter_wf_of_common hE H I fun S hS => by
      choose Y h1 _ h2 using hS
      obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
      exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  have ua : UniAll W κ d := fun A' _ _ c' hE' H' eA ec I _ => by
    subst eA ec
    exact unif_down hE H hE' H' h (Subtype.ext hk) I (card_unif hE H ((le_max_right _ _).trans_lt h1) tA ne I)
  have inf : ω ≤ κ := by
    obtain ⟨A', _, _, rfl⟩ : ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A), typeLT A = d := ⟨d.ToType, inferInstance, inferInstance, Ordinal.type_toType d⟩
    obtain ⟨c', rfl⟩ := place_onto kd
    exact (not_le.mp fun k => not_omega aD k N).le
  refine ⟨W, κ, d, inf, kd, cd, aD, P, wa, ua, N, normal_succ h Ld LE kd acc N, exists_onto Ld _ kd (fun x _ => P _) inf, ?_, fun W' s e he => no_extension Ld kd _ (omega0_pos.trans_le inf) N (fun x _ => P _) s he, ?_⟩
  · rintro ⟨g, hg, fu, on⟩
    exact no_map_below h Ld LE kd hk unc hg fu on
  · exact fun W' d' m q' kd' cd' a' H' wf' un' P' => countable_unique kd kd' cd cd' aD a' N H' wa wf' ua un' P P'

end Tru
end LogicUnity.CrossRepo.MainCoitPart
