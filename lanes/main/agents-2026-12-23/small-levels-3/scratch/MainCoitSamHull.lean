import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruExample

/-!
# Small levels at almost every ordinal below κ

U is a normal measure on all subsets of κ, V its family, δ ample, P a countable set in L_δ[V]. `Sp G`: the elements that are definable from finitely many members of G; it is an elementary part (`sp_elm`) with at most max(ℵ₀, #G) elements (`sp_card`).
`closed_ae`: for almost all ξ < κ the ordinals below κ that are definable from P and ordinals below ξ are the ordinals below ξ. `level_at`: **for such ξ the collapse is a level L_d[W] with d < ξ⁺, W normal on ξ, and the map to L_δ[V] is the
identity below ξ and sends ξ to κ.** For ξ = κ no condition is needed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Sam

section Span
variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}}

/-- The elements that are definable from finitely many members of G. -/
def Sp (G : Set (Lev V δ)) : Set ZFSet.{u} := {y | ∃ (m : ℕ) (p : Fin m → Lev V δ), (∀ i, p i ∈ G) ∧ y ∈ dfS p}

theorem Sp.mono {G G' : Set (Lev V δ)} (h : G ⊆ G') : Sp G ⊆ Sp G' := fun _ ⟨m, p, hp, k⟩ => ⟨m, p, fun i => h (hp i), k⟩

theorem Sp.self {G : Set (Lev V δ)} {y : Lev V δ} (h : y ∈ G) : y.1 ∈ Sp G := ⟨1, fun _ => y, fun _ => h, dfS_self (fun _ : Fin 1 => y) 0⟩

theorem dfS_sub (hδ : Order.IsSuccLimit δ) {m n : ℕ} {p : Fin m → Lev V δ} {q : Fin n → Lev V δ} (r : Fin m → Fin n) (h : ∀ i, p i = q (r i)) : dfS p ⊆ dfS q := by
  rintro y ⟨hy, φ, k⟩
  obtain ⟨χ, hχ⟩ := (UF.of.{u} φ).rename (Fin.snoc (fun i => (r i)↟) (Fin.last n) : Fin (m+1) → Fin (n+1))
  refine ⟨hy, χ, fun z => (hχ V δ hδ _).symm.trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_))) (k z))⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [h]

theorem sp_card (G : Set (Lev V δ)) : #(Sp G) ≤ max ℵ₀ #G := by
  have cn : Countable (Σ n, F (n+1)) := by have := fun n => fm_countable (n+1); infer_instance
  choose m p hp hy φ hφ using fun y : Sp G => y.2
  let f : Sp G → List G × (Σ n, F (n+1)) := fun y => (List.ofFn fun i => ⟨p y i, hp y i⟩, ⟨m y, φ y⟩)
  have key : ∀ (m m' : ℕ) (q : Fin m → G) (q' : Fin m' → G) (φ : F (m+1)) (φ' : F (m'+1)) (y y' : Lev V δ), (∀ z, In' V (Lev V δ) φ (Fin.snoc (fun i => (q i).1) z : Fin (m+1) → Lev V δ) ↔ z = y) →
      (∀ z, In' V (Lev V δ) φ' (Fin.snoc (fun i => (q' i).1) z : Fin (m'+1) → Lev V δ) ↔ z = y') → List.ofFn q = List.ofFn q' → (⟨m, φ⟩ : Σ n, F (n+1)) = ⟨m', φ'⟩ → y = y' := by
    intro m m' q q' φ φ' y y' h h' e1 e2
    cases e2
    have := List.ofFn_injective e1
    subst this
    exact (h' y).mp ((h y).mpr rfl)
  have inj : Function.Injective f := fun y y' e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Subtype.ext (congrArg (fun z : Lev V δ => z.1) (key _ _ _ _ _ _ _ _ (hφ y) (hφ y') e1 e2))
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [Cardinal.mk_prod]
  refine (Cardinal.mul_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _))
  · rw [Cardinal.lift_id'.{0, u+1}]; exact Cardinal.mk_list_le_max _
  · refine le_trans ?_ (le_max_left _ _)
    rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0

variable {κ : Ordinal.{u}} (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ)
include hδ κδ H

theorem sp_kap (G : Set (Lev V δ)) : κ.toZFSet ∈ Sp G := ⟨0, Fin.elim0, fun i => i.elim0, dfS_kap _ hδ κδ H⟩

/-- **The definable elements over G form an elementary part.** -/
theorem sp_elm (G : Set (Lev V δ)) : Elm V (Lev V δ) (Sp G) := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  refine elm_of_wit (fun y ⟨_, _, _, h⟩ => h.1) fun n φ v ex => ?_
  choose m p hp hy using fun i => (v i).2
  let e := Fintype.equivFin (Σ i, Fin (m i))
  let q : Fin (Fintype.card (Σ i, Fin (m i))) → Lev V δ := fun k => p (e.symm k).1 (e.symm k).2
  have hv (i) : (v i).1 ∈ dfS q := dfS_sub L (fun j => e ⟨i, j⟩) (fun j => by
    have : ∀ k : Σ i, Fin (m i), k = ⟨i, j⟩ → p i j = p k.1 k.2 := fun k h => by subst h; rfl
    exact this _ (e.symm_apply_apply _)) (hy i)
  obtain ⟨s, E⟩ := dfS_elm q hδ κδ H
  by_contra no
  push Not at no
  obtain ⟨y, k⟩ := ex
  have h1 := (E n (all' fun _ => not' φ) fun i => ⟨(v i).1, hv i⟩).mp ((in_all _ _).mpr fun z => (E _ (not' φ) (Fin.snoc (fun i => ⟨(v i).1, hv i⟩) z)).mpr fun hz => by
    refine no ⟨z.1, _, q, fun k => hp _ _, z.2⟩ (Eq.mp (congrArg _ (funext fun i => ?_)) hz)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)
  exact (in_all _ _).mp h1 y k

end Span

/-! ### Collapse at ξ -/

section At
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}}

/-- P and the ordinals below ξ. -/
def Gn (P : Set (Lev V δ)) (ξ : Ordinal.{u}) : Set (Lev V δ) := {y | y ∈ P ∨ ∃ a < ξ, y.1 = a.toZFSet}

theorem Gn.mono (P : Set (Lev V δ)) {ξ ξ' : Ordinal.{u}} (h : ξ ≤ ξ') : Gn P ξ ⊆ Gn P ξ' := fun _ k => k.imp id fun ⟨a, ha, e⟩ => ⟨a, ha.trans_le h, e⟩

theorem gn_card {P : Set (Lev V δ)} (cP : P.Countable) (ξ : Ordinal.{u}) : max ℵ₀ #(Gn P ξ) ≤ max ℵ₀ (Cardinal.lift.{u+1} ξ.card) := by
  refine max_le (le_max_left _ _) ?_
  have : Gn P ξ ⊆ P ∪ {y | ∃ a < ξ, y.1 = a.toZFSet} := fun y h => h
  refine (Cardinal.mk_le_mk_of_subset this).trans ((Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _))))
  · exact (Cardinal.mk_le_aleph0_iff.mpr cP.to_subtype).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [← Cardinal.mk_Iio_ordinal]
    choose a ha e using fun y : {y : Lev V δ | ∃ a < ξ, y.1 = a.toZFSet} => y.2
    exact Cardinal.mk_le_of_injective (f := fun y => (⟨a y, ha y⟩ : Iio ξ)) fun y y' h => Subtype.ext (Subtype.ext ((e y).trans ((congrArg (fun x : Iio ξ => x.1.toZFSet) h).trans (e y').symm)))

/-- **The level at ξ.** -/
theorem level_at (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ) {P : Set (Lev V δ)} (cP : P.Countable) {ξ : Ordinal.{u}} (inf : ω ≤ ξ) (ξκ : ξ ≤ κ) (cl : ∀ a < κ, a.toZFSet ∈ Sp (Gn P ξ) → a < ξ) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev V δ), EMap W d V δ J ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧ d.card ≤ ξ.card ∧ NormalAt W ξ d ∧ W ⊆ Lev W d ∧
      (∃ k : ξ < d, (J ⟨ξ.toZFSet, (ord_mem _ _).mpr k⟩).1 = κ.toZFSet) ∧ (∀ x : Lev W d, x.1 ∈ ξ.toZFSet → (J x).1 = x.1) ∧ ∀ y : Lev V δ, y ∈ range J ↔ y.1 ∈ Sp (Gn P ξ) := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  obtain ⟨W, κ', d, J, h, h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩ := level_of_elm H.sub hδ κδ (sp_elm hδ κδ H (Gn P ξ)) (sp_kap hδ κδ H _)
  have tW := lev_transitive (V := W) d
  have tV := lev_transitive (V := V) δ
  have inX {a : Ordinal.{u}} (ha : a < ξ) : a.toZFSet ∈ Sp (Gn P ξ) := Sp.self (y := ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans_le (ξκ.trans κδ.le))⟩) (.inr ⟨a, ha, rfl⟩)
  -- the ordinals below κ' do not move
  have fx (a : Ordinal.{u}) : ∀ h : a < κ', (J ⟨a.toZFSet, (ord_mem _ _).mpr (h.trans h6)⟩).1 = a.toZFSet := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    intro ha
    let a' : Lev W d := ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans h6)⟩
    have m : (J a').1 ∈ κ.toZFSet := h7 ▸ (h.mem a' ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    obtain ⟨e, he, ee⟩ := Ordinal.mem_toZFSet_iff.mp m
    have eξ : e < ξ := cl e he (ee ▸ (h8 (J a')).mp ⟨_, rfl⟩)
    have ae : a ≤ e := le_of_forall_lt fun b hb => by
      have := (h.mem ⟨b.toZFSet, (ord_mem _ _).mpr ((hb.trans ha).trans h6)⟩ a').mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
      rw [ih b hb (hb.trans ha), ← ee] at this
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
    rcases ae.lt_or_eq with l | l
    · exfalso
      obtain ⟨y, hy⟩ := (h8 ⟨a.toZFSet, (ord_mem _ _).mpr ((l.trans he).trans κδ)⟩).mpr (inX (l.trans eξ))
      have hy1 : (J y).1 = a.toZFSet := congrArg Subtype.val hy
      have : y.1 ∈ a.toZFSet := (h.mem y a').mpr (by rw [hy1, ← ee]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
      obtain ⟨b, hb, eb⟩ := Ordinal.mem_toZFSet_iff.mp this
      have : y = ⟨b.toZFSet, (ord_mem _ _).mpr ((hb.trans ha).trans h6)⟩ := Subtype.ext eb.symm
      rw [this, ih b hb (hb.trans ha)] at hy1
      exact hb.ne (Ordinal.toZFSet_injective hy1)
    · rw [← ee, l]
  have ek : κ' = ξ := by
    refine le_antisymm (le_of_forall_lt fun a ha => cl a (ha.trans_le h1) ?_) (not_lt.mp fun l => ?_)
    · rw [← fx a ha]; exact (h8 _).mp ⟨_, rfl⟩
    · have lκ : κ' < κ := l.trans_le ξκ
      obtain ⟨y, hy⟩ := (h8 ⟨κ'.toZFSet, (ord_mem _ _).mpr (lκ.trans κδ)⟩).mpr (inX l)
      have hy1 : (J y).1 = κ'.toZFSet := congrArg Subtype.val hy
      have : y.1 ∈ κ'.toZFSet := (h.mem y ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mpr (by rw [hy1, h7]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lκ)
      obtain ⟨b, hb, eb⟩ := Ordinal.mem_toZFSet_iff.mp this
      have : y = ⟨b.toZFSet, (ord_mem _ _).mpr (hb.trans h6)⟩ := Subtype.ext eb.symm
      rw [this, fx b hb] at hy1
      exact hb.ne (Ordinal.toZFSet_injective hy1)
  subst ek
  refine ⟨W, d, J, h, h2, h3, ?_, h.normal h3 L h4 h6 h7 H, h5, ⟨h6, h7⟩, fun x hx => ?_, h8⟩
  · have i1 : #(Iio d) ≤ #(Sp (Gn P κ')) := Cardinal.mk_le_of_injective (f := fun a => ⟨(J ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩).1, (h8 _).mp ⟨_, rfl⟩⟩) fun a b e => by
      have := h.inj (Subtype.ext (congrArg (fun z : Sp (Gn P κ') => z.1) e))
      exact Subtype.ext (Ordinal.toZFSet_injective (congrArg (fun z : Lev W d => z.1) this))
    have i2 := (i1.trans (sp_card _)).trans (gn_card cP κ')
    rw [Cardinal.mk_Iio_ordinal, max_eq_right] at i2
    · exact Cardinal.lift_le.mp i2
    · rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card inf
  · obtain ⟨b, hb, eb⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have : x = ⟨b.toZFSet, (ord_mem _ _).mpr (hb.trans h6)⟩ := Subtype.ext eb.symm
    rw [this]; exact fx b hb

end At

/-! ### Almost all ξ -/

section Ae
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) {V : Set ZFSet.{u}} {δ : Ordinal.{u}}

/-- A regressive function is constant on a large set. -/
theorem press {S : Set (Iio c)} (hS : S ∈ U.U) (h : Iio c → Iio c) (r : ∀ x ∈ S, h x < x) : ∃ a, {x | x ∈ S ∧ h x = a} ∈ U.U := by
  by_contra no
  push Not at no
  have := U.diag (fun a => {x | x ∈ S ∧ h x = a}ᶜ) fun a => Ultrafilter.compl_mem_iff_notMem.mpr (no a)
  obtain ⟨x, h1, h2⟩ := U.U.nonempty_of_mem (Filter.inter_mem hS this)
  exact h2 (h x) (r x h1) ⟨h1, rfl⟩

/-- **For almost all ξ**, the ordinals below κ that are definable from P and ordinals below ξ are below ξ; and ξ ≥ ω. -/
theorem closed_ae {P : Set (Lev V δ)} (cP : P.Countable) : {x : Iio c | ω ≤ place x.1 ∧ ∀ a < place c, a.toZFSet ∈ Sp (Gn P (place x.1)) → a < place x.1} ∈ U.U := by
  obtain ⟨θ, r, hθ, eθ⟩ := nm_card U
  have L : Order.IsSuccLimit (place c) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  -- a bound for the definable ordinals
  have bd (x : Iio c) : ∃ y : Iio c, ∀ a < place c, a.toZFSet ∈ Sp (Gn P (place x.1)) → a < place y.1 := by
    let S := {a : Ordinal.{u} | a < place c ∧ a.toZFSet ∈ Sp (Gn P (place x.1))}
    have h1 : #S ≤ max ℵ₀ (Cardinal.lift.{u+1} (place x.1).card) :=
      (Cardinal.mk_le_of_injective (f := fun a : S => (⟨a.1.toZFSet, a.2.2⟩ : Sp (Gn P (place x.1)))) fun a b e => Subtype.ext (Ordinal.toZFSet_injective (congrArg Subtype.val e))).trans
        ((sp_card _).trans (gn_card cP _))
    have h2 : max ℵ₀ (Cardinal.lift.{u+1} (place x.1).card) < Cardinal.lift.{u+1} θ :=
      max_lt (Cardinal.aleph0_lt_lift.mpr hθ) (Cardinal.lift_lt.mpr (Cardinal.lt_ord.mp (eθ ▸ place_lt.mpr x.2)))
    have sm : Small.{u} S := small_subset (s := Iio (place c)) (t := S) fun a h => h.1
    have h3 : ⨆ a : S, a.1 < place c := by
      refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun a => a.2.1
      rw [← eθ, Cardinal.lift_id'.{u, u+1}, Cardinal.lift_ord, (Cardinal.IsRegular.lift r).cof_ord]
      exact h1.trans_lt h2
    obtain ⟨y, hy⟩ := below (L.succ_lt h3)
    refine ⟨y, fun a ha k => ?_⟩
    rw [hy]
    exact Order.lt_succ_of_le (le_ciSup (f := fun a : S => a.1) (Ordinal.bddAbove_of_small) ⟨a, ha, k⟩)
  choose f hf using bd
  obtain ⟨o, ho⟩ := below (show ω < place c by rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr hθ)
  choose s hs using fun x : Iio c => below (L.succ_lt (place_lt.mpr x.2))
  filter_upwards [U.tail o, U.diag (fun a => Ioi (f a)) fun a => U.tail _, U.diag (fun a => Ioi (s a)) fun a => U.tail _] with x h1 h2 h3
  have ox : ω < place x.1 := ho ▸ place_lt.mpr h1
  refine ⟨ox.le, fun a ha ⟨m, p, hp, k⟩ => ?_⟩
  have h4 (i) : ∃ b < place x.1, p i ∈ Gn P b := by
    rcases hp i with h | ⟨b, hb, e⟩
    · exact ⟨0, pos_of_gt ox, .inl h⟩
    · obtain ⟨b', rfl⟩ := below (hb.trans (place_lt.mpr x.2))
      refine ⟨Order.succ (place b'.1), ?_, .inr ⟨_, Order.lt_succ _, e⟩⟩
      rw [← hs]; exact place_lt.mpr (h3 b' (place_lt.mp hb : b'.1 < x.1))
  choose b hb hb' using h4
  have h5 : Finset.univ.sup b < place x.1 := (Finset.sup_lt_iff (pos_of_gt ox)).mpr fun i _ => hb i
  obtain ⟨z, hz⟩ := below (h5.trans (place_lt.mpr x.2))
  have := hf z a ha ⟨m, p, fun i => Gn.mono P ((Finset.le_sup (Finset.mem_univ i)).trans hz.ge) (hb' i), k⟩
  exact this.trans (place_lt.mpr (h2 z (place_lt.mp (hz.trans_lt h5) : z.1 < x.1)))

end Ae
end Sam
end LogicUnity.CrossRepo.MainCoitPart
