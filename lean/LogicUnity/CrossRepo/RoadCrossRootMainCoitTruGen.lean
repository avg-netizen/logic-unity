import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruMap

/-!
# The least generator

V is normal on κ at the ample δ, κ < δ. `exists_wo`: one formula gives a well-order of L_δ[V], the same formula for all V and δ. `GenO P`: each element of L_δ[V] is definable from P and finitely many ordinals below κ.
`least_gen`: **if there is such a P, then the least one is in every elementary part that contains κ and one such P.** `part_sub`: so two elementary parts that have κ, the same ordinals below κ and a generator each are equal.
`same_common`: two levels with elementary maps into the same L_δ[V], with the same κ' and the critical point κ', and with a generator each, are the same level. Nothing is assumed on the images of the generators.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

/-! ### Finite sequences of ordinals, by their form -/

/-- Forms of nested pairs. -/
inductive Sh
  | leaf
  | node (a b : Sh)

/-- o is made from members of k by pairs, in the given form. -/
def TS (k : ZFSet.{u}) : Sh → ZFSet.{u} → Prop
  | .leaf, o => o ∈ k
  | .node a b, o => ∃ x y, o = ZFSet.pair x y ∧ TS k a x ∧ TS k b y

theorem uf_ts : ∀ (sh : Sh) {n : ℕ} (i j : Fin n), UF.{u} n fun _ _ v => TS (v i).1 sh (v j).1
  | .leaf, _, i, j => UF.mem j i
  | .node a b, n, i, j => by
    refine (UF.ex (Q := fun V δ (v : Fin n → Lev V δ) (x : Lev V δ) => ∃ y : Lev V δ, (v j).1 = ZFSet.pair x.1 y.1 ∧ TS (v i).1 a x.1 ∧ TS (v i).1 b y.1) (UF.ex (Q := fun V δ (v : Fin (n+1) → Lev V δ) (y : Lev V δ) =>
      (v j↟).1 = ZFSet.pair (v (Fin.last n)).1 y.1 ∧ TS (v i↟).1 a (v (Fin.last n)).1 ∧ TS (v i↟).1 b y.1)
      ((UF.pair j↟↟ (Fin.last n)↟ (Fin.last (n+1))).and ((uf_ts a i↟↟ (Fin.last n)↟).and (uf_ts b i↟↟ (Fin.last (n+1))))))).congr fun V δ _ v => ?_
    constructor
    · rintro ⟨x, y, e, h, k⟩
      have t := lev_transitive (V := V) δ
      have hp : ZFSet.pair x y ∈ Lev V δ := e ▸ (v j).2
      have h1 : ({x} : ZFSet.{u}) ∈ Lev V δ := t _ hp _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
      exact ⟨⟨x, t _ h1 _ (ZFSet.mem_singleton.mpr rfl)⟩, ⟨y, right_mem t hp⟩, e, h, k⟩
    · rintro ⟨x, y, e, h, k⟩; exact ⟨x.1, y.1, e, h, k⟩

/-- Sequences of ordinals below κ are in each level at a limit above κ. -/
theorem ts_lev {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (hd : Order.IsSuccLimit d) (κd : κ < d) : ∀ {sh : Sh} {o : ZFSet.{u}}, TS κ.toZFSet sh o → o ∈ Lev V d
  | .leaf, _, h => lev_transitive d _ ((ord_mem _ _).mpr κd) _ h
  | .node _ _, _, ⟨_, _, e, h, k⟩ => e ▸ pair_lim hd (ts_lev hd κd h) (ts_lev hd κd k)

/-- A map that fixes the ordinals below κ' fixes the sequences. -/
theorem ts_fix {W V : Set ZFSet.{u}} {d δ κ' : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) (κd : κ' < d)
    (fx : ∀ x : Lev W d, x.1 ∈ κ'.toZFSet → (J x).1 = x.1) : ∀ (sh : Sh) (x : Lev W d), TS κ'.toZFSet sh x.1 → (J x).1 = x.1
  | .leaf, x, k => fx x k
  | .node a b, x, ⟨y, z, e, k, l⟩ => by
    let y' : Lev W d := ⟨y, ts_lev hd κd k⟩
    let z' : Lev W d := ⟨z, ts_lev hd κd l⟩
    have := (h.uf hd hδ (UF.pair (0 : Fin 3) 1 2) ![x, y', z']).mp e
    have : (J x).1 = ZFSet.pair (J y').1 (J z').1 := this
    rw [this, ts_fix h hd hδ κd fx a y' k, ts_fix h hd hδ κd fx b z' l]; exact e.symm

/-! ### A definable well-order -/

abbrev O4 := Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u}

/-- The ranks of four sets. -/
noncomputable def Rk (w : Fin 4 → ZFSet.{u}) : O4.{u} := toLex ((w 0).rank, toLex ((w 1).rank, toLex ((w 2).rank, (w 3).rank)))

/-- The first difference. -/
def Ll (w w' : Fin 4 → ZFSet.{u}) : Prop := w 0 ∈ w' 0 ∨ w 0 = w' 0 ∧ (w 1 ∈ w' 1 ∨ w 1 = w' 1 ∧ (w 2 ∈ w' 2 ∨ w 2 = w' 2 ∧ w 3 ∈ w' 3))

theorem ll_iff {w w' : Fin 4 → ZFSet.{u}} (h : ∀ i, (w i).IsOrdinal) (h' : ∀ i, (w' i).IsOrdinal) : Ll w w' ↔ Rk w < Rk w' := by
  have m (i) : w i ∈ w' i ↔ (w i).rank < (w' i).rank := by
    rw [← (h i).toZFSet_rank_eq, ← (h' i).toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet]
  have e (i) : w i = w' i ↔ (w i).rank = (w' i).rank := ⟨fun h => by rw [h], fun k => by rw [← (h i).toZFSet_rank_eq, ← (h' i).toZFSet_rank_eq, k]⟩
  simp only [Ll, Rk, Prod.Lex.toLex_lt_toLex, m, e]

theorem rk_inj {w w' : Fin 4 → ZFSet.{u}} (h : ∀ i, (w i).IsOrdinal) (h' : ∀ i, (w' i).IsOrdinal) (e : Rk w = Rk w') : w = w' := by
  simp only [Rk, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at e
  have : ∀ i, (w i).rank = (w' i).rank := by
    intro i; fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2
  exact funext fun i => by rw [← (h i).toZFSet_rank_eq, ← (h' i).toZFSet_rank_eq, this i]

/-- **One formula for a well-order of each L_δ[V]**, V normal on κ < δ, δ ample. -/
theorem exists_wo : ∃ R : LvR.{u} 2, UF 2 R ∧ ∀ (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}), Ample δ → κ < δ → NormalAt V κ δ →
    ∃ ρ : Lev V δ → O4.{u}, Function.Injective ρ ∧ ∀ x y, R V δ ![x, y] ↔ ρ x < ρ y := by
  by_cases ne : ∃ (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}), Ample δ ∧ κ < δ ∧ NormalAt V κ δ
  swap
  · exact ⟨_, UF.false, fun V κ δ h1 h2 h3 => absurd ⟨V, κ, δ, h1, h2, h3⟩ ne⟩
  obtain ⟨V0, κ0, δ0, a1, a2, a3⟩ := ne
  obtain ⟨N, hN, h⟩ := exists_nm a1 a2 a3
  have nr (n : ℕ) (a : Fin 4 → Fin n) (b : Fin n) : UF n fun V δ v => N V δ (Fin.snoc (fun i => v (a i)) (v b) : Fin 5 → Lev V δ) :=
    (hN.rename (Fin.snoc a b : Fin 5 → Fin n)).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]))
  let R : LvR.{u} 2 := fun V δ x => ∃ w : Fin 4 → Lev V δ, N V δ (Fin.snoc w (x 0) : Fin 5 → Lev V δ) ∧ ∀ w' : Fin 4 → Lev V δ, N V δ (Fin.snoc w' (x 1) : Fin 5 → Lev V δ) → Ll (fun i => (w i).1) fun i => (w' i).1
  refine ⟨R, ?_, fun V κ δ hδ κδ H => ?_⟩
  · refine (UF.exN (n := 2) 4 (Q := fun V δ v => N V δ (Fin.snoc (fun i => v (Fin.natAdd 2 i)) (v (Fin.castAdd 4 0)) : Fin 5 → Lev V δ) ∧ ∀ w' : Fin 4 → Lev V δ, N V δ (Fin.snoc w' (v (Fin.castAdd 4 1)) : Fin 5 → Lev V δ) →
      Ll (fun i => (v (Fin.natAdd 2 i)).1) fun i => (w' i).1) (UF.and (nr _ _ _) ?_)).congr fun V δ _ v => ?_
    · refine (UF.allN (n := 6) 4 (Q := fun V δ v => N V δ (Fin.snoc (fun i => v (Fin.natAdd 6 i)) (v (Fin.castAdd 4 (Fin.castAdd 4 1))) : Fin 5 → Lev V δ) →
        Ll (fun i => (v (Fin.castAdd 4 (Fin.natAdd 2 i))).1) fun i => (v (Fin.natAdd 6 i)).1) ((nr _ _ _).imp ?_)).congr fun V δ _ v => ?_
      · unfold Ll
        exact (UF.mem _ _).or ((UF.eq _ _).and ((UF.mem _ _).or ((UF.eq _ _).and ((UF.mem _ _).or ((UF.eq _ _).and (UF.mem _ _))))))
      · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]; exact Iff.rfl
  · obtain ⟨o, f, ex⟩ := h V κ δ hδ κδ H
    have mn (y : Lev V δ) : ∃ w : Fin 4 → Lev V δ, N V δ (Fin.snoc w y : Fin 5 → Lev V δ) ∧ ∀ w' : Fin 4 → Lev V δ, N V δ (Fin.snoc w' y : Fin 5 → Lev V δ) → Rk (fun i => (w i).1) ≤ Rk fun i => (w' i).1 := by
      obtain ⟨w, hw, k⟩ := (InvImage.wf (fun w : Fin 4 → Lev V δ => Rk fun i => (w i).1) wellFounded_lt).has_min {w | N V δ (Fin.snoc w y : Fin 5 → Lev V δ)} (ex y)
      exact ⟨w, hw, fun w' h' => not_lt.mp (k w' h')⟩
    choose W hW mW using mn
    refine ⟨fun y => Rk fun i => (W y i).1, fun x y e => ?_, fun x y => ?_⟩
    · have := rk_inj (o _ _ (hW x)) (o _ _ (hW y)) e
      have : W x = W y := funext fun i => Subtype.ext (congrFun this i)
      exact f _ _ _ (hW x) (this ▸ hW y)
    · constructor
      · rintro ⟨w, h1, h2⟩
        exact (mW x w h1).trans_lt ((ll_iff (o _ _ h1) (o _ _ (hW y))).mp (h2 _ (hW y)))
      · intro l
        exact ⟨W x, hW x, fun w' h' => (ll_iff (o _ _ (hW x)) (o _ _ h')).mpr (l.trans_le (mW y w' h'))⟩

/-! ### Generators -/

section Gen
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}}

/-- **P is a generator**: each element is definable from P and a finite sequence of ordinals below κ. -/
def GenO (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}) (P : Lev V δ) : Prop := ∀ y : Lev V δ, ∃ (sh : Sh) (o : Lev V δ), TS κ.toZFSet sh o.1 ∧ ∃ φ : F 3, ∀ z, In' V (Lev V δ) φ ![o, P, z] ↔ z = y

/-- **Y has witnesses**: each formula with parameters in Y that has a solution has one in Y. -/
def Wt (V : Set ZFSet.{u}) (δ : Ordinal.{u}) (Y : Set (Lev V δ)) : Prop := ∀ (n : ℕ) (Q : LvR.{u} (n+1)), UF (n+1) Q → ∀ p : Fin n → Lev V δ, (∀ i, p i ∈ Y) → (∃ y, Q V δ (Fin.snoc p y : Fin (n+1) → Lev V δ)) →
  ∃ y ∈ Y, Q V δ (Fin.snoc p y : Fin (n+1) → Lev V δ)

theorem uf_vec {n : ℕ} (φ : F 3) (a b c : Fin n) : UF.{u} n fun V δ v => In' V (Lev V δ) φ ![v a, v b, v c] :=
  ((UF.of φ).rename ![a, b, c]).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

/-- "z ↦ φ(o, P, z) has the only solution y." -/
theorem uf_only {n : ℕ} (φ : F 3) (o P y : Fin n) : UF.{u} n fun V δ v => ∀ z, In' V (Lev V δ) φ ![v o, v P, z] ↔ z = v y :=
  UF.all (Q := fun V δ (v : Fin n → Lev V δ) (z : Lev V δ) => In' V (Lev V δ) φ ![v o, v P, z] ↔ z = v y) ((uf_vec φ o↟ P↟ (Fin.last n)).iff ((UF.eq (Fin.last n) y↟).congr fun _ _ _ _ => Subtype.ext_iff))

variable (hδ : Ample δ) (κδ : κ < δ)
include hδ κδ

/-- A generator is found from each element from which one generator is definable. -/
theorem gen_step {g P : Lev V δ} (hg : GenO V κ δ g) {sh : Sh} {o : Lev V δ} (ho : TS κ.toZFSet sh o.1) {φ : F 3} (h : ∀ z, In' V (Lev V δ) φ ![o, P, z] ↔ z = g) : GenO V κ δ P := by
  have L := (hδ.closed (pos_of_gt κδ)).limit
  intro y
  obtain ⟨sh', o', ho', ψ, k⟩ := hg y
  have U : UF.{u} 3 fun V δ v => ∃ a b c : Lev V δ, (v 0).1 = ZFSet.pair a.1 b.1 ∧ (∀ z, In' V (Lev V δ) φ ![a, v 1, z] ↔ z = c) ∧ In' V (Lev V δ) ψ ![b, c, v 2] :=
    UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (a : Lev V δ) => ∃ b c : Lev V δ, (v 0).1 = ZFSet.pair a.1 b.1 ∧ (∀ z, In' V (Lev V δ) φ ![a, v 1, z] ↔ z = c) ∧ In' V (Lev V δ) ψ ![b, c, v 2])
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (b : Lev V δ) => ∃ c : Lev V δ, (v 0).1 = ZFSet.pair (v 3).1 b.1 ∧ (∀ z, In' V (Lev V δ) φ ![v 3, v 1, z] ↔ z = c) ∧ In' V (Lev V δ) ψ ![b, c, v 2])
        (UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (c : Lev V δ) => (v 0).1 = ZFSet.pair (v 3).1 (v 4).1 ∧ (∀ z, In' V (Lev V δ) φ ![v 3, v 1, z] ↔ z = c) ∧ In' V (Lev V δ) ψ ![v 4, c, v 2])
          ((UF.pair 0 3 4).and ((uf_only φ 3 1 5).and (uf_vec ψ 4 5 2)))))
  obtain ⟨χ, hχ⟩ := U
  refine ⟨.node sh sh', ⟨_, pair_lim L o.2 o'.2⟩, ⟨_, _, rfl, ho, ho'⟩, χ, fun z => (hχ V δ L _).symm.trans ?_⟩
  constructor
  · rintro ⟨a, b, c, e, h1, h2⟩
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    obtain rfl : o = a := Subtype.ext e1
    obtain rfl : o' = b := Subtype.ext e2
    obtain rfl : g = c := (h1 g).mp ((h g).mpr rfl)
    exact (k z).mp h2
  · rintro rfl
    exact ⟨o, o', g, rfl, h, (k z).mpr rfl⟩

variable (H : NormalAt V κ δ)
include H

/-- **The least generator** is in each part with witnesses that has κ and one generator. -/
theorem least_gen {g : Lev V δ} (hg : GenO V κ δ g) : ∃ P, GenO V κ δ P ∧ ∀ Y, Wt V δ Y → ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ ∈ Y → ∀ g ∈ Y, GenO V κ δ g → P ∈ Y := by
  obtain ⟨R, hR, w⟩ := exists_wo.{u}
  obtain ⟨ρ, ri, hρ⟩ := w V κ δ hδ κδ H
  obtain ⟨P, hP, mn⟩ := (InvImage.wf ρ wellFounded_lt).has_min {P | GenO V κ δ P} ⟨g, hg⟩
  refine ⟨P, hP, fun Y hY kY g gY hg => ?_⟩
  obtain ⟨sh, o, ho, φ, h⟩ := hP g
  let D : ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), Lev V δ → Lev V δ → Lev V δ → Prop := fun V δ k g P => ∃ o : Lev V δ, TS k.1 sh o.1 ∧ ∀ z, In' V (Lev V δ) φ ![o, P, z] ↔ z = g
  have uD {n : ℕ} (a b c : Fin n) : UF.{u} n fun V δ v => D V δ (v a) (v b) (v c) :=
    UF.ex (Q := fun V δ (v : Fin n → Lev V δ) (o : Lev V δ) => TS (v a).1 sh o.1 ∧ ∀ z, In' V (Lev V δ) φ ![o, v c, z] ↔ z = v b) ((uf_ts sh a↟ (Fin.last n)).and (uf_only φ (Fin.last n) c↟ b↟))
  have U : UF.{u} 3 fun V δ v => D V δ (v 0) (v 1) (v 2) ∧ ∀ P', R V δ ![P', v 2] → ¬ D V δ (v 0) (v 1) P' :=
    (uD 0 1 2).and (UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (P' : Lev V δ) => R V δ ![P', v 2] → ¬ D V δ (v 0) (v 1) P')
      (((hR.rename ![3, 2]).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))).imp (uD 0 1 3).not))
  have sub {P'} (h' : D V δ ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ g P') : GenO V κ δ P' := by
    obtain ⟨o', ho', k⟩ := h'; exact gen_step hδ κδ hg ho' k
  obtain ⟨y, hy, h1, h2⟩ := hY 2 _ U ![⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩, g] (Fin.forall_fin_two.mpr ⟨kY, gY⟩) ⟨P, ⟨o, ho, h⟩, fun P' r k => mn P' (sub k) ((hρ _ _).mp r)⟩
  have h1 : D V δ ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ g y := h1
  have e : y = P := by
    refine ri (le_antisymm (not_lt.mp fun l => h2 P ((hρ _ _).mpr l) ⟨o, ho, h⟩) (not_lt.mp (mn y (sub h1))))
  exact e ▸ hy

/-- **Two parts with a generator each and the same sequences of ordinals below κ.** -/
theorem part_sub {Y Y' : Set (Lev V δ)} (hY : Wt V δ Y) (hY' : Wt V δ Y') (kY : ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ ∈ Y) (kY' : ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ ∈ Y')
    (lo : ∀ sh, ∀ o ∈ Y, TS κ.toZFSet sh o.1 → o ∈ Y') {g g' : Lev V δ} (gY : g ∈ Y) (gY' : g' ∈ Y') (hg : GenO V κ δ g) (hg' : GenO V κ δ g') : Y ⊆ Y' := by
  obtain ⟨P, hP, l⟩ := least_gen hδ κδ H hg
  have PY := l Y hY kY g gY hg
  have PY' := l Y' hY' kY' g' gY' hg'
  intro y hy
  obtain ⟨sh, o, ho, φ, h⟩ := hP y
  have U : UF.{u} 4 fun V δ v => TS (v 0).1 sh (v 3).1 ∧ ∀ z, In' V (Lev V δ) φ ![v 3, v 1, z] ↔ z = v 2 := (uf_ts sh 0 3).and (uf_only φ 3 1 2)
  obtain ⟨o1, h1, h2, h3⟩ := hY 3 _ U ![⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩, P, y] (by intro i; fin_cases i; exacts [kY, PY, hy]) ⟨o, ho, h⟩
  have h3 : ∀ z, In' V (Lev V δ) φ ![o1, P, z] ↔ z = y := h3
  obtain ⟨z, hz, k⟩ := hY' 2 _ (uf_vec φ 0 1 2) ![o1, P] (Fin.forall_fin_two.mpr ⟨lo sh o1 h1 h2, PY'⟩) ⟨y, (h3 y).mpr rfl⟩
  exact (h3 z).mp k ▸ hz

end Gen

/-! ### Two levels in one -/

theorem wt_range {W V : Set ZFSet.{u}} {d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) : Wt V δ (range J) := by
  intro n Q hQ p hp ex
  choose x hx using hp
  obtain rfl : (fun i => J (x i)) = p := funext hx
  obtain ⟨y, -, k⟩ := h.wit hd hδ hQ x ex
  exact ⟨J y, ⟨y, rfl⟩, k⟩

/-- **Two levels with elementary maps into one L_δ[V]**, both with the critical point κ' and κ' ↦ κ, and both with an element whose image is a generator over κ, are the same. The generators need not correspond. -/
theorem same_common {W W' V : Set ZFSet.{u}} {d d' δ κ κ' : Ordinal.{u}} (hd : Order.IsSuccLimit d) (hd' : Order.IsSuccLimit d') (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ) (kd : κ' < d) (kd' : κ' < d')
    {J : Lev W d → Lev V δ} {J' : Lev W' d' → Lev V δ} (h : EMap W d V δ J) (h' : EMap W' d' V δ J')
    (fx : ∀ x : Lev W d, x.1 ∈ κ'.toZFSet → (J x).1 = x.1) (fx' : ∀ x : Lev W' d', x.1 ∈ κ'.toZFSet → (J' x).1 = x.1)
    (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet) (hk' : (J' ⟨κ'.toZFSet, (ord_mem _ _).mpr kd'⟩).1 = κ.toZFSet)
    {g : Lev W d} {g' : Lev W' d'} (hg : GenO V κ δ (J g)) (hg' : GenO V κ δ (J' g')) : d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  have L := (hδ.closed (pos_of_gt κδ)).limit
  have key {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (hd : Order.IsSuccLimit d) (hd' : Order.IsSuccLimit d') (kd : κ' < d) (kd' : κ' < d') {J : Lev W d → Lev V δ} {J' : Lev W' d' → Lev V δ}
      (h : EMap W d V δ J) (h' : EMap W' d' V δ J') (fx : ∀ x : Lev W d, x.1 ∈ κ'.toZFSet → (J x).1 = x.1) (fx' : ∀ x : Lev W' d', x.1 ∈ κ'.toZFSet → (J' x).1 = x.1)
      (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet) : ∀ sh, ∀ o ∈ range J, TS κ.toZFSet sh o.1 → o ∈ range J' := by
    rintro sh _ ⟨x, rfl⟩ k
    have k1 : TS κ'.toZFSet sh x.1 := by
      refine (h.uf hd L (uf_ts sh (0 : Fin 2) 1) ![⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩, x]).mpr ?_
      change TS (J ⟨κ'.toZFSet, _⟩).1 sh (J x).1; rw [hk]; exact k
    refine ⟨⟨x.1, ts_lev hd' kd' k1⟩, Subtype.ext ?_⟩
    rw [ts_fix h' hd' L kd' fx' sh _ k1, ts_fix h hd L kd fx sh _ k1]
  have m1 : ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ ∈ range J := ⟨_, Subtype.ext hk⟩
  have m2 : ⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩ ∈ range J' := ⟨_, Subtype.ext hk'⟩
  refine emap_same h h' (subset_antisymm ?_ ?_)
  · exact part_sub hδ κδ H (wt_range h hd L) (wt_range h' hd' L) m1 m2 (key hd hd' kd kd' h h' fx fx' hk) ⟨g, rfl⟩ ⟨g', rfl⟩ hg hg'
  · exact part_sub hδ κδ H (wt_range h' hd' L) (wt_range h hd L) m2 m1 (key hd' hd kd' kd h' h fx' fx hk') ⟨g', rfl⟩ ⟨g, rfl⟩ hg' hg

end Tru
end LogicUnity.CrossRepo.MainCoitPart
