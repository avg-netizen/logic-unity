import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisPart

/-!
# The traces of the levels at the ordinals below κ

`Wt V κ ξ e p`: e is long, e is the least long ordinal with p ∈ L_e[V], p consists of sets of rank < κ, and ξ is closed: what is definable in L_e[V] from κ, p and elements of rank < ξ has rank < ξ, if its rank is < κ.
`KP V κ z`: z = (ξ, (p ∩ V_ξ, c)) for such ξ, e, p, and a program c that is true in L_e[V] at (κ, p, c).

`KF`: the same as one bounded formula, over a large level (`bd_kf`; what it says at one level: `k1_iff` in `RoadCrossRootMainCoitDisSet`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

/-! ### The least long level with p, as a formula -/

/-- e is long, and it is the least long ordinal with p in the level. -/
def Lst (V : Set ZFSet.{u}) (κ e : Ordinal.{u}) (p : ZFSet.{u}) : Prop := LongC κ e ∧ ∀ e' < e, LongC κ e' → p ∉ Lev V e'

theorem exists_lst : ∃ Q : LvR.{u} 2, UF 2 Q ∧ ∀ (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}), (∀ x ∈ V, x ⊆ κ.toZFSet) → Order.IsSuccLimit δ → ∀ v : Fin 2 → Lev V δ, (v 0).1 = κ.toZFSet → (Q V δ v ↔ Lst V κ δ (v 1).1) := by
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  let R : LvR.{u} 2 := fun V δ v => (∀ x : Lev V δ, x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1) ∧
    ∀ E : Lev V δ, E.1.IsOrdinal → (∀ x : Lev V δ, x.1 ∈ E.1 → ∃ f : Lev V δ, f.1 ∈ E.1 ∧ FxX (Lev V δ) (v 0).1 f.1 ∧ x.1 ∈ f.1) → ∀ D : Lev V δ, D.1 ∈ E.1 → ∀ w : Lev V δ, ¬ Θ.Sat (ZV V) ![(v 1).1, D.1, (v 0).1, w.1]
  refine ⟨R, UF.and ?_ ?_, fun V κ δ hV hδ v hk => ?_⟩
  · refine UF.all (Q := fun V δ v (x : Lev V δ) => x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1) ((uf_ord (Fin.last 2)).imp ?_)
    exact UF.ex (Q := fun V δ v (e : Lev V δ) => FxX (Lev V δ) (v 0).1 e.1 ∧ (v (Fin.last 2)).1 ∈ e.1) ((uf_fix (0 : Fin 4) (Fin.last 3)).and (UF.mem (2 : Fin 4) (Fin.last 3)))
  · refine UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (E : Lev V δ) => E.1.IsOrdinal → (∀ x : Lev V δ, x.1 ∈ E.1 → ∃ f : Lev V δ, f.1 ∈ E.1 ∧ FxX (Lev V δ) (v 0).1 f.1 ∧ x.1 ∈ f.1) → ∀ D : Lev V δ, D.1 ∈ E.1 → ∀ w : Lev V δ, ¬ Θ.Sat (ZV V) ![(v 1).1, D.1, (v 0).1, w.1])
      ((uf_ord 2).imp (UF.imp ?_ ?_))
    · exact UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (x : Lev V δ) => x.1 ∈ (v 2).1 → ∃ f : Lev V δ, f.1 ∈ (v 2).1 ∧ FxX (Lev V δ) (v 0).1 f.1 ∧ x.1 ∈ f.1) ((UF.mem 3 2).imp
        (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (f : Lev V δ) => f.1 ∈ (v 2).1 ∧ FxX (Lev V δ) (v 0).1 f.1 ∧ (v 3).1 ∈ f.1) ((UF.mem 4 2).and ((uf_fix 0 4).and (UF.mem 3 4)))))
    · refine UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (D : Lev V δ) => D.1 ∈ (v 2).1 → ∀ w : Lev V δ, ¬ Θ.Sat (ZV V) ![(v 1).1, D.1, (v 0).1, w.1]) ((UF.mem 3 2).imp
        (UF.all (Q := fun V δ (v : Fin 4 → Lev V δ) (w : Lev V δ) => ¬ Θ.Sat (ZV V) ![(v 1).1, (v 3).1, (v 0).1, w.1]) (UF.not ?_)))
      have b : Bd.{u+1} 4 fun S x => Θ.Sat S x := ⟨Θ, fun _ _ => Iff.rfl⟩
      refine ((UF.bd b).rename (![1, 3, 0, 4] : Fin 4 → Fin 5)).congr fun V δ _ v => iff_of_eq (congrArg (Θ.Sat (ZV V)) (funext fun i => ?_))
      fin_cases i <;> rfl
  · obtain ⟨h1, h2⟩ := hΘ V κ hV
    have t := lev_transitive (V := V) δ
    change _ ∧ _ ↔ _ ∧ _
    rw [hk]
    constructor
    · rintro ⟨a, b⟩
      have la : LongC κ δ := fun x hx => by
        obtain ⟨⟨f, mf⟩, k1, k2⟩ := a ⟨x.toZFSet, (ord_mem _ _).mpr hx⟩ (ZFSet.isOrdinal_toZFSet x)
        obtain ⟨o, rfl, ho⟩ := FxX.fixC t mf k1
        exact ⟨o, ho, Ordinal.toZFSet_mem_toZFSet_iff.mp k2, (ord_mem _ _).mp mf⟩
      refine ⟨la, fun E hE l m => ?_⟩
      have E0 : 0 < E := pos_of_gt (rank_lt m)
      have LE := (l.ample.closed E0).limit
      have m' := m
      rw [lev_limit LE] at m'
      obtain ⟨b0, hb, m0⟩ : ∃ b0 < E, (v 1).1 ∈ Lev V b0 := by simpa only [mem_iUnion, mem_Iio, exists_prop] using m'
      obtain ⟨D, k1, k2, w, hw, k3⟩ := h2 E l.ample (l.lt E0) b0 hb
      refine b ⟨E.toZFSet, (ord_mem _ _).mpr hE⟩ (ZFSet.isOrdinal_toZFSet E) (fun x hx => ?_) ⟨D.toZFSet, (ord_mem _ _).mpr (k2.trans hE)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr k2) ⟨w, lev_mono hE.le hw⟩ (k3 _ (lev_mono k1.le m0))
      obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp hx
      obtain ⟨f, hf, l1, l2⟩ := l o ho
      exact ⟨⟨f.toZFSet, (ord_mem _ _).mpr (l2.trans hE)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr l2, fxX_lev hV hδ hf (l2.trans hE), by rw [← eo]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l1⟩
    · rintro ⟨la, b⟩
      refine ⟨fun ⟨x, hx⟩ ox => ?_, fun ⟨E, hE⟩ oE lE ⟨D, hD⟩ DE ⟨w, hw⟩ k => ?_⟩
      · obtain ⟨o, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ox
        obtain ⟨f, hf, l1, l2⟩ := la o ((ord_mem _ _).mp hx)
        exact ⟨⟨f.toZFSet, (ord_mem _ _).mpr l2⟩, fxX_lev hV hδ hf l2, Ordinal.toZFSet_mem_toZFSet_iff.mpr l1⟩
      · obtain ⟨o, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp oE
        obtain ⟨-, D', T, rfl, -, -, -, m, -⟩ := h1 _ _ _ k
        have oδ := (ord_mem _ _).mp hE
        have Do : D' < o := Ordinal.toZFSet_mem_toZFSet_iff.mp DE
        refine b o oδ (fun x hx => ?_) (lev_mono Do.le m)
        obtain ⟨⟨f, mf⟩, k0, k1, k2⟩ := lE ⟨x.toZFSet, (ord_mem _ _).mpr (hx.trans oδ)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hx)
        obtain ⟨f', rfl, hf⟩ := FxX.fixC t mf k1
        exact ⟨f', hf, Ordinal.toZFSet_mem_toZFSet_iff.mp k2, Ordinal.toZFSet_mem_toZFSet_iff.mp k0⟩

/-! ### The property -/

/-- The part of p of rank < ξ. -/
def tr (p : ZFSet.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (fun z => z.rank < ξ) p

theorem mem_tr {p z : ZFSet.{u}} {ξ : Ordinal.{u}} : z ∈ tr p ξ ↔ z ∈ p ∧ z.rank < ξ := ZFSet.mem_sep

/-- κ, p, and the elements of rank < ξ. -/
def Gs (V : Set ZFSet.{u}) (κ e : Ordinal.{u}) (p : ZFSet.{u}) (ξ : Ordinal.{u}) : Set (Lev V e) := {y | y.1 = κ.toZFSet ∨ y.1 = p ∨ y.1.rank < ξ}

structure Wt (V : Set ZFSet.{u}) (κ ξ e : Ordinal.{u}) (p : ZFSet.{u}) : Prop where
  lst : Lst V κ e p
  mem : p ∈ Lev V e
  sub : ∀ z ∈ p, z.rank < κ
  cl : ∀ x ∈ Sp (Gs V κ e p ξ), x.rank < κ → x.rank < ξ

/-- **z is a trace.** -/
def KP (V : Set ZFSet.{u}) (κ : Ordinal.{u}) (z : ZFSet.{u}) : Prop := ∃ ξ < κ, ω ≤ ξ ∧ ∃ (e : Ordinal.{u}) (p : ZFSet.{u}) (c : Pg), Wt V κ ξ e p ∧
  z = ZFSet.pair ξ.toZFSet (ZFSet.pair (tr p ξ) (gc c)) ∧ ev V (lz V e) c (ZFSet.pair (vt ![κ.toZFSet, p]) (gc c))

/-! ### The formula -/

section Formula
variable (S : Str.{v})

/-- "The rank of a is in ξ." -/
def Rin (F ξ a : S.M) : Prop := ∃ o, S.E o ξ ∧ S.Vl F a o

/-- Y consists of stacks over s₀, with entries of rank < ξ. -/
def Ch (M F ξ s0 Y : S.M) : Prop := ∀ s, S.E s Y → s = s0 ∨ ∃ s', S.E s' Y ∧ ∃ a, S.E a M ∧ S.Pr s s' a ∧ Rin S F ξ a

/-- "x is definable." -/
def Xr (M C T F ξ s0 x : S.M) : Prop := ∃ c, S.E c C ∧ ∃ Y, S.E Y M ∧ ∃ s, S.E s Y ∧ Ch S M F ξ s0 Y ∧ ∀ x', S.E x' M → ((∃ u, S.E u M ∧ S.Pr u s x' ∧ S.Vl T c u) ↔ x' = x)

/-- The conditions on ξ, q, c, for the level M with the codes C, the truth relation T and the rank function F. -/
def K1 (H k cf s1 ξ q c M C T F : S.M) : Prop := ∃ p, S.E p M ∧ ∃ s0, S.E s0 H ∧ S.Pr s0 s1 p ∧ S.Vl T cf s0 ∧ (∀ z, S.E z p → Rin S F k z) ∧
  (∀ z, S.E z q → S.E z p ∧ Rin S F ξ z) ∧ (∀ z, S.E z p → Rin S F ξ z → S.E z q) ∧
  (∀ x, S.E x M → Xr S M C T F ξ s0 x → Rin S F k x → Rin S F ξ x) ∧ ∃ s2, S.E s2 H ∧ S.Pr s2 s0 c ∧ S.Vl T c s2

def KF (t : Fin 7 → S.M) (H k om L cf s1 z : S.M) : Prop := ∃ ξ, S.E ξ k ∧ (om = ξ ∨ S.E om ξ) ∧ ∃ r, S.E r H ∧ ∃ q, S.E q H ∧ ∃ c, S.E c H ∧ S.Pr z ξ r ∧ S.Pr r q c ∧
  ∃ M, S.E M L ∧ ∃ C, S.E C H ∧ ∃ T, S.E T H ∧ ∃ F, S.E F H ∧ Full S t M C T ∧ (Rf S H F ∧ ∀ u, S.E u M → ∃ o, S.E o H ∧ S.Vl F u o) ∧ K1 S H k cf s1 ξ q c M C T F

end Formula

theorem bd_k1 : Bd.{v} 11 fun S x => K1 S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) := by
  unfold K1 Xr Ch Rin; bdp

theorem bd_kf : Bd.{v} 14 fun S x => KF S (fun i => x (Fin.castLE (by omega) i)) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) := by
  have h0 : Bd.{v} 22 fun S x => Full S (fun i : Fin 7 => x (Fin.castLE (by omega) i)) (x 18) (x 19) (x 20) := by
    refine (Tru.bd_full.rename (![0, 1, 2, 3, 4, 5, 6, 18, 19, 20] : Fin 10 → Fin 22)).congr fun S x => ?_
    refine iff_of_eq (congrArg (fun t => Full S t (x 18) (x 19) (x 20)) (funext fun i => ?_))
    fin_cases i <;> rfl
  unfold KF
  repeat' first
    | exact h0.congr fun S x => Iff.rfl
    | exact (bd_rf.rename (![7, 21] : Fin 2 → Fin 22)).congr fun S x => Iff.rfl
    | exact (bd_k1.rename (![7, 8, 11, 12, 14, 16, 17, 18, 19, 20, 21] : Fin 11 → Fin 22)).congr fun S x => Iff.rfl
    | with_reducible apply bd_pr
    | with_reducible apply bd_vl
    | with_reducible apply Bd.and
    | with_reducible apply Bd.or
    | with_reducible apply Bd.all
    | with_reducible apply Bd.ex
    | with_reducible apply Bd.eq
    | with_reducible apply Bd.mem
    | exact ⟨_, fun _ _ => rfl⟩

end Dis
end LogicUnity.CrossRepo.MainCoitPart
