import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondElem
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemFail
import Mathlib.ModelTheory.Skolem

/-!
# Elementary parts and uniform formulas

`UF n Q`: the relation Q, given for all levels L_δ[V] with δ a limit, is defined by one formula in ∈ and V, the same for all V and δ. It is closed under the logical operations (`UF.and`, `UF.ex`, …) and contains the
bounded formulas (`UF.bd`), pairs and tuples (`UF.pair`, `UF.tup`).

`EMap W d V δ J`: J : L_d[W] → L_δ[V] is elementary, for all formulas. `exists_hull`: each countable subset of L_δ[V] is contained in a countable elementary part.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### One formula for all levels -/

/-- A relation for all levels. -/
abbrev LvR (n : ℕ) := ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), (Fin n → Lev V δ) → Prop

/-- **Q is given by one formula in all levels at limits.** -/
def UF (n : ℕ) (Q : LvR.{u} n) : Prop := ∃ φ : F n, ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), Order.IsSuccLimit δ → ∀ x, Q V δ x ↔ In' V (Lev V δ) φ x

section Closure
variable {n : ℕ} {Q R : LvR.{u} n}

theorem UF.congr (h : UF n Q) (e : ∀ V δ, Order.IsSuccLimit δ → ∀ x, R V δ x ↔ Q V δ x) : UF n R := by
  obtain ⟨φ, k⟩ := h
  exact ⟨φ, fun V δ l x => (e V δ l x).trans (k V δ l x)⟩
theorem UF.of (φ : F n) : UF n fun V δ x => In' V (Lev V δ) φ x := ⟨φ, fun _ _ _ _ => Iff.rfl⟩
theorem UF.mem (i j : Fin n) : UF n fun _ _ x => (x i).1 ∈ (x j).1 := ⟨mem' i j, fun _ _ _ _ => Iff.rfl⟩
theorem UF.eq (i j : Fin n) : UF n fun _ _ x => (x i).1 = (x j).1 := ⟨eq' i j, fun _ _ _ _ => Subtype.ext_iff.symm⟩
theorem UF.big (i : Fin n) : UF n fun V _ x => (x i).1 ∈ V := ⟨big' i, fun _ _ _ _ => Iff.rfl⟩
theorem UF.false : UF n fun _ _ _ => False := ⟨bot', fun _ _ _ _ => Iff.rfl⟩
theorem UF.imp (h : UF n Q) (k : UF n R) : UF n fun V δ x => Q V δ x → R V δ x := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, k⟩ := k
  exact ⟨imp' φ ψ, fun V δ l x => imp_congr (h V δ l x) (k V δ l x)⟩
theorem UF.not (h : UF n Q) : UF n fun V δ x => ¬ Q V δ x := h.imp .false
theorem UF.and (h : UF n Q) (k : UF n R) : UF n fun V δ x => Q V δ x ∧ R V δ x := (h.imp k.not).not.congr fun _ _ _ _ => by tauto
theorem UF.or (h : UF n Q) (k : UF n R) : UF n fun V δ x => Q V δ x ∨ R V δ x := (h.not.imp k).congr fun _ _ _ _ => by tauto
theorem UF.iff (h : UF n Q) (k : UF n R) : UF n fun V δ x => (Q V δ x ↔ R V δ x) := ((h.imp k).and (k.imp h)).congr fun _ _ _ _ => by tauto
theorem UF.all {Q : ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), (Fin n → Lev V δ) → Lev V δ → Prop} (h : UF (n+1) fun V δ x => Q V δ (Fin.init x) (x (Fin.last n))) :
    UF n fun V δ x => ∀ y, Q V δ x y := by
  obtain ⟨φ, h⟩ := h
  refine ⟨all' fun _ => φ, fun V δ l x => Iff.trans (forall_congr' fun y => ?_) (tr_all _ _ _ _).symm⟩
  have := h V δ l (Fin.snoc x y)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this
theorem UF.ex {Q : ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), (Fin n → Lev V δ) → Lev V δ → Prop} (h : UF (n+1) fun V δ x => Q V δ (Fin.init x) (x (Fin.last n))) :
    UF n fun V δ x => ∃ y, Q V δ x y := (UF.all (Q := fun V δ x y => ¬ Q V δ x y) h.not).not.congr fun _ _ _ _ => by simp
theorem UF.rename (h : UF n Q) {k : ℕ} (ρ : Fin n → Fin k) : UF k fun V δ x => Q V δ (x ∘ ρ) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨Rel.sub.{u+1} φ ρ, fun V δ l x => (h V δ l _).trans (in_sub _ _ _).symm⟩

/-- Bounded formulas. -/
theorem UF.bd {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (h : Bd n Q) : UF n fun V _ x => Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨χ, k⟩ := exists_full.{u+1} φ
  exact ⟨χ, fun V δ _ x => (h _ _).trans ((lev_sat V δ φ x).symm.trans (k (levZ V δ) x).symm)⟩

theorem UF.pair (p a b : Fin n) : UF n fun _ _ x => (x p).1 = ZFSet.pair (x a).1 (x b).1 :=
  ⟨pairF p a b, fun V δ _ x => (tr_pairF (lev_transitive (V := V) δ) p a b x).symm⟩
theorem UF.at (g a b : Fin n) : UF n fun _ _ x => ZFSet.pair (x a).1 (x b).1 ∈ (x g).1 :=
  ⟨atF g a b, fun V δ _ x => (tr_atF (lev_transitive (V := V) δ) g a b x).symm⟩
theorem UF.empty (i : Fin n) : UF n fun _ _ x => (x i).1 = ∅ := by
  refine (UF.all (Q := fun V δ x (y : Lev V δ) => ¬ y.1 ∈ (x i).1) (UF.mem (Fin.last n) i.castSucc).not).congr fun V δ _ x => ?_
  rw [ZFSet.eq_empty]
  exact ⟨fun h y => h _, fun h y hy => h ⟨y, lev_transitive (V := V) δ _ (x i).2 _ hy⟩ hy⟩

/-- Tuples. -/
theorem UF.tup : ∀ {n k : ℕ} (j : Fin k) (ρ : Fin n → Fin k), UF.{u} k fun _ _ x => (x j).1 = ztup fun i => (x (ρ i)).1
  | 0, _, j, _ => UF.empty j
  | 1, _, j, ρ => UF.eq j (ρ 0)
  | n+2, k, j, ρ => by
    have ih := UF.tup (n := n+1) (k := k+1) (Fin.last k) fun i => (ρ i.castSucc).castSucc
    refine (UF.ex (Q := fun V δ (v : Fin k → Lev V δ) (u : Lev V δ) => u.1 = ztup (fun i : Fin (n+1) => (v (ρ i.castSucc)).1) ∧
      (v j).1 = ZFSet.pair u.1 (v (ρ (Fin.last _))).1) (ih.and (UF.pair j.castSucc (Fin.last k) (ρ (Fin.last _)).castSucc))).congr fun V δ lim v => ?_
    constructor
    · intro e
      exact ⟨⟨_, ztup_mem lim (n := n+1) (w := fun i => (v (ρ i.castSucc)).1) fun i => (v _).2⟩, rfl, e⟩
    · rintro ⟨u, e, k⟩
      rw [k, e]; rfl

/-- Several quantifiers. -/
theorem UF.exN : ∀ (k : ℕ) {Q : LvR.{u} (n+k)}, UF (n+k) Q → UF n fun V δ x => ∃ y : Fin k → Lev V δ, Q V δ (Fin.append x y)
  | 0, Q, h => h.congr fun V δ _ x => ⟨fun ⟨y, k⟩ => by rw [Subsingleton.elim y Fin.elim0, Fin.append_elim0] at k; exact k, fun k => ⟨Fin.elim0, by rw [Fin.append_elim0]; exact k⟩⟩
  | k+1, Q, h => by
    have h1 : UF (n+k) fun V δ x => ∃ y, Q V δ (Fin.snoc x y : Fin (n+k+1) → Lev V δ) :=
      UF.ex (Q := fun V δ x y => Q V δ (Fin.snoc x y : Fin (n+k+1) → Lev V δ)) (UF.congr h fun V δ _ x => by rw [Fin.snoc_init_self])
    refine (UF.exN k h1).congr fun V δ _ x => ⟨fun ⟨y, q⟩ => ⟨Fin.init y, y (Fin.last k), ?_⟩, fun ⟨y, z, q⟩ => ⟨Fin.snoc y z, ?_⟩⟩
    · rw [← append_last, Fin.snoc_init_self]; exact q
    · rw [append_last]; exact q

theorem UF.allN (k : ℕ) {Q : LvR.{u} (n+k)} (h : UF (n+k) Q) : UF n fun V δ x => ∀ y : Fin k → Lev V δ, Q V δ (Fin.append x y) :=
  (UF.exN k h.not).not.congr fun _ _ _ _ => by simp

end Closure

/-! ### Elementary maps between levels -/

/-- **J is elementary**, for all formulas in ∈ and the predicate. -/
def EMap (W : Set ZFSet.{u}) (d : Ordinal.{u}) (V : Set ZFSet.{u}) (δ : Ordinal.{u}) (J : Lev W d → Lev V δ) : Prop :=
  ∀ (n : ℕ) (φ : F n) (x : Fin n → Lev W d), In' W (Lev W d) φ x ↔ In' V (Lev V δ) φ fun i => J (x i)

section Map
variable {W V : Set ZFSet.{u}} {d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J)
include h

theorem EMap.mem (x y : Lev W d) : x.1 ∈ y.1 ↔ (J x).1 ∈ (J y).1 := h 2 (mem' 0 1) ![x, y]
theorem EMap.big (x : Lev W d) : x.1 ∈ W ↔ (J x).1 ∈ V := h 1 (big' 0) ![x]
theorem EMap.inj : Function.Injective J := fun x y e => (h 2 (eq' 0 1) ![x, y]).mpr e

variable (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ)
include hd hδ

theorem EMap.uf {n : ℕ} {Q : LvR.{u} n} (hQ : UF n Q) (x : Fin n → Lev W d) : Q W d x ↔ Q V δ fun i => J (x i) := by
  obtain ⟨φ, k⟩ := hQ
  exact (k W d hd x).trans ((h n φ x).trans (k V δ hδ _).symm)

/-- **Witnesses.** -/
theorem EMap.wit {n : ℕ} {Q : LvR.{u} (n+1)} (hQ : UF (n+1) Q) (x : Fin n → Lev W d) (ex : ∃ y, Q V δ (Fin.snoc (fun i => J (x i)) y : Fin (n+1) → Lev V δ)) :
    ∃ y, Q W d (Fin.snoc x y : Fin (n+1) → Lev W d) ∧ Q V δ (Fin.snoc (fun i => J (x i)) (J y) : Fin (n+1) → Lev V δ) := by
  have h1 : UF n fun V δ x => ∃ y, Q V δ (Fin.snoc x y : Fin (n+1) → Lev V δ) :=
    UF.ex (Q := fun V δ x y => Q V δ (Fin.snoc x y : Fin (n+1) → Lev V δ)) (hQ.congr fun V δ _ x => by rw [Fin.snoc_init_self])
  obtain ⟨y, hy⟩ := (h.uf hd hδ h1 x).mpr ex
  refine ⟨y, hy, ?_⟩
  have := (h.uf hd hδ hQ _).mp hy
  refine Eq.mp (congrArg (Q V δ) (funext fun i => ?_)) this
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Map

/-! ### Countable parts -/

/-- **X is an elementary part of M**, for all formulas. -/
def Elm (V M X : Set ZFSet.{u}) : Prop := ∃ s : X ⊆ M, ∀ (n : ℕ) (φ : F n) (x : Fin n → X), In' V X φ x ↔ In' V M φ fun i => ⟨(x i).1, s (x i).2⟩

theorem Elm.sub1 {V M X : Set ZFSet.{u}} (t : Trans' M) (h : Elm V M X) : Stg.Sub1 V M X := by
  obtain ⟨s, h⟩ := h
  refine (Stg.sub1_iff t s).mpr ⟨fun n φ x => ?_, fun n φ x => ?_⟩
  · obtain ⟨χ, k⟩ := exists_full.{u+1} φ
    exact (k (Stg.strX V X) x).symm.trans ((h n χ x).trans (k (Stg.strX V M) _))
  · obtain ⟨χ, k⟩ := exists_full.{u+1} φ
    have h1 := h n (ex' fun _ => χ) x
    refine Iff.trans ?_ (h1.trans ?_)
    · exact Iff.trans (exists_congr fun y => (k (Stg.strX V X) _).symm) (tr_ex_all _ _ χ x).symm
    · exact Iff.trans (tr_ex_all _ _ χ _) (exists_congr fun y => k (Stg.strX V M) _)

theorem lin_countable : Countable (Σ n, Lin.Relations n) := by
  let f : (Σ n, Sy n) → ℕ := fun x => match x with
    | ⟨_, Sy.mem⟩ => 0
    | ⟨_, Sy.big⟩ => 1
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ e
  · rfl
  · exact absurd e (by simp [f])
  · exact absurd e (by simp [f])
  · rfl

/-- **Countable elementary parts exist**, above each countable set of elements. -/
theorem exists_hull (V : Set ZFSet.{u}) {δ : Ordinal.{u}} (inf : ω ≤ δ) {P : Set ZFSet.{u}} (hP : P ⊆ Lev V δ) (cP : P.Countable) :
    ∃ X, P ⊆ X ∧ X.Countable ∧ Elm V (Lev V δ) X := by
  letI := st (fun x y : Lev V δ => x.1 ∈ y.1) fun x => x.1 ∈ V
  have big : ℵ₀ ≤ #(Lev V δ) := by
    refine Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective (fun n : ℕ => (⟨((n : Ordinal.{u})).toZFSet, (ord_mem _ _).mpr ((natCast_lt_omega0 n).trans_le inf)⟩ : Lev V δ)) fun n m e => ?_)
    exact_mod_cast Ordinal.toZFSet_injective (congrArg Subtype.val e)
  have cL : Lin.card ≤ ℵ₀ := by
    have := lin_countable
    have : Countable (Σ n, Lin.Functions n) := ⟨fun f => f.2.elim, fun f => f.2.elim⟩
    exact Cardinal.mk_le_aleph0_iff.mpr (inferInstanceAs (Countable ((Σ n, Lin.Functions n) ⊕ Σ n, Lin.Relations n)))
  obtain ⟨S, s, e⟩ := Lin.exists_elementarySubstructure_card_eq (M := Lev V δ) {x | x.1 ∈ P} (ℵ₀ : Cardinal.{0}) le_rfl (by
    have : ({x : Lev V δ | x.1 ∈ P}).Countable := cP.preimage Subtype.val_injective
    simpa using this.le_aleph0) (by simpa using cL) (by simpa using big)
  let X : Set ZFSet.{u} := Subtype.val '' (S : Set (Lev V δ))
  have sX : X ⊆ Lev V δ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  refine ⟨X, fun x hx => ⟨⟨x, hP hx⟩, s hx, rfl⟩, ?_, sX, fun n φ x => ?_⟩
  · refine Set.Countable.image ?_ _
    have : #S ≤ ℵ₀ := by simpa using e.le
    exact Cardinal.mk_le_aleph0_iff.mp this
  · -- the structure on X is the one on S
    let j : S ≃ X := Equiv.ofBijective (fun y => ⟨y.1.1, y.1, y.2, rfl⟩) ⟨fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : X => z.1) e)), fun ⟨z, y, hy, e⟩ => ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
    have h1 : In' V X φ x ↔ Tr (fun a b : S => a.1.1 ∈ b.1.1) (fun a : S => a.1.1 ∈ V) φ (j.symm ∘ x) := by
      have := tr_equiv (E := fun a b : S => a.1.1 ∈ b.1.1) (P := fun a : S => a.1.1 ∈ V) (E' := fun a b : X => a.1 ∈ b.1) (P' := fun a : X => a.1 ∈ V) j (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) n φ (j.symm ∘ x)
      refine Iff.trans (iff_of_eq (congrArg _ ?_)) this.symm
      funext i; simp
    have es : (S.toSubstructure.inducedStructure : Lin.Structure S) = st (fun a b : S => a.1.1 ∈ b.1.1) (fun a : S => a.1.1 ∈ V) := by
      ext n f
      · exact f.elim
      · match n, f with
        | _, Sy.mem => exact Iff.rfl
        | _, Sy.big => exact Iff.rfl
    have h2 := S.subtype.map_boundedFormula φ default (j.symm ∘ x)
    refine h1.trans (Iff.trans (iff_of_eq ?_) (h2.symm.trans (iff_of_eq ?_)))
    · rw [Tr, ← es]
    · refine congr (congrArg _ (Subsingleton.elim _ _)) (funext fun i => Subtype.ext ?_)
      exact congrArg (fun z : X => z.1) (j.apply_symm_apply (x i))

end LogicUnity.CrossRepo.MainCoitPart
