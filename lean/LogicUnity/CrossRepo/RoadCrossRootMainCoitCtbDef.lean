import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondRec

/-!
# Definable elements

V is a normal measure on κ for L_δ[V], δ is ample. `exists_sk`: **if ∃y φ(v, y) is true in (L_δ[V], ∈, V), then one such y is definable from v**, for all formulas φ, by a formula that depends only on φ. (Each element has a
name, a quadruple of ordinals; take the least name.)

`dfS p`: the elements that are definable from the finite tuple p. `dfS_elm`: they form an elementary part. So `exists_ptw`: **there is a countable level L_d[W] with a normal measure in which each element is definable from q, and an elementary
map J : L_d[W] → L_δ[V] with J q = p; its range is `dfS p`.** For the empty tuple: each element of L_d[W] has a name, a formula with one free variable.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

/-! ### The test for elementary parts -/

/-- **A part with witnesses is elementary.** -/
theorem elm_of_wit {V M X : Set ZFSet.{u}} (s : X ⊆ M) (h : ∀ (n : ℕ) (φ : F (n+1)) (v : Fin n → X), (∃ y, In' V M φ (Fin.snoc (fun i => ⟨(v i).1, s (v i).2⟩) y : Fin (n+1) → M)) →
    ∃ y : X, In' V M φ (Fin.snoc (fun i => ⟨(v i).1, s (v i).2⟩) ⟨y.1, s y.2⟩ : Fin (n+1) → M)) : Elm V M X := by
  refine ⟨s, Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun n x => Iff.rfl
  · exact fun n i j x => (in_eq i j x).trans (in_eq (V := V) (X := M) i j fun i => ⟨(x i).1, s (x i).2⟩).symm
  · exact fun n i j x => Iff.rfl
  · exact fun n i x => Iff.rfl
  · exact fun n φ ψ a b x => imp_congr (a x) (b x)
  · intro n φ ih x
    have e (y : X) : (fun i => (⟨((Fin.snoc x y : Fin (n+1) → X) i).1, s ((Fin.snoc x y : Fin (n+1) → X) i).2⟩ : M)) = (Fin.snoc (fun i => ⟨(x i).1, s (x i).2⟩) ⟨y.1, s y.2⟩ : Fin (n+1) → M) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    refine (in_all _ _).trans (Iff.trans ?_ (in_all _ _).symm)
    constructor
    · intro k y
      by_contra no
      obtain ⟨y', hy'⟩ := h n (not' φ) x ⟨y, no⟩
      have := (ih _).mp (k y')
      rw [e] at this
      exact hy' this
    · intro k y
      refine (ih _).mpr ?_
      rw [e]; exact k _

/-! ### Least ordinals -/

/-- The last variable is an ∈-minimal solution. -/
def lstQ {n : ℕ} (Q : LvR.{u} (n+1)) : LvR.{u} (n+1) := fun V δ x => Q V δ x ∧ ∀ t : Lev V δ, t.1 ∈ (x (Fin.last n)).1 → ¬ Q V δ (Fin.snoc (Fin.init x) t)

theorem UF.lst {n : ℕ} {Q : LvR.{u} (n+1)} (h : UF (n+1) Q) : UF (n+1) (lstQ Q) := by
  refine h.and (UF.all (Q := fun V δ x (t : Lev V δ) => t.1 ∈ (x (Fin.last n)).1 → ¬ Q V δ (Fin.snoc (Fin.init x) t)) ((UF.mem (Fin.last (n+1)) (Fin.last n)↟).imp ?_))
  refine ((h.rename (Fin.snoc (fun i => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))).not
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.init]

theorem lst_unique {n : ℕ} {Q : LvR.{u} (n+1)} {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {v : Fin n → Lev V δ} (o : ∀ t, Q V δ (Fin.snoc v t : Fin (n+1) → Lev V δ) → t.1.IsOrdinal)
    (ex : ∃ t, Q V δ (Fin.snoc v t : Fin (n+1) → Lev V δ)) : ∃ t, Q V δ (Fin.snoc v t : Fin (n+1) → Lev V δ) ∧ ∀ t', lstQ Q V δ (Fin.snoc v t' : Fin (n+1) → Lev V δ) ↔ t' = t := by
  have ex' : ∃ a : Ordinal.{u}, ∃ h : a.toZFSet ∈ Lev V δ, Q V δ (Fin.snoc v ⟨_, h⟩ : Fin (n+1) → Lev V δ) := by
    obtain ⟨⟨t, ht⟩, k⟩ := ex
    obtain ⟨a, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp (o _ k)
    exact ⟨a, ht, k⟩
  obtain ⟨a, ⟨ha, k⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {a | ∃ h : a.toZFSet ∈ Lev V δ, Q V δ (Fin.snoc v ⟨_, h⟩ : Fin (n+1) → Lev V δ)} ex'
  refine ⟨⟨_, ha⟩, k, fun t' => ?_⟩
  simp only [lstQ, Fin.snoc_last, Fin.init_snoc]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t', ht'⟩ := t'
    obtain ⟨b, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp (o _ h1)
    rcases lt_trichotomy a b with l | rfl | l
    · exact absurd k (h2 ⟨_, ha⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
    · rfl
    · exact absurd l (mn b ⟨ht', h1⟩)
  · rintro rfl
    refine ⟨k, fun t ht h1 => ?_⟩
    obtain ⟨t, mt⟩ := t
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
    exact mn b ⟨mt, h1⟩ hb

/-- **One value is definable**, for a relation in which the value is a function of k ordinals. -/
theorem exists_unif {n : ℕ} : ∀ (k : ℕ) (R : LvR.{u} (n+k+1)), UF (n+k+1) R → ∃ S : LvR.{u} (n+1), UF (n+1) S ∧ ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}),
    (∀ (w : Fin (n+k) → Lev V δ) y, R V δ (Fin.snoc w y : Fin (n+k+1) → Lev V δ) → ∀ i : Fin k, (w (Fin.natAdd n i)).1.IsOrdinal) →
    (∀ (w : Fin (n+k) → Lev V δ) y y', R V δ (Fin.snoc w y : Fin (n+k+1) → Lev V δ) → R V δ (Fin.snoc w y' : Fin (n+k+1) → Lev V δ) → y = y') →
    ∀ v : Fin n → Lev V δ, (∃ (t : Fin k → Lev V δ) (y : Lev V δ), R V δ (Fin.snoc (Fin.append v t) y : Fin (n+k+1) → Lev V δ)) →
      ∃ (t : Fin k → Lev V δ) (y : Lev V δ), R V δ (Fin.snoc (Fin.append v t) y : Fin (n+k+1) → Lev V δ) ∧ ∀ z, S V δ (Fin.snoc v z : Fin (n+1) → Lev V δ) ↔ z = y
  | 0, R, hR => ⟨R, hR, fun V δ _ un v ⟨t, y, h⟩ => by
      have e : (Fin.append v t : Fin (n+0) → Lev V δ) = v := by rw [Subsingleton.elim t Fin.elim0, Fin.append_elim0]; rfl
      refine ⟨t, y, h, fun z => ⟨fun k => un v z y k (by rw [e] at h; exact h), ?_⟩⟩
      rintro rfl; rw [e] at h; exact h⟩
  | k+1, R, hR => by
    let Q : LvR.{u} (n+k+1) := fun V δ w => ∃ y, R V δ (Fin.snoc w y : Fin (n+k+1+1) → Lev V δ)
    have hQ : UF (n+k+1) Q := UF.ex (Q := fun V δ w y => R V δ (Fin.snoc w y : Fin (n+k+1+1) → Lev V δ)) (UF.congr hR fun V δ _ x => by rw [Fin.snoc_init_self])
    let R' : LvR.{u} (n+k+1) := fun V δ x => ∃ t, lstQ Q V δ (Fin.snoc (Fin.init x) t : Fin (n+k+1) → Lev V δ) ∧ R V δ (Fin.snoc (Fin.snoc (Fin.init x) t : Fin (n+k+1) → Lev V δ) (x (Fin.last _)) : Fin (n+k+1+1) → Lev V δ)
    have hR' : UF (n+k+1) R' := by
      refine UF.ex (Q := fun V δ x t => lstQ Q V δ (Fin.snoc (Fin.init x) t : Fin (n+k+1) → Lev V δ) ∧ R V δ (Fin.snoc (Fin.snoc (Fin.init x) t : Fin (n+k+1) → Lev V δ) (x (Fin.last _)) : Fin (n+k+1+1) → Lev V δ)) (UF.and ?_ ?_)
      · refine (hQ.lst.rename (Fin.snoc (fun i => i↟↟) (Fin.last (n+k+1)) : Fin (n+k+1) → Fin (n+k+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp [Fin.init]
      · refine (UF.rename (n := n+k+1+1) hR (Fin.snoc (Fin.snoc (fun i => i↟↟) (Fin.last (n+k+1)) : Fin (n+k+1) → Fin (n+k+2)) (Fin.last (n+k))↟ : Fin (n+k+1+1) → Fin (n+k+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
        · simp [Fin.init]
        · simp
        · simp [Fin.init]
    obtain ⟨S, hS, kS⟩ := exists_unif k R' hR'
    refine ⟨S, hS, fun V δ o un v ex => ?_⟩
    have oQ (w : Fin (n+k) → Lev V δ) (t) (h : Q V δ (Fin.snoc w t : Fin (n+k+1) → Lev V δ)) : t.1.IsOrdinal := by
      obtain ⟨y, hy⟩ := h
      have := o _ y hy (Fin.last k)
      rwa [show Fin.natAdd n (Fin.last k) = Fin.last (n+k) from rfl, Fin.snoc_last] at this
    have r' (w : Fin (n+k) → Lev V δ) (y) : R' V δ (Fin.snoc w y : Fin (n+k+1) → Lev V δ) ↔ ∃ t, lstQ Q V δ (Fin.snoc w t : Fin (n+k+1) → Lev V δ) ∧ R V δ (Fin.snoc (Fin.snoc w t : Fin (n+k+1) → Lev V δ) y : Fin (n+k+1+1) → Lev V δ) := by
      simp only [R', Fin.init_snoc, Fin.snoc_last]
    obtain ⟨t, y, h1, h2⟩ := kS V δ (fun w y h i => by
        obtain ⟨t, -, h⟩ := (r' w y).mp h
        have := o _ y h i↟
        rwa [show Fin.natAdd n i↟ = (Fin.natAdd n i)↟ from rfl, Fin.snoc_castSucc] at this) (fun w y y' h h' => by
        obtain ⟨t, a, h⟩ := (r' w y).mp h
        obtain ⟨t', a', h'⟩ := (r' w y').mp h'
        obtain ⟨t0, -, u⟩ := lst_unique (Q := Q) (oQ w) ⟨t, a.1⟩
        obtain rfl : t = t' := ((u t).mp a).trans ((u t').mp a').symm
        exact un _ y y' h h') v (by
        obtain ⟨t, y, h⟩ := ex
        have e : (Fin.append v t : Fin (n+(k+1)) → Lev V δ) = (Fin.snoc (Fin.append v (Fin.init t)) (t (Fin.last k)) : Fin (n+k+1) → Lev V δ) := by rw [← append_last, Fin.snoc_init_self]
        rw [e] at h
        obtain ⟨t0, ⟨y0, h0⟩, u⟩ := lst_unique (Q := Q) (oQ _) ⟨_, y, h⟩
        exact ⟨Fin.init t, y0, (r' _ _).mpr ⟨t0, (u t0).mpr rfl, h0⟩⟩)
    obtain ⟨t', -, h3⟩ := (r' _ _).mp h1
    refine ⟨Fin.snoc t t', y, ?_, h2⟩
    rw [append_last]; exact h3

/-! ### Names -/

/-- k is the largest element of V. -/
def kapQ {n : ℕ} (k : Fin n) : LvR.{u} n := fun V δ x => (x k).1 ∈ V ∧ ∀ y : Lev V δ, y.1 ∈ V → ∀ z : Lev V δ, z.1 ∈ y.1 → z.1 ∈ (x k).1

theorem uf_kapQ {n : ℕ} (k : Fin n) : UF.{u} n (kapQ k) :=
  (UF.big k).and (UF.all (Q := fun V δ x (y : Lev V δ) => y.1 ∈ V → ∀ z : Lev V δ, z.1 ∈ y.1 → z.1 ∈ (x k).1) ((UF.big (Fin.last n)).imp
    (UF.all (Q := fun V δ x (z : Lev V δ) => z.1 ∈ (x (Fin.last n)).1 → z.1 ∈ (x k↟).1) ((UF.mem (Fin.last (n+1)) (Fin.last n)↟).imp (UF.mem (Fin.last (n+1)) k↟↟)))))

section Names
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ)
include κδ H

omit κδ in
/-- κ is in V. -/
theorem kap_big (h0 : 0 < δ) : κ.toZFSet ∈ V := by
  have h1 : (∅ : ZFSet.{u}) ∈ Lev V δ := by simpa using (ord_mem (V := V) δ 0).mpr h0
  have := (H.ultra ∅ h1 (ZFSet.empty_subset _)).resolve_left H.empty
  rwa [show κ.toZFSet \ (∅ : ZFSet.{u}) = κ.toZFSet from by ext z; simp] at this

theorem kapQ_iff {n : ℕ} (k : Fin n) (x : Fin n → Lev V δ) : kapQ k V δ x ↔ (x k).1 = κ.toZFSet := by
  have kV := kap_big H (pos_of_gt κδ)
  have kM : κ.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr κδ
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    exact ⟨fun hz => H.sub _ h1 hz, fun hz => h2 ⟨_, kM⟩ kV ⟨z, lev_transitive δ _ kM _ hz⟩ hz⟩
  · intro e
    exact ⟨e ▸ kV, fun y hy z hz => e ▸ H.sub _ hy hz⟩

include hδ

/-- **Each element is given by four ordinals**, by one formula. -/
theorem exists_nm : ∃ N : LvR.{u} 5, UF 5 N ∧ ∀ (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}), Ample δ → κ < δ → NormalAt V κ δ →
    (∀ (w : Fin 4 → Lev V δ) y, N V δ (Fin.snoc w y : Fin 5 → Lev V δ) → ∀ i, (w i).1.IsOrdinal) ∧
    (∀ (w : Fin 4 → Lev V δ) y y', N V δ (Fin.snoc w y : Fin 5 → Lev V δ) → N V δ (Fin.snoc w y' : Fin 5 → Lev V δ) → y = y') ∧
    ∀ y : Lev V δ, ∃ w : Fin 4 → Lev V δ, N V δ (Fin.snoc w y : Fin 5 → Lev V δ) := by
  clear hδ κδ H
  obtain ⟨χ, hχ⟩ := exists_nmF.{u}
  obtain ⟨χ', hχ'⟩ := exists_cls.{u} 5 χ 6 Fin.castSucc (Fin.last 5)
  -- variables T d o a y k g G
  let N : LvR.{u} 5 := fun V δ x => ∃ k : Lev V δ, kapQ (Fin.last 5) V δ (Fin.snoc x k : Fin 6 → Lev V δ) ∧ ∃ g G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, k] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1
  refine ⟨N, ?_, fun V κ δ hδ κδ H => ?_⟩
  · refine UF.ex (Q := fun V δ x k => kapQ (Fin.last 5) V δ (Fin.snoc x k : Fin 6 → Lev V δ) ∧ ∃ g G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, k] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) (UF.and ?_ ?_)
    · exact (uf_kapQ (Fin.last 5)).congr fun V δ _ x => by rw [Fin.snoc_init_self]
    · refine UF.ex (Q := fun V δ (x : Fin 6 → Lev V δ) g => ∃ G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, x 5] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) ?_
      refine UF.ex (Q := fun V δ (x : Fin 7 → Lev V δ) G => In' V (Lev V δ) χ' ![x 0, x 1, x 2, x 6, G, x 5] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) ?_
      refine UF.and ?_ ((UF.mem 3 1).and (UF.at 7 3 4))
      refine ((UF.of χ').rename (![0, 1, 2, 6, 7, 5] : Fin 6 → Fin 8)).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i <;> rfl
  · have hV := H.sub
    have t := lev_transitive (V := V) δ
    have mean (x : Fin 5 → Lev V δ) : N V δ x ↔ ∃ g G : Lev V δ, (LcX (Lev V δ) (x 0).1 ∧ Nms (low κ V) (x 0).1 (x 1).1 (x 2).1 g.1 G.1) ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1 := by
      have c1 (T d o g G k : Lev V δ) (hk : k.1 = κ.toZFSet) : In' V (Lev V δ) χ' ![T, d, o, g, G, k] ↔ LcX (Lev V δ) T.1 ∧ Nms (low κ V) T.1 d.1 o.1 g.1 G.1 :=
        (hχ' V κ _ t (lev_cut' V κ δ) ![T, d, o, g, G, k] hk).trans ((hχ (low κ V) _ t _).trans Iff.rfl)
      constructor
      · rintro ⟨k, hk, g, G, h1, h2⟩
        have ek := (kapQ_iff κδ H _ _).mp hk
        rw [Fin.snoc_last] at ek
        exact ⟨g, G, (c1 _ _ _ _ _ _ ek).mp h1, h2⟩
      · rintro ⟨g, G, h1, h2⟩
        exact ⟨⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩, (kapQ_iff κδ H _ _).mpr (by rw [Fin.snoc_last]), g, G, (c1 _ _ _ _ _ _ rfl).mpr h1, h2⟩
    have mean' (w : Fin 4 → Lev V δ) (y) : N V δ (Fin.snoc w y : Fin 5 → Lev V δ) ↔ ∃ g G : Lev V δ, (LcX (Lev V δ) (w 0).1 ∧ Nms (low κ V) (w 0).1 (w 1).1 (w 2).1 g.1 G.1) ∧ (w 3).1 ∈ (w 1).1 ∧ ZFSet.pair (w 3).1 y.1 ∈ G.1 := mean _
    refine ⟨fun w y h => ?_, fun w y y' h h' => ?_, fun y => ?_⟩
    · obtain ⟨g, G, ⟨-, T, D, O, -, -, -, e1, e2, e3, -, -⟩, h3, -⟩ := (mean' w y).mp h
      have od (o : Ordinal.{u}) := ZFSet.isOrdinal_toZFSet o
      refine Fin.forall_fin_succ.mpr ⟨e1 ▸ od T, Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
      · exact (show (w 1).1 = _ from e2) ▸ od D
      · exact (show (w 2).1 = _ from e3) ▸ od O
      · obtain ⟨a, -, e⟩ := Ordinal.mem_toZFSet_iff.mp (e2 ▸ h3)
        exact (show _ = (w 3).1 from e) ▸ od a
    · obtain ⟨g, G, ⟨-, T, D, O, -, -, -, e1, e2, e3, -, kG⟩, h3, h4⟩ := (mean' w y).mp h
      obtain ⟨g', G', ⟨-, T', D', O', -, -, -, e1', e2', e3', -, kG'⟩, h3', h4'⟩ := (mean' w y').mp h'
      obtain rfl := Ordinal.toZFSet_injective (e2.symm.trans e2')
      obtain rfl := Ordinal.toZFSet_injective (e3.symm.trans e3')
      obtain ⟨a, -, e⟩ := (kG _).mp h4
      obtain ⟨a', -, e'⟩ := (kG' _).mp h4'
      obtain ⟨p1, p2⟩ := ZFSet.pair_injective e
      obtain ⟨p1', p2'⟩ := ZFSet.pair_injective e'
      obtain rfl := Ordinal.toZFSet_injective (p1.symm.trans p1')
      exact Subtype.ext (p2.trans p2'.symm)
    · have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
      obtain ⟨b, hb, yb⟩ := lev_lt L y.2
      obtain ⟨D, O, T, h1, h2, h3, h4, rd⟩ := exists_ready (N := low κ V) hδ hb
      obtain ⟨G, hG, kG⟩ := nam_graph hδ h4 h3 h2 rd
      have hg := graph_mem pairRule (low κ V) T
      rw [h4.1.omega_mul, lev_low hV] at hg
      have hg : graph pairRule (low κ V) T ∈ Lev V δ := lev_mono (by
        have := L.succ_lt (L.succ_lt h3)
        rw [show Order.succ (Order.succ T) = T + 2 by rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] ] at this
        exact this.le) hg
      rw [lev_low hV] at hG
      have hy' : y.1 ∈ Lev (cls (low κ V)) D := by rw [lev_low hV]; exact lev_mono h1.le yb
      obtain ⟨a, ha, e⟩ := rd.onto hy'
      have Dδ := h2.trans h3
      refine ⟨![⟨T.toZFSet, (ord_mem _ _).mpr h3⟩, ⟨D.toZFSet, (ord_mem _ _).mpr Dδ⟩, ⟨O.toZFSet, (ord_mem _ _).mpr (rd.1.2.trans Dδ)⟩, ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans Dδ)⟩], (mean' _ _).mpr ?_⟩
      exact ⟨⟨_, hg⟩, ⟨G, hG⟩, ⟨lcX_lev hV L h4 h3, T, D, O, h4, h2, rd, rfl, rfl, rfl, rfl, kG⟩, zmem.mpr ha, (kG _).mpr ⟨a, ha, by rw [← e]; rfl⟩⟩

/-- **Definable witnesses.** -/
theorem exists_sk {n : ℕ} (φ : F (n+1)) : ∃ S : LvR.{u} (n+1), UF (n+1) S ∧ ∀ v : Fin n → Lev V δ, (∃ y, In' V (Lev V δ) φ (Fin.snoc v y : Fin (n+1) → Lev V δ)) →
    ∃ y, In' V (Lev V δ) φ (Fin.snoc v y : Fin (n+1) → Lev V δ) ∧ ∀ z, S V δ (Fin.snoc v z : Fin (n+1) → Lev V δ) ↔ z = y := by
  obtain ⟨N, hN, kN⟩ := exists_nm hδ κδ H
  obtain ⟨n1, n2, n3⟩ := kN V κ δ hδ κδ H
  let R : LvR.{u} (n+4+1) := fun V δ x => In' V (Lev V δ) φ (Fin.snoc (fun i => x (Fin.castAdd 4 i)↟) (x (Fin.last _)) : Fin (n+1) → Lev V δ) ∧ N V δ (Fin.snoc (fun i => x (Fin.natAdd n i)↟) (x (Fin.last _)) : Fin 5 → Lev V δ)
  have hR : UF (n+4+1) R := by
    refine UF.and ?_ ?_
    · refine ((UF.of φ).rename (Fin.snoc (fun i => (Fin.castAdd 4 i)↟) (Fin.last _) : Fin (n+1) → Fin (n+4+1))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine (hN.rename (Fin.snoc (fun i => (Fin.natAdd n i)↟) (Fin.last _) : Fin 5 → Fin (n+4+1))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
  have mR (w : Fin (n+4) → Lev V δ) (y) : R V δ (Fin.snoc w y : Fin (n+4+1) → Lev V δ) ↔ In' V (Lev V δ) φ (Fin.snoc (fun i => w (Fin.castAdd 4 i)) y : Fin (n+1) → Lev V δ) ∧ N V δ (Fin.snoc (fun i => w (Fin.natAdd n i)) y : Fin 5 → Lev V δ) := by
    simp only [R, Fin.snoc_last, Fin.snoc_castSucc]
  obtain ⟨S, hS, kS⟩ := exists_unif 4 R hR
  refine ⟨S, hS, fun v ⟨y, hy⟩ => ?_⟩
  obtain ⟨w, hw⟩ := n3 y
  obtain ⟨t, y', h1, h2⟩ := kS V δ (fun w y h i => n1 _ y ((mR w y).mp h).2 i) (fun w y y' h h' => n2 _ y y' ((mR w y).mp h).2 ((mR w y').mp h').2) v
    ⟨w, y, (mR _ _).mpr ⟨by simpa only [Fin.append_left] using hy, by simpa only [Fin.append_right] using hw⟩⟩
  have := ((mR _ _).mp h1).1
  simp only [Fin.append_left] at this
  exact ⟨y', this, h2⟩

end Names

/-! ### The definable elements -/

/-- y is the only solution of a formula with the values p. -/
def DfE {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {m : ℕ} (p : Fin m → Lev V δ) (y : Lev V δ) : Prop := ∃ φ : F (m+1), ∀ z, In' V (Lev V δ) φ (Fin.snoc p z : Fin (m+1) → Lev V δ) ↔ z = y

/-- The set of these elements. -/
def dfS {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {m : ℕ} (p : Fin m → Lev V δ) : Set ZFSet.{u} := {y | ∃ h : y ∈ Lev V δ, DfE p ⟨y, h⟩}

section Hull
variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {m : ℕ} (p : Fin m → Lev V δ)

theorem dfS_self (i : Fin m) : (p i).1 ∈ dfS p := ⟨(p i).2, eq' (Fin.last m) i↟, fun z => by
  refine (in_eq _ _ _).trans ?_
  rw [Fin.snoc_last, Fin.snoc_castSucc]
  exact Subtype.ext_iff.symm⟩

theorem fm_countable (n : ℕ) : Countable (F n) := by
  have := lin_countable
  have h1 : Countable (Σ n, Lin.Functions n) := ⟨fun f => f.2.elim, fun f => f.2.elim⟩
  have h2 : Lin.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (inferInstanceAs (Countable ((Σ n, Lin.Functions n) ⊕ Σ n, Lin.Relations n)))
  have h3 := FirstOrder.Language.BoundedFormula.card_le (L := Lin) (α := Empty)
  have h4 : Countable (Σ n, Lin.BoundedFormula Empty n) := Cardinal.mk_le_aleph0_iff.mp (h3.trans (max_le le_rfl (by simpa using h2)))
  exact Function.Injective.countable (f := fun φ : F n => (⟨n, φ⟩ : Σ n, Lin.BoundedFormula Empty n)) fun φ ψ e => by simpa using e

theorem dfS_countable : (dfS p).Countable := by
  have := fm_countable (m+1)
  choose φ hφ using fun y : dfS p => y.2.choose_spec
  refine Set.countable_coe_iff.mp (Function.Injective.countable (f := φ) fun x y e => Subtype.ext ?_)
  have h1 := (hφ x _).mpr rfl
  rw [e] at h1
  exact congrArg (fun z : Lev V δ => z.1) ((hφ y _).mp h1)

variable {p} {κ : Ordinal.{u}} (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ)
include hδ κδ H

variable (p) in
theorem dfS_kap : κ.toZFSet ∈ dfS p := by
  obtain ⟨φ, h⟩ := uf_kapQ.{u} (Fin.last m)
  refine ⟨(ord_mem _ _).mpr κδ, φ, fun z => (h V δ (hδ.closed (pos_of_gt κδ)).limit _).symm.trans ((kapQ_iff κδ H _ _).trans ?_)⟩
  rw [Fin.snoc_last]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg (fun z : Lev V δ => z.1) e⟩

variable (p) in
/-- **The elements that are definable from p form an elementary part.** -/
theorem dfS_elm : Elm V (Lev V δ) (dfS p) := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  refine elm_of_wit (fun y h => h.1) fun n φ v ex => ?_
  obtain ⟨S, hS, kS⟩ := exists_sk hδ κδ H φ
  obtain ⟨y, h1, h2⟩ := kS _ ex
  choose ψ hψ using fun i => (v i).2.choose_spec
  -- y is defined from p
  have U : UF.{u} (m+1) fun V δ x => ∃ w : Fin n → Lev V δ, (∀ i, In' V (Lev V δ) (ψ i) (Fin.snoc (Fin.init x) (w i) : Fin (m+1) → Lev V δ)) ∧ S V δ (Fin.snoc w (x (Fin.last m)) : Fin (n+1) → Lev V δ) := by
    refine (UF.exN (n := m+1) n (Q := fun V δ x => (∀ i, In' V (Lev V δ) (ψ i) (Fin.snoc (fun j => x (Fin.castAdd n j↟)) (x (Fin.natAdd (m+1) i)) : Fin (m+1) → Lev V δ)) ∧
      S V δ (Fin.snoc (fun i => x (Fin.natAdd (m+1) i)) (x (Fin.castAdd n (Fin.last m))) : Fin (n+1) → Lev V δ)) (UF.and (UF.fin fun i => ?_) ?_)).congr fun V δ _ x => ?_
    · refine ((UF.of (ψ i)).rename (Fin.snoc (fun j => Fin.castAdd n j↟) (Fin.natAdd (m+1) i) : Fin (m+1) → Fin (m+1+n))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine (hS.rename (Fin.snoc (fun i => Fin.natAdd (m+1) i) (Fin.castAdd n (Fin.last m)) : Fin (n+1) → Fin (m+1+n))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · simp only [Fin.append_left, Fin.append_right]; rfl
  obtain ⟨χ, hχ⟩ := U
  refine ⟨⟨y.1, y.2, χ, fun z => (hχ V δ L _).symm.trans ?_⟩, h1⟩
  simp only [Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨w, h3, h4⟩
    have : w = fun i => ⟨(v i).1, (v i).2.1⟩ := funext fun i => (hψ i _).mp (h3 i)
    rw [this] at h4; exact (h2 z).mp h4
  · rintro rfl
    exact ⟨_, fun i => (hψ i _).mpr rfl, (h2 _).mpr rfl⟩

end Hull

/-- **Each element of L_d[W] is definable from q.** -/
def Ptw (W : Set ZFSet.{u}) (d : Ordinal.{u}) {m : ℕ} (q : Fin m → Lev W d) : Prop := ∀ x, DfE q x

/-- **A level with names.** V is normal on κ at the ample δ, and p is a finite tuple in L_δ[V]. -/
theorem exists_ptw {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Ample δ) (κδ : κ < δ) (H : NormalAt V κ δ) {m : ℕ} (p : Fin m → Lev V δ) :
    ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}) (J : Lev W d → Lev V δ) (q : Fin m → Lev W d), EMap W d V δ J ∧ κ' ≤ κ ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧ (Lev W d).Countable ∧ NormalAt W κ' d ∧ W ⊆ Lev W d ∧
      (∃ k : κ' < d, (J ⟨κ'.toZFSet, (ord_mem _ _).mpr k⟩).1 = κ.toZFSet) ∧ (∀ i, J (q i) = p i) ∧ Ptw W d q ∧ ∀ y : Lev V δ, y ∈ range J ↔ y.1 ∈ dfS p := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  obtain ⟨W, κ', d, J, h, h1, h2, h3, h4, h5, ⟨h6, h7⟩, h8⟩ := level_of_elm H.sub hδ κδ (dfS_elm p hδ κδ H) (dfS_kap p hδ κδ H)
  choose q hq using fun i => (h8 (p i)).mpr (dfS_self p i)
  refine ⟨W, κ', d, J, q, h, h1, h2, h3, h.countable (dfS_countable p) fun x => (h8 _).mp ⟨x, rfl⟩, h.normal h3 L h4 h6 h7 H, h5, ⟨h6, h7⟩, hq, fun x => ?_, h8⟩
  obtain ⟨hy, φ, hφ⟩ := (h8 (J x)).mp ⟨x, rfl⟩
  refine ⟨φ, fun z => (h _ φ _).trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_))) ((hφ (J z)).trans h.inj.eq_iff))⟩
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hq]

end LogicUnity.CrossRepo.MainCoitPart
