import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisCtb

/-!
# Properties of levels that go up along elementary maps, and three lemmas on levels

`EMap.normal_up`, `EMap.long_up`: for an elementary J : L_d[W] → L_δ[V] with J κ' = κ the normality and the length condition go from W to V. `wf_up`: if each countable part of L_δ[V] is in the range of such a map from a level with well-founded iterates, then the iterates of L_δ[V] along well-orders are well-founded.
`lev_card`: |L_a[V]| ≤ max(ℵ₀, |a|). `level_of_rcg`: a transitive set in which each element lies in a level that is a part of it, is a level.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

/-! ### Cardinality -/

theorem def_card (V X : Set ZFSet.{u}) : #(Def V X) ≤ max ℵ₀ #X := by
  have cn : Countable (Σ n, F (n+1)) := by have := fun n => fm_countable (n+1); infer_instance
  choose m φ p hφ using fun y : Def V X => y.2
  let f : Def V X → List X × (Σ n, F (n+1)) := fun y => (List.ofFn (p y), ⟨m y, φ y⟩)
  have key : ∀ (m m' : ℕ) (q : Fin m → X) (q' : Fin m' → X) (φ : F (m+1)) (φ' : F (m'+1)) (y y' : ZFSet.{u}), (∀ z, z ∈ y ↔ ∃ h : z ∈ X, In' V X φ (Fin.snoc q ⟨z, h⟩)) →
      (∀ z, z ∈ y' ↔ ∃ h : z ∈ X, In' V X φ' (Fin.snoc q' ⟨z, h⟩)) → List.ofFn q = List.ofFn q' → (⟨m, φ⟩ : Σ n, F (n+1)) = ⟨m', φ'⟩ → y = y' := by
    intro m m' q q' φ φ' y y' h h' e1 e2
    cases e2
    have := List.ofFn_injective e1
    subst this
    exact ZFSet.ext fun z => (h z).trans (h' z).symm
  have inj : Function.Injective f := fun y y' e => Subtype.ext (key _ _ _ _ _ _ _ _ (hφ y) (hφ y') (congrArg Prod.fst e) (congrArg Prod.snd e))
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [Cardinal.mk_prod]
  refine (Cardinal.mul_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _))
  · rw [Cardinal.lift_id'.{0, u+1}]; exact Cardinal.mk_list_le_max _
  · refine le_trans ?_ (le_max_left _ _)
    rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0

theorem lev_card (V : Set ZFSet.{u}) (a : Ordinal.{u}) : #(Lev V a) ≤ max ℵ₀ (Cardinal.lift.{u+1} a.card) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  have e : Lev V a = ⋃ b : Iio a, Def V (Lev V b.1) := by
    ext y; rw [mem_lev, mem_iUnion]; exact ⟨fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩, fun ⟨b, h⟩ => ⟨b.1, b.2, h⟩⟩
  rw [e]
  refine (Cardinal.mk_iUnion_le _).trans ((Cardinal.mul_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _)))
  · rw [Cardinal.mk_Iio_ordinal]; exact le_max_right _ _
  · refine ciSup_le' fun b => (def_card _ _).trans (max_le (le_max_left _ _) ((ih b.1 b.2).trans (max_le_max le_rfl ?_)))
    exact Cardinal.lift_le.mpr (Ordinal.card_le_card (le_of_lt b.2))

/-! ### Recognition -/

/-- Bounded formulas are absolute for transitive sets. -/
theorem trans_sat (V : Set ZFSet.{u}) {X : Set ZFSet.{u}} (t : Trans' X) {n : ℕ} (φ : Fm n) (x : Fin n → X) : φ.Sat (strX V X) x ↔ φ.Sat (ZV V) fun i => (x i).1 := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | eq i j => exact Subtype.ext_iff
  | big i => exact Iff.rfl
  | imp φ ψ h h' => exact imp_congr (h x) (h' x)
  | all j φ h =>
    have sn (y : X) : (fun i => ((Fin.snoc x y : Fin _ → X) i).1) = Fin.snoc (fun i => (x i).1) y.1 := by
      funext k; refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    constructor
    · intro k y hy
      have := (h _).mp (k ⟨y, t _ (x j).2 _ hy⟩ hy)
      exact Eq.mp (congrArg (φ.Sat (ZV V)) (sn _)) this
    · intro k y hy
      exact (h _).mpr (Eq.mpr (congrArg (φ.Sat (ZV V)) (sn y)) (k y.1 hy))

/-- **A transitive set that consists of levels is a level.** -/
theorem level_of_rcg {W X : Set ZFSet.{u}} (t : Trans' X) {κ δ : Ordinal.{u}} (kX : κ.toZFSet ∈ X) (nX : δ.toZFSet ∉ X)
    (rcg : ∀ x ∈ X, ∃ D T : Ordinal.{u}, D < T ∧ T.toZFSet ∈ X ∧ x ∈ Lev W D ∧ ∀ z ∈ Lev W D, z ∈ X) : ∃ d, κ < d ∧ Order.IsSuccLimit d ∧ X = Lev W d := by
  let d := sInf {o : Ordinal.{u} | o.toZFSet ∉ X}
  have hd : d.toZFSet ∉ X := csInf_mem (s := {o : Ordinal.{u} | o.toZFSet ∉ X}) ⟨δ, nX⟩
  have iff (o : Ordinal.{u}) : o.toZFSet ∈ X ↔ o < d := by
    refine ⟨fun k => not_le.mp fun l => hd (l.eq_or_lt.elim (fun e => e ▸ k) fun l => t _ k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)), fun k => ?_⟩
    by_contra no; exact not_lt.mpr (csInf_le' (s := {o : Ordinal.{u} | o.toZFSet ∉ X}) no) k
  have κd : κ < d := (iff κ).mp kX
  have step {o : Ordinal.{u}} (ho : o < d) : ∃ D, o < D ∧ D < d ∧ ∀ z ∈ Lev W D, z ∈ X := by
    obtain ⟨D, T, l, hT, m, s⟩ := rcg _ ((iff o).mpr ho)
    exact ⟨D, (ord_mem _ _).mp m, l.trans ((iff T).mp hT), s⟩
  have Ld : Order.IsSuccLimit d := ⟨not_isMin_iff.mpr ⟨κ, κd⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => by
    obtain ⟨D, h1, h2, -⟩ := step ho; exact (Order.succ_le_of_lt h1).trans_lt h2⟩
  refine ⟨d, κd, Ld, Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨D, T, l, hT, m, -⟩ := rcg z hz
    exact lev_mono (l.trans ((iff T).mp hT)).le m
  · obtain ⟨b, hb, m⟩ := lev_lt Ld hz
    obtain ⟨D, h1, -, s⟩ := step hb
    exact s z (lev_mono h1.le m)

/-! ### Upwards -/

section Map
variable {W V : Set ZFSet.{u}} {κ κ' d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ)
  (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hW : ∀ x ∈ W, x ⊆ κ'.toZFSet) (kd : κ' < d) (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet)
include h hd hδ hk

theorem EMap.normal_up (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (H : NormalAt W κ' d) : NormalAt V κ δ := by
  have κδ : κ < δ := (ord_mem _ _).mp (hk ▸ (J _).2)
  let v : Fin 1 → Lev W d := ![⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩]
  have hv : (J (v 0)).1 = κ.toZFSet := hk
  exact (normal_iff hδ κδ hV (0 : Fin 1) (fun i => J (v i)) hv).mp ((h 1 _ _).mp ((normal_iff hd kd H.sub (0 : Fin 1) v rfl).mpr H))

theorem EMap.long_up (hW : ∀ x ∈ W, x ⊆ κ'.toZFSet) (l : LongC κ' d) : LongC κ δ := by
  have U : UF.{u} 1 fun V δ v => ∀ x : Lev V δ, x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1 := by
    refine UF.all (Q := fun V δ v (x : Lev V δ) => x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1) ((uf_ord (Fin.last 1)).imp ?_)
    exact UF.ex (Q := fun V δ v (e : Lev V δ) => FxX (Lev V δ) (v 0).1 e.1 ∧ (v (Fin.last 1)).1 ∈ e.1) ((uf_fix (0 : Fin 3) (Fin.last 2)).and (UF.mem (1 : Fin 3) (Fin.last 2)))
  have k := (h.uf hd hδ U ![⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩]).mp (by
    rintro ⟨x, hx⟩ ox
    obtain ⟨o, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ox
    obtain ⟨e, he, h1, h2⟩ := l o ((ord_mem _ _).mp hx)
    exact ⟨⟨e.toZFSet, (ord_mem _ _).mpr h2⟩, fxX_lev hW hd he h2, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1⟩)
  intro x hx
  obtain ⟨⟨e, me⟩, h1, h2⟩ := k ⟨x.toZFSet, (ord_mem _ _).mpr hx⟩ (ZFSet.isOrdinal_toZFSet x)
  change FxX _ (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 _ at h1
  rw [hk] at h1
  obtain ⟨o, rfl, ho⟩ := FxX.fixC (lev_transitive (V := V) δ) me h1
  exact ⟨o, ho, Ordinal.toZFSet_mem_toZFSet_iff.mp h2, (ord_mem _ _).mp me⟩

end Map

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **Well-foundedness from countable parts.** -/
theorem wf_up (cov : ∀ y : ℕ → Lev V (typeLT A), ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}) (J : Lev W d → Lev V (typeLT A)), EMap W d V (typeLT A) J ∧ Ample d ∧ NormalAt W κ' d ∧ WfAll W κ' d ∧
      (∃ k : κ' < d, (J ⟨κ'.toZFSet, (ord_mem _ _).mpr k⟩).1 = (place c).toZFSet) ∧ ∀ n, ∃ z, J z = y n) (I : Type u) [LinearOrder I] [WellFoundedLT I] : WellFounded (SIter.mem hE H I) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨p, hp⟩ => ?_⟩
  choose G hG using fun n => exists_cl hE H (p n)
  have dat (m) : ∃ (n : ℕ) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → I) (y : ZFSet.{u}) (hy : y ∈ Lev V (typeLT A)), IsCode (⟨y, hy⟩ : Lev V (typeLT A)) f ∧ (G m).1 = fun s => f (s ∘ a) := by
    obtain ⟨n, f, a, ⟨y, hy, k⟩, e⟩ := (G m).2
    exact ⟨n, f, a, y, hy, k, e⟩
  choose n f a y hy k e using dat
  obtain ⟨W, κ', d, J, h, ad, nw, wf, ⟨kd, hk⟩, hz⟩ := cov fun m => ⟨y m, hy m⟩
  obtain ⟨A', _, _, c', rfl, rfl⟩ := Dis.exists_type kd
  choose z hz using hz
  have hk' : J (zk W c') = zk V c := Subtype.ext hk
  have L' := (ad.closed (pos_type c')).limit
  have L := (hE.closed (pos_type c)).limit
  -- the functions of the small level
  have co (m) : ∃ g : (Fin (n m) → Iio c') → ZFSet.{u}, IsCode (z m) g := by
    refine (code_iff ad (z m)).mp ((h.uf L' L (uf_fnQ (n m)) ![z m, zk W c']).mpr ?_)
    have e : (fun i => J (![z m, zk W c'] i)) = ![J (z m), zk V c] := funext (Fin.forall_fin_two.mpr ⟨rfl, hk'⟩)
    rw [e, hz]
    exact (code_iff hE _).mpr ⟨f m, k m⟩
  choose g hg using co
  let q (m : ℕ) : SIter ad nw I := SIter.cl ad nw ⟨fun s => g m (s ∘ a m), n m, g m, a m, (hg m).sfun, rfl⟩
  have key (m : ℕ) : SIter.mem ad nw I (q (m+1)) (q m) := by
    let σ : Fin 2 → ℕ := ![m+1, m]
    have hT : Bd.{u+1} 2 fun S x => S.E (x 0) (x 1) := Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩
    obtain ⟨N, b, ρ, hb, eb⟩ := increasing_common fun i : Fin 2 => a (σ i)
    have big : Lg hE H I {s | (fun (S : Str.{u+1}) (x : Fin 2 → S.M) => S.E (x 0) (x 1)) (ZV V) fun i => f (σ i) (s ∘ b ∘ ρ i)} := by
      have h0 := hp m
      rw [← hG, ← hG] at h0
      have h0 : Lg hE H I {s | (G (m+1)).1 s ∈ (G m).1 s} := h0
      refine Eq.mp (congrArg _ (Set.ext fun s => ?_)) h0
      have e1 : (G (m+1)).1 s = f (σ 0) (s ∘ b ∘ ρ 0) := (congrFun (e (m+1)) s).trans (congrArg (fun t => f (m+1) (s ∘ t)) (eb 0))
      have e2 : (G m).1 s = f (σ 1) (s ∘ b ∘ ρ 1) := (congrFun (e m) s).trans (congrArg (fun t => f m (s ∘ t)) (eb 1))
      change (G (m+1)).1 s ∈ (G m).1 s ↔ f (σ 0) (s ∘ b ∘ ρ 0) ∈ f (σ 1) (s ∘ b ∘ ρ 1)
      rw [e1, e2]
    have h1 := (lg_iff hE H ρ hT (y := fun i => J (z (σ i))) (f := fun i => f (σ i)) (fun i => by rw [hz]; exact k (σ i)) hb).mp big
    have h2 := (h.uf L' L (UF.qan (uf_valQ ρ hT)) fun i => z (σ i)).mpr h1
    have h3 := (lg_iff ad nw ρ hT (y := fun i => z (σ i)) (f := fun i => g (σ i)) (fun i => hg (σ i)) hb).mpr h2
    change Lg ad nw I {s | g (m+1) (s ∘ a (m+1)) ∈ g m (s ∘ a m)}
    refine Eq.mp (congrArg _ (Set.ext fun s => ?_)) h3
    have e1 : g (m+1) (s ∘ a (m+1)) = g (σ 0) (s ∘ b ∘ ρ 0) := congrArg (fun t => g (m+1) (s ∘ t)) (eb 0)
    have e2 : g m (s ∘ a m) = g (σ 1) (s ∘ b ∘ ρ 1) := congrArg (fun t => g m (s ∘ t)) (eb 1)
    change g (σ 0) (s ∘ b ∘ ρ 0) ∈ g (σ 1) (s ∘ b ∘ ρ 1) ↔ g (m+1) (s ∘ a (m+1)) ∈ g m (s ∘ a m)
    rw [e1, e2]
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wf A' c' ad nw rfl rfl I)).false ⟨q, key⟩

end Two

end Mix
end LogicUnity.CrossRepo.MainCoitPart
