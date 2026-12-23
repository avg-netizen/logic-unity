import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeCollapse

/-!
# The embedding into the iterate, and ordinals that it does not move

jp : δ → the iterate along θ, the map of the ordinals given by the constants. `jp_into`: it preserves bounded formulas.

`jp_fix`: **λ < δ is not moved if jp maps λ into λ and each family of at most κ ordinals below λ is bounded below λ** (cofinality of λ above κ).

`jp_small`: δ₀ is a regular cardinal, θ < δ₀ ≤ δ and μ^κ < δ₀ for all cardinals μ < δ₀. **Then jp maps δ₀ into δ₀.** (Counting of names.)

`common_fixed`: for two structures under these conditions δ₀ many ordinals below δ₀ are not moved by both maps.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### The embedding -/

section Emb
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})} (hδ : LimC (typeLT A)) (m : IsMeasure c U)
variable {θ : Cardinal.{u}} [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))]

variable (θ) in
/-- The map of the ordinals into the iterate along θ. -/
noncomputable def jp (a : A) : Ordinal.{u} := place (jc hδ m (Stage θ) a)

theorem jp_mono : StrictMono (jp hδ m θ) := fun _ _ h => place_lt.mpr (jc_lt hδ m _ h)

/-- Bounded formulas go over to the iterate. -/
theorem jc_sat {I : Type u} [LinearOrder I] {n : ℕ} {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) (v : Fin n → A) :
    Sat (hC (lift c U)) (hP (lift c U)) φ v ↔ Sat (innerShort hδ m).C' (innerShort hδ m).P' φ fun k => jc hδ m I (v k) := by
  let L := innerShort hδ m
  rw [L.los h]
  have e : L.P = hP (lift c U) := funext fun a => propext (m.large hδ a)
  have k : (inner hδ m).ae {s : I → Iio c | ∀ k, L.nm (jc hδ m I (v k)) s = v k} := by
    have (n : ℕ) (v : Fin n → A) : (inner hδ m).ae {s : I → Iio c | ∀ k, L.nm (jc hδ m I (v k)) s = v k} := by
      induction n with
      | zero => exact ae_of_forall _ fun s k => k.elim0
      | succ n ih => exact AE.mono (AE.inter (jc_nm hδ m I (v 0)) (ih fun k => v k.succ)) fun s hs => Fin.cases hs.1 hs.2
    exact this n v
  have hs (s : I → Iio c) (hs : ∀ k, L.nm (jc hδ m I (v k)) s = v k) : L.Holds φ (fun k => L.nm (jc hδ m I (v k)) s) ↔ Sat (hC (lift c U)) (hP (lift c U)) φ v := by
    rw [funext hs]
    change Sat L.C L.P φ v ↔ _
    rw [e]; exact Iff.rfl
  constructor
  · exact fun a => AE.mono k fun s h => (hs s h).mpr a
  · intro a
    obtain ⟨s, h1, h2⟩ := (inner hδ m).ae_ne (AE.inter a k)
    exact (hs s h2).mp h1

theorem jp_into (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner hδ m).size < θ) : Into (lift c U) (clubs θ) (jp hδ m θ) where
  mono := jp_mono hδ m
  sat hφ v := (jc_sat hδ m hφ v).trans (bdd_initial (C' := fun x y => x ∈ T (clubs θ) y) (P' := fun x => T (clubs θ) x ∈ clubs θ) place_mono place_init
    (fun p q => MainCoitPart.iter_mem hδ m r h small p q) (fun q => MainCoitPart.iter_big hδ m r h small q) hφ _)

/-- κ goes to θ. -/
theorem jp_kappa (h : ℵ₀ < θ) (small : (inner hδ m).size < θ) : jp hδ m θ c = θ.ord := MainCoitPart.jc_kappa hδ m h small

theorem le_jp {j : A → Ordinal.{u}} (hj : StrictMono j) (a : A) : place a ≤ j a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  by_contra l
  obtain ⟨b, hb⟩ := place_onto ((not_le.mp l).trans (typein_lt_type _ a))
  have ba : b < a := place_lt.mp (hb.trans_lt (not_le.mp l))
  exact absurd ((ih b ba).trans_lt (hj ba)) (by rw [hb]; exact lt_irrefl _)

/-- **Ordinals that are not moved.** -/
theorem jp_fix (inf : ℵ₀ ≤ #(Iio c)) (l : A) (cl : ∀ a < l, jp hδ m θ a < place l) (cf : ∀ (X : Type u), #X ≤ #(Iio c) → ∀ f : X → A, (∀ x, f x < l) → ∃ b < l, ∀ x, f x ≤ b) :
    jp hδ m θ l = place l := by
  let L := innerShort hδ m
  refine le_antisymm (not_lt.mp fun k => ?_) (le_jp (jp_mono hδ m) l)
  obtain ⟨q, hq⟩ := place_onto (k.trans (typein_lt_type _ _))
  have ql : q < jc hδ m (Stage θ) l := place_lt.mp (hq.trans_lt k)
  obtain ⟨n, f, i, -, e⟩ := L.nm_mem q
  obtain ⟨b, bl, hb⟩ := cf {t : Fin n → Iio c // f t < l} ((mk_subtype_le _).trans ((Measured.tuples_small _ n).trans (max_le inf le_rfl))) (fun t => f t.1) fun t => t.2
  have : ¬ jc hδ m (Stage θ) b < q := fun no => by
    obtain ⟨s, ⟨h1, h2⟩, h3, h4⟩ := (inner hδ m).ae_ne (AE.inter (AE.inter ((L.lt_iff _ _).mp no) (jc_nm hδ m _ b)) (AE.inter ((L.lt_iff _ _).mp ql) (jc_nm hδ m _ l)))
    have h1 : L.nm (jc hδ m _ b) s < L.nm q s := h1
    have h3 : L.nm q s < L.nm (jc hδ m _ l) s := h3
    rw [show L.nm (jc hδ m _ b) s = b from h2, e] at h1
    rw [show L.nm (jc hδ m _ l) s = l from h4, e] at h3
    exact absurd (hb ⟨s ∘ i, h3⟩) (not_le.mpr h1)
  have := (place_mono.monotone (not_lt.mp this)).trans_lt (cl b bl)
  rw [hq] at this; exact lt_irrefl _ this

/-- The number of elements below the image of a. -/
theorem jc_count (inf : ℵ₀ ≤ #(Iio c)) (h : ℵ₀ ≤ θ) (a : A) : #{q : (innerShort hδ m).Iter (Stage θ) // q < jc hδ m (Stage θ) a} ≤ ℵ₀ * (#(Iic a) ^ #(Iio c) * θ) := by
  classical
  let L := innerShort hδ m
  choose n f i hf e using fun q : L.Iter (Stage θ) => L.nm_mem q
  let F : {q : L.Iter (Stage θ) // q < jc hδ m (Stage θ) a} → Σ n : ℕ, ((Fin n → Iio c) → Iic a) × (Fin n → Stage θ) :=
    fun q => ⟨n q.1, fun t => ⟨min (f q.1 t) a, min_le_right _ _⟩, i q.1⟩
  have val (q) (s : Stage θ → Iio c) : L.nm q s = f q (s ∘ i q) := congrFun (e q) s
  let ev : (Σ n : ℕ, ((Fin n → Iio c) → Iic a) × (Fin n → Stage θ)) → (Stage θ → Iio c) → A := fun x s => (x.2.1 (s ∘ x.2.2)).1
  have inj : Function.Injective F := by
    intro q q' k
    refine Subtype.ext ?_
    rw [← L.el_nm q.1, ← L.el_nm q'.1]
    refine L.el_eq.mpr (AE.mono (AE.inter (jc_nm hδ m _ a) (AE.inter ((L.lt_iff _ _).mp q.2) ((L.lt_iff _ _).mp q'.2))) fun s ⟨h0, h1, h2⟩ => ?_)
    have h0 : L.nm (jc hδ m _ a) s = a := h0
    have h1 : L.nm q.1 s < L.nm (jc hδ m _ a) s := h1
    have h2 : L.nm q'.1 s < L.nm (jc hδ m _ a) s := h2
    have k := congrFun (congrArg ev k) s
    have k : min (f q.1 (s ∘ i q.1)) a = min (f q'.1 (s ∘ i q'.1)) a := k
    rw [h0, val] at h1 h2
    rw [min_eq_left h1.le, min_eq_left h2.le] at k
    change L.nm q.1 s = L.nm q'.1 s
    rw [val, val, k]
  refine (mk_le_of_injective inj).trans ?_
  have cell (n : ℕ) : #(((Fin n → Iio c) → Iic a) × (Fin n → Stage θ)) ≤ #(Iic a) ^ #(Iio c) * θ := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine mul_le_mul' ?_ ((Measured.tuples_small _ n).trans (max_le h (by simp)))
    rw [← power_def]
    exact power_le_power_left (mk_ne_zero_iff.mpr ⟨⟨a, le_rfl⟩⟩) ((Measured.tuples_small _ n).trans (max_le inf le_rfl))
  rw [mk_sigma]
  refine (sum_le_sum _ _ cell).trans ?_
  rw [sum_const]; simp

/-- **The image of a ordinal below δ₀ is below δ₀.** -/
theorem jp_small (inf : ℵ₀ ≤ #(Iio c)) (h : ℵ₀ ≤ θ) {δ₀ : Cardinal.{u}} (hθ : θ < δ₀) (pw : ∀ μ < δ₀, μ ^ #(Iio c) < δ₀) (a : A) (ha : place a < δ₀.ord) :
    jp hδ m θ a < δ₀.ord := by
  have i0 : ℵ₀ < δ₀ := h.trans_lt hθ
  have e : #{q : (innerShort hδ m).Iter (Stage θ) // q < jc hδ m (Stage θ) a} = (jp hδ m θ a).card := by
    rw [jp, place, card_typein]
  rw [lt_ord, ← e]
  refine (jc_count hδ m inf h a).trans_lt (mul_lt_of_lt i0.le i0 (mul_lt_of_lt i0.le (pw _ ?_) hθ))
  have e' : #(Iio a) = (place a).card := by rw [place, card_typein]; rfl
  have : #(Iic a) ≤ #(Iio a) + 1 := by rw [← Iio_insert]; exact mk_insert_le
  exact this.trans_lt (add_lt_of_lt i0.le (by rw [e']; exact lt_ord.mp ha) (one_lt_aleph0.trans i0))

end Emb

/-! ### Common fixed ordinals -/

section Common

/-- A small family in a regular cardinal is bounded. -/
theorem fam_bound {θ : Cardinal.{u}} (r : θ.IsRegular) {X : Type u} (hX : #X < θ) (f : X → Ordinal.{u}) (hf : ∀ x, f x < θ.ord) : ∃ o < θ.ord, ∀ x, f x < o := by
  refine ⟨⨆ x, Order.succ (f x), Ordinal.iSup_lt_of_lt_cof (by rwa [r.cof_ord]) fun x => (isSuccLimit_ord r.aleph0_le).succ_lt (hf x), fun x => ?_⟩
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun x => Order.succ (f x)) x)

/-- **Closing off κ⁺ times.** -/
theorem long_close {κ δ₀ : Cardinal.{u}} (inf : ℵ₀ ≤ κ) (r : δ₀.IsRegular) (hκ : Order.succ κ < δ₀) (g : Ordinal.{u} → Ordinal.{u}) (gm : ∀ x y, x ≤ y → y < δ₀.ord → g x ≤ g y)
    (hg : ∀ o < δ₀.ord, o < g o ∧ g o < δ₀.ord) {o : Ordinal.{u}} (ho : o < δ₀.ord) : ∃ l < δ₀.ord, o < l ∧ (∀ x < l, g x < l) ∧
      ∀ (X : Type u), #X ≤ κ → ∀ f : X → Ordinal.{u}, (∀ x, f x < l) → ∃ b < l, ∀ x, f x ≤ b := by
  have rk : (Order.succ κ).IsRegular := isRegular_succ inf
  let W := Stage (Order.succ κ)
  let s : W → Ordinal.{u} := (wellFounded_lt (α := W)).fix fun i s => g (max o (⨆ k : Iio i, s k.1 k.2))
  have es (i : W) : s i = g (max o (⨆ k : Iio i, s k.1)) := (wellFounded_lt (α := W)).fix_eq _ i
  have cW (i : W) : #(Iio i) < δ₀ := (mk_set_le _).trans_lt (by rw [show #W = Order.succ κ from by simp [W] ]; exact hκ)
  have lt (i : W) : s i < δ₀.ord ∧ (⨆ k : Iio i, s k.1) < δ₀.ord := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : (⨆ k : Iio i, s k.1) < δ₀.ord := Ordinal.iSup_lt_of_lt_cof (by rw [r.cof_ord]; exact cW i) fun k => (ih k.1 k.2).1
    exact ⟨by rw [es]; exact (hg _ (max_lt ho a)).2, a⟩
  have stp {k i : W} (h : k < i) : g (s k) ≤ s i := by
    rw [es i]
    exact gm _ _ ((Ordinal.le_iSup (fun k : Iio i => s k.1) ⟨k, h⟩).trans (le_max_right _ _)) (max_lt ho (lt i).2)
  have mono {k i : W} (h : k < i) : s k < s i := (hg _ (lt k).1).1.trans_le (stp h)
  have up (i : W) : ∃ i', i < i' := by
    obtain ⟨o', h1, h2⟩ := fam_bound rk (X := PUnit) (by simpa using one_lt_aleph0.trans_le rk.aleph0_le) (fun _ => place i) (fun _ => pl_lt i)
    obtain ⟨i', rfl⟩ := pl_onto h1
    exact ⟨i', place_lt.mp (h2 ⟨⟩)⟩
  have le (i : W) : s i ≤ ⨆ i, s i := Ordinal.le_iSup s i
  have st (i : W) : s i < ⨆ i, s i := by obtain ⟨i', h⟩ := up i; exact (mono h).trans_le (le i')
  obtain ⟨i₀, -⟩ := pl_onto (θ := Order.succ κ) (o := 0) (ord_pos.mpr (aleph0_pos.trans_le rk.aleph0_le))
  refine ⟨⨆ i, s i, Ordinal.iSup_lt_of_lt_cof (by rw [r.cof_ord]; simpa [W] using hκ) fun i => (lt i).1, ?_, fun x hx => ?_, fun X hX f hf => ?_⟩
  · refine lt_of_le_of_lt ?_ (st i₀)
    rw [es]; exact (le_max_left _ _).trans (hg _ (max_lt ho (lt i₀).2)).1.le
  · obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨i', h⟩ := up i
    exact ((gm _ _ hi.le (lt i).1).trans (stp h)).trans_lt (st i')
  · choose i hi using fun x => Ordinal.lt_iSup_iff.mp (hf x)
    obtain ⟨o', h1, h2⟩ := fam_bound rk (hX.trans_lt (Order.lt_succ κ)) (fun x => place (i x)) fun x => pl_lt _
    obtain ⟨i', rfl⟩ := pl_onto h1
    exact ⟨s i', st i', fun x => ((hi x).trans (mono (place_lt.mp (h2 x)))).le⟩

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {B : Type u} [LinearOrder B] [WellFoundedLT B]

/-- **δ₀ common fixed ordinals.** -/
theorem common_fixed {κ δ₀ : Cardinal.{u}} (inf : ℵ₀ ≤ κ) (r : δ₀.IsRegular) (hκ : Order.succ κ < δ₀) (hA : δ₀.ord ≤ typeLT A) (hB : δ₀.ord ≤ typeLT B)
    {j : A → Ordinal.{u}} {j' : B → Ordinal.{u}} (hj : StrictMono j) (hj' : StrictMono j') (sj : ∀ a, place a < δ₀.ord → j a < δ₀.ord)
    (sj' : ∀ a, place a < δ₀.ord → j' a < δ₀.ord)
    (fj : ∀ l, (∀ a < l, j a < place l) → (∀ (X : Type u), #X ≤ κ → ∀ f : X → A, (∀ x, f x < l) → ∃ b < l, ∀ x, f x ≤ b) → j l = place l)
    (fj' : ∀ l, (∀ a < l, j' a < place l) → (∀ (X : Type u), #X ≤ κ → ∀ f : X → B, (∀ x, f x < l) → ∃ b < l, ∀ x, f x ≤ b) → j' l = place l) :
    δ₀ ≤ #(cmn j j') := by
  have oA {o : Ordinal.{u}} (h : o < δ₀.ord) : ∃ a : A, place a = o := place_onto (h.trans_le hA)
  have oB {o : Ordinal.{u}} (h : o < δ₀.ord) : ∃ a : B, place a = o := place_onto (h.trans_le hB)
  have pos : 0 < δ₀.ord := ord_pos.mpr (aleph0_pos.trans_le r.aleph0_le)
  have : Nonempty A := ⟨(oA pos).choose⟩
  have : Nonempty B := ⟨(oB pos).choose⟩
  choose! J hJ using fun (o : Ordinal.{u}) (h : o < δ₀.ord) => oA h
  choose! J' hJ' using fun (o : Ordinal.{u}) (h : o < δ₀.ord) => oB h
  have ls := isSuccLimit_ord r.aleph0_le
  by_contra no
  have no := not_le.mp no
  obtain ⟨o, ho, ko⟩ := fam_bound r (X := {z : cmn j j' // place z.1 < δ₀.ord}) ((mk_subtype_le _).trans_lt no) (fun z => place z.1.1) fun z => z.2
  -- both maps in one function
  obtain ⟨l, hl, ol, cl, cf⟩ := long_close inf r hκ (fun o => Order.succ (max (j (J o)) (j' (J' o)))) (fun x y h hy => by
      have hx := h.trans_lt hy
      refine Order.succ_le_succ (max_le_max (hj.monotone (not_lt.mp fun k => ?_)) (hj'.monotone (not_lt.mp fun k => ?_)))
      · have := place_lt.mpr k; rw [hJ x hx, hJ y hy] at this; exact absurd h (not_le.mpr this)
      · have := place_lt.mpr k; rw [hJ' x hx, hJ' y hy] at this; exact absurd h (not_le.mpr this))
    (fun o ho => ⟨Order.lt_succ_of_le (((hJ o ho).symm.trans_le (le_jp hj _)).trans (le_max_left _ _)),
      ls.succ_lt (max_lt (sj _ (by rw [hJ o ho]; exact ho)) (sj' _ (by rw [hJ' o ho]; exact ho)))⟩) ho
  have e1 : j (J l) = place (J l) := by
    refine fj _ (fun a ha => ?_) fun X hX f hf => ?_
    · have k := place_lt.mpr ha
      rw [hJ l hl] at k ⊢
      have := cl _ k
      rw [show J (place a) = a from place_inj (hJ _ (k.trans hl))] at this
      exact ((le_max_left _ _).trans (Order.le_succ _)).trans_lt this
    · obtain ⟨b, hb, kb⟩ := cf X hX (fun x => place (f x)) fun x => (place_lt.mpr (hf x)).trans_eq (hJ l hl)
      refine ⟨J b, place_lt.mp (by rw [hJ l hl, hJ b (hb.trans hl)]; exact hb), fun x => not_lt.mp fun k => ?_⟩
      have := place_lt.mpr k; rw [hJ b (hb.trans hl)] at this; exact absurd (kb x) (not_le.mpr this)
  have e2 : j' (J' l) = place (J' l) := by
    refine fj' _ (fun a ha => ?_) fun X hX f hf => ?_
    · have k := place_lt.mpr ha
      rw [hJ' l hl] at k ⊢
      have := cl _ k
      rw [show J' (place a) = a from place_inj (hJ' _ (k.trans hl))] at this
      exact ((le_max_right _ _).trans (Order.le_succ _)).trans_lt this
    · obtain ⟨b, hb, kb⟩ := cf X hX (fun x => place (f x)) fun x => (place_lt.mpr (hf x)).trans_eq (hJ' l hl)
      refine ⟨J' b, place_lt.mp (by rw [hJ' l hl, hJ' b (hb.trans hl)]; exact hb), fun x => not_lt.mp fun k => ?_⟩
      have := place_lt.mpr k; rw [hJ' b (hb.trans hl)] at this; exact absurd (kb x) (not_le.mpr this)
  have := ko ⟨⟨J l, J' l, by rw [e1, e2, hJ l hl, hJ' l hl]⟩, by rw [hJ l hl]; exact hl⟩
  change place (J l) < o at this
  rw [hJ l hl] at this
  exact lt_asymm this ol

end Common
end Stg
end LogicUnity.CrossRepo.MainCoitPart
