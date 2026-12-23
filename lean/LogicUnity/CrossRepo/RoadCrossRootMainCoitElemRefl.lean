import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakSize
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeNormal

/-!
# Reflection gives Łoś's theorem for all formulas

`Agree V b δ φ`: L_b[V] and L_δ[V] agree on φ for all parameters from L_b[V]. `Refl V δ`: for any two formulas there are such b < δ above each
ordinal below δ. `Refl.unif`: **if L_δ[V] reflects, then Łoś's theorem holds for all formulas**, along every linear order.

`refl_regular`: **L_θ[V] reflects for each regular uncountable θ and every V.** So all maps between the iterates and between the well-founded stages are
elementary if δ is a regular cardinal above κ (`regular_map`, `regular_pi`). `measure_pi`: the case of a normal measure on all subsets of κ, where all
stages along well-orders are well-founded.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- **Truth in a set is given by a bounded formula with this set as a parameter.** -/
theorem exists_rel : ∀ (n : ℕ) (φ : F n) (m : ℕ) (ρ : Fin n → Fin m) (j : Fin m), ∃ ψ : Fm m, ∀ (V X : Set ZFSet.{u}) (x : Fin m → ZFSet.{u}) (v : Fin n → X),
    (∀ z, z ∈ x j ↔ z ∈ X) → (∀ i, x (ρ i) = (v i).1) → (ψ.Sat (ZV V) x ↔ In' V X φ v) := by
  refine Rel.formula_ind (fun n m ρ j => ⟨.bot, fun V X x v h k => Iff.rfl⟩) (fun n i i' m ρ j => ⟨.eq (ρ i) (ρ i'), fun V X x v h k => ?_⟩)
    (fun n i i' m ρ j => ⟨.mem (ρ i) (ρ i'), fun V X x v h k => ?_⟩) (fun n i m ρ j => ⟨.big (ρ i), fun V X x v h k => ?_⟩)
    (fun n φ ψ a b m ρ j => ?_) fun n φ a m ρ j => ?_
  · change x (ρ i) = x (ρ i') ↔ v i = v i'
    rw [k, k]; exact Subtype.ext_iff.symm
  · change x (ρ i) ∈ x (ρ i') ↔ (v i).1 ∈ (v i').1
    rw [k, k]
  · change x (ρ i) ∈ V ↔ (v i).1 ∈ V
    rw [k]
  · obtain ⟨α, hα⟩ := a m ρ j
    obtain ⟨β, hβ⟩ := b m ρ j
    exact ⟨.imp α β, fun V X x v h k => imp_congr (hα V X x v h k) (hβ V X x v h k)⟩
  · obtain ⟨α, hα⟩ := a (m+1) (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1)) j.castSucc
    refine ⟨.all j α, fun V X x v h k => ?_⟩
    refine Iff.trans ?_ (tr_all _ _ _ _).symm
    have key (y : X) : α.Sat (ZV V) (Fin.snoc x y.1 : Fin (m+1) → ZFSet.{u}) ↔ In' V X φ (Fin.snoc v y) := by
      refine hα V X _ _ (fun z => by simp only [Fin.snoc_castSucc]; exact h z) fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]; exact k i
    exact ⟨fun q y => (key y).mp (q y.1 ((h _).mpr y.2)), fun q y hy => (key ⟨y, (h _).mp hy⟩).mpr (q ⟨y, (h _).mp hy⟩)⟩

/-- A level as an element of the next level. -/
theorem lev_set (V : Set ZFSet.{u}) (b : Ordinal.{u}) : ∃ B ∈ Lev V (Order.succ b), ∀ z, z ∈ B ↔ z ∈ Lev V b := by
  obtain ⟨B, hB, k⟩ := Dl.cut (V := V) (a := b) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  exact ⟨B, hB, fun z => (k z).trans (and_iff_left trivial)⟩

theorem lev_lt {V : Set ZFSet.{u}} {a : Ordinal.{u}} (h : Order.IsSuccLimit a) {y : ZFSet.{u}} (hy : y ∈ Lev V a) : ∃ b < a, y ∈ Lev V b := by
  rw [lev_limit h] at hy
  simpa only [mem_iUnion, mem_Iio, exists_prop] using hy

/-- L_b[V] and L_δ[V] agree on φ. -/
def Agree (V : Set ZFSet.{u}) (b δ : Ordinal.{u}) {n : ℕ} (φ : F n) : Prop :=
  ∀ (v : Fin n → ZFSet.{u}) (h : ∀ i, v i ∈ Lev V b) (h' : ∀ i, v i ∈ Lev V δ),
    In' V (Lev V b) φ (fun i => ⟨v i, h i⟩) ↔ In' V (Lev V δ) φ fun i => ⟨v i, h' i⟩

/-- **Reflection** for two formulas at a time. -/
def Refl (V : Set ZFSet.{u}) (δ : Ordinal.{u}) : Prop :=
  ∀ (n : ℕ) (φ : F n) (m : ℕ) (ψ : F m), ∀ a < δ, ∃ b, a < b ∧ b < δ ∧ Agree V b δ φ ∧ Agree V b δ ψ

theorem snoc_val {X : Set ZFSet.{u}} {n : ℕ} (v : Fin n → ZFSet.{u}) (y : ZFSet.{u}) (h : ∀ i, v i ∈ X) (hy : y ∈ X)
    (h' : ∀ i, (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i ∈ X) :
    (Fin.snoc (fun i => (⟨v i, h i⟩ : X)) ⟨y, hy⟩ : Fin (n+1) → X) = fun i => ⟨(Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i, h' i⟩ := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i
  · exact Subtype.ext (by simp only [Fin.snoc_last])
  · exact Subtype.ext (by simp only [Fin.snoc_castSucc])

theorem snoc_in {X : Set ZFSet.{u}} {n : ℕ} {v : Fin n → ZFSet.{u}} {y : ZFSet.{u}} (h : ∀ i, v i ∈ X) (hy : y ∈ X) :
    ∀ i, (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i ∈ X :=
  Fin.lastCases (by simpa only [Fin.snoc_last] using hy) fun i => by simpa only [Fin.snoc_castSucc] using h i

section Unif
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **Reflection gives functions that choose witnesses**, for all s at once. -/
theorem Refl.skolem (R : Refl V (typeLT A)) {k n : ℕ} (φ : F (n+1)) {f : Fin n → (Fin k → Iio c) → ZFSet.{u}} (hf : ∀ i, SFun V (f i)) :
    ∃ g : (Fin k → Iio c) → ZFSet.{u}, ∃ hg : SFun V g, ∀ s, (∃ y, TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) y)) →
      TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) ⟨g s, hg.into s⟩) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  choose d hd using fun i => (hf i).bounded hV hE
  haveI : Nonempty A := ⟨c⟩
  obtain ⟨d₀, hd₀⟩ := Finite.exists_le d
  obtain ⟨b, b1, b2, r1, r2⟩ := R _ φ _ (ex' fun _ => φ) (place d₀) (typein_lt_type _ d₀)
  have fb (i s) : f i s ∈ Lev V b := lev_mono ((not_lt.mp fun k => not_lt.mpr (hd₀ i) (place_lt.mp k) : place (d i) ≤ place d₀).trans b1.le) (hd i s)
  obtain ⟨B, hB, kB⟩ := lev_set V b
  have LE := (hE.closed (pos_type c)).limit
  have hB : B ∈ Lev V (typeLT A) := lev_mono (LE.succ_lt b2).le hB
  obtain ⟨e, he⟩ := place_onto b2
  obtain ⟨ψ, hψ⟩ := exists_rel (n+1) φ (n+2) (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2)) (Fin.last n).castSucc
  obtain ⟨g, hg, kg⟩ := sfun_skolem hV hE m (F := (Fin.snoc f fun _ => B : Fin (n+1) → (Fin k → Iio c) → ZFSet.{u}))
    (Fin.lastCases (by rw [Fin.snoc_last]; exact sfun_const hV hE m hB) fun i => by rw [Fin.snoc_castSucc]; exact hf i) e
    (R := fun S x => S.E (x (Fin.last _)) (x (Fin.last n).castSucc) ∧ ψ.Sat S x)
    (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ⟨ψ, fun _ _ => Iff.rfl⟩)
  refine ⟨g, hg, fun s ⟨y, hy⟩ => ?_⟩
  let x (y : ZFSet.{u}) : Fin (n+2) → ZFSet.{u} := Fin.snoc (fun i => (Fin.snoc f fun _ => B : Fin (n+1) → (Fin k → Iio c) → ZFSet.{u}) i s) y
  have xl (y) : x y (Fin.last _) = y := Fin.snoc_last ..
  have xB (y) : x y (Fin.last n).castSucc = B := by simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
  have xf (y) (i : Fin n) : x y i.castSucc.castSucc = f i s := by simp only [x, Fin.snoc_castSucc]
  have key (y) (hy : y ∈ Lev V b) : ψ.Sat (ZV V) (x y) ↔ In' V (Lev V b) φ (Fin.snoc (fun i => ⟨f i s, fb i s⟩) ⟨y, hy⟩) := by
    refine hψ V (Lev V b) (x y) _ (fun z => by rw [xB]; exact kB z) fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, xl]
    · simp only [Fin.snoc_castSucc, xf]
  have up (y) (hy : y ∈ Lev V b) (hy' : y ∈ Lev V (typeLT A)) : In' V (Lev V b) φ (Fin.snoc (fun i => ⟨f i s, fb i s⟩) ⟨y, hy⟩) ↔
      TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) ⟨y, hy'⟩) := by
    rw [snoc_val (X := Lev V b) (fun i => f i s) y (fun i => fb i s) hy (snoc_in (fun i => fb i s) hy), TrM,
      snoc_val (X := Lev V (typeLT A)) (fun i => f i s) y (fun i => (hf i).into s) hy' (snoc_in (fun i => (hf i).into s) hy')]
    exact r1 _ _ _
  have h1 : In' V (Lev V b) (ex' fun _ => φ) fun i => ⟨f i s, fb i s⟩ :=
    (r2 (fun i => f i s) (fun i => fb i s) fun i => (hf i).into s).mpr ((tr_ex_all _ _ φ _).mpr ⟨y, hy⟩)
  obtain ⟨y', h2⟩ := (tr_ex_all _ _ φ _).mp h1
  obtain ⟨h3, h4⟩ := kg s ⟨y'.1, by rw [he]; exact y'.2, by
    refine ⟨?_, (key y'.1 y'.2).mpr h2⟩
    change x y'.1 (Fin.last _) ∈ x y'.1 (Fin.last n).castSucc
    rw [xl, xB]; exact (kB _).mpr y'.2⟩
  have h3 : x (g s) (Fin.last _) ∈ x (g s) (Fin.last n).castSucc := h3
  rw [xl, xB] at h3
  have h3 := (kB _).mp h3
  exact (up _ h3 _).mp ((key _ h3).mp h4)

/-- **If L_δ[V] reflects, then Łoś's theorem holds for all formulas along every linear order.** -/
theorem Refl.unif (R : Refl V (typeLT A)) (I : Type u) [LinearOrder I] : Unif hE H I := by
  intro n φ F h
  obtain ⟨k, a, f, hf, e⟩ := sname_common ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 (fun i => (F i).1) fun i => (F i).2
  obtain ⟨g, hg, kg⟩ := R.skolem hE H φ hf
  have eF (s : I → Iio c) (i) : vat (F i) s = ⟨f i (s ∘ a), (hf i).into _⟩ := Subtype.ext (congrFun (e i) s)
  refine ⟨⟨fun s => g (s ∘ a), k, g, a, hg, rfl⟩, AE.mono h fun s hs => ?_⟩
  have hs : ∃ y, TrM A V φ (Fin.snoc (fun i => vat (F i) s) y) := hs
  change TrM A V φ (Fin.snoc (fun i => vat (F i) s) ⟨g (s ∘ a), hg.into _⟩)
  simp only [eF] at hs ⊢
  exact kg _ hs

theorem Refl.los (R : Refl V (typeLT A)) (I : Type u) [LinearOrder I] : LosAll hE H I := (los_all_iff hE H).mpr (R.unif hE H I)

end Unif

/-! ### Regular cardinals -/

section Regular
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
include r h

/-- Tuples from a level below θ: ordinals below θ given for each tuple have a bound below θ. -/
theorem bound_tuples (V : Set ZFSet.{u}) (n : ℕ) {a : Ordinal.{u}} (ha : a < θ.ord) (w : (Fin n → ZFSet.{u}) → Ordinal.{u}) (hw : ∀ v, w v < θ.ord) :
    ∃ b < θ.ord, ∀ v, (∀ i, v i ∈ Lev V a) → w v ≤ b := by
  let Ω : Type u := (max a.card ℵ₀).out
  have cΩ : #Ω = max a.card ℵ₀ := mk_out _
  haveI : Infinite Ω := infinite_iff.mpr (by rw [cΩ]; exact le_max_right _ _)
  obtain ⟨g, hg⟩ := few_lev (Ω := Ω) V a (by rw [cΩ]; exact le_max_left _ _)
  have lt : #(Fin n → Ω) < θ := by
    refine lt_of_le_of_lt ?_ (show #Ω < θ by rw [cΩ]; exact max_lt (lt_ord.mp ha) h)
    have e : #(Fin n → Ω) = #Ω ^ n := by simp
    rw [e]; exact Cardinal.power_nat_le (aleph0_le_mk Ω)
  refine ⟨⨆ t : Fin n → Ω, w (g ∘ t), iSup_lt_of_lt_cof (by rwa [r.cof_ord]) fun t => hw _, fun v hv => ?_⟩
  choose t ht using fun i => hg (hv i)
  obtain rfl : g ∘ t = v := funext ht
  exact Ordinal.le_iSup (fun t : Fin n → Ω => w (g ∘ t)) t

/-- For each formula there is a function such that every limit ordinal closed under it agrees with θ. -/
theorem exists_closing (V : Set ZFSet.{u}) : ∀ (n : ℕ) (φ : F n), ∃ G : Ordinal.{u} → Ordinal.{u}, (∀ x < θ.ord, G x < θ.ord) ∧
    ∀ d < θ.ord, Order.IsSuccLimit d → (∀ x < d, ∃ c, x < c ∧ c < d ∧ G c < d) → Agree V d θ.ord φ := by
  have p : 0 < θ.ord := by rw [lt_ord, card_zero]; exact aleph0_pos.trans h
  refine Rel.formula_ind (fun n => ⟨fun _ => 0, fun _ _ => p, fun d _ _ _ v _ _ => Iff.rfl⟩)
    (fun n i j => ⟨fun _ => 0, fun _ _ => p, fun d _ _ _ v _ _ => ?_⟩)
    (fun n i j => ⟨fun _ => 0, fun _ _ => p, fun d _ _ _ v _ _ => Iff.rfl⟩) (fun n i => ⟨fun _ => 0, fun _ _ => p, fun d _ _ _ v _ _ => Iff.rfl⟩)
    (fun n φ ψ a b => ?_) fun n φ a => ?_
  · refine (tr_eq _ _ _ _ _).trans (Iff.trans ?_ (tr_eq _ _ _ _ _).symm)
    exact Subtype.ext_iff.trans (Subtype.ext_iff (a1 := (⟨v i, _⟩ : Lev V θ.ord)) (a2 := ⟨v j, _⟩)).symm
  · obtain ⟨G, g1, g2⟩ := a
    obtain ⟨G', g3, g4⟩ := b
    refine ⟨fun x => max (G x) (G' x), fun x hx => max_lt (g1 x hx) (g3 x hx), fun d hd l k v h1 h2 => ?_⟩
    refine imp_congr (g2 d hd l (fun x hx => ?_) v h1 h2) (g4 d hd l (fun x hx => ?_) v h1 h2)
    · obtain ⟨c, c1, c2, c3⟩ := k x hx; exact ⟨c, c1, c2, (le_max_left _ _).trans_lt c3⟩
    · obtain ⟨c, c1, c2, c3⟩ := k x hx; exact ⟨c, c1, c2, (le_max_right _ _).trans_lt c3⟩
  · classical
    obtain ⟨G, g1, g2⟩ := a
    have LE : Order.IsSuccLimit θ.ord := isSuccLimit_ord h.le
    -- the level of a counterexample
    have ex (v : Fin n → ZFSet.{u}) : ∃ b < θ.ord, ∀ hv : ∀ i, v i ∈ Lev V θ.ord,
        (∃ y : Lev V θ.ord, ¬ In' V (Lev V θ.ord) φ (Fin.snoc (fun i => ⟨v i, hv i⟩) y)) →
          ∃ y : Lev V θ.ord, y.1 ∈ Lev V b ∧ ¬ In' V (Lev V θ.ord) φ (Fin.snoc (fun i => ⟨v i, hv i⟩) y) := by
      by_cases k : ∃ hv : ∀ i, v i ∈ Lev V θ.ord, ∃ y : Lev V θ.ord, ¬ In' V (Lev V θ.ord) φ (Fin.snoc (fun i => ⟨v i, hv i⟩) y)
      · obtain ⟨hv, y, hy⟩ := k
        obtain ⟨b, b1, b2⟩ := lev_lt LE y.2
        exact ⟨b, b1, fun _ _ => ⟨y, b2, hy⟩⟩
      · exact ⟨0, p, fun hv q => absurd ⟨hv, q⟩ k⟩
    choose w w1 w2 using ex
    choose! B b1 b2 using fun (a : Ordinal.{u}) (ha : a < θ.ord) => bound_tuples r h V n ha w w1
    refine ⟨fun x => max (G x) (B x), fun x hx => max_lt (g1 x hx) (b1 x hx), fun d hd l k v h1 h2 => ?_⟩
    have ag := g2 d hd l fun x hx => by obtain ⟨c, c1, c2, c3⟩ := k x hx; exact ⟨c, c1, c2, (le_max_left _ _).trans_lt c3⟩
    have step (y) (hy : y ∈ Lev V d) (hy' : y ∈ Lev V θ.ord) : In' V (Lev V d) φ (Fin.snoc (fun i => ⟨v i, h1 i⟩) ⟨y, hy⟩) ↔
        In' V (Lev V θ.ord) φ (Fin.snoc (fun i => ⟨v i, h2 i⟩) ⟨y, hy'⟩) := by
      rw [snoc_val (X := Lev V d) v y h1 hy (snoc_in h1 hy), snoc_val (X := Lev V θ.ord) v y h2 hy' (snoc_in h2 hy')]
      exact ag _ _ _
    refine (tr_all _ _ _ _).trans (Iff.trans ⟨fun q => ?_, fun q y => ?_⟩ (tr_all _ _ _ _).symm)
    · by_contra k'
      have k' : ∃ y : Lev V θ.ord, ¬ In' V (Lev V θ.ord) φ (Fin.snoc (fun i => ⟨v i, h2 i⟩) y) := by
        by_contra k2; exact k' fun y => by by_contra k3; exact k2 ⟨y, k3⟩
      obtain ⟨y, y1, y2⟩ := w2 v h2 k'
      -- all parameters lie in one level below d
      have par : ∃ x < d, ∀ i, v i ∈ Lev V x := by
        have : ∀ i, ∃ x : Iio d, v i ∈ Lev V x.1 := fun i => by
          obtain ⟨b, b1, b2⟩ := lev_lt l (h1 i)
          exact ⟨⟨b, b1⟩, b2⟩
        choose x hx using this
        haveI : Nonempty (Iio d) := ⟨⟨0, l.bot_lt⟩⟩
        obtain ⟨x₀, hx₀⟩ := Finite.exists_le x
        exact ⟨x₀.1, x₀.2, fun i => lev_mono (hx₀ i) (hx i)⟩
      obtain ⟨x, hx, px⟩ := par
      obtain ⟨c, c1, c2, c3⟩ := k x hx
      have le : w v ≤ B c := b2 c (c2.trans hd) v fun i => lev_mono c1.le (px i)
      have yd : y.1 ∈ Lev V d := lev_mono (le.trans ((le_max_right _ _).trans c3.le)) y1
      exact y2 ((step y.1 yd y.2).mp (q ⟨y.1, yd⟩))
    · exact (step y.1 y.2 (lev_mono hd.le y.2)).mpr (q _)

/-- **L_θ[V] reflects** if θ is regular and uncountable. V is any class of sets. -/
theorem refl_regular (V : Set ZFSet.{u}) : Refl V θ.ord := by
  intro n φ m ψ a ha
  obtain ⟨G, g1, g2⟩ := exists_closing r h V n φ
  obtain ⟨G', g3, g4⟩ := exists_closing r h V m ψ
  have LE : Order.IsSuccLimit θ.ord := isSuccLimit_ord h.le
  obtain ⟨d, d1, d2, d3⟩ := close r h (F := fun x => Order.succ (max x (max (G x) (G' x))))
    (fun x hx => ⟨Order.lt_succ_iff.mpr (le_max_left _ _), LE.succ_lt (max_lt hx (max_lt (g1 x hx) (g3 x hx)))⟩) ha
  have cl (x) (hx : x < d) : ∃ c, x < c ∧ c < d ∧ max (G c) (G' c) < d := by
    obtain ⟨c, c1, c2, c3⟩ := d3 x hx
    exact ⟨c, c1, c2, ((le_max_right _ _).trans_lt (Order.lt_succ _)).trans c3⟩
  have l : Order.IsSuccLimit d := by
    refine ⟨not_isMin_iff.mpr ⟨a, d1⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_⟩
    obtain ⟨c, c1, c2, -⟩ := cl x hx
    exact (Order.succ_le_of_lt c1).trans_lt c2
  refine ⟨d, d1, d2, g2 d d2 l fun x hx => ?_, g4 d d2 l fun x hx => ?_⟩
  · obtain ⟨c, c1, c2, c3⟩ := cl x hx; exact ⟨c, c1, c2, (le_max_left _ _).trans_lt c3⟩
  · obtain ⟨c, c1, c2, c3⟩ := cl x hx; exact ⟨c, c1, c2, (le_max_right _ _).trans_lt c3⟩

end Regular

/-! ### The maps for regular δ -/

section Maps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (e : typeLT A = θ.ord)
include r h e

theorem regular_unif (I : Type u) [LinearOrder I] : Unif hE H I := Refl.unif hE H (e ▸ refl_regular r h V) I

/-- **For a regular δ Łoś's theorem holds for all formulas.** -/
theorem regular_los (I : Type u) [LinearOrder I] : LosAll hE H I := (los_all_iff hE H).mpr (regular_unif hE H r h e I)

/-- **For a regular δ the maps between the iterates are elementary.** -/
theorem regular_map {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) {n : ℕ} (φ : F n) (x : Fin n → SIter hE H I) :
    TrI hE H J φ (fun i => SIter.map hE H hσ (x i)) ↔ TrI hE H I φ x :=
  map_elem hE H hσ (regular_unif hE H r h e I) (regular_unif hE H r h e J) φ x

/-- **For a regular δ the maps between the well-founded stages are elementary.** -/
theorem regular_pi {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))] {a b : W} (l : a ≤ b) {n : ℕ} (φ : F n)
    (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    In' (vv hE H b) (Lev (vv hE H b) (dl hE H b)) φ (fun i => pi hE H l (x i)) ↔ In' (vv hE H a) (Lev (vv hE H a) (dl hE H a)) φ x :=
  pi_elem hE H l (regular_unif hE H r h e _) (regular_unif hE H r h e _) φ x

omit H in
/-- **A normal measure on all subsets of κ and a regular δ**: the stages along a well-order are well-founded and all maps between them are elementary. -/
theorem measure_pi (U : SubtleOmega.NormalMeasure (Iio c)) (W : Type u) [LinearOrder W] [WellFoundedLT W] :
    ∃ _ : ∀ a : W, WellFoundedLT (OI hE (normalAt_ofZ U (typeLT A)) (Iio a)), ∀ (a b : W) (l : a ≤ b) (n : ℕ) (φ : F n)
      (x : Fin n → Lev (vv hE (normalAt_ofZ U (typeLT A)) a) (dl hE (normalAt_ofZ U (typeLT A)) a)),
      In' (vv hE (normalAt_ofZ U (typeLT A)) b) (Lev (vv hE (normalAt_ofZ U (typeLT A)) b) (dl hE (normalAt_ofZ U (typeLT A)) b)) φ
          (fun i => pi hE (normalAt_ofZ U (typeLT A)) l (x i)) ↔
        In' (vv hE (normalAt_ofZ U (typeLT A)) a) (Lev (vv hE (normalAt_ofZ U (typeLT A)) a) (dl hE (normalAt_ofZ U (typeLT A)) a)) φ x :=
  ⟨fun a => ofZ_wf hE U (Iio a), fun a b l n φ x => by
    haveI := fun a : W => ofZ_wf hE U (Iio a)
    exact regular_pi hE _ r h e l φ x⟩

end Maps
end LogicUnity.CrossRepo.MainCoitPart
