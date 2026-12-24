import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleCert

/-!
# Sets of levels, and transitive images of L_δ[V], for each limit δ

`exists_Y`: for each limit δ and d < δ the set {L_β[V] : β < d} is an element of L_δ[V].

T is transitive and j : L_δ[V] → T keeps bounded formulas in ∈ and V, V', and is cofinal; δ > ω is a limit. `image_levels`, `image_lev`: j(L_β[V]) = L_{j(β)}[V'].
`image_level`: **T = L_δ'[V'] for a limit δ'**. `image_normal`: V' is normal at δ' if V is normal at δ. `image_add`: j(x + n) = j(x) + n, and so δ = κ + ω gives δ' = κ' + ω.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert
open PlainMeas.Jh (IsY)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Levels as sets -/

/-- L_a[V] as a set. -/
noncomputable def bx (V : Set ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} := (lev_set V a).choose
theorem bx_mem (V : Set ZFSet.{u}) (a : Ordinal.{u}) : bx V a ∈ Lev V (Order.succ a) := (lev_set V a).choose_spec.1
theorem mem_bx {V : Set ZFSet.{u}} {a : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ bx V a ↔ z ∈ Lev V a := (lev_set V a).choose_spec.2 z
theorem bx_eq {V : Set ZFSet.{u}} {a : Ordinal.{u}} {B : ZFSet.{u}} (h : ∀ z, z ∈ B ↔ z ∈ Lev V a) : B = bx V a := ZFSet.ext fun z => (h z).trans mem_bx.symm
theorem bx_lt {V : Set ZFSet.{u}} {a b : Ordinal.{u}} (h : bx V a ∈ Lev V b) : a < b := by
  by_contra c; exact ZFSet.mem_irrefl _ (mem_bx.mpr (lev_mono (not_lt.mp c) h))
theorem isY_iff {V : Set ZFSet.{u}} {Y : ZFSet.{u}} {d : Ordinal.{u}} : IsY (Lev V) Y d ↔ ∀ z, z ∈ Y ↔ ∃ β < d, z = bx V β :=
  forall_congr' fun _ => iff_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => ⟨fun h => bx_eq h, fun h x => by rw [h]; exact mem_bx⟩)

/-- Each element z of Y is the union of definable subsets of elements w of Y in z, with certificates in B. -/
def Gs (V : Set ZFSet.{u}) (B Y : ZFSet.{u}) : Prop := ∀ z ∈ Y, ∀ y ∈ z, ∃ w ∈ Y, w ∈ z ∧ Crt V B y w
/-- If w ∈ z are in Y, then z has the subsets of w with a certificate in B. -/
def Hs (V : Set ZFSet.{u}) (B Y : ZFSet.{u}) : Prop := ∀ z ∈ Y, ∀ w ∈ Y, w ∈ z → ∀ y ∈ B, Crt V B y w → y ∈ z

theorem uf_gs {k : ℕ} {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : Vz k f) (hg : Vz k g) : Uf k fun V v => Gs V (f v) (g v) := by
  have : Uf.{u} 2 fun V v => Gs V (v 0) (v 1) := by unfold Gs; uf; apply uf_crt <;> exact ⟨_, fun _ => rfl⟩
  exact this.sub (F := ![f, g]) (by intro i; fin_cases i <;> assumption)
theorem uf_hs {k : ℕ} {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : Vz k f) (hg : Vz k g) : Uf k fun V v => Hs V (f v) (g v) := by
  have : Uf.{u} 2 fun V v => Hs V (v 0) (v 1) := by unfold Hs; uf; apply uf_crt <;> exact ⟨_, fun _ => rfl⟩
  exact this.sub (F := ![f, g]) (by intro i; fin_cases i <;> assumption)

/-- **Sets with these closure properties are sets of levels.** -/
theorem levels_of {V : Set ZFSet.{u}} {Y : ZFSet.{u}} (g : ∀ z ∈ Y, ∀ y ∈ z, ∃ w ∈ Y, w ∈ z ∧ ∀ X : Set ZFSet.{u}, (∀ q, q ∈ w ↔ q ∈ X) → y ∈ Def V X)
    (h : ∀ z ∈ Y, ∀ b, bx V b ∈ Y → bx V b ∈ z → ∀ y ∈ Def V (Lev V b), y ∈ z) (z : ZFSet.{u}) : z ∈ Y → ∃ β, z = bx V β := by
  classical
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro hz
    let f (w : {w // w ∈ z}) : Ordinal.{u} := if c : w.1 ∈ Y then Order.succ (ih w.1 w.2 c).choose else 0
    have bdd : BddAbove (range f) := Ordinal.bddAbove_of_small
    refine ⟨⨆ w, f w, bx_eq fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨w, wY, wz, c⟩ := g z hz x hx
      have hw := (ih w wz wY).choose_spec
      have := c (Lev V (ih w wz wY).choose) (fun q => (iff_of_eq (congrArg (q ∈ ·) hw)).trans mem_bx)
      rw [← lev_succ] at this
      refine lev_mono ?_ this
      have e : f ⟨w, wz⟩ = Order.succ (ih w wz wY).choose := dif_pos wY
      rw [← e]; exact le_ciSup bdd _
    · obtain ⟨b, hb, k⟩ := mem_lev.mp hx
      haveI : Nonempty {w // w ∈ z} := by
        by_contra c
        haveI := not_nonempty_iff.mp c
        rw [ciSup_of_empty] at hb; exact absurd hb not_lt_bot
      obtain ⟨⟨w, wz⟩, hw⟩ := exists_lt_of_lt_ciSup hb
      by_cases wY : w ∈ Y
      · have e : f ⟨w, wz⟩ = Order.succ (ih w wz wY).choose := dif_pos wY
        have hw' := (ih w wz wY).choose_spec
        rw [e] at hw
        have k : x ∈ Def V (Lev V (ih w wz wY).choose) := by
          rw [← lev_succ] at k ⊢
          exact lev_mono (Order.succ_le_succ_iff.mpr (Order.lt_succ_iff.mp hw)) k
        exact h z hz _ (hw' ▸ wY) (hw' ▸ wz) x k
      · have e : f ⟨w, wz⟩ = 0 := dif_neg wY
        rw [e] at hw; exact absurd hw not_lt_zero

/-- **{L_β[V] : β < d} is an element of L_δ[V]**, for each limit δ > d. -/
theorem exists_Y (V : Set ZFSet.{u}) (d : Ordinal.{u}) : ∀ δ : Ordinal.{u}, Order.IsSuccLimit δ → d < δ → ∃ Y ∈ Lev V δ, IsY (Lev V) Y d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro δ hδ hd
    haveI : Fact (Order.IsSuccLimit δ) := ⟨hδ⟩
    simp only [isY_iff]
    rcases Ordinal.zero_or_succ_or_isSuccLimit d with rfl | ⟨e, rfl⟩ | ld
    · exact ⟨∅, (BF.emp (k := 0)).into (v := Fin.elim0) fun i => i.elim0, fun z => iff_of_false (ZFSet.notMem_empty _) fun ⟨β, h, _⟩ => not_lt_zero h⟩
    · have ed := (Order.lt_succ e).trans hd
      obtain ⟨Y, hY, kY⟩ := ih e (Order.lt_succ e) δ hδ ed
      have kY := isY_iff.mp kY
      refine ⟨Y ∪ {bx V e}, (BF.uni (k := 0) (.cst hY) (BF.sing (.cst (lev_mono (lsucc ed).le (bx_mem V e))))).into (v := Fin.elim0) fun i => i.elim0, fun z => ?_⟩
      rw [ZFSet.mem_union, ZFSet.mem_singleton, kY]
      constructor
      · rintro (⟨β, h, e'⟩ | e')
        · exact ⟨β, h.trans (Order.lt_succ e), e'⟩
        · exact ⟨e, Order.lt_succ e, e'⟩
      · rintro ⟨β, h, e'⟩
        rcases (Order.lt_succ_iff.mp h).lt_or_eq with l | rfl
        · exact .inl ⟨β, l, e'⟩
        · exact .inr e'
    · haveI : Fact (Order.IsSuccLimit d) := ⟨ld⟩
      have mB : bx V d ∈ Lev V δ := lev_mono (lsucc hd).le (bx_mem V d)
      have allB (z) (hz : z ∈ Lev V d) : z ∈ bx V d := mem_bx.mpr hz
      have Q : Bq V δ 1 fun v => ∃ Y ∈ bx V d, Gs V (bx V d) Y ∧ Hs V (bx V d) Y ∧ v 0 ∈ Y := by
        have : Uf.{u} 2 fun V v => ∃ Y ∈ v 1, Gs V (v 1) Y ∧ Hs V (v 1) Y ∧ v 0 ∈ Y := by
          uf
          · apply uf_gs <;> exact ⟨_, fun _ => rfl⟩
          · apply uf_hs <;> exact ⟨_, fun _ => rfl⟩
        exact this.bq.cst mB
      refine ⟨_, set_mem (P := fun z => ∃ Y ∈ bx V d, Gs V (bx V d) Y ∧ Hs V (bx V d) Y ∧ z ∈ Y) Q mB, fun z => ZFSet.mem_sep.trans ⟨?_, ?_⟩⟩
      · rintro ⟨hz, Y, hY, g, h, zY⟩
        have tY {w} (hw : w ∈ Y) : w ∈ Lev V d := lev_transitive (V := V) d _ (mem_bx.mp hY) _ hw
        obtain ⟨β, rfl⟩ := levels_of (V := V) (fun z hz y hy => by
          obtain ⟨w, h1, h2, h3⟩ := g z hz y hy
          exact ⟨w, h1, h2, fun X hX => crt_sound hX h3⟩) (fun z hz b hb hb' y hy => by
          have bd := bx_lt (tY hb)
          have my : y ∈ Lev V d := lev_mono (Order.succ_le_of_lt bd) (by rw [lev_succ]; exact hy)
          obtain ⟨_, _, k⟩ := crt_at (δ := d) (tY hb) (fun q => mem_bx) hy
          exact h z hz _ hb hb' y (allB y my) (k _ fun z hz => allB z (lev_mono (le_of_lt ‹_›) hz))) z zY
        exact ⟨β, bx_lt (mem_bx.mp hz), rfl⟩
      · rintro ⟨β, hβ, rfl⟩
        have sβ := ld.succ_lt hβ
        obtain ⟨Y, hY, kY⟩ := ih _ sβ d ld sβ
        have kY := isY_iff.mp kY
        refine ⟨allB _ (lev_mono sβ.le (bx_mem V β)), Y, allB _ hY, ?_, ?_, (kY _).mpr ⟨β, Order.lt_succ β, rfl⟩⟩
        · intro z hz y hy
          obtain ⟨γ, hγ, rfl⟩ := (kY z).mp hz
          obtain ⟨b, hb, k⟩ := mem_lev.mp (mem_bx.mp hy)
          have bd : b < d := hb.trans (hγ.trans sβ)
          obtain ⟨_, l, k⟩ := crt_at (δ := d) (lev_mono (ld.succ_lt bd).le (bx_mem V b)) (fun q => mem_bx) k
          exact ⟨bx V b, (kY _).mpr ⟨b, hb.trans hγ, rfl⟩, mem_bx.mpr (lev_mono (Order.succ_le_of_lt hb) (bx_mem V b)), k _ fun z hz => allB z (lev_mono l.le hz)⟩
        · intro z hz w hw wz y _ c
          obtain ⟨γ, hγ, rfl⟩ := (kY z).mp hz
          obtain ⟨b, hb, rfl⟩ := (kY w).mp hw
          have := crt_sound (fun q => mem_bx) c
          rw [← lev_succ] at this
          exact mem_bx.mpr (lev_mono (Order.succ_le_of_lt (bx_lt (mem_bx.mp wz))) this)

/-! ### Normality in terms of two sets -/

/-- The conditions of `NormalAt` for the sets and functions in B, where the sets that they ask for are elements of B'. -/
def Nrm (V : Set ZFSet.{u}) (K B B' : ZFSet.{u}) : Prop := (∀ x ∈ B, x ∈ V → ∃ w ∈ x, w ∈ x) ∧
  (∀ x ∈ B, ∀ y ∈ B, x ∈ V → y ∈ V → ∃ z ∈ B', z ∈ V ∧ (∀ w ∈ z, w ∈ x ∧ w ∈ y) ∧ ∀ w ∈ x, w ∈ y → w ∈ z) ∧
  (∀ x ∈ B, (∀ w ∈ x, w ∈ K) → x ∈ V ∨ ∃ z ∈ B', z ∈ V ∧ (∀ w ∈ z, w ∈ K ∧ ¬ w ∈ x) ∧ ∀ w ∈ K, ¬ w ∈ x → w ∈ z) ∧
  (∀ a ∈ K, ∃ z ∈ B', z ∈ V ∧ (∀ w ∈ z, w ∈ K ∧ a ∈ w) ∧ ∀ w ∈ K, a ∈ w → w ∈ z) ∧
  ∀ f ∈ B, (∀ p ∈ f, ∃ a ∈ K, ∃ b ∈ K, p = ZFSet.pair a b) → (∀ a ∈ K, ∃ b ∈ K, ZFSet.pair a b ∈ f ∧ ∀ b' ∈ K, ZFSet.pair a b' ∈ f → b' = b) →
    (∃ r ∈ B', r ∈ V ∧ (∀ w ∈ r, w ∈ K ∧ ∃ y ∈ w, ZFSet.pair w y ∈ f) ∧ ∀ w ∈ K, (∃ y ∈ w, ZFSet.pair w y ∈ f) → w ∈ r) →
      ∃ a ∈ K, ∃ z ∈ B', z ∈ V ∧ (∀ w ∈ z, w ∈ K ∧ ZFSet.pair w a ∈ f) ∧ ∀ w ∈ K, ZFSet.pair w a ∈ f → w ∈ z
theorem uf_nrm : Uf.{u} 3 fun V v => Nrm V (v 0) (v 1) (v 2) := by unfold Nrm; uf

section Normal
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}}

theorem fun_iff {k f : ZFSet.{u}} : ZFSet.IsFunc k k f ↔ (∀ p ∈ f, ∃ a ∈ k, ∃ b ∈ k, p = ZFSet.pair a b) ∧ ∀ a ∈ k, ∃ b ∈ k, ZFSet.pair a b ∈ f ∧ ∀ b' ∈ k, ZFSet.pair a b' ∈ f → b' = b := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ZFSet.mem_prod.mp (h1 hp), fun a ha => ?_⟩
    obtain ⟨b, hb, u⟩ := h2 a ha
    exact ⟨b, (ZFSet.pair_mem_prod.mp (h1 hb)).2, hb, fun b' _ h => u b' h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ZFSet.mem_prod.mpr (h1 p hp), fun a ha => ?_⟩
    obtain ⟨b, _, h3, u⟩ := h2 a ha
    exact ⟨b, h3, fun b' h => by
      obtain ⟨_, _, b2, hb2, e⟩ := h1 _ h
      exact u b' ((ZFSet.pair_inj.mp e).2 ▸ hb2) h⟩

theorem nrm_of [LE : Fact (Order.IsSuccLimit δ)] (H : NormalAt V κ δ) (hκ : κ < δ) {a : Ordinal.{u}} (ha : a < δ) : ∃ b₀ < δ, ∀ b, b₀ ≤ b → b < δ → Nrm V κ.toZFSet (bx V a) (bx V b) := by
  have mκ : κ.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr hκ
  let a1 := max a κ
  have h1 : a1 < δ := max_lt ha hκ
  obtain ⟨b1, l1, k1⟩ := (BF.sep (V := V) (δ := δ) (k := 2) (f := fun v => v 0) (Q := fun v w => w ∈ v 1) vb (by bq)).1 a1 h1
  obtain ⟨b2, l2, k2⟩ := (BF.dif (V := V) (δ := δ) (k := 1) (f := fun _ => κ.toZFSet) (g := fun v => v 0) (.cst mκ) vb).1 a1 h1
  obtain ⟨b3, l3, k3⟩ := (BF.sep (V := V) (δ := δ) (k := 1) (f := fun _ => κ.toZFSet) (Q := fun v w => v 0 ∈ w) (.cst mκ) (by bq)).1 a1 h1
  obtain ⟨b4, l4, k4⟩ := (BF.sep (V := V) (δ := δ) (k := 2) (f := fun _ => κ.toZFSet) (Q := fun v w => ZFSet.pair w (v 1) ∈ v 0) (.cst mκ) (bq_mem (.pair vb vb) vb)).1 a1 h1
  refine ⟨max (max b1 b2) (max b3 b4), max_lt (max_lt l1 l2) (max_lt l3 l4), fun b hb bδ => ?_⟩
  have c1 : b1 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have c2 : b2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have c3 : b3 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have c4 : b4 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have up {x} (h : x ∈ bx V a) : x ∈ Lev V a1 := lev_mono (le_max_left _ _) (mem_bx.mp h)
  have dn {x} (h : x ∈ bx V a) : x ∈ Lev V δ := lev_mono ha.le (mem_bx.mp h)
  have ok {x} (h : x ∈ κ.toZFSet) : ∃ o < κ, x = o.toZFSet := by obtain ⟨o, h1, h2⟩ := Ordinal.mem_toZFSet_iff.mp h; exact ⟨o, h1, h2.symm⟩
  have mo {o : Ordinal.{u}} (h : o < κ) : o.toZFSet ∈ Lev V a1 := (ord_mem _ _).mpr (h.trans_le (le_max_right _ _))
  refine ⟨fun x _ hx => ?_, fun x hx y hy hx' hy' => ⟨x ∩ y, ?_, H.inter x (dn hx) y (dn hy) hx' hy', fun w hw => ZFSet.mem_inter.mp hw, fun w h h' => ZFSet.mem_inter.mpr ⟨h, h'⟩⟩, fun x hx s => ?_,
    fun x hx => ?_, fun f hf f1 f2 ⟨r, _, rV, r1, r2⟩ => ?_⟩
  · by_contra c
    push Not at c
    have : x = ∅ := (ZFSet.eq_empty _).mpr fun w hw => c w hw hw
    exact H.empty (this ▸ hx)
  · exact mem_bx.mpr (lev_mono c1 (k1 ![x, y] (Fin.forall_fin_two.mpr ⟨up hx, up hy⟩)))
  · refine (H.ultra x (dn hx) fun w hw => s w hw).imp id fun h => ⟨_, ?_, h, fun w hw => ZFSet.mem_sdiff.mp hw, fun w h h' => ZFSet.mem_sdiff.mpr ⟨h, h'⟩⟩
    exact mem_bx.mpr (lev_mono c2 (k2 (fun _ => x) fun _ => up hx))
  · obtain ⟨o, ho, rfl⟩ := ok hx
    exact ⟨_, mem_bx.mpr (lev_mono c3 (k3 (fun _ => o.toZFSet) fun _ => mo ho)), H.tail o ho, fun w hw => ZFSet.mem_sep.mp hw, fun w h h' => ZFSet.mem_sep.mpr ⟨h, h'⟩⟩
  · have e : regr κ f = r := ZFSet.ext fun w => mem_regr.trans ⟨fun h => r2 w h.1 h.2, r1 w⟩
    obtain ⟨o, ho, h⟩ := H.normal f (dn hf) (fun_iff.mpr ⟨f1, f2⟩) (e ▸ rV)
    exact ⟨_, zmem.mpr ho, _, mem_bx.mpr (lev_mono c4 (k4 ![f, o.toZFSet] (Fin.forall_fin_two.mpr ⟨up hf, mo ho⟩))), h, fun w hw => mem_fiber.mp hw, fun w h h' => mem_fiber.mpr ⟨h, h'⟩⟩

/-- **From the conditions in terms of sets to `NormalAt`.** -/
theorem normalAt_of (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hT : V ⊆ Lev V δ) (h : ∀ x ∈ Lev V δ, ∀ y ∈ Lev V δ, ∃ B B' : ZFSet.{u}, x ∈ B ∧ y ∈ B ∧ y ∈ B' ∧ Nrm V κ.toZFSet B B') (h0 : κ.toZFSet ∈ Lev V δ) :
    NormalAt V κ δ := by
  refine ⟨hV, fun e => ?_, fun x hx y hy hx' hy' => ?_, fun x hx s => ?_, fun a ha => ?_, fun f hf hf' hr => ?_⟩
  · obtain ⟨B, B', h1, -, -, N⟩ := h _ (hT e) _ (hT e)
    obtain ⟨w, hw, -⟩ := N.1 _ h1 e; exact ZFSet.notMem_empty _ hw
  · obtain ⟨B, B', h1, h2, -, N⟩ := h x hx y hy
    obtain ⟨z, -, hz, k1, k2⟩ := N.2.1 x h1 y h2 hx' hy'
    rwa [show x ∩ y = z from ZFSet.ext fun w => ZFSet.mem_inter.trans ⟨fun q => k2 w q.1 q.2, k1 w⟩]
  · obtain ⟨B, B', h1, -, -, N⟩ := h x hx x hx
    refine (N.2.2.1 x h1 fun w hw => s hw).imp id ?_
    rintro ⟨z, -, hz, k1, k2⟩
    rwa [show κ.toZFSet \ x = z from ZFSet.ext fun w => ZFSet.mem_sdiff.trans ⟨fun q => k2 w q.1 q.2, k1 w⟩]
  · obtain ⟨B, B', -, -, -, N⟩ := h _ h0 _ h0
    obtain ⟨z, -, hz, k1, k2⟩ := N.2.2.2.1 _ (zmem.mpr ha)
    rwa [show ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet = z from ZFSet.ext fun w => mem_tl.trans ⟨fun q => k2 w q.1 q.2, k1 w⟩]
  · obtain ⟨B, B', h1, -, h2, N⟩ := h f hf _ (hT hr)
    obtain ⟨f1, f2⟩ := fun_iff.mp hf'
    obtain ⟨x, hx, z, -, hz, k1, k2⟩ := N.2.2.2.2 f h1 f1 f2 ⟨_, h2, hr, fun w hw => mem_regr.mp hw, fun w h h' => mem_regr.mpr ⟨h, h'⟩⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    refine ⟨a, ha, ?_⟩
    rwa [show fiber κ f a = z from ZFSet.ext fun w => mem_fiber.trans ⟨fun q => k2 w q.1 q.2, k1 w⟩]
end Normal

/-! ### The image -/

section Image
variable {V V' T : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (hω : ω < δ)
variable {j : Lev V δ → T} (hj : Bdd V V' j)

/-- L_a[V] as an element of L_δ[V]. -/
noncomputable def bxe (V : Set ZFSet.{u}) {δ a : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (h : a < δ) : Lev V δ := ⟨bx V a, lev_mono (hδ.succ_lt h).le (bx_mem V a)⟩

include hδ hω hj

/-- **The image of a set of levels is a set of levels.** -/
theorem image_levels {d : Ordinal.{u}} (hd : d < δ) : ∃ Y : Lev V δ, IsY (Lev V) Y.1 d ∧ ∀ z ∈ (j Y).1, ∃ β, z = bx V' β := by
  haveI : Fact (Order.IsSuccLimit δ) := ⟨hδ⟩
  obtain ⟨Y, hY, kY⟩ := exists_Y V d δ hδ hd
  obtain ⟨y0, hy0, mY⟩ := lev_lt hδ hY
  obtain ⟨b, hb, cr⟩ := crt_unif (V := V) hω hd
  let γ := max y0 b
  have hγ : γ < δ := max_lt hy0 hb
  let B' := bxe V hδ hγ
  let Y' : Lev V δ := ⟨Y, hY⟩
  have kY2 := isY_iff.mp kY
  have mY : Y ∈ Lev V γ := lev_mono (le_max_left _ _) mY
  have eB : Lev V γ = {z | z ∈ B'.1} := Set.ext fun z => mem_bx.symm
  have tB : Trans' {z | z ∈ B'.1} := eB ▸ lev_transitive γ
  have YB : Y'.1 ∈ B'.1 := mem_bx.mpr mY
  have g : Gs V B'.1 Y := by
    intro z hz y hy
    obtain ⟨β, hβ, rfl⟩ := (kY2 z).mp hz
    obtain ⟨b1, hb1, k⟩ := mem_lev.mp (mem_bx.mp hy)
    refine ⟨bx V b1, (kY2 _).mpr ⟨b1, hb1.trans hβ, rfl⟩, mem_bx.mpr (lev_mono (Order.succ_le_of_lt hb1) (bx_mem V b1)), ?_⟩
    exact cr _ (lev_mono (Order.succ_le_of_lt (hb1.trans hβ)) (bx_mem V b1)) _ (fun q => mem_bx) y k _ fun z hz => mem_bx.mpr (lev_mono (le_max_right _ _) hz)
  have g' := ((uf_gs (k := 2) (f := fun v => v 0) (g := fun v => v 1) ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩).transfer hj ![B', Y']).mp g
  have g' : Gs V' (j B').1 (j Y').1 := g'
  have tB' := hj.trans tB
  have mY' : (j Y').1 ∈ (j B').1 := hj.mem.mp YB
  refine ⟨Y', kY, levels_of (fun z hz y hy => ?_) fun z hz b1 hb1 hz1 x hx => ?_⟩
  · obtain ⟨w, h1, h2, h3⟩ := g' z hz y hy
    exact ⟨w, h1, h2, fun X hX => crt_sound hX h3⟩
  · -- closure under each formula
    obtain ⟨m, χ, p, k⟩ := hx
    obtain ⟨ψ, hψ⟩ := exists_rel (m+1) χ (m+2) Fin.castSucc (Fin.last _)
    have h : Cld.Hs ψ V {z | z ∈ B'.1} Y := eB ▸ Cld.hs_lev mY kY hψ
    have h' := ((Cld.ud_hs ψ).transfer hj tB (fun _ => Y') fun _ => YB).mp h
    have mz := tB' _ mY' z hz
    have mw := tB' _ mz _ hz1
    obtain ⟨y, hy, ky⟩ := h' ⟨z, mz⟩ ⟨_, mw⟩ hz hb1 hz1 (fun i => ⟨(p i).1, tB' _ mw _ (mem_bx.mpr (p i).2)⟩) fun i => mem_bx.mpr (p i).2
    have : x = y.1 := by
      refine ZFSet.ext fun q => ?_
      rw [k q]
      have sat (q : ZFSet.{u}) (hq : q ∈ Lev V' b1) := hψ V' (Lev V' b1) (Fin.snoc (Fin.snoc (fun i => (p i).1) q : Fin (m+1) → ZFSet.{u}) (bx V' b1) : Fin (m+2) → ZFSet.{u})
        (Fin.snoc p ⟨q, hq⟩) (fun x => by rw [Fin.snoc_last]; exact mem_bx) (fun i => by
          rw [Fin.snoc_castSucc]
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc])
      constructor
      · rintro ⟨hq, i⟩
        have qw := mem_bx.mpr hq
        exact (ky ⟨q, tB' _ mw _ qw⟩).mpr ⟨qw, (sat q hq).mpr i⟩
      · intro hq
        obtain ⟨h3, h4⟩ := (ky ⟨q, tB' _ y.2 _ hq⟩).mp hq
        exact ⟨mem_bx.mp h3, (sat q (mem_bx.mp h3)).mp h4⟩
    rw [this]; exact hy

/-- **j(L_β[V]) = L_{j(β)}[V'].** -/
theorem image_lev {β : Ordinal.{u}} (hβ : β < δ) : ∃ β' : Ordinal.{u}, (j (od V hβ)).1 = β'.toZFSet ∧ (j (bxe V hδ hβ)).1 = bx V' β' := by
  have LE := hδ
  obtain ⟨Y, kY, h⟩ := image_levels hδ hω hj (LE.succ_lt hβ)
  have BY : (bxe V hδ hβ).1 ∈ Y.1 := (isY_iff.mp kY _).mpr ⟨β, Order.lt_succ β, rfl⟩
  obtain ⟨β', k'⟩ := h _ (hj.mem.mp BY)
  have tO : Trans' {z | z ∈ (od V (LE.succ_lt hβ)).1} := fun x hx y hy => ZFSet.IsOrdinal.mem_trans (ZFSet.isOrdinal_toZFSet _) hy hx
  have mO : (od V hβ).1 ∈ (od V (LE.succ_lt hβ)).1 := zmem.mpr (Order.lt_succ β)
  have o : (j (od V hβ)).1.IsOrdinal := ((show Ud 1 fun _ _ v => (v 0).1.IsOrdinal by udf).transfer hj tO (fun _ => od V hβ) fun _ => mO).mp (ZFSet.isOrdinal_toZFSet β)
  obtain ⟨β₁, e⟩ : ∃ o : Ordinal.{u}, (j (od V hβ)).1 = o.toZFSet := ⟨_, (ZFSet.IsOrdinal.toZFSet_rank_eq o).symm⟩
  have b1 : Uf.{u} 2 fun _ x => (∀ z ∈ x 0, z ∈ x 1) ∧ ¬ x 0 ∈ x 1 := by uf
  have b2 := (b1.transfer hj ![od V hβ, bxe V hδ hβ]).mp ⟨fun z hz => by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact mem_bx.mpr ((ord_mem _ _).mpr ho), fun c => lt_irrefl _ ((ord_mem _ _).mp (mem_bx.mp c))⟩
  have b2 : (∀ z, z ∈ (j (od V hβ)).1 → z ∈ (j (bxe V hδ hβ)).1) ∧ ¬ (j (od V hβ)).1 ∈ (j (bxe V hδ hβ)).1 := b2
  rw [e, k'] at b2
  have : β₁ = β' := le_antisymm (le_of_forall_lt fun x hx => (ord_mem _ _).mp (mem_bx.mp (b2.1 _ (zmem.mpr hx)))) (not_lt.mp fun l => b2.2 (mem_bx.mpr ((ord_mem _ _).mpr l)))
  exact ⟨β', by rw [e, this], k'⟩

omit hω in
/-- Successors go to successors. -/
theorem image_succ {β β' : Ordinal.{u}} (hβ : β < δ) (e : (j (od V hβ)).1 = β'.toZFSet) : (j (od V (hδ.succ_lt hβ))).1 = (Order.succ β').toZFSet := by
  have b1 : Uf.{u} 2 fun _ x => (∀ z ∈ x 1, z ∈ x 0 ∨ z = x 0) ∧ (∀ z ∈ x 0, z ∈ x 1) ∧ x 0 ∈ x 1 := by uf
  have so (β : Ordinal.{u}) (z : ZFSet.{u}) : z ∈ (Order.succ β).toZFSet ↔ z ∈ β.toZFSet ∨ z = β.toZFSet := by
    simp only [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (Order.lt_succ_iff.mp ha).lt_or_eq with l | rfl
      · exact .inl ⟨a, l, rfl⟩
      · exact .inr rfl
    · rintro (⟨a, ha, rfl⟩ | rfl)
      · exact ⟨a, ha.trans (Order.lt_succ _), rfl⟩
      · exact ⟨_, Order.lt_succ _, rfl⟩
  have b2 := (b1.transfer hj ![od V hβ, od V (hδ.succ_lt hβ)]).mp ⟨fun z hz => (so β z).mp hz, fun z hz => (so β z).mpr (.inl hz), (so β _).mpr (.inr rfl)⟩
  have b2 : (∀ z ∈ (j (od V (hδ.succ_lt hβ))).1, z ∈ (j (od V hβ)).1 ∨ z = (j (od V hβ)).1) ∧ (∀ z ∈ (j (od V hβ)).1, z ∈ (j (od V (hδ.succ_lt hβ))).1) ∧ (j (od V hβ)).1 ∈ (j (od V (hδ.succ_lt hβ))).1 := b2
  rw [e] at b2
  exact ZFSet.ext fun z => ⟨fun hz => (so _ z).mpr (b2.1 z hz), fun hz => ((so _ z).mp hz).elim (b2.2.1 z) fun e => e ▸ b2.2.2⟩

variable (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hκ : κ < δ) (tT : Trans' T) (hT : V' ⊆ T) (cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1)

include hV hκ tT hT cof in
/-- **A transitive image of L_δ[V] is a level L_δ'[V'].** -/
theorem image_level : ∃ δ' κ' : Ordinal.{u}, Order.IsSuccLimit δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ (∀ x ∈ V', x ⊆ κ'.toZFSet) ∧
    ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ x, ∀ hx : x < δ, f x < δ' ∧ (j (od V hx)).1 = (f x).toZFSet ∧ (j (bxe V hδ hx)).1 = bx V' (f x)) ∧ ∀ x < δ', ∃ y < δ, x < f y := by
  classical
  have LE := hδ
  choose f0 f1 f2 using fun x : Iio δ => image_lev hδ hω hj x.2
  let f (x : Ordinal.{u}) : Ordinal.{u} := if h : x < δ then f0 ⟨x, h⟩ else 0
  have ff {x} (hx : x < δ) : f x = f0 ⟨x, hx⟩ := dif_pos hx
  let δ' : Ordinal.{u} := ⨆ x, f0 x
  have bdd : BddAbove (range f0) := Ordinal.bddAbove_of_small
  have mono {x y : Ordinal.{u}} (hx : x < δ) (hy : y < δ) (h : x < y) : f0 ⟨x, hx⟩ < f0 ⟨y, hy⟩ := by
    have := hj.mem.mp (show (od V hx).1 ∈ (od V hy).1 from zmem.mpr h)
    rw [f1 ⟨x, hx⟩, f1 ⟨y, hy⟩] at this; exact zmem.mp this
  have flt (x : Iio δ) : f0 x < δ' := (mono x.2 (LE.succ_lt x.2) (Order.lt_succ _)).trans_le (le_ciSup bdd ⟨_, LE.succ_lt x.2⟩)
  haveI : Nonempty (Iio δ) := ⟨⟨κ, hκ⟩⟩
  have up (x : Ordinal.{u}) (hx : x < δ') : ∃ y : Iio δ, x < f0 y := exists_lt_of_lt_ciSup hx
  refine ⟨δ', f0 ⟨κ, hκ⟩, ?_, ?_, flt _, f1 ⟨κ, hκ⟩, ?_, f, fun x hx => ⟨by rw [ff hx]; exact flt _, by rw [ff hx]; exact f1 ⟨x, hx⟩, by rw [ff hx]; exact f2 ⟨x, hx⟩⟩,
    fun x hx => by obtain ⟨y, hy⟩ := up x hx; exact ⟨y.1, y.2, by rw [ff y.2]; exact hy⟩⟩
  · refine ⟨not_isMin_iff.mpr ⟨_, flt ⟨κ, hκ⟩⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := up x hx
    exact (Order.succ_le_of_lt hy).trans_lt (flt y)
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := cof ⟨y, hy⟩
      obtain ⟨b, hb, h2⟩ := lev_lt LE x.2
      have tB : Trans' {z | z ∈ (bxe V hδ hb).1} := fun x hx z hz => mem_bx.mpr (lev_transitive (V := V) b x (mem_bx.mp hx) z hz)
      have := hj.trans tB _ (hj.mem.mp (mem_bx.mpr h2 : x.1 ∈ (bxe V hδ hb).1)) y hx
      have this : y ∈ (j (bxe V hδ hb)).1 := this
      rw [f2 ⟨b, hb⟩] at this
      exact lev_mono (flt ⟨b, hb⟩).le (mem_bx.mp this)
    · intro hy
      obtain ⟨b, hb, h2⟩ := mem_lev.mp hy
      obtain ⟨x, hx⟩ := up b hb
      exact tT _ (j (bxe V hδ x.2)).2 y (by rw [f2 x]; exact mem_bx.mpr (mem_lev.mpr ⟨b, hx, h2⟩))
  · rw [← f1 ⟨κ, hκ⟩]; exact image_sub hV hκ hT hj cof

include hκ tT hT cof in
/-- **The image of a normal measure is a normal measure** on κ' for the sets and functions in L_δ'[V']. -/
theorem image_normal (H : NormalAt V κ δ) : ∃ δ' κ' : Ordinal.{u}, Order.IsSuccLimit δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ NormalAt V' κ' δ' ∧
    ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ x, ∀ hx : x < δ, f x < δ' ∧ (j (od V hx)).1 = (f x).toZFSet ∧ (j (bxe V hδ hx)).1 = bx V' (f x)) ∧ ∀ x < δ', ∃ y < δ, x < f y := by
  haveI : Fact (Order.IsSuccLimit δ) := ⟨hδ⟩
  obtain ⟨δ', κ', h1, h2, h3, h4, h5, f, h6, h7⟩ := image_level hδ hω hj H.sub hκ tT hT cof
  refine ⟨δ', κ', h1, h2, h3, h4, normalAt_of h5 (h2 ▸ hT) (fun x hx y hy => ?_) ((ord_mem _ _).mpr h3), f, h6, h7⟩
  obtain ⟨a1, l1, m1⟩ := lev_lt h1 hx
  obtain ⟨a2, l2, m2⟩ := lev_lt h1 hy
  obtain ⟨a, ha, k⟩ := h7 _ (max_lt l1 l2)
  obtain ⟨b₀, hb₀, N⟩ := nrm_of H hκ ha
  have hb := max_lt hb₀ ha
  have N := N (max b₀ a) (le_max_left _ _) hb
  have N' := (uf_nrm.transfer hj ![od V hκ, bxe V hδ ha, bxe V hδ hb]).mp N
  have N' : Nrm V' (j (od V hκ)).1 (j (bxe V hδ ha)).1 (j (bxe V hδ hb)).1 := N'
  have mono : a ≤ max b₀ a := le_max_right _ _
  have m3 : x ∈ (j (bxe V hδ ha)).1 := by rw [(h6 a ha).2.2]; exact mem_bx.mpr (lev_mono ((le_max_left _ _).trans k.le) m1)
  have m4 : y ∈ (j (bxe V hδ ha)).1 := by rw [(h6 a ha).2.2]; exact mem_bx.mpr (lev_mono ((le_max_right _ _).trans k.le) m2)
  have sb := ((show Uf.{u} 2 fun _ x => ∀ z ∈ x 0, z ∈ x 1 by uf).transfer hj ![bxe V hδ ha, bxe V hδ hb]).mp fun z hz => mem_bx.mpr (lev_mono mono (mem_bx.mp hz))
  exact ⟨_, _, m3, m4, sb y m4, h4 ▸ N'⟩

omit hω in
/-- **Finite steps are kept.** -/
theorem image_add {β β' : Ordinal.{u}} (hβ : β < δ) (e : (j (od V hβ)).1 = β'.toZFSet) (n : ℕ) : ∃ h : β + n < δ, (j (od V h)).1 = (β' + n).toZFSet := by
  induction n with
  | zero =>
    have e0 : β + ((0 : ℕ) : Ordinal.{u}) = β := by simp
    have h : β + ((0 : ℕ) : Ordinal.{u}) < δ := by rw [e0]; exact hβ
    refine ⟨h, ?_⟩
    rw [show od V h = od V hβ from Subtype.ext (congrArg Ordinal.toZFSet e0), e]; simp
  | succ n ih =>
    obtain ⟨h, k⟩ := ih
    have e0 : β + ((n+1 : ℕ) : Ordinal.{u}) = Order.succ (β + n) := by rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
    have e1 : β' + ((n+1 : ℕ) : Ordinal.{u}) = Order.succ (β' + n) := by rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
    have h' : β + ((n+1 : ℕ) : Ordinal.{u}) < δ := by rw [e0]; exact hδ.succ_lt h
    refine ⟨h', ?_⟩
    rw [show od V h' = od V (hδ.succ_lt h) from Subtype.ext (congrArg Ordinal.toZFSet e0), image_succ hδ hj h k, e1]
end Image

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
