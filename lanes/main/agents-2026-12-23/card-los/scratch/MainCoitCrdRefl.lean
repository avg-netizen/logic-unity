import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdCard
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbDef

/-!
# A singular cardinal δ of the same cofinality as κ where Łoś's theorem holds

`sing_refl`: θ is a regular uncountable limit cardinal, B a well-order without a last element, #B < θ. Then there are cardinals μ < θ, above each ordinal below θ, that are the limit of a strictly
increasing sequence of length B, such that L_μ[V] reflects each formula. V is any class.

`sing_los`: so, if V is normal on κ < θ at all levels, **there is a cardinal δ with κ < δ < θ, the limit of an increasing sequence of length κ, where Łoś's theorem holds for all formulas** and
M → M_I is elementary. So the cofinality of δ does not decide the question, not even if every set is in some L_d[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Sing
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
include r h

/-- One function for all formulas. -/
theorem closing_all (V : Set ZFSet.{u}) : ∃ G : Ordinal.{u} → Ordinal.{u}, (∀ x < θ.ord, G x < θ.ord) ∧
    ∀ d < θ.ord, Order.IsSuccLimit d → (∀ x < d, ∃ c, x < c ∧ c < d ∧ G c < d) → ∀ (n : ℕ) (φ : F n), Agree V d θ.ord φ := by
  choose G g1 g2 using fun q : (Σ n, F n) => exists_closing r h V q.1 q.2
  have cn : Countable (Σ n, F n) := by have := fun n => fm_countable n; infer_instance
  haveI : Nonempty (Σ n, F n) := ⟨⟨0, bot'⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Σ n, F n)
  refine ⟨fun x => ⨆ i : ULift.{u} ℕ, G (f i.down) x, fun x hx => iSup_lt_of_lt_cof (by rw [r.cof_ord]; simpa using h) fun i => g1 _ x hx, fun d hd l k n φ => ?_⟩
  obtain ⟨i, hi⟩ := hf ⟨n, φ⟩
  have := g2 (f i) d hd l fun x hx => by
    obtain ⟨c, c1, c2, c3⟩ := k x hx
    exact ⟨c, c1, c2, (Ordinal.le_iSup (fun i : ULift.{u} ℕ => G (f i.down) c) ⟨i⟩).trans_lt c3⟩
  rw [hi] at this; exact this

/-- **Singular reflecting cardinals below a regular limit cardinal.** -/
theorem sing_refl (lim : ∀ ν < θ, Order.succ ν < θ) (V : Set ZFSet.{u}) {B : Type u} [LinearOrder B] [WellFoundedLT B] [Nonempty B] (nm : ∀ b : B, ∃ b', b < b') (hB : #B < θ)
    {a : Ordinal.{u}} (ha : a < θ.ord) :
    ∃ μ : Cardinal.{u}, a < μ.ord ∧ μ < θ ∧ (∃ s : B → Ordinal.{u}, StrictMono s ∧ (∀ b, s b < μ.ord) ∧ ∀ x < μ.ord, ∃ b, x < s b) ∧ Refl V μ.ord := by
  have LE : Order.IsSuccLimit θ.ord := isSuccLimit_ord h.le
  obtain ⟨G, g1, g2⟩ := closing_all r h V
  let CP (d : Ordinal.{u}) : Prop := ∀ x < d, ∃ c, x < c ∧ c < d ∧ G c < d ∧ (Order.succ c.card).ord < d
  have ex (a : Ordinal.{u}) (ha : a < θ.ord) : ∃ d, a < d ∧ d < θ.ord ∧ CP d := by
    obtain ⟨d, d1, d2, d3⟩ := close r h (F := fun x => Order.succ (max x (max (G x) (Order.succ x.card).ord)))
      (fun x hx => ⟨Order.lt_succ_iff.mpr (le_max_left _ _), LE.succ_lt (max_lt hx (max_lt (g1 x hx) (ord_lt_ord.mpr (lim _ (lt_ord.mp hx)))))⟩) ha
    refine ⟨d, d1, d2, fun x hx => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := d3 x hx
    have c3 := (Order.lt_succ _).trans c3
    exact ⟨c, c1, c2, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt c3, ((le_max_right _ _).trans (le_max_right _ _)).trans_lt c3⟩
  choose! pk p1 p2 p3 using ex
  -- the sequence
  let s : B → Ordinal.{u} := wellFounded_lt.fix fun b ih => pk (max a (⨆ x : Iio b, ih x.1 x.2))
  have es (b : B) : s b = pk (max a (⨆ x : Iio b, s x.1)) := wellFounded_lt.fix_eq _ b
  have below' (b : B) (ih : ∀ x < b, s x < θ.ord) : max a (⨆ x : Iio b, s x.1) < θ.ord :=
    max_lt ha (iSup_lt_of_lt_cof (by rw [r.cof_ord]; exact (mk_subtype_le _).trans_lt hB) fun x => ih x.1 x.2)
  have sθ (b : B) : s b < θ.ord := by
    induction b using WellFoundedLT.induction with
    | ind b ih => rw [es]; exact p2 _ (below' b ih)
  have mono : StrictMono s := fun x b l => by
    rw [es b]; exact ((Ordinal.le_iSup (fun x : Iio b => s x.1) ⟨x, l⟩).trans (le_max_right _ _)).trans_lt (p1 _ (below' b fun x _ => sθ x))
  have cp (b : B) : CP (s b) := by rw [es]; exact p3 _ (below' b fun x _ => sθ x)
  have as (b : B) : a < s b := by rw [es]; exact (le_max_left _ _).trans_lt (p1 _ (below' b fun x _ => sθ x))
  let δ : Ordinal.{u} := ⨆ b, s b
  have δθ : δ < θ.ord := iSup_lt_of_lt_cof (by rwa [r.cof_ord]) sθ
  have sδ (b : B) : s b < δ := by obtain ⟨b', l⟩ := nm b; exact (mono l).trans_le (Ordinal.le_iSup s b')
  have un (x) (hx : x < δ) : ∃ b, x < s b := (Ordinal.lt_iSup_iff).mp hx
  have cpδ : CP δ := fun x hx => by
    obtain ⟨b, hb⟩ := un x hx
    obtain ⟨c, c1, c2, c3, c4⟩ := cp b x hb
    exact ⟨c, c1, c2.trans (sδ b), c3.trans (sδ b), c4.trans (sδ b)⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have slim {d : Ordinal.{u}} (h0 : a < d) (hd : CP d) : Order.IsSuccLimit d :=
    ⟨not_isMin_iff.mpr ⟨a, h0⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => by
      obtain ⟨c, c1, c2, -⟩ := hd x hx; exact (Order.succ_le_of_lt c1).trans_lt c2⟩
  have agr {d : Ordinal.{u}} (h0 : a < d) (h1 : d < θ.ord) (hd : CP d) (n : ℕ) (φ : F n) : Agree V d θ.ord φ :=
    g2 d h1 (slim h0 hd) (fun x hx => by obtain ⟨c, c1, c2, c3, -⟩ := hd x hx; exact ⟨c, c1, c2, c3⟩) n φ
  have aδ : a < δ := (as b₀).trans (sδ b₀)
  -- δ is a cardinal
  have eδ : δ.card.ord = δ := by
    refine (ord_card_le δ).eq_of_not_lt fun l => ?_
    obtain ⟨c, c1, -, -, c4⟩ := cpδ _ l
    have h1 : δ.card ≤ c.card := by have := Ordinal.card_le_card c1.le; rwa [card_ord] at this
    exact not_le.mpr c4 (le_of_lt (lt_ord.mpr (Order.lt_succ_of_le h1)))
  refine ⟨δ.card, by rwa [eδ], lt_ord.mp δθ, ⟨s, mono, fun b => by rw [eδ]; exact sδ b, fun x hx => un x (by rwa [eδ] at hx)⟩, ?_⟩
  rw [eδ]
  have key (b : B) (n : ℕ) (φ : F n) : Agree V (s b) δ φ := fun v h1 h2 =>
    (agr (as b) (sθ b) (cp b) n φ v h1 fun i => lev_mono δθ.le (h2 i)).trans (agr aδ δθ cpδ n φ v h2 _).symm
  intro n φ m ψ x hx
  obtain ⟨b, hb⟩ := un x hx
  exact ⟨s b, hb, sδ b, key b n φ, key b m ψ⟩

/-- **Łoś's theorem at a singular cardinal of the cofinality of κ.** θ > κ is a regular limit cardinal, V is normal on κ at all levels. Then there is a cardinal μ, κ < μ < θ, the limit of an
increasing sequence of length κ, such that Łoś's theorem holds for all formulas at δ = μ along every order, and the maps M → M_I are elementary. -/
theorem sing_los (lim : ∀ ν < θ, Order.succ ν < θ) {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (H : ∀ δ, NormalAt V κ δ) (l : κ < θ.ord) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (μ : Cardinal.{u}),
      place c = κ ∧ typeLT A = μ.ord ∧ μ < θ ∧ (∃ s : Iio κ → Ordinal.{u}, StrictMono s ∧ (∀ b, s b < μ.ord) ∧ ∀ x < μ.ord, ∃ b, x < s b) ∧
        ∀ (I : Type u) [LinearOrder I], LosAll hE H I ∧ CstElem hE H I := by
  have tθ : typeLT θ.ord.ToType = θ.ord := type_toType _
  obtain ⟨c₀, hc₀⟩ := place_onto (A := θ.ord.ToType) (l.trans_eq tθ.symm)
  have hE₀ : Ample (typeLT θ.ord.ToType) := by rw [tθ]; exact ample_card h
  have H₀ : NormalAt V (place c₀) (typeLT θ.ord.ToType) := by rw [hc₀]; exact H _
  have L := kap_lim hE₀ H₀
  haveI : Nonempty (Iio c₀) := by obtain ⟨x, -⟩ := below (c := c₀) L.bot_lt; exact ⟨x⟩
  have cB : #(Iio c₀) < θ := by
    have h1 : (typeLT (Iio c₀)).card = #(Iio c₀) := Ordinal.card_type _
    rw [← h1, show typeLT (Iio c₀) = place c₀ from rfl, hc₀]; exact lt_ord.mp l
  obtain ⟨μ, κμ, μθ, ⟨s, s1, s2, s3⟩, R⟩ := sing_refl r h lim V (B := Iio c₀) (fun b => by
    obtain ⟨x, hx⟩ := below (c := c₀) (L.succ_lt (place_lt.mpr b.2))
    exact ⟨x, (place_lt (A := θ.ord.ToType)).mp (by rw [hx]; exact Order.lt_succ _)⟩) cB l
  have inf : ℵ₀ < μ := by
    refine lt_of_le_of_lt ?_ (lt_ord.mp κμ)
    rw [← hc₀]
    simpa using Ordinal.card_le_card (Ordinal.omega0_le_of_isSuccLimit L)
  have tA : typeLT μ.ord.ToType = μ.ord := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := μ.ord.ToType) (κμ.trans_eq tA.symm)
  have hE : Ample (typeLT μ.ord.ToType) := by rw [tA]; exact ample_card inf
  have H' : NormalAt V (place c) (typeLT μ.ord.ToType) := by rw [hc]; exact H _
  have R' : Refl V (typeLT μ.ord.ToType) := by rw [tA]; exact R
  have bx (o : Iio κ) : ∃ x : Iio c₀, place x.1 = o.1 := below (c := c₀) (by rw [hc₀]; exact o.2)
  choose t ht using bx
  refine ⟨μ.ord.ToType, inferInstance, inferInstance, c, hE, H', μ, hc, tA, μθ, ⟨fun o => s (t o), fun o o' l => s1 ((place_lt (A := θ.ord.ToType)).mp (by rw [ht, ht]; exact l)), fun o => s2 _,
    fun x hx => ?_⟩, fun I _ => ⟨R'.los hE H' I, fun n φ x => cst_elem hE H' (R'.unif hE H' I) φ x⟩⟩
  obtain ⟨b, hb⟩ := s3 x hx
  refine ⟨⟨place b.1, hc₀ ▸ place_lt.mpr b.2⟩, ?_⟩
  have : t ⟨place b.1, hc₀ ▸ place_lt.mpr b.2⟩ = b := Subtype.ext (place_inj (ht _))
  exact hb.trans_eq (congrArg s this.symm)

end Sing
end LogicUnity.CrossRepo.MainCoitPart
