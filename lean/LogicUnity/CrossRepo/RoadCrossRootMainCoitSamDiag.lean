import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamHull
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakSize

/-!
# Two small levels with the same κ need not be comparable

`SmL W ξ d`: L_d[W] is a small level at ξ: ξ < d < ξ⁺, d ample, W normal on ξ at d, all iterates along well-orders well-founded.
`disagree`: U is a normal measure on all subsets of κ with the family V, and each subset of κ × κ is in some L_a[V]. **Then there are ξ < κ, two small levels L_d[W], L_d'[W'] at the same ξ, and a set y ⊆ ξ in both with y ∈ W and y ∉ W'.**
So neither is an initial part of the other (`not_initial`).

The proof is a diagonal argument. Suppose that small levels at the same ξ < κ always agree. Let R(ξ, A) be the sets that are in all small levels at ξ to which A belongs; there are at most #ξ of them, listed as g(ξ, η), η < ξ. By recursion let C code
the relation η ∈ g(ξ, η), where A is the part of C below ξ. The set r of all η < κ with "η ∉ g(ξ, η) for almost all ξ" is defined from C and V. For almost all ξ there is a small level at ξ that is a copy of a part of L_δ[V], and in it, so in all
small levels with the part of C, the same definition gives r ∩ ξ. So r ∩ ξ = g(ξ, h(ξ)), h(ξ) < ξ, and h is constant almost everywhere, with value ζ. Then ζ ∈ r iff ζ ∉ r.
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

/-- **A small level at ξ.** -/
structure SmL (W : Set ZFSet.{u}) (ξ d : Ordinal.{u}) : Prop where
  lt : ξ < d
  card : d.card ≤ ξ.card
  ample : Ample d
  normal : NormalAt W ξ d
  wf : WfAll W ξ d

/-! ### Copies of a normal measure -/

section Copy
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) (l : LongC (place c) (typeLT A))
include l

/-- **The small level at ξ**, for ξ as in `closed_ae`, and for ξ = κ. -/
theorem small_at {P : Set (Lev (ofZ U) (typeLT A))} (cP : P.Countable) {ξ : Ordinal.{u}} (inf : ω ≤ ξ) (ξκ : ξ ≤ place c) (cl : ∀ a < place c, a.toZFSet ∈ Sp (Gn P ξ) → a < ξ) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (ofZ U) (typeLT A)), EMap W d (ofZ U) (typeLT A) J ∧ SmL W ξ d ∧ W ⊆ Lev W d ∧
      (∃ k : ξ < d, (J ⟨ξ.toZFSet, (ord_mem _ _).mpr k⟩).1 = (place c).toZFSet) ∧ (∀ x : Lev W d, x.1 ∈ ξ.toZFSet → (J x).1 = x.1) ∧ ∀ y : Lev (ofZ U) (typeLT A), y ∈ range J ↔ y.1 ∈ Sp (Gn P ξ) := by
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨W, d, J, h, -, Ld, cd, N, WL, ⟨kd, hk⟩, fx, rg⟩ := level_at hE (typein_lt_type _ c) H cP inf ξκ cl
  refine ⟨W, d, J, h, ⟨kd, cd, (h.long Ld LE H.sub kd hk l).ample, N, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩, WL, ⟨kd, hk⟩, fx, rg⟩
  subst eA ec
  exact wf_down hE H hE' H' h (Subtype.ext hk) I (siter_wf_of_common hE H I fun S hS => by
    choose Y h1 _ h2 using hS
    obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
    exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)

end Copy

/-! ### Sections of a set of pairs -/

/-- The ζ ∈ k with (ζ, η) ∉ C. -/
def Sq (k C η : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun ζ => ZFSet.pair ζ η ∉ C) k

theorem mem_sq {k C η z : ZFSet.{u}} : z ∈ Sq k C η ↔ z ∈ k ∧ ZFSet.pair z η ∉ C := ZFSet.mem_sep

theorem uf_sq {n : ℕ} (s k C η : Fin n) : UF.{u} n fun _ _ v => (v s).1 = Sq (v k).1 (v C).1 (v η).1 := by
  refine (UF.all (Q := fun V δ (v : Fin n → Lev V δ) (z : Lev V δ) => z.1 ∈ (v s).1 ↔ z.1 ∈ (v k).1 ∧ ¬ ZFSet.pair z.1 (v η).1 ∈ (v C).1)
    ((UF.mem (Fin.last n) s↟).iff ((UF.mem (Fin.last n) k↟).and (UF.at C↟ (Fin.last n) η↟).not))).congr fun V δ _ v => ?_
  have t := lev_transitive (V := V) δ
  constructor
  · intro e z; rw [e]; exact mem_sq
  · intro h
    ext z
    rw [mem_sq]
    exact ⟨fun hz => (h ⟨z, t _ (v s).2 _ hz⟩).mp hz, fun hz => (h ⟨z, t _ (v k).2 _ hz.1⟩).mpr hz⟩

theorem sq_lev {W : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d) {k C η : ZFSet.{u}} (hk : k ∈ Lev W d) (hC : C ∈ Lev W d) (hη : η ∈ Lev W d) : Sq k C η ∈ Lev W d := by
  have gen : ∀ x ∈ Lev W d, ∃ b < d, x ∈ Lev W b := fun x hx => by
    rw [lev_limit hd] at hx
    simpa only [mem_iUnion, mem_Iio, exists_prop] using hx
  obtain ⟨b1, l1, m1⟩ := gen k hk
  obtain ⟨b2, l2, m2⟩ := gen C hC
  obtain ⟨b3, l3, m3⟩ := gen η hη
  let b := max (max b1 b2) b3
  have t := lev_transitive (V := W) b
  have n1 : k ∈ Lev W b := lev_mono ((le_max_left _ _).trans (le_max_left _ _)) m1
  have n2 : C ∈ Lev W b := lev_mono ((le_max_right _ _).trans (le_max_left _ _)) m2
  have n3 : η ∈ Lev W b := lev_mono (le_max_right _ _) m3
  obtain ⟨y, hy, e⟩ := Dl.cut (V := W) (a := b) (Q := fun z => z ∈ k ∧ ¬ ZFSet.pair z η ∈ C) ((Dl.memc n1 0).and
    (((((Dl.at t ((Fin.last 1)↟) (((0 : Fin 1)↟)↟) (Fin.last 2)).fix (⟨η, n3⟩ : Lev W b)).fix (⟨C, n2⟩ : Lev W b)).congr fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]).not))
  have : Sq k C η = y := by
    ext z
    rw [mem_sq, e]
    exact ⟨fun h => ⟨t _ n1 _ h.1, h⟩, fun h => h.2⟩
  rw [this]
  exact lev_mono (hd.succ_lt (max_lt (max_lt l1 l2) l3)).le hy

/-- The η ∈ k with a large section. -/
def Rr (W : Set ZFSet.{u}) (k C : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun η => Sq k C η ∈ W) k

theorem rr_lev {W : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Ample d) {k C : ZFSet.{u}} (hk : k ∈ Lev W d) (hC : C ∈ Lev W d) : Rr W k C ∈ Lev W d := by
  have d0 : 0 < d := pos_of_gt (rank_lt hk)
  have L := (hd.closed d0).limit
  have gen : ∀ x ∈ Lev W d, ∃ b < d, x ∈ Lev W b := fun x hx => by
    rw [lev_limit L] at hx
    simpa only [mem_iUnion, mem_Iio, exists_prop] using hx
  obtain ⟨b1, l1, m1⟩ := gen k hk
  obtain ⟨b2, l2, m2⟩ := gen C hC
  obtain ⟨b, h1, h2, h3⟩ := hd.lt_closed (max_lt l1 l2)
  have t := lev_transitive (V := W) b
  have n1 : k ∈ Lev W b := lev_mono ((le_max_left _ _).trans h1.le) m1
  have n2 : C ∈ Lev W b := lev_mono ((le_max_right _ _).trans h1.le) m2
  have U : UF.{u} 3 fun V δ v => (v 2).1 ∈ (v 0).1 ∧ ∃ s : Lev V δ, s.1 = Sq (v 0).1 (v 1).1 (v 2).1 ∧ s.1 ∈ V :=
    (UF.mem 2 0).and (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (s : Lev V δ) => s.1 = Sq (v 0).1 (v 1).1 (v 2).1 ∧ s.1 ∈ V) ((uf_sq 3 0 1 2).and (UF.big 3)))
  obtain ⟨φ, hφ⟩ := U
  obtain ⟨y, hy, e⟩ := lev_cut (V := W) (a := b) φ ![⟨k, n1⟩, ⟨C, n2⟩]
  have : Rr W k C = y := by
    ext z
    rw [e, Rr, ZFSet.mem_sep]
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨t _ n1 _ h4, (hφ W b h3.limit _).mp ⟨h4, ⟨_, sq_lev h3.limit n1 n2 (t _ n1 _ h4)⟩, rfl, h5⟩⟩
    · rintro ⟨h4, h5⟩
      obtain ⟨h6, ⟨s, hs⟩, h7, h8⟩ := (hφ W b h3.limit _).mpr h5
      have h7 : s = Sq k C z := h7
      exact ⟨h6, h7 ▸ h8⟩
  rw [this]
  exact lev_mono (L.succ_lt h2).le hy

/-! ### The lists -/

/-- The sets that are in all small levels at ξ to which A belongs. -/
def Rs (ξ : Ordinal.{u}) (A : ZFSet.{u}) : Set ZFSet.{u} := {z | ∀ W d, SmL W ξ d → A ∈ Lev W d → z ∈ Lev W d}

/-- **There are at most #ξ of them.** -/
theorem exists_list : ∃ g : Ordinal.{u} → ZFSet.{u} → Ordinal.{u} → ZFSet.{u}, ∀ ξ A, ω ≤ ξ → (∃ W d, SmL W ξ d ∧ A ∈ Lev W d) → ∀ z ∈ Rs ξ A, ∃ η < ξ, g ξ A η = z := by
  have : ∀ (ξ : Ordinal.{u}) (A : ZFSet.{u}), ∃ g : Ordinal.{u} → ZFSet.{u}, ω ≤ ξ → (∃ W d, SmL W ξ d ∧ A ∈ Lev W d) → ∀ z ∈ Rs ξ A, ∃ η < ξ, g η = z := by
    intro ξ A
    by_cases k : ω ≤ ξ ∧ ∃ W d, SmL W ξ d ∧ A ∈ Lev W d
    swap
    · exact ⟨fun _ => ∅, fun h1 h2 => absurd ⟨h1, h2⟩ k⟩
    obtain ⟨inf, W, d, h, hA⟩ := k
    have : Infinite ξ.ToType := by rw [Cardinal.infinite_iff, Cardinal.mk_toType]; simpa using Ordinal.card_le_card inf
    obtain ⟨f, hf⟩ := few_lev (Ω := ξ.ToType) W d (by rw [Cardinal.mk_toType]; exact h.card)
    refine ⟨fun η => if k : η < ξ then f (ToType.mk ⟨η, k⟩) else ∅, fun _ _ z hz => ?_⟩
    obtain ⟨x, hx⟩ := hf (hz W d h hA)
    refine ⟨(ToType.mk.symm x).1, (ToType.mk.symm x).2, ?_⟩
    exact (dif_pos (show (ToType.mk.symm x).1 < ξ from (ToType.mk.symm x).2)).trans ((congrArg f (ToType.mk.apply_symm_apply x)).trans hx)
  choose g hg using this
  exact ⟨g, hg⟩

/-- The pairs (ζ, η) with ζ < ξ and η ∈ t ζ, in κ × κ. -/
noncomputable def Cc (κ : Ordinal.{u}) (t : Ordinal.{u} → Set Ordinal.{u}) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ ζ < ξ, ∃ η ∈ t ζ, p = ZFSet.pair ζ.toZFSet η.toZFSet) (κ.toZFSet.prod κ.toZFSet)

theorem pair_cc {κ ξ ζ η : Ordinal.{u}} {t : Ordinal.{u} → Set Ordinal.{u}} (ht : ∀ ζ, ∀ η ∈ t ζ, η < ζ) (ξκ : ξ ≤ κ) :
    ZFSet.pair ζ.toZFSet η.toZFSet ∈ Cc κ t ξ ↔ ζ < ξ ∧ η ∈ t ζ := by
  rw [Cc, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, ζ', h1, η', h2, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    obtain rfl := Ordinal.toZFSet_injective e1
    obtain rfl := Ordinal.toZFSet_injective e2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (h1.trans_le ξκ), Ordinal.toZFSet_mem_toZFSet_iff.mpr ((ht _ _ h2).trans (h1.trans_le ξκ))⟩, ζ, h1, η, h2, rfl⟩

/-- **The recursion.** -/
theorem exists_t (κ : Ordinal.{u}) (g : Ordinal.{u} → ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) :
    ∃ t : Ordinal.{u} → Set Ordinal.{u}, ∀ ξ, t ξ = {η | η < ξ ∧ η.toZFSet ∈ g ξ (Cc κ t ξ) η} := by
  let G : ∀ ξ : Ordinal.{u}, (∀ ζ, ζ < ξ → Set Ordinal.{u}) → Set Ordinal.{u} := fun ξ f =>
    {η | η < ξ ∧ η.toZFSet ∈ g ξ (Cc κ (fun ζ => {η | ∃ h : ζ < ξ, η ∈ f ζ h}) ξ) η}
  refine ⟨(wellFounded_lt (α := Ordinal.{u})).fix G, fun ξ => ?_⟩
  rw [WellFounded.fix_eq]
  have : Cc κ (fun ζ => {η | ∃ _ : ζ < ξ, η ∈ (wellFounded_lt (α := Ordinal.{u})).fix G ζ}) ξ = Cc κ ((wellFounded_lt (α := Ordinal.{u})).fix G) ξ := by
    ext p
    simp only [Cc, ZFSet.mem_sep]
    refine and_congr_right fun _ => exists_congr fun ζ => and_congr_right fun h => exists_congr fun η => and_congr_left fun _ => ?_
    exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨h, k⟩⟩
  simp only [G, this]

/-! ### The theorem -/

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) (l : LongC (place c) (typeLT A))
include l

/-- **Two small levels at one ξ < κ that disagree.** -/
theorem disagree (hyp : ∀ y, y ⊆ (place c).toZFSet.prod (place c).toZFSet → y ∈ Lev (ofZ U) (typeLT A)) :
    ∃ ξ < place c, ω ≤ ξ ∧ ∃ W d W' d', SmL W ξ d ∧ SmL W' ξ d' ∧ ∃ y ⊆ ξ.toZFSet, y ∈ Lev W d ∧ y ∈ Lev W' d' ∧ y ∈ W ∧ y ∉ W' := by
  by_contra no
  have agree : ∀ ξ < place c, ω ≤ ξ → ∀ W d W' d', SmL W ξ d → SmL W' ξ d' → ∀ y, y ∈ Lev W d → y ∈ Lev W' d' → y ∈ W → y ∈ W' := by
    intro ξ h1 h2 W d W' d' s s' y m m' hy
    by_contra hn
    exact no ⟨ξ, h1, h2, W, d, W', d', s, s', y, s.normal.sub y hy, m, m', hy, hn⟩
  let κ := place c
  have hE := l.ample
  have LE := (hE.closed (pos_type c)).limit
  have κE : κ < typeLT A := typein_lt_type _ c
  obtain ⟨g, hg⟩ := exists_list.{u}
  obtain ⟨t, et⟩ := exists_t κ g
  have ht : ∀ ζ, ∀ η ∈ t ζ, η < ζ := fun ζ η h => by rw [et] at h; exact h.1
  let C := Cc κ t κ
  have hC : C ∈ Lev (ofZ U) (typeLT A) := hyp C fun z hz => (ZFSet.mem_sep.mp hz).1
  let C' : Lev (ofZ U) (typeLT A) := ⟨C, hC⟩
  have kE : κ.toZFSet ∈ Lev (ofZ U) (typeLT A) := (ord_mem _ _).mpr κE
  let r := Rr (ofZ U) κ.toZFSet C
  -- sections in the measure
  have sec (η : Ordinal.{u}) : Sq κ.toZFSet C η.toZFSet ∈ ofZ U ↔ {x : Iio c | η ∉ t (place x.1)} ∈ U.U := by
    have e : {x : Iio c | (place x.1).toZFSet ∈ Sq κ.toZFSet C η.toZFSet} = {x : Iio c | η ∉ t (place x.1)} := by
      ext x
      have h1 : place x.1 < κ := place_lt.mpr x.2
      rw [mem_setOf_eq, mem_sq, pair_cc ht le_rfl]
      exact ⟨fun h k => h.2 ⟨h1, k⟩, fun h => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr h1, fun k => h k.2⟩⟩
    refine ⟨fun h => e ▸ h.2, fun h => ⟨fun z hz => (mem_sq.mp hz).1, e ▸ h⟩⟩
  -- the part of r below ξ is on the list
  have G := closed_ae U (countable_singleton C')
  have st (x : Iio c) (hx : ω ≤ place x.1 ∧ ∀ a < place c, a.toZFSet ∈ Sp (Gn {C'} (place x.1)) → a < place x.1) :
      ∃ η < place x.1, ∀ ζ < place x.1, ζ.toZFSet ∈ g (place x.1) (Cc κ t (place x.1)) η ↔ ζ.toZFSet ∈ r := by
    obtain ⟨inf, cl⟩ := hx
    have ξκ : place x.1 < κ := place_lt.mpr x.2
    obtain ⟨W, d, J, h, s, -, ⟨kd, hk⟩, fx, rg⟩ := small_at U l (countable_singleton C') inf ξκ.le cl
    have Ld := (s.ample.closed (pos_of_gt s.lt)).limit
    have tW := lev_transitive (V := W) d
    have tV := lev_transitive (V := ofZ U) (typeLT A)
    let ξ' : Lev W d := ⟨(place x.1).toZFSet, (ord_mem _ _).mpr kd⟩
    have hk : (J ξ').1 = κ.toZFSet := hk
    have ol {a : Ordinal.{u}} (ha : a < place x.1) : a.toZFSet ∈ Lev W d := (ord_mem _ _).mpr (ha.trans kd)
    have fo {a : Ordinal.{u}} (ha : a < place x.1) : (J ⟨a.toZFSet, ol ha⟩).1 = a.toZFSet := fx _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    -- C goes down to its part
    obtain ⟨C0, eC⟩ := (rg C').mpr (Sp.self (.inl rfl))
    have eC1 : (J C0).1 = C := congrArg Subtype.val eC
    have pr {ζ η : Ordinal.{u}} (h1 : ζ < place x.1) (h2 : η < place x.1) : ZFSet.pair ζ.toZFSet η.toZFSet ∈ C0.1 ↔ ZFSet.pair ζ.toZFSet η.toZFSet ∈ C := by
      have := h.uf Ld LE (UF.at (0 : Fin 3) 1 2) ![C0, ⟨_, ol h1⟩, ⟨_, ol h2⟩]
      have : ZFSet.pair ζ.toZFSet η.toZFSet ∈ C0.1 ↔ ZFSet.pair (J ⟨_, ol h1⟩).1 (J ⟨_, ol h2⟩).1 ∈ (J C0).1 := this
      rwa [fo h1, fo h2, eC1] at this
    have e0 : C0.1 = Cc κ t (place x.1) := by
      have U1 : UF.{u} 2 fun V δ v => ∀ p : Lev V δ, p.1 ∈ (v 0).1 → ∃ a b : Lev V δ, p.1 = ZFSet.pair a.1 b.1 ∧ a.1 ∈ (v 1).1 ∧ b.1 ∈ (v 1).1 :=
        UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (p : Lev V δ) => p.1 ∈ (v 0).1 → ∃ a b : Lev V δ, p.1 = ZFSet.pair a.1 b.1 ∧ a.1 ∈ (v 1).1 ∧ b.1 ∈ (v 1).1) ((UF.mem 2 0).imp
          (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (a : Lev V δ) => ∃ b : Lev V δ, (v 2).1 = ZFSet.pair a.1 b.1 ∧ a.1 ∈ (v 1).1 ∧ b.1 ∈ (v 1).1)
            (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (b : Lev V δ) => (v 2).1 = ZFSet.pair (v 3).1 b.1 ∧ (v 3).1 ∈ (v 1).1 ∧ b.1 ∈ (v 1).1) ((UF.pair 2 3 4).and ((UF.mem 3 1).and (UF.mem 4 1))))))
      have dn := (h.uf Ld LE U1 ![C0, ξ']).mpr (by
        intro p hp
        have hp : p.1 ∈ (J C0).1 := hp
        change ∃ a b : Lev (ofZ U) (typeLT A), p.1 = ZFSet.pair a.1 b.1 ∧ a.1 ∈ (J ξ').1 ∧ b.1 ∈ (J ξ').1
        rw [eC1] at hp
        rw [hk]
        obtain ⟨-, ζ, h1, η, h2, e⟩ := ZFSet.mem_sep.mp hp
        have h3 := (ht _ _ h2).trans h1
        exact ⟨⟨_, (ord_mem _ _).mpr (h1.trans κE)⟩, ⟨_, (ord_mem _ _).mpr (h3.trans κE)⟩, e, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1, Ordinal.toZFSet_mem_toZFSet_iff.mpr h3⟩)
      ext p
      constructor
      · intro hp
        obtain ⟨a, b, e, h1, h2⟩ := dn ⟨p, tW _ C0.2 _ hp⟩ hp
        obtain ⟨ζ, h1, e1⟩ := Ordinal.mem_toZFSet_iff.mp (show a.1 ∈ (place x.1).toZFSet from h1)
        obtain ⟨η, h2, e2⟩ := Ordinal.mem_toZFSet_iff.mp (show b.1 ∈ (place x.1).toZFSet from h2)
        have e : p = ZFSet.pair ζ.toZFSet η.toZFSet := by rw [e1, e2]; exact e
        rw [e] at hp ⊢
        exact (pair_cc ht ξκ.le).mpr ⟨h1, ((pair_cc ht le_rfl).mp ((pr h1 h2).mp hp)).2⟩
      · intro hp
        obtain ⟨-, ζ, h1, η, h2, e⟩ := ZFSet.mem_sep.mp hp
        rw [e]
        exact (pr h1 ((ht _ _ h2).trans h1)).mpr ((pair_cc ht le_rfl).mpr ⟨h1.trans ξκ, h2⟩)
    have mC : Cc κ t (place x.1) ∈ Lev W d := e0 ▸ C0.2
    -- the same sections are large
    have sm {ζ : Ordinal.{u}} (hζ : ζ < place x.1) : Sq (place x.1).toZFSet (Cc κ t (place x.1)) ζ.toZFSet ∈ W ↔ Sq κ.toZFSet C ζ.toZFSet ∈ ofZ U := by
      have m := sq_lev Ld ξ'.2 mC (ol hζ)
      have h1 := (h.uf Ld LE (uf_sq (0 : Fin 4) 1 2 3) ![⟨_, m⟩, ξ', C0, ⟨_, ol hζ⟩]).mp (by
        change Sq ξ'.1 (Cc κ t (place x.1)) ζ.toZFSet = Sq ξ'.1 C0.1 ζ.toZFSet
        rw [e0])
      have h1 : (J ⟨_, m⟩).1 = Sq (J ξ').1 (J C0).1 (J ⟨_, ol hζ⟩).1 := h1
      rw [hk, eC1, fo hζ] at h1
      rw [← h1]; exact h.big ⟨_, m⟩
    -- so the part of r is in all small levels with the part of C
    have mem : Rr W (place x.1).toZFSet (Cc κ t (place x.1)) ∈ Rs (place x.1) (Cc κ t (place x.1)) := by
      intro W' d' s' m'
      have k' : (place x.1).toZFSet ∈ Lev W' d' := (ord_mem _ _).mpr s'.lt
      have : Rr W (place x.1).toZFSet (Cc κ t (place x.1)) = Rr W' (place x.1).toZFSet (Cc κ t (place x.1)) := by
        ext z
        simp only [Rr, ZFSet.mem_sep]
        refine and_congr_right fun hz => ?_
        have m1 := sq_lev Ld ξ'.2 mC (tW _ ξ'.2 _ hz)
        have m2 := sq_lev (s'.ample.closed (pos_of_gt s'.lt)).limit k' m' (lev_transitive _ _ k' _ hz)
        exact ⟨agree _ ξκ inf W d W' d' s s' _ m1 m2, agree _ ξκ inf W' d' W d s' s _ m2 m1⟩
      rw [this]
      exact rr_lev s'.ample k' m'
    obtain ⟨η, hη, e⟩ := hg _ _ inf ⟨W, d, s, mC⟩ _ mem
    refine ⟨η, hη, fun ζ hζ => ?_⟩
    rw [e, Rr, ZFSet.mem_sep, sm hζ]
    refine Iff.trans ?_ ZFSet.mem_sep.symm
    exact ⟨fun h => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hζ.trans ξκ), h.2⟩, fun h => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ, h.2⟩⟩
  -- the position is constant
  choose! f hf using st
  obtain ⟨x0, -⟩ := U.U.nonempty_of_mem G
  have ex (x : Iio c) : ∃ y : Iio c, (x ∈ {x : Iio c | ω ≤ place x.1 ∧ ∀ a < place c, a.toZFSet ∈ Sp (Gn {C'} (place x.1)) → a < place x.1}) → place y.1 = f x := by
    by_cases hx : x ∈ {x : Iio c | ω ≤ place x.1 ∧ ∀ a < place c, a.toZFSet ∈ Sp (Gn {C'} (place x.1)) → a < place x.1}
    · obtain ⟨y, hy⟩ := below ((hf x hx).1.trans (place_lt.mpr x.2)); exact ⟨y, fun _ => hy⟩
    · exact ⟨x0, fun h => absurd h hx⟩
  choose y hy using ex
  obtain ⟨z, hz⟩ := press U G y fun x hx => (place_lt.mp ((hy x hx).trans_lt (hf x hx).1) : (y x).1 < x.1)
  have D := Filter.inter_mem hz (U.tail z)
  have key : ∀ x ∈ {x | x ∈ {x : Iio c | ω ≤ place x.1 ∧ ∀ a < place c, a.toZFSet ∈ Sp (Gn {C'} (place x.1)) → a < place x.1} ∧ y x = z} ∩ Ioi z, place z.1 ∈ t (place x.1) ↔ (place z.1).toZFSet ∈ r := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    have h4 : place z.1 < place x.1 := place_lt.mpr h3
    have h5 : f x = place z.1 := by rw [← hy x h1, h2]
    rw [et, mem_setOf_eq, ← (hf x h1).2 _ h4, h5]
    exact ⟨fun h => h.2, fun h => ⟨h4, h⟩⟩
  have mr : (place z.1).toZFSet ∈ r ↔ {x : Iio c | place z.1 ∉ t (place x.1)} ∈ U.U := by
    rw [← sec]
    exact ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr z.2), h⟩⟩
  by_cases hr : (place z.1).toZFSet ∈ r
  · obtain ⟨x, h1, h2⟩ := U.U.nonempty_of_mem (Filter.inter_mem D (mr.mp hr))
    exact h2 ((key x h1).mpr hr)
  · exact hr (mr.mpr (Filter.mem_of_superset D fun x hx k => hr ((key x hx).mp k)))

end Main

/-! ### The form without a longer order -/

section Form
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The family of a normal measure on Ω, as sets of ordinals below the type of Ω. -/
def fam (U : NormalMeasure Ω) : Set ZFSet.{u} := {y | y ⊆ (typeLT Ω).toZFSet ∧ {x : Ω | (place x).toZFSet ∈ y} ∈ U.U}

theorem place_iso {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (e : Ω ≃o Iio c) (x : Ω) : place (e x).1 = place x := by
  let f : InitialSeg (α := Ω) (β := A) (· < ·) (· < ·) := ⟨⟨⟨fun x => (e x).1, fun x y h => e.injective (Subtype.ext h)⟩, fun {x y} => e.lt_iff_lt⟩, fun x b h => ⟨e.symm ⟨b, lt_trans h (e x).2⟩, by simp⟩⟩
  exact Ordinal.typein_apply f x

/-- A long order with Ω as an initial part, on which the hierarchy has all these sets. -/
theorem exists_long (U : NormalMeasure Ω) (hyp : ∀ y, y ⊆ (typeLT Ω).toZFSet.prod (typeLT Ω).toZFSet → ∃ a, y ∈ Lev (fam U) a) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (U' : NormalMeasure (Iio c)), place c = typeLT Ω ∧ ofZ U' = fam U ∧ LongC (place c) (typeLT A) ∧
      ∀ y, y ⊆ (place c).toZFSet.prod (place c).toZFSet → y ∈ Lev (ofZ U') (typeLT A) := by
  let κ := typeLT Ω
  let D : Set (Ω × Ω) → ZFSet.{u} := fun S => ZFSet.sep (fun p => ∃ x ∈ S, p = ZFSet.pair (place x.1).toZFSet (place x.2).toZFSet) (κ.toZFSet.prod κ.toZFSet)
  choose a ha using fun S => hyp (D S) fun z hz => (ZFSet.mem_sep.mp hz).1
  have all : ∀ y, y ⊆ κ.toZFSet.prod κ.toZFSet → y ∈ Lev (fam U) (⨆ S, a S) := by
    intro y hy
    have : y = D {x | ZFSet.pair (place x.1).toZFSet (place x.2).toZFSet ∈ y} := by
      ext p
      rw [ZFSet.mem_sep]
      constructor
      · intro hp
        obtain ⟨u, hu, v, hv, e⟩ := ZFSet.mem_prod.mp (hy hp)
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
        obtain ⟨x, rfl⟩ := place_onto (A := Ω) ho
        obtain ⟨x', rfl⟩ := place_onto (A := Ω) ho'
        subst e; exact ⟨hy hp, (x, x'), hp, rfl⟩
      · rintro ⟨-, x, hx, rfl⟩; exact hx
    rw [this]
    exact lev_mono (Ordinal.le_iSup a _) (ha _)
  obtain ⟨μ, h1, h2⟩ := exists_limit (max (max #Ω ℵ₀) (⨆ S, a S).card)
  let A := μ.ord.ToType
  have tA : typeLT A = μ.ord := Ordinal.type_toType _
  have m0 : ℵ₀ < μ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1
  have hΩ : typeLT Ω < μ.ord := Cardinal.lt_ord.mpr (by rw [Ordinal.card_type]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1)
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by rw [tA]; exact hΩ)
  obtain ⟨e0⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm.trans (type_below c).symm)
  let e : Ω ≃o Iio c := OrderIso.ofRelIsoLT e0
  let U' : NormalMeasure (Iio c) := U.along e
  have ef : ofZ U' = fam U := by
    ext y
    change (y ⊆ (place c).toZFSet ∧ e ⁻¹' {x : Iio c | (place x.1).toZFSet ∈ y} ∈ U.U) ↔ _
    rw [hc]
    have : e ⁻¹' {x : Iio c | (place x.1).toZFSet ∈ y} = {x : Ω | (place x).toZFSet ∈ y} := by
      ext x; simp only [mem_preimage, mem_setOf_eq, place_iso]
    rw [this]; rfl
  have l : LongC (place c) (typeLT A) := by rw [tA]; exact long_card m0 h2 (hc ▸ hΩ)
  refine ⟨A, inferInstance, inferInstance, c, U', hc, ef, l, fun y hy => ?_⟩
  rw [ef]
  refine lev_mono ?_ (all y (by rwa [hc] at hy))
  rw [tA]; exact (Cardinal.lt_ord.mpr ((le_max_right _ _).trans_lt h1)).le

/-- **Small levels at the same ξ need not be comparable.** U is a normal measure on all subsets of the well-ordered set Ω, of type κ, and V is its family of subsets of κ. Each subset of κ × κ is in the hierarchy L[V] (for example, because each set is). Then there
are ξ < κ, small levels L_d[W] and L_d'[W'] at ξ, and y ⊆ ξ in both that is large for W and not for W'. -/
theorem levels_disagree (U : NormalMeasure Ω) (hyp : ∀ y, y ⊆ (typeLT Ω).toZFSet.prod (typeLT Ω).toZFSet → ∃ a, y ∈ Lev (fam U) a) :
    ∃ ξ < typeLT Ω, ω ≤ ξ ∧ ∃ W d W' d', SmL W ξ d ∧ SmL W' ξ d' ∧ ∃ y ⊆ ξ.toZFSet, y ∈ Lev W d ∧ y ∈ Lev W' d' ∧ y ∈ W ∧ y ∉ W' := by
  obtain ⟨A, _, _, c, U', hc, -, l, h⟩ := exists_long U hyp
  rw [← hc]; exact disagree U' l h

end Form

/-- **Neither is an initial part of the other**: not even on the common levels are the large sets the same. -/
theorem not_initial {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} {y : ZFSet.{u}} (h : y ∈ Lev W d) (h' : y ∈ Lev W' d') (k : y ∈ W) (k' : y ∉ W') :
    ¬ ∀ a ≤ min d d', Lev W a = Lev W' a ∧ ∀ y ∈ Lev W a, y ∈ W ↔ y ∈ W' := fun no => by
  obtain ⟨-, h2⟩ := no _ le_rfl
  refine k' ((h2 y ?_).mp k)
  rcases le_total d d' with l | l
  · rwa [min_eq_left l]
  · rw [min_eq_right l, (no d' (le_min l le_rfl)).1]; exact h'

end Sam
end LogicUnity.CrossRepo.MainCoitPart
