import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixLim
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixUp

/-!
# Small levels at almost all ξ < κ have a limit at κ

`exists_lim`: U is a normal measure on all subsets of κ, and for almost all ξ < κ there is given a small level L_{d ξ}[W ξ] at ξ with `LongC ξ (d ξ)`, so that d ξ is a limit of ordinals e > ξ with ω^e = e. Then there is a small level L_d'[W'] at κ, their limit:
if t ξ ⊆ ξ is in L_{d ξ}[W ξ] for almost all ξ, then the set y of the b < κ with b ∈ t ξ for almost all ξ is in L_d'[W'], and y ∈ W' iff t ξ ∈ W ξ for almost all ξ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Sam (SmL)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

/-- A small level has a list of its elements over the points below ξ. -/
theorem exists_list {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (x : Ω) {W : Set ZFSet.{u}} {d : Ordinal.{u}} (h : SmL W (place x) d) (l : LongC (place x) d) :
    ∃ s : Ω → Lev W d, ∀ z, ∃ a < x, s a = z := by
  have inf : ω < place x := Dis.SmG.inf ⟨h.lt, l, h.normal, h.wf⟩
  have c1 : #(Iio x) = (place x).card := card_place x
  have c2 : #(Lev W d) ≤ Cardinal.lift.{u+1} #(Iio x) := by
    rw [c1]
    refine (lev_card W d).trans (max_le ?_ (Cardinal.lift_le.mpr h.card))
    rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card inf.le
  have c3 : Cardinal.lift.{u} #(Lev W d) ≤ Cardinal.lift.{u+1} #(Iio x) := by rwa [Cardinal.lift_id'.{u, u+1}]
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp c3
  haveI : Nonempty (Lev W d) := ⟨⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr (pos_of_gt h.lt)⟩⟩
  refine ⟨fun a => Function.invFun (fun z => (f z).1) a, fun z => ⟨(f z).1, (f z).2, ?_⟩⟩
  exact Function.leftInverse_invFun (f := fun z => (f z).1) (fun a b e => f.injective (Subtype.ext e)) z

section Lim
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {W : Ω → Set ZFSet.{u}} {d : Ω → Ordinal.{u}} {s : ∀ x, Ω → Lev (W x) (d x)} (on : Onto U s)
  (g : ∀ᶠ x in (U.U : Filter Ω), SmL (W x) (place x) (d x) ∧ LongC (place x) (d x))
include on g

/-- **Ordinals below κ have names.** -/
theorem exists_pt (b : Ω) : ∃ c, ∀ᶠ x in (U.U : Filter Ω), (s x c).1 = (place b).toZFSet := by
  refine name U on (Q := fun x z => z.1 = (place b).toZFSet) ?_
  filter_upwards [g, U.tail b] with x h l
  exact ⟨⟨_, (ord_mem _ _).mpr ((place_lt.mpr l).trans h.1.lt)⟩, rfl⟩

theorem rep_pt (b : Ω) : ∀ c, (∀ᶠ x in (U.U : Filter Ω), (s x c).1 = (place b).toZFSet) → rep U s c = (place b).toZFSet := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro c hc
  ext z
  rw [mem_rep]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨b', hb'⟩ := press' U (Q := fun x b' => b' < b ∧ (s x a).1 = (place b').toZFSet) (by
      filter_upwards [hc, h, U.tail b] with x h1 h2 h3
      rw [h1] at h2
      obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp h2
      obtain ⟨b', rfl⟩ := place_onto (A := Ω) (ho.trans (typein_lt_type _ b))
      have l := place_lt.mp ho
      exact ⟨b', l.trans h3, l, e.symm⟩)
    have l := hb'.exists.choose_spec.1
    rw [ih b' l a (hb'.mono fun _ h => h.2)]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l)
  · intro hz
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨b', rfl⟩ := place_onto (A := Ω) (ho.trans (typein_lt_type _ b))
    obtain ⟨a, ha⟩ := exists_pt U on g b'
    refine ⟨a, ?_, ih b' (place_lt.mp ho) a ha⟩
    unfold E; filter_upwards [hc, ha] with x h1 h2
    rw [h1, h2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ho

/-- **Names of sets of ordinals below ξ.** -/
theorem rep_low {a : Ω} (h : ∀ᶠ x in (U.U : Filter Ω), (s x a).1 ⊆ (place x).toZFSet) {z : ZFSet.{u}} : z ∈ rep U s a ↔ ∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ (s x a).1 := by
  rw [mem_rep]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, hb⟩ := press' U (Q := fun x b => (s x c).1 = (place b).toZFSet) (by
      filter_upwards [h, hc] with x h1 h2
      obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp (h1 h2)
      obtain ⟨b, rfl⟩ := place_onto (A := Ω) (ho.trans (typein_lt_type _ x))
      exact ⟨b, place_lt.mp ho, e.symm⟩)
    refine ⟨b, rep_pt U on g b c hb, ?_⟩
    filter_upwards [hb, hc] with x h1 h2
    exact h1 ▸ h2
  · rintro ⟨b, rfl, h2⟩
    obtain ⟨c, hc⟩ := exists_pt U on g b
    refine ⟨c, ?_, rep_pt U on g b c hc⟩
    unfold E; filter_upwards [h2, hc] with x k1 k2
    rw [k2]; exact k1

theorem exists_kap : ∃ e, (∀ᶠ x in (U.U : Filter Ω), (s x e).1 = (place x).toZFSet) ∧ rep U s e = (typeLT Ω).toZFSet := by
  obtain ⟨e, he⟩ := name U on (Q := fun x z => z.1 = (place x).toZFSet) (by
    filter_upwards [g] with x h; exact ⟨⟨_, (ord_mem _ _).mpr h.1.lt⟩, rfl⟩)
  refine ⟨e, he, ZFSet.ext fun z => ?_⟩
  rw [rep_low U on g (he.mono fun x h => by rw [h])]
  constructor
  · rintro ⟨b, rfl, -⟩; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ b)
  · intro hz
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨b, rfl⟩ := place_onto (A := Ω) ho
    refine ⟨b, rfl, ?_⟩
    filter_upwards [he, U.tail b] with x h1 h2
    rw [h1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h2)

theorem limW_sub : ∀ w ∈ LimW U s, w ⊆ (typeLT Ω).toZFSet := by
  rintro _ ⟨a, rfl, ha⟩ z hz
  obtain ⟨b, rfl, -⟩ := (rep_low U on g (by filter_upwards [ha, g] with x h1 h2; exact h2.1.normal.sub _ h1)).mp hz
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ b)

omit on g in
theorem lim_trans : Trans' (range (rep U s)) := by
  rintro _ ⟨b, rfl⟩ y hy
  obtain ⟨a, -, rfl⟩ := (mem_rep U s).mp hy
  exact ⟨a, rfl⟩

/-- **The limit is a level.** -/
theorem lim_level : ∃ D, typeLT Ω < D ∧ Order.IsSuccLimit D ∧ range (rep U s) = Lev (LimW U s) D := by
  obtain ⟨e, he, re⟩ := exists_kap U on g
  have t := lim_trans U (s := s)
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨so', -⟩ := hΘ (LimW U s) (typeLT Ω) (limW_sub U on g)
  obtain ⟨χ, hχ⟩ := exists_full.{u+1} Θ
  have sm : ∃ δ : Ordinal.{u}, δ.toZFSet ∉ range (rep U s) := by
    by_contra no
    push Not at no
    haveI : Small.{u} (range (rep U s)) := inferInstance
    haveI : Small.{u} Ordinal.{u} := small_of_injective (β := range (rep U s)) (f := fun δ => ⟨δ.toZFSet, no δ⟩) fun a b h => Ordinal.toZFSet_injective (congrArg Subtype.val h)
    exact not_small_ordinal.{u, u} inferInstance
  obtain ⟨δ, nX⟩ := sm
  refine level_of_rcg t (re ▸ ⟨e, rfl⟩ : (typeLT Ω).toZFSet ∈ range (rep U s)) nX ?_
  rintro _ ⟨a, rfl⟩
  have h0 : ∀ᶠ x in (U.U : Filter Ω), ∃ D w : Lev (W x) (d x), Θ.Sat (ZV (W x)) ![(s x a).1, D.1, (place x).toZFSet, w.1] := by
    filter_upwards [g] with x h
    obtain ⟨-, co⟩ := hΘ (W x) (place x) h.1.normal.sub
    have L := (h.1.ample.closed (pos_of_gt h.1.lt)).limit
    obtain ⟨b, hb, m⟩ := lev_lt L (s x a).2
    obtain ⟨D, h1, h2, w, hw, k⟩ := co (d x) h.1.ample h.1.lt b hb
    exact ⟨⟨D.toZFSet, (ord_mem _ _).mpr h2⟩, ⟨w, hw⟩, k _ (lev_mono h1.le m)⟩
  obtain ⟨p, hp⟩ := name U on h0
  obtain ⟨q, hq⟩ := name U on hp
  have h1 := (los U on 4 χ ![a, p, e, q]).mpr (by
    filter_upwards [hq, he] with x h1 h2
    refine (hχ (strX (W x) (Lev (W x) (d x))) _).mpr ((trans_sat (W x) (lev_transitive (V := W x) _) Θ _).mpr ?_)
    refine Eq.mp (congrArg (Θ.Sat (ZV (W x))) ?_) h1
    funext i; fin_cases i <;> first | rfl | exact h2.symm)
  have h2 := (trans_sat (LimW U s) t Θ _).mp ((hχ (strX (LimW U s) (range (rep U s))) _).mp h1)
  have e2 : (fun i => (el U s (![a, p, e, q] i)).1) = ![rep U s a, rep U s p, (typeLT Ω).toZFSet, rep U s q] := by
    funext i; fin_cases i <;> first | rfl | exact re
  rw [e2] at h2
  obtain ⟨-, D, T, -, -, l, m1, m2, m3⟩ := so' _ _ _ h2
  exact ⟨D, T, l, t _ ⟨q, rfl⟩ _ m1, m2, fun z hz => t _ ⟨q, rfl⟩ _ (m3 z hz)⟩

/-- **Elementary maps into the limit**, at almost all x; each name below x goes to its set. -/
theorem lim_map {D : Ordinal.{u}} (eD : range (rep U s) = Lev (LimW U s) D) :
    ∀ᶠ x in (U.U : Filter Ω), ∃ J : Lev (W x) (d x) → Lev (LimW U s) D, EMap (W x) (d x) (LimW U s) D J ∧ ∀ a < x, (J (s x a)).1 = rep U s a := by
  have cn : Countable (Σ n, F n) := by have := fun n => fm_countable n; infer_instance
  haveI : Nonempty (Σ n, F n) := ⟨⟨0, bot'⟩⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat (Σ n, F n)
  let el' (a : Ω) : Lev (LimW U s) D := ⟨rep U s a, eD ▸ ⟨a, rfl⟩⟩
  have T : ∀ᶠ x in (U.U : Filter Ω), ∀ k : ℕ, ∀ a : Fin (en k).1 → Ω, (∀ i, a i < x) →
      (In' (LimW U s) (Lev (LimW U s) D) (en k).2 (fun i => el' (a i)) ↔ In' (W x) (Lev (W x) (d x)) (en k).2 fun i => s x (a i)) := by
    refine evn U fun k => diagN U fun a => ?_
    have h1 := (Tru.in_same eD (fun _ _ => Iff.rfl) (en k).2 (fun i => el U s (a i)) (fun i => el' (a i)) fun i => rfl).symm.trans (los U on _ (en k).2 a)
    by_cases h : In' (LimW U s) (Lev (LimW U s) D) (en k).2 (fun i => el' (a i))
    · filter_upwards [h1.mp h] with x hx; exact iff_of_true h hx
    · filter_upwards [Ultrafilter.eventually_not.mpr fun k => h (h1.mpr k)] with x hx; exact iff_of_false h hx
  filter_upwards [T, on] with x hx ho
  choose c hc sc using ho
  have em : EMap (W x) (d x) (LimW U s) D fun z => el' (c z) := by
    intro n φ v
    obtain ⟨k, hk⟩ := hen ⟨n, φ⟩
    have := hx k
    rw [hk] at this
    have := (this (fun i => c (v i)) fun i => hc _).symm
    simp only [sc] at this
    exact this
  refine ⟨_, em, fun a ha => ?_⟩
  have : ∀ {n : ℕ} (φ : F n) (a : Fin n → Ω), (∀ i, a i < x) → (In' (LimW U s) (Lev (LimW U s) D) φ (fun i => el' (a i)) ↔ In' (W x) (Lev (W x) (d x)) φ fun i => s x (a i)) := by
    intro n φ
    obtain ⟨k, hk⟩ := hen ⟨n, φ⟩
    have := hx k
    rwa [hk] at this
  have k0 : In' (W x) (Lev (W x) (d x)) (eq' (0 : Fin 2) 1) (fun i => s x ((![c (s x a), a] : Fin 2 → Ω) i)) := sc (s x a)
  have := (this (eq' (0 : Fin 2) 1) ![c (s x a), a] (Fin.forall_fin_two.mpr ⟨hc _, ha⟩)).mpr k0
  exact congrArg Subtype.val (show el' (c (s x a)) = el' a from this)

/-- **The limit is a small level at κ.** -/
theorem lim_small : ∃ D, SmL (LimW U s) (typeLT Ω) D ∧ LongC (typeLT Ω) D ∧ range (rep U s) = Lev (LimW U s) D := by
  obtain ⟨D, κD, LD, eD⟩ := lim_level U on g
  obtain ⟨e, he, re⟩ := exists_kap U on g
  have mp := lim_map U on g eD
  have sub := limW_sub U on g
  -- κ goes to κ
  have mp : ∀ᶠ x in (U.U : Filter Ω), ∃ J : Lev (W x) (d x) → Lev (LimW U s) D, EMap (W x) (d x) (LimW U s) D J ∧ (∀ a < x, (J (s x a)).1 = rep U s a) ∧
      ∃ k : place x < d x, (J ⟨(place x).toZFSet, (ord_mem _ _).mpr k⟩).1 = (typeLT Ω).toZFSet := by
    filter_upwards [mp, g, he, U.tail e] with x ⟨J, h1, h2⟩ h3 h4 h5
    refine ⟨J, h1, h2, h3.1.lt, ?_⟩
    rw [← re, ← h2 e h5]
    exact congrArg (fun z => (J z).1) (Subtype.ext h4.symm)
  obtain ⟨x, ⟨J, h1, -, k, h2⟩, h3, h4⟩ := (mp.and g).exists
  have L := (h3.ample.closed (pos_of_gt h3.lt)).limit
  have H := EMap.normal_up h1 L LD k h2 sub h3.normal
  have l := EMap.long_up h1 L LD k h2 h3.normal.sub h4
  refine ⟨D, ⟨κD, ?_, l.ample, H, ?_⟩, l, eD⟩
  · have ex (a : Iio D) : ∃ b : Ω, rep U s b = a.1.toZFSet := by
      have : a.1.toZFSet ∈ range (rep U s) := eD ▸ (ord_mem _ _).mpr a.2
      exact this
    choose f hf using ex
    have : Cardinal.lift.{u} #(Iio D) ≤ Cardinal.lift.{u+1} #Ω := Cardinal.lift_mk_le'.mpr ⟨⟨f, fun a b h => Subtype.ext (Ordinal.toZFSet_injective ((hf a).symm.trans ((congrArg (rep U s) h).trans (hf b))))⟩⟩
    rw [Cardinal.lift_id'.{u, u+1}, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at this
    rwa [Ordinal.card_type]
  · intro A _ _ c hE H' eA ec I _ _
    subst eA
    refine wf_up hE H' (fun y => ?_) I
    have ex (n) : ∃ b : Ω, rep U s b = (y n).1 := by
      have : (y n).1 ∈ range (rep U s) := eD.ge (y n).2
      exact this
    choose b hb using ex
    obtain ⟨x, ⟨J, h1, h5, k, h2⟩, h6, h3, h4⟩ := (mp.and ((evn U fun n => U.tail (b n)).and g)).exists
    exact ⟨W x, place x, d x, J, h1, h3.ample, h3.normal, h3.wf, ⟨k, by rw [ec]; exact h2⟩, fun n => ⟨s x (b n), Subtype.ext ((h5 _ (h6 n)).trans (hb n))⟩⟩

end Lim

/-- **The limit of small levels.** -/
theorem exists_lim {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {W : Ω → Set ZFSet.{u}} {d : Ω → Ordinal.{u}} (g : ∀ᶠ x in (U.U : Filter Ω), SmL (W x) (place x) (d x) ∧ LongC (place x) (d x)) :
    ∃ W' d', SmL W' (typeLT Ω) d' ∧ LongC (typeLT Ω) d' ∧ ∀ t : Ω → ZFSet.{u}, (∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x) ∧ t x ⊆ (place x).toZFSet) →
      ∃ y ∈ Lev W' d', (∀ z, z ∈ y ↔ ∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ t x) ∧ (y ∈ W' ↔ ∀ᶠ x in (U.U : Filter Ω), t x ∈ W x) := by
  classical
  let G (x : Ω) : Prop := SmL (W x) (place x) (d x) ∧ LongC (place x) (d x)
  let d1 (x : Ω) : Ordinal.{u} := if G x then d x else 1
  have ex (x : Ω) : ∃ s : Ω → Lev (W x) (d1 x), G x → ∀ z, ∃ a < x, s a = z := by
    by_cases h : G x
    · obtain ⟨s, hs⟩ := exists_list x h.1 h.2
      have e : d1 x = d x := if_pos h
      rw [e]; exact ⟨s, fun _ => hs⟩
    · have e : d1 x = 1 := if_neg h
      rw [e]; exact ⟨fun _ => ⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr zero_lt_one⟩, fun k => absurd k h⟩
  choose s hs using ex
  have on : Onto U s := by unfold Onto; filter_upwards [g] with x hx; exact hs x hx
  have g1 : ∀ᶠ x in (U.U : Filter Ω), SmL (W x) (place x) (d1 x) ∧ LongC (place x) (d1 x) := by
    filter_upwards [g] with x hx
    rw [show d1 x = d x from if_pos hx]; exact hx
  obtain ⟨D, h1, h2, eD⟩ := lim_small U on g1
  refine ⟨_, D, h1, h2, fun t ht => ?_⟩
  obtain ⟨a, ha⟩ := name U on (Q := fun x z => z.1 = t x) (by
    filter_upwards [ht, g] with x h3 hx
    exact ⟨⟨t x, by rw [show d1 x = d x from if_pos hx]; exact h3.1⟩, rfl⟩)
  refine ⟨rep U s a, eD ▸ ⟨a, rfl⟩, fun z => ?_, ?_⟩
  · rw [rep_low U on g1 (by filter_upwards [ha, ht] with x h3 h4; rw [h3]; exact h4.2)]
    refine exists_congr fun b => and_congr_right fun _ => eventually_congr ?_
    filter_upwards [ha] with x h3; rw [h3]
  · rw [rep_big U on]
    refine eventually_congr ?_
    filter_upwards [ha] with x h3; rw [h3]

end Mix
end LogicUnity.CrossRepo.MainCoitPart
