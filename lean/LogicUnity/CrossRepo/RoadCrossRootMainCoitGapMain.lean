import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapCol

/-!
# A small level of length ≥ κ⁺ of L[U] that disagrees with U, in the case of countable cofinality

U is a normal measure on all subsets of κ, V = `fam U`, μ = `plus V κ`: the κ⁺ of L[V].

`gap_two`: **if μ has countable cofinality, there are two small levels at κ, both of length ≥ μ, that disagree with each other.** `gap_level`: so one small level L_d[W] at κ of length d ≥ μ disagrees with V, on a set in L_μ[W] and L_μ[V].

Proof. Let R_k ⊆ κ × κ in L[V] be well-founded of length e_k, the e_k cofinal in μ. At almost all ξ there are two good nodes that disagree (`split_ae`). Each of them gives a small level at ξ that has ordinals in the order of each R_k ∩ (ξ × ξ) (`small_of`).
The limits of these small levels at κ (`exists_lim'`) have ordinals in the order of each R_k, so their lengths are at least μ. If both agreed with V on the common sets at length μ, they would agree with V at all lengths (`agree_up`), so with each other.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (kap_lim om_kap exists_big)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

/-- **The limit of small levels**, with a set N t for each choice t of elements. -/
theorem exists_lim' {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {W : Ω → Set ZFSet.{u}} {d : Ω → Ordinal.{u}} (g : ∀ᶠ x in (U.U : Filter Ω), SmL (W x) (place x) (d x) ∧ LongC (place x) (d x)) :
    ∃ W' d', SmL W' (typeLT Ω) d' ∧ LongC (typeLT Ω) d' ∧ ∃ N : (Ω → ZFSet.{u}) → ZFSet.{u}, (∀ t, (∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x)) → N t ∈ Lev W' d' ∧ (N t ∈ W' ↔ ∀ᶠ x in (U.U : Filter Ω), t x ∈ W x)) ∧
      ∀ t t', (∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x)) → (∀ᶠ x in (U.U : Filter Ω), t' x ∈ Lev (W x) (d x)) → ((∀ᶠ x in (U.U : Filter Ω), t x ∈ t' x) → N t ∈ N t') ∧
        ((∀ᶠ x in (U.U : Filter Ω), t x ⊆ (place x).toZFSet) → ∀ z, z ∈ N t ↔ ∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ t x) := by
  classical
  let G (x : Ω) : Prop := SmL (W x) (place x) (d x) ∧ LongC (place x) (d x)
  let d1 (x : Ω) : Ordinal.{u} := if G x then d x else 1
  have ex (x : Ω) : ∃ s : Ω → Lev (W x) (d1 x), G x → ∀ z, ∃ a < x, s a = z := by
    by_cases h : G x
    · obtain ⟨s, hs⟩ := Mix.exists_list x h.1 h.2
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
  have nm (t : Ω → ZFSet.{u}) : ∃ a, (∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x)) → ∀ᶠ x in (U.U : Filter Ω), (s x a).1 = t x := by
    by_cases ht : ∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (W x) (d x)
    · obtain ⟨a, ha⟩ := name U on (Q := fun x z => z.1 = t x) (by
        filter_upwards [ht, g] with x h3 hx
        exact ⟨⟨t x, by rw [show d1 x = d x from if_pos hx]; exact h3⟩, rfl⟩)
      exact ⟨a, fun _ => ha⟩
    · obtain ⟨x, -⟩ := g1.exists
      exact ⟨x, fun h => absurd h ht⟩
  choose n hn using nm
  refine ⟨_, D, h1, h2, fun t => rep U s (n t), fun t ht => ⟨eD ▸ ⟨_, rfl⟩, ?_⟩, fun t t' ht ht' => ⟨fun h => ?_, fun h z => ?_⟩⟩
  · rw [rep_big U on]
    refine eventually_congr ?_
    filter_upwards [hn t ht] with x h3; rw [h3]
  · refine (rep_mem U on).mpr ?_
    unfold Mix.E
    filter_upwards [hn t ht, hn t' ht', h] with x h3 h4 h5
    rw [h3, h4]; exact h5
  · rw [rep_low U on g1 (by filter_upwards [hn t ht, h] with x h3 h4; rw [h3]; exact h4)]
    refine exists_congr fun b => and_congr_right fun _ => eventually_congr ?_
    filter_upwards [hn t ht] with x h3; rw [h3]

/-- **Relations of length e < μ** on κ, in L[V]: g maps a part of κ onto e. -/
theorem exists_rel {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {e : Ordinal.{u}} (he : e < plus (fam U) (typeLT Ω)) : ∃ R, InL (fam U) R ∧ (∀ w ∈ R, ∃ a ∈ (typeLT Ω).toZFSet, ∃ b ∈ (typeLT Ω).toZFSet, w = ZFSet.pair a b) ∧
    (WellFounded fun a b : Ordinal.{u} => ZFSet.pair a.toZFSet b.toZFSet ∈ R) ∧ ∃ a : Ordinal.{u} → Ω, ∀ i < e, ∀ j < e, i < j → ZFSet.pair (place (a i)).toZFSet (place (a j)).toZFSet ∈ R := by
  obtain ⟨E, f, hf, f1, f2⟩ := onto_iff.mpr he
  have iF := inl_lev hf
  obtain ⟨R, iR, eR, fR⟩ := Ev.graph (V := fam U) (P := fun a b => ∃ x ∈ lz (fam U) E, ∃ y ∈ lz (fam U) E, ZFSet.pair a x ∈ f ∧ ZFSet.pair b y ∈ f ∧ x ∈ y) (by evt) (inl_ord (typeLT Ω)) (inl_ord (typeLT Ω))
  classical
  refine ⟨R, iR, fR, ?_, ?_⟩
  · let g (a : Ordinal.{u}) : ZFSet.{u} := if h : ∃ x, ZFSet.pair a.toZFSet x ∈ f then h.choose else ∅
    have hg {a : Ordinal.{u}} {x : ZFSet.{u}} (h : ZFSet.pair a.toZFSet x ∈ f) : g a = x := by
      have h' : ∃ x, ZFSet.pair a.toZFSet x ∈ f := ⟨x, h⟩
      simp only [g, dif_pos h']; exact f1 _ _ _ h'.choose_spec h
    refine Subrelation.wf (fun {a b} h => ?_) (InvImage.wf g ZFSet.mem_wf)
    obtain ⟨-, -, x, -, y, -, h1, h2, h3⟩ := (eR _ _).mp h
    change g a ∈ g b
    rw [hg h1, hg h2]; exact h3
  · obtain ⟨x0, -⟩ := (pt_ae U).exists
    have ex (i : Ordinal.{u}) : ∃ b : Ω, i < e → ZFSet.pair (place b).toZFSet i.toZFSet ∈ f := by
      by_cases hi : i < e
      · obtain ⟨a, ha, k⟩ := f2 _ ⟨i, hi, rfl⟩
        obtain ⟨b, rfl⟩ := place_onto (A := Ω) ha
        exact ⟨b, fun _ => k⟩
      · exact ⟨x0, fun h => absurd h hi⟩
    choose a ha using ex
    refine ⟨a, fun i hi j hj l => (eR _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt' _), Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt' _), i.toZFSet, (mem_lz _ _).mpr (right_in hf (ha i hi)).2, j.toZFSet,
      (mem_lz _ _).mpr (right_in hf (ha j hj)).2, ha i hi, ha j hj, Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩⟩

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- A small level at ξ with ordinals in the order of each R_k. -/
def Lvl (R : ℕ → ZFSet.{u}) (ξ : Ordinal.{u}) (q : Set ZFSet.{u} × Ordinal.{u}) : Prop := (SmL q.1 ξ q.2 ∧ LongC ξ q.2) ∧
  ∀ k, ∃ u : Ordinal.{u} → ZFSet.{u}, (∀ a < ξ, u a ∈ Lev q.1 q.2) ∧ ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R k → u a ∈ u b

/-- **The limit is long.** -/
theorem lim_len {e : ℕ → Ordinal.{u}} {R : ℕ → ZFSet.{u}} (cof : ∀ x < plus (fam U) (typeLT Ω), ∃ k, x < e k) (hR : ∀ k, ∃ a : Ordinal.{u} → Ω, ∀ i < e k, ∀ j < e k, i < j → ZFSet.pair (place (a i)).toZFSet (place (a j)).toZFSet ∈ R k)
    {q : Ω → Set ZFSet.{u} × Ordinal.{u}} (h : ∀ᶠ x in (U.U : Filter Ω), Lvl R (place x) (q x)) {t : Ω → ZFSet.{u}} (ht : ∀ᶠ x in (U.U : Filter Ω), t x ∈ Lev (q x).1 (q x).2 ∧ t x ⊆ (place x).toZFSet) :
    ∃ W d, SmL W (typeLT Ω) d ∧ LongC (typeLT Ω) d ∧ plus (fam U) (typeLT Ω) ≤ d ∧
      ∃ y ∈ Lev W d, (∀ z, z ∈ y ↔ ∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ t x) ∧ (y ∈ W ↔ ∀ᶠ x in (U.U : Filter Ω), t x ∈ (q x).1) := by
  obtain ⟨W, d, s, l, N, h1, h2⟩ := exists_lim' U (W := fun x => (q x).1) (d := fun x => (q x).2) (h.mono fun x h => h.1)
  refine ⟨W, d, s, l, not_lt.mp fun lt => ?_, N t, (h1 t (ht.mono fun x h => h.1)).1, (h2 t t (ht.mono fun x h => h.1) (ht.mono fun x h => h.1)).2 (ht.mono fun x h => h.2), (h1 t (ht.mono fun x h => h.1)).2⟩
  obtain ⟨k, hk⟩ := cof d lt
  obtain ⟨a, ha⟩ := hR k
  obtain ⟨u, hu⟩ := (h.mono fun x h => h.2 k).choice
  -- the names of the ordinals below e k
  have m (i : Ordinal.{u}) : ∀ᶠ x in (U.U : Filter Ω), u x (place (a i)) ∈ Lev (q x).1 (q x).2 := by
    filter_upwards [hu, U.tail (a i)] with x h3 h4; exact h3.1 _ (place_lt.mpr h4)
  let r (i : Ordinal.{u}) : ZFSet.{u} := N fun x => u x (place (a i))
  have inc {i j : Ordinal.{u}} (hj : j < e k) (l : i < j) : r i ∈ r j := by
    refine (h2 _ _ (m i) (m j)).1 ?_
    filter_upwards [hu, U.tail (a i), U.tail (a j)] with x h3 h4 h5
    exact h3.2 _ (place_lt.mpr h4) _ (place_lt.mpr h5) (ha i (l.trans hj) j hj l)
  have le (i : Ordinal.{u}) (hi : i < e k) : i ≤ (r i).rank := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact le_of_forall_lt fun j hj => (ih j hj (hj.trans hi)).trans_lt (ZFSet.rank_lt_of_mem (inc hi hj))
  exact absurd (rank_lt (h1 _ (m d)).1) (not_lt.mpr (le d hk))

/-- **Two small levels of length ≥ μ that disagree with each other**, if μ has countable cofinality. -/
theorem gap_two {e : ℕ → Ordinal.{u}} (e1 : ∀ k, e k < plus (fam U) (typeLT Ω)) (cof : ∀ x < plus (fam U) (typeLT Ω), ∃ k, x < e k) :
    ∃ W d W' d' y, (SmL W (typeLT Ω) d ∧ LongC (typeLT Ω) d) ∧ (SmL W' (typeLT Ω) d' ∧ LongC (typeLT Ω) d') ∧ plus (fam U) (typeLT Ω) ≤ d ∧ plus (fam U) (typeLT Ω) ≤ d' ∧ Dgr W d W' d' y := by
  obtain ⟨m, lm, κm, μm, len⟩ := exists_len U
  obtain ⟨X, ρ, β, K⟩ := exists_ranks U lm κm
  choose R iR fR wf hR using fun k => exists_rel U (e1 k)
  have mR (k) : R k ∈ Lev (fam U) m := small_m U μm (iR k) (fR k)
  have h : ∀ᶠ x in (U.U : Filter Ω), ∃ q : (Set ZFSet.{u} × Ordinal.{u}) × (Set ZFSet.{u} × Ordinal.{u}) × ZFSet.{u}, Lvl R (place x) q.1 ∧ Lvl R (place x) q.2.1 ∧
      q.2.2 ⊆ (place x).toZFSet ∧ q.2.2 ∈ Lev q.1.1 q.1.2 ∧ q.2.2 ∈ Lev q.2.1.1 q.2.1.2 ∧ q.2.2 ∈ q.1.1 ∧ q.2.2 ∉ q.2.1.1 := by
    filter_upwards [split_ae U lm κm K μm] with x ⟨p, p', A, A', g, g', hA, hA', AV, nA, Aκ', eA⟩
    have Aκ := (mem_fam U).mp AV |>.1
    obtain ⟨W, d, s, l, ⟨y, my, ey, by'⟩, hu⟩ := small_of U lm κm len K g hA Aκ mR wf
    obtain ⟨W', d', s', l', ⟨y', my', ey', by''⟩, hu'⟩ := small_of U lm κm len K g' hA' Aκ' mR wf
    obtain rfl : y = y' := ZFSet.ext fun z => by
      rw [ey, ey']
      refine and_congr_left fun hz => ?_
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact eA a ha
    exact ⟨((W, d), (W', d'), y), ⟨⟨s, l⟩, hu⟩, ⟨⟨s', l'⟩, hu'⟩, fun z hz => ((ey z).mp hz).2, my, my', by'.mpr AV, fun k => nA (by''.mp k)⟩
  haveI : Nonempty ((Set ZFSet.{u} × Ordinal.{u}) × (Set ZFSet.{u} × Ordinal.{u}) × ZFSet.{u}) := ⟨((∅, 0), (∅, 0), ∅)⟩
  obtain ⟨q, hq⟩ := h.choice
  obtain ⟨W, d, s, l, le, y, my, ey, by'⟩ := lim_len U cof hR (q := fun x => (q x).1) (hq.mono fun x h => h.1) (t := fun x => (q x).2.2) (hq.mono fun x h => ⟨h.2.2.2.1, h.2.2.1⟩)
  obtain ⟨W', d', s', l', le', y', my', ey', by''⟩ := lim_len U cof hR (q := fun x => (q x).2.1) (hq.mono fun x h => h.2.1) (t := fun x => (q x).2.2) (hq.mono fun x h => ⟨h.2.2.2.2.1, h.2.2.1⟩)
  obtain rfl : y = y' := ZFSet.ext fun z => (ey z).trans (ey' z).symm
  refine ⟨W, d, W', d', y, ⟨s, l⟩, ⟨s', l'⟩, le, le', my, my', by'.mpr (hq.mono fun x h => h.2.2.2.2.2.1), fun k => ?_⟩
  obtain ⟨x, h1, h2⟩ := ((by''.mp k).and hq).exists
  exact h2.2.2.2.2.2.2 h1

/-- **A small level of length d ≥ μ that disagrees with V**, on a set y in L_μ[W] and L_μ[V]. -/
theorem gap_level {e : ℕ → Ordinal.{u}} (e1 : ∀ k, e k < plus (fam U) (typeLT Ω)) (cof : ∀ x < plus (fam U) (typeLT Ω), ∃ k, x < e k) :
    ∃ W d y, Bad U W d y ∧ plus (fam U) (typeLT Ω) ≤ d ∧ y ∈ Lev W (plus (fam U) (typeLT Ω)) ∧ y ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) := by
  have hc := fam_closed U
  have T := fam_topd U
  have Lμ := plus_limit T hc
  -- a level that does not agree with V
  have key {W : Set ZFSet.{u}} {d : Ordinal.{u}} (s : SmL W (typeLT Ω) d) (l : LongC (typeLT Ω) d) (le : plus (fam U) (typeLT Ω) ≤ d) (no : ¬ ∀ x ∈ Lev W (plus (fam U) (typeLT Ω)), x ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) → (x ∈ W ↔ x ∈ fam U)) :
      ∃ y, Bad U W d y ∧ y ∈ Lev W (plus (fam U) (typeLT Ω)) ∧ y ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) := by
    push Not at no
    obtain ⟨x, h1, h2, h3⟩ := no
    by_cases hx : x ∈ W
    · have hx' : x ∉ fam U := by tauto
      exact ⟨x, ⟨s, l, lev_mono le h1, lev_mono le h2, hx, hx'⟩, h1, h2⟩
    · have hx' : x ∈ fam U := by tauto
      have comp {V : Set ZFSet.{u}} (h : x ∈ Lev V (plus (fam U) (typeLT Ω))) : (typeLT Ω).toZFSet \ x ∈ Lev V (plus (fam U) (typeLT Ω)) := by
        obtain ⟨b, lb, hb⟩ := gen_lim Lμ h
        have κb := (ord_mem (V := V) (max b (Order.succ (typeLT Ω))) (typeLT Ω)).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))
        have hb := lev_mono (le_max_left b (Order.succ (typeLT Ω))) hb
        obtain ⟨y, hy, ey⟩ := Dl.cut (V := V) (a := max b (Order.succ (typeLT Ω))) (Q := fun z => z ∈ (typeLT Ω).toZFSet ∧ ¬ z ∈ x) ((Dl.memc κb 0).and (Dl.memc hb 0).not)
        have : y = (typeLT Ω).toZFSet \ x := ZFSet.ext fun z => by
          rw [ey, ZFSet.mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨lev_transitive _ _ κb _ h.1, h⟩⟩
        rw [← this]; exact lev_mono (Lμ.succ_lt (max_lt lb (Lμ.succ_lt (kap_plus T hc)))).le hy
      have c1 := comp h1
      have c2 := comp h2
      have big := (s.normal.ultra x (lev_mono le h1) hx'.1).resolve_left hx
      refine ⟨_, ⟨s, l, lev_mono le c1, lev_mono le c2, big, fun k => ?_⟩, c1, c2⟩
      obtain ⟨z, k1, k2⟩ := (((mem_fam U).mp hx').2.and ((mem_fam U).mp k).2).exists
      exact (ZFSet.mem_sdiff.mp k2).2 k1
  obtain ⟨W, d, W', d', y, ⟨s, l⟩, ⟨s', l'⟩, le, le', my, my', hy, ny⟩ := gap_two U e1 cof
  by_cases no : ∀ x ∈ Lev W (plus (fam U) (typeLT Ω)), x ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) → (x ∈ W ↔ x ∈ fam U)
  · by_cases no' : ∀ x ∈ Lev W' (plus (fam U) (typeLT Ω)), x ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) → (x ∈ W' ↔ x ∈ fam U)
    · exact absurd (((agree_up hc T s'.normal.sub le_rfl no' d').2 y my').mpr (((agree_up hc T s.normal.sub le_rfl no d).2 y my).mp hy)) ny
    · obtain ⟨y, h⟩ := key s' l' le' no'; exact ⟨W', d', y, h.1, le', h.2⟩
  · obtain ⟨y, h⟩ := key s l le no; exact ⟨W, d, y, h.1, le, h.2⟩

/-- A cofinal sequence, for a limit of countable cofinality. -/
theorem exists_seq {o : Ordinal.{u}} (L : Order.IsSuccLimit o) (c : o.cof ≤ ℵ₀) : ∃ e : ℕ → Ordinal.{u}, (∀ k, e k < o) ∧ ∀ x < o, ∃ k, x < e k := by
  obtain ⟨s, h1, h2⟩ := Order.exists_cof_eq o.ToType
  rw [Ordinal.cof_toType] at h2
  have sc : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp (h2.trans_le c)
  have o0 : 0 < o := L.bot_lt
  obtain ⟨y0, hy0, -⟩ := h1 (Ordinal.ToType.mk ⟨0, o0⟩)
  obtain ⟨f, hf⟩ := sc.exists_eq_range ⟨y0, hy0⟩
  refine ⟨fun k => Order.succ (Ordinal.ToType.toOrd (f k)).1, fun k => L.succ_lt (Ordinal.ToType.toOrd (f k)).2, fun x hx => ?_⟩
  obtain ⟨y, hy, le⟩ := h1 (Ordinal.ToType.mk ⟨x, hx⟩)
  obtain ⟨k, rfl⟩ := hf ▸ hy
  refine ⟨k, Order.lt_succ_iff.mpr ?_⟩
  have := Ordinal.ToType.mk.symm.monotone le
  rwa [OrderIso.symm_apply_apply] at this

/-- **If the κ⁺ of L[V] has cofinality ω, a small level of at least this length disagrees with V** on a set of both levels of length κ⁺ of L[V]. -/
theorem gap_cof (c : (plus (fam U) (typeLT Ω)).cof = ℵ₀) :
    ∃ W d y, Bad U W d y ∧ plus (fam U) (typeLT Ω) ≤ d ∧ y ∈ Lev W (plus (fam U) (typeLT Ω)) ∧ y ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) := by
  obtain ⟨e, e1, e2⟩ := exists_seq (plus_limit (fam_topd U) (fam_closed U)) c.le
  exact gap_level U e1 e2

end Main
end Gap
end LogicUnity.CrossRepo.MainCoitPart
