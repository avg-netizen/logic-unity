import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixRel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixLev

/-!
# Two small levels at ξ that contain a given list and disagree

`no_agr_rel` (see `MixRel` for the notions), and `disagree_rel`: **S ∈ L[V] is a list of sets of V, for a < κ. Then for almost all ξ < κ there are two small levels at ξ that contain all S_a ∩ ξ, a < ξ, as large sets, and disagree on some set in both.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm sp_card SmL)
open Dis

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

theorem rank_mem_ord {ξ : Ordinal.{u}} {z : ZFSet.{u}} (h : z ∈ ξ.toZFSet) : z.rank < ξ := by
  have := ZFSet.rank_lt_of_mem h; rwa [Ordinal.rank_toZFSet] at this

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

theorem kp_tag {S : ZFSet.{u}} {s : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) : Kp U S (ZFSet.pair ∅ s) ↔ s ∈ S := by
  constructor
  · rintro (⟨ξ, _, inf, _, _, _, _, e, _⟩ | ⟨s', h, -, e⟩)
    · have := (pair_iff.mp e).1
      have : (∅ : ZFSet.{u}).rank = ξ := by rw [this, Ordinal.rank_toZFSet]
      rw [ZFSet.rank_empty] at this
      exact absurd (omega0_pos.trans_le inf) (this ▸ lt_irrefl _)
    · exact (pair_iff.mp e).2 ▸ h
  · exact fun h => .inr ⟨s, h, Sκ s h, rfl⟩

variable {S : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) {K P : ZFSet.{u}} (eK : ∀ z, z ∈ K ↔ Kp U S z) (eP : ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z)
include Sκ eK eP

theorem rr_P {V : Set ZFSet.{u}} {η a : ZFSet.{u}} : Rr (ZV V) P η a ↔ ZFSet.pair η a ∈ S := by
  rw [rr_iff, ← kp_tag U Sκ, ← eK]
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨z, hz, e⟩ := (eP _).mp h
    exact (pair_iff.mp e).2 ▸ hz
  · exact fun h => ⟨_, (eP _).mpr ⟨_, h, rfl⟩⟩

theorem rr_tr {V : Set ZFSet.{u}} {ξ : Ordinal.{u}} (L : Order.IsSuccLimit ξ) {η a : ZFSet.{u}} (hη : η.rank < ξ) (ha : a.rank < ξ) : Rr (ZV V) (tr P ξ) η a ↔ ZFSet.pair η a ∈ S := by
  rw [← rr_P U Sκ eK eP (V := V), rr_iff, rr_iff]
  constructor
  · exact fun ⟨ρ, h⟩ => ⟨ρ, (mem_tr.mp h).1⟩
  · rintro ⟨ρ, h⟩
    refine ⟨ρ, mem_tr.mpr ⟨h, ?_⟩⟩
    have h0 : (∅ : ZFSet.{u}).rank < ξ := by rw [ZFSet.rank_empty]; exact L.bot_lt
    have r := pair_rank L h0 (pair_rank L hη ha)
    obtain ⟨z, -, e⟩ := (eP _).mp h
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    rw [e1, ← e2]
    exact pair_rank L (by rwa [Ordinal.rank_toZFSet]) r

/-- The formula at P gives the rows. -/
theorem rc_of_phi {ξ : Ordinal.{u}} (L : Order.IsSuccLimit ξ) {W : Set ZFSet.{u}} {d : Ordinal.{u}} (s : SmG W ξ d) {v : Fin 2 → Lev W d} (v0 : (v 0).1 = ξ.toZFSet) (v1 : (v 1).1 = tr P ξ) (h : Phi W d v) : Rc S ξ W d := by
  intro a ha
  have t := lev_transitive (V := W) d
  obtain ⟨r, rW, hr⟩ := h ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans s.lt)⟩ (by rw [v0]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
  have ra : (a.toZFSet : ZFSet.{u}).rank < ξ := by rwa [Ordinal.rank_toZFSet]
  have key : r.1 = row S ξ a := by
    ext z
    rw [mem_row]
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := (hr ⟨z, t _ r.2 _ hz⟩).mp hz
      rw [v0] at h1
      rw [v1] at h2
      exact ⟨h1, (rr_tr U Sκ eK eP L ra (rank_mem_ord h1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      have mz : z ∈ Lev W d := t _ (v 0).2 _ (by rw [v0]; exact h1)
      refine (hr ⟨z, mz⟩).mpr ⟨by rw [v0]; exact h1, ?_⟩
      rw [v1]; exact (rr_tr U Sκ eK eP L ra (rank_mem_ord h1)).mpr h2
  exact ⟨key ▸ r.2, key ▸ rW⟩

theorem phi_top {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) (κd : typeLT Ω < d) (mP : P ∈ Lev (fam U) d) (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) {v : Fin 2 → Lev (fam U) d} (v0 : (v 0).1 = (typeLT Ω).toZFSet) (v1 : (v 1).1 = P) : Phi (fam U) d v := by
  rintro ⟨η, mη⟩ hη
  rw [v0] at hη
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
  have e : row S (typeLT Ω) a = ZFSet.sep (fun z => Rr (ZV (fam U)) P a.toZFSet z) (typeLT Ω).toZFSet := by
    ext z; rw [mem_row, ZFSet.mem_sep, rr_P U Sκ eK eP]
  have m : row S (typeLT Ω) a ∈ Lev (fam U) d := by
    rw [e]
    exact lev_sep Ld (Q := fun S x => Rr S (x 0) (x 1) (x 2)) bd_rr ![P, a.toZFSet] (Fin.forall_fin_two.mpr ⟨mP, mη⟩) ((ord_mem _ _).mpr κd)
  refine ⟨⟨_, m⟩, rows a ha, fun z => ?_⟩
  rw [v0, v1]
  exact mem_row.trans (and_congr_right fun _ => (rr_P U Sκ eK eP).symm)

omit eK eP in
/-- **The small levels with the rows of S do not agree at almost all ξ.** -/
theorem no_agr_rel {E : Ordinal.{u}} (hS : S ∈ Lev (fam U) E) (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) :
    {x : Ω | ∀ W d W' d', SmG.{u} W (place x) d → SmG W' (place x) d' → Rc S (place x) W d → Rc S (place x) W' d' → ∀ y ∈ Lev W d, y ∈ Lev W' d' → y ∈ W → y ∈ W'} ∉ U.U := by
  intro G
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  obtain ⟨E1, K, hK, eK⟩ := exists_Kp U hS Sκ
  obtain ⟨E, P, hE, eP⟩ := exists_ranked hV hK
  have ex : ∃ d, LongC (typeLT Ω) d ∧ P ∈ Lev (fam U) d := by
    obtain ⟨μ, h1, h2⟩ := exists_limit (max (max (typeLT Ω).card ℵ₀) E.card)
    exact ⟨μ.ord, long_card (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1) h2 (lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1)), lev_mono (lt_ord.mpr ((le_max_right _ _).trans_lt h1)).le hE⟩
  obtain ⟨d, ⟨ld, mP⟩, mn⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {d | LongC (typeLT Ω) d ∧ P ∈ Lev (fam U) d} ex
  have lst : Lst (fam U) (typeLT Ω) d P := ⟨ld, fun e he l m => mn e ⟨l, m⟩ he⟩
  have d0 : 0 < d := pos_of_gt (rank_lt mP)
  have κd := ld.lt d0
  have Ld := (ld.ample.closed d0).limit
  have κm : (typeLT Ω).toZFSet ∈ Lev (fam U) d := (ord_mem _ _).mpr κd
  have sub : ∀ z ∈ P, z.rank < typeLT Ω := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (eP w).mp hw
    have : z.rank < typeLT Ω := by
      rcases (eK z).mp hz with h | ⟨s, -, h, rfl⟩
      · exact kp_rank Lκ h
      · exact pair_rank Lκ (by rw [ZFSet.rank_empty]; exact Lκ.bot_lt) h
    exact pair_rank Lκ (by rwa [Ordinal.rank_toZFSet]) this
  -- the formula
  have UF3 : UF.{u} 3 fun V δ v => Phi V δ ![v 0, v 1] ∧ ¬ ∃ u : Lev V δ, u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1 := by
    have b : Bd.{u+1} 4 fun S x => ∀ ξ, S.E ξ (x 3) → Rl S (x 1) ξ (x 2) := Bd.all (Q := fun S x ξ => Rl S (x 1) ξ (x 2)) ⟨3, fun _ _ => rfl⟩ ((bd_rl.rename (![1, 4, 2] : Fin 3 → Fin 5)).congr fun S x => Iff.rfl)
    refine UF.and ((uf_phi.rename (![0, 1] : Fin 2 → Fin 3)).congr fun V δ _ v => iff_of_eq (congrArg (Phi V δ) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))) ?_
    exact (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (u : Lev V δ) => u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1) ((UF.big 3).and ((UF.bd b).congr fun V δ _ v => Iff.rfl))).not
  obtain ⟨φ, hφ⟩ := UF3
  obtain ⟨c, hc⟩ := Tru.exists_pg 3 φ
  have gm {V : Set ZFSet.{u}} {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) : gc c ∈ Lev V d := (mem_lz _ d).mp (Tru.gc_mem (goo_lz (V := V) Ld) c)
  have self {V : Set ZFSet.{u}} {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) (k p : Lev V d) : ev V (lz V d) c (ZFSet.pair (vt ![k.1, p.1]) (gc c)) ↔ Phi V d ![k, p] ∧ ¬ ∃ u : Lev V d, u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) p.1 ξ (gc c) :=
    (hc V (Lev V d) (lz V d) (fun z => mem_lz _ d) ![k, p, ⟨_, gm Ld⟩]).trans (hφ V d Ld _).symm
  have top : Phi (fam U) d ![⟨_, κm⟩, ⟨P, mP⟩] := phi_top U Sκ eK eP Ld κd mP rows rfl rfl
  have self0 := self Ld ⟨_, κm⟩ ⟨P, mP⟩
  have key : ∀ x ∈ {x : Ω | ∀ W d W' d', SmG.{u} W (place x) d → SmG W' (place x) d' → Rc S (place x) W d → Rc S (place x) W' d' → ∀ y ∈ Lev W d, y ∈ Lev W' d' → y ∈ W → y ∈ W'} ∩
      {x : Ω | ω ≤ place x ∧ Order.IsSuccLimit (place x) ∧ ∀ y ∈ Sp (Gs (fam U) (typeLT Ω) d P (place x)), y.rank < typeLT Ω → y.rank < place x},
      (Rl (ZV (fam U)) P (place x).toZFSet (gc c) ↔ ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))) := by
    rintro x ⟨ag, inf, Lx, cl⟩
    have ξκ : place x < typeLT Ω := typein_lt_type _ x
    have w : Wt (fam U) (typeLT Ω) (place x) d P := ⟨lst, mP, sub, cl⟩
    rw [rl_iff eP Lx, eK]
    constructor
    · rintro (⟨ξ, -, -, e, p, c', w', e1, h⟩ | ⟨s, -, -, e1⟩)
      · obtain ⟨e1, e2⟩ := pair_iff.mp e1
        obtain ⟨e4, e3⟩ := pair_iff.mp e2
        obtain rfl := Ordinal.toZFSet_injective e1
        obtain rfl := Tru.gc_inj e3
        obtain ⟨W, dW, s, m, l, k, q⟩ := trace_down U inf ξκ w
        obtain ⟨W', dW', s', m', l', k', -⟩ := trace_down U inf ξκ w'
        have h := (k' c).mp h
        rw [← e4] at m' l' h
        have k := k c
        have o := (ord_mem (V := W) dW _).mpr s.lt
        have o' := (ord_mem (V := W') dW' _).mpr s'.lt
        have R := rc_of_phi U Sκ eK eP Lx s (v := ![⟨_, o⟩, ⟨_, m⟩]) rfl rfl ((q uf_phi ![⟨_, κm⟩, ⟨P, mP⟩] _ rfl rfl rfl rfl).mp top)
        have R' := rc_of_phi U Sκ eK eP Lx s' (v := ![⟨_, o'⟩, ⟨_, m'⟩]) rfl rfl ((self s'.limit ⟨_, o'⟩ ⟨_, m'⟩).mp h).1
        obtain ⟨rfl, h1, h2⟩ := same_pair (fun y hy hy' => ⟨ag _ _ _ _ s s' R R' y hy hy', ag _ _ _ _ s' s R' R y hy' hy⟩) s s' m m' l l'
        refine k.mpr ?_
        obtain ⟨φ', hφ'⟩ := uf_evv.{u} c 3
        have a1 := hφ' W dW s.limit ![⟨_, o⟩, ⟨_, m⟩, ⟨_, gm s.limit⟩]
        have a2 := hφ' W' dW s.limit ![⟨_, o'⟩, ⟨_, m'⟩, ⟨_, gm s.limit⟩]
        exact (a1.trans ((Tru.in_same h1 h2 φ' _ _ fun i => by fin_cases i <;> rfl).trans a2.symm)).mpr h
      · have := (pair_iff.mp e1).1
        have : place x = (∅ : ZFSet.{u}).rank := by rw [← this, Ordinal.rank_toZFSet]
        rw [ZFSet.rank_empty] at this
        exact absurd (omega0_pos.trans_le inf) (this ▸ lt_irrefl _)
    · intro h
      exact .inl ⟨_, ξκ, inf, d, P, c, w, rfl, h⟩
  have big := Filter.inter_mem G (closure_ae U (fam U) d P)
  by_cases h : ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))
  · refine (self0.mp h).2 ?_
    obtain ⟨b1, l1, m1⟩ := gen_lim Ld mP
    obtain ⟨b2, l2, m2⟩ := gen_lim Ld (gm (V := fam U) Ld)
    let b := max (max b1 b2) (Order.succ (typeLT Ω))
    have bd : b < d := max_lt (max_lt l1 l2) (Ld.succ_lt κd)
    have n1 : P ∈ Lev (fam U) b := lev_mono ((le_max_left _ _).trans (le_max_left _ _)) m1
    have n2 : gc c ∈ Lev (fam U) b := lev_mono ((le_max_right _ _).trans (le_max_left _ _)) m2
    have n3 : (typeLT Ω).toZFSet ∈ Lev (fam U) b := (ord_mem _ _).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))
    obtain ⟨u, hu, eu⟩ := Dl.cut (V := fam U) (a := b) (Q := fun ξ => ξ ∈ (typeLT Ω).toZFSet ∧ Rl (ZV (fam U)) P ξ (gc c)) ((Dl.memc n3 0).and
      ((((((bd_rl.{u+1}.dl (V := fam U) b).rename (![1, 0, 2] : Fin 3 → Fin 3)).fix (⟨_, n2⟩ : Lev (fam U) b)).fix (⟨_, n1⟩ : Lev (fam U) b))).congr fun v => Iff.rfl))
    refine ⟨⟨u, lev_mono (Ld.succ_lt bd).le hu⟩, ⟨fun z hz => ((eu z).mp hz).2.1, Filter.mem_of_superset big fun x hx => ?_⟩, fun ξ hξ => ((eu ξ).mp hξ).2.2⟩
    have m : (place x).toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ x)
    exact (eu _).mpr ⟨lev_transitive (V := fam U) b _ n3 _ m, m, (key x hx).mpr h⟩
  · obtain ⟨u, hu, k⟩ := not_not.mp fun no => h (self0.mpr ⟨top, no⟩)
    obtain ⟨x, hx, h1⟩ := U.U.nonempty_of_mem (Filter.inter_mem big hu.2)
    exact h ((key x hx).mp (k _ h1))

end Main

/-! ### Small size -/

/-- **A level at ξ can be made small**, and at most |ξ| given subsets of ξ in it are kept. -/
theorem shrink_keep {W : Set ZFSet.{u}} {ξ d : Ordinal.{u}} (s : SmG W ξ d) {T : Set ZFSet.{u}} (hT : T ⊆ Lev W d) (sT : ∀ t ∈ T, t ⊆ ξ.toZFSet) (cT : #T ≤ Cardinal.lift.{u+1} ξ.card) :
    ∃ W₁ d₁, SmL W₁ ξ d₁ ∧ LongC ξ d₁ ∧ ∀ t ∈ T, t ∈ Lev W₁ d₁ ∧ (t ∈ W₁ ↔ t ∈ W) := by
  have hE := s.long.ample
  have Ld := s.limit
  let G : Set (Lev W d) := {z | z.1 ∈ T ∨ ∃ a < ξ, z.1 = a.toZFSet}
  have kG := Sam.sp_kap hE s.lt s.normal G
  obtain ⟨W', ξ', d', J, h, h1, h2, Ld', h4, h5, ⟨h6, h7⟩, h8⟩ := level_of_elm s.normal.sub hE s.lt (sp_elm hE s.lt s.normal G) kG
  have fx : ∀ a < ξ, ∃ x : Lev W' d', x.1 = a.toZFSet ∧ (J x).1 = a.toZFSet := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    intro ha
    obtain ⟨x, hx⟩ := (h8 ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans s.lt)⟩).mpr (Sp.self (y := ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans s.lt)⟩) (.inr ⟨a, ha, rfl⟩))
    have hx1 : (J x).1 = a.toZFSet := congrArg Subtype.val hx
    refine ⟨x, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, hx1⟩
    · have mz := lev_transitive (V := W') d' _ x.2 _ hz
      have k := (h.mem ⟨z, mz⟩ x).mp hz
      rw [hx1] at k
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.mp k
      obtain ⟨x', e1, e2⟩ := ih b hb (hb.trans ha)
      have : (⟨z, mz⟩ : Lev W' d') = x' := h.inj (Subtype.ext (e.symm.trans e2.symm))
      rw [show z = x'.1 from congrArg Subtype.val this, e1]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨x', e1, e2⟩ := ih b hb (hb.trans ha)
      rw [← e1]
      exact (h.mem x' x).mpr (by rw [e2, hx1]; exact hz)
  -- subsets of ξ do not move
  have keep {x : Lev W' d'} (hx : (J x).1 ⊆ ξ.toZFSet) : x.1 = (J x).1 := by
    ext z
    constructor
    · intro hz
      have mz := lev_transitive (V := W') d' _ x.2 _ hz
      have k := (h.mem ⟨z, mz⟩ x).mp hz
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.mp (hx k)
      obtain ⟨x', e1, e2⟩ := fx b hb
      have : (⟨z, mz⟩ : Lev W' d') = x' := h.inj (Subtype.ext (e.symm.trans e2.symm))
      rw [show z = x'.1 from congrArg Subtype.val this, e1, e]; exact k
    · intro hz
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hx hz)
      obtain ⟨x', e1, e2⟩ := fx b hb
      rw [← e1]; exact (h.mem x' x).mpr (by rw [e2]; exact hz)
  have ek : ξ' = ξ := by
    have := keep (x := ⟨ξ'.toZFSet, (ord_mem _ _).mpr h6⟩) (by rw [h7])
    exact Ordinal.toZFSet_injective (this.trans h7)
  subst ek
  have hk : ∀ x : Lev W' d', x.1 = ξ'.toZFSet → (J x).1 = ξ'.toZFSet := fun x hx => by
    have : x = ⟨ξ'.toZFSet, (ord_mem _ _).mpr h6⟩ := Subtype.ext hx
    rw [this]; exact h7
  have ls := h.long Ld' Ld s.normal.sub h6 h7 s.long
  refine ⟨W', d', ⟨h6, ?_, ls.ample, h.normal Ld' Ld h4 h6 h7 s.normal, wf_all h s hk⟩, ls, fun t ht => ?_⟩
  · have i1 : #(Iio d') ≤ #(Sp G) := Cardinal.mk_le_of_injective (f := fun a => ⟨(J ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩).1, (h8 _).mp ⟨_, rfl⟩⟩) fun a b e => by
      have := h.inj (Subtype.ext (congrArg (fun z : Sp G => z.1) e))
      exact Subtype.ext (Ordinal.toZFSet_injective (congrArg (fun z : Lev W' d' => z.1) this))
    rw [Cardinal.mk_Iio_ordinal] at i1
    have inf : ℵ₀ ≤ Cardinal.lift.{u+1} ξ'.card := by rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card s.inf.le
    have cG : #G ≤ Cardinal.lift.{u+1} ξ'.card := by
      let f : G → (T ∪ (Ordinal.toZFSet '' Iio ξ') : Set ZFSet.{u}) := fun z => ⟨z.1.1, z.2.imp id fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩
      refine (Cardinal.mk_le_of_injective (f := f) fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : (T ∪ (Ordinal.toZFSet '' Iio ξ') : Set ZFSet.{u}) => z.1) e))).trans ?_
      refine (Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le cT ?_) inf))
      exact Cardinal.mk_image_le.trans (Cardinal.mk_Iio_ordinal ξ').le
    exact Cardinal.lift_le.mp ((i1.trans (sp_card _)).trans (max_le inf cG))
  · obtain ⟨x, hx⟩ := (h8 ⟨t, hT ht⟩).mpr (Sp.self (y := ⟨t, hT ht⟩) (.inl ht))
    have hx1 : (J x).1 = t := congrArg Subtype.val hx
    have e := keep (x := x) (by rw [hx1]; exact sT t ht)
    rw [hx1] at e
    refine ⟨e ▸ x.2, ?_⟩
    have := h.big x
    rw [e, hx1] at this; exact this

theorem row_sub {S : ZFSet.{u}} {κ a : Ordinal.{u}} : row S κ a ⊆ κ.toZFSet := fun _ h => (mem_row.mp h).1

/-- **Two small levels with the rows of S that disagree**, at almost all ξ. -/
theorem disagree_rel {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {S : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) {E : Ordinal.{u}} (hS : S ∈ Lev (fam U) E) (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) :
    ∀ᶠ x in (U.U : Filter Ω), ∃ W d W' d', (SmL.{u} W (place x) d ∧ LongC (place x) d) ∧ (SmL W' (place x) d' ∧ LongC (place x) d') ∧ Rc S (place x) W d ∧ Rc S (place x) W' d' ∧ ∃ y, Dgr W d W' d' y := by
  refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (no_agr_rel U Sκ hS rows)) fun x hx => ?_
  have hx : ¬ ∀ W d W' d', SmG.{u} W (place x) d → SmG W' (place x) d' → Rc S (place x) W d → Rc S (place x) W' d' → ∀ y ∈ Lev W d, y ∈ Lev W' d' → y ∈ W → y ∈ W' := hx
  push Not at hx
  obtain ⟨W, d, W', d', s, s', R, R', y, m, m', k, k'⟩ := hx
  let T : Set ZFSet.{u} := insert y ((fun a => row S (place x) a) '' Iio (place x))
  have sT : ∀ t ∈ T, t ⊆ (place x).toZFSet := by
    rintro t (rfl | ⟨a, -, rfl⟩)
    · exact s.normal.sub _ k
    · exact row_sub
  have cT : #T ≤ Cardinal.lift.{u+1} (place x).card := by
    have inf : ℵ₀ ≤ Cardinal.lift.{u+1} (place x).card := by rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card s.inf.le
    refine Cardinal.mk_insert_le.trans ((add_le_add_left (Cardinal.mk_image_le.trans (Cardinal.mk_Iio_ordinal _).le) _).trans ?_)
    exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl (Cardinal.one_le_aleph0.trans inf)) inf)
  obtain ⟨W₁, d₁, s1, l1, h1⟩ := shrink_keep s (T := T) (by rintro t (rfl | ⟨a, ha, rfl⟩); exacts [m, (R a ha).1]) sT cT
  obtain ⟨W₂, d₂, s2, l2, h2⟩ := shrink_keep s' (T := T) (by rintro t (rfl | ⟨a, ha, rfl⟩); exacts [m', (R' a ha).1]) sT cT
  have ra (a) (ha : a < place x) : row S (place x) a ∈ T := .inr ⟨a, ha, rfl⟩
  exact ⟨W₁, d₁, W₂, d₂, ⟨s1, l1⟩, ⟨s2, l2⟩, fun a ha => ⟨(h1 _ (ra a ha)).1, (h1 _ (ra a ha)).2.mpr (R a ha).2⟩, fun a ha => ⟨(h2 _ (ra a ha)).1, (h2 _ (ra a ha)).2.mpr (R' a ha).2⟩,
    y, (h1 y (.inl rfl)).1, (h2 y (.inl rfl)).1, (h1 y (.inl rfl)).2.mpr k, fun h => k' ((h2 y (.inl rfl)).2.mp h)⟩

end Mix
end LogicUnity.CrossRepo.MainCoitPart
