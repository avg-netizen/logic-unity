import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisAe

/-!
# Small levels disagree at almost all ξ, without an assumption on L[U]

`no_agr`: **U is a normal measure on all subsets of κ. Then the set of the ξ < κ at which small levels agree is not in U.** `disagree_ae`: so for almost all ξ < κ there are two small levels L_d[W], L_d'[W'] at ξ and a set y in both with y ∈ W, y ∉ W'.
No assumption on the sets in L[U].

Proof. Let K be the set of all traces, P the same set with ranks, and d the least long ordinal with P ∈ L_d[V]. At almost all ξ the set P ∩ V_ξ is a trace that comes from L_d[V]. If small levels agree at ξ, all levels with the same trace have the same truths,
so for almost all ξ a formula c is true in L_d[V] at (κ, P, c) iff (ξ, P ∩ V_ξ, c) ∈ K. Hence L_d[V] defines its own truth from κ and P. This is impossible.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm sp_card)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

section Formula
variable (S : Str.{v})

/-- y is a pair with first entry in ξ. -/
def Fs (ξ y : S.M) : Prop := ∃ b, S.E b y ∧ ∃ o, S.E o b ∧ ∃ a, S.E a b ∧ S.Pr y o a ∧ S.E o ξ

/-- "(ξ, (the part of P below ξ, x)) is the second entry of a member of P." -/
def Rl (P ξ x : S.M) : Prop := ∃ w, S.E w P ∧ ∃ b, S.E b w ∧ ∃ o, S.E o b ∧ ∃ z, S.E z b ∧ S.Pr w o z ∧ ∃ b1, S.E b1 z ∧ ∃ r, S.E r b1 ∧ S.Pr z ξ r ∧ ∃ b2, S.E b2 r ∧ ∃ q, S.E q b2 ∧ S.Pr r q x ∧
  (∀ y, S.E y q → S.E y P ∧ Fs S ξ y) ∧ ∀ y, S.E y P → Fs S ξ y → S.E y q

end Formula

theorem bd_rl : Bd.{v} 3 fun S x => Rl S (x 0) (x 1) (x 2) := by unfold Rl Fs; bdp

theorem pair_parts {a b : ZFSet.{u}} : ∃ c ∈ ZFSet.pair a b, a ∈ c ∧ b ∈ c :=
  ⟨{a, b}, by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl, ZFSet.mem_pair.mpr (.inl rfl), ZFSet.mem_pair.mpr (.inr rfl)⟩

theorem fs_iff {V : Set ZFSet.{u}} {ξ y : ZFSet.{u}} : Fs (ZV V) ξ y ↔ ∃ o ∈ ξ, ∃ a, y = ZFSet.pair o a := by
  constructor
  · rintro ⟨b, -, o, -, a, -, e, h⟩; exact ⟨o, h, a, prZ.mp e⟩
  · rintro ⟨o, h, a, rfl⟩
    obtain ⟨c, h1, h2, h3⟩ := pair_parts (a := o) (b := a)
    exact ⟨c, h1, o, h2, a, h3, prZ.mpr rfl, h⟩

theorem rl_iff {V : Set ZFSet.{u}} {K P : ZFSet.{u}} (hP : ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z) {ξ : Ordinal.{u}} (Lξ : Order.IsSuccLimit ξ) {x : ZFSet.{u}} :
    Rl (ZV V) P ξ.toZFSet x ↔ ZFSet.pair ξ.toZFSet (ZFSet.pair (tr P ξ) x) ∈ K := by
  have fs {y : ZFSet.{u}} (hy : y ∈ P) : Fs (ZV V) ξ.toZFSet y ↔ y.rank < ξ := by
    obtain ⟨z, -, rfl⟩ := (hP y).mp hy
    rw [fs_iff]
    constructor
    · rintro ⟨o, ho, a, e⟩
      obtain ⟨rfl, -⟩ := pair_iff.mp e
      have h := Ordinal.toZFSet_mem_toZFSet_iff.mp ho
      exact pair_rank Lξ (by rwa [Ordinal.rank_toZFSet]) h
    · intro h
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Tru.rk_pair.2.trans h), _, rfl⟩
  constructor
  · rintro ⟨w, hw, -, -, o, -, z, -, e1, -, -, r, -, e2, -, -, q, -, e3, h1, h2⟩
    obtain ⟨z', hz, e⟩ := (hP w).mp hw
    have e1 := prZ.mp e1
    rw [e] at e1
    obtain ⟨-, rfl⟩ := pair_iff.mp e1
    have : q = tr P ξ := by
      refine ZFSet.ext fun y => ?_
      rw [mem_tr]
      exact ⟨fun h => ⟨(h1 y h).1, (fs (h1 y h).1).mp (h1 y h).2⟩, fun h => h2 y h.1 ((fs h.1).mpr h.2)⟩
    rw [← this, ← prZ.mp e3, ← prZ.mp e2]; exact hz
  · intro h
    obtain ⟨b, h1, h2, h3⟩ := pair_parts (a := (ZFSet.pair ξ.toZFSet (ZFSet.pair (tr P ξ) x)).rank.toZFSet) (b := ZFSet.pair ξ.toZFSet (ZFSet.pair (tr P ξ) x))
    obtain ⟨b1, k1, -, k3⟩ := pair_parts (a := ξ.toZFSet) (b := ZFSet.pair (tr P ξ) x)
    obtain ⟨b2, l1, l2, -⟩ := pair_parts (a := tr P ξ) (b := x)
    exact ⟨_, (hP _).mpr ⟨_, h, rfl⟩, b, h1, _, h2, _, h3, prZ.mpr rfl, b1, k1, _, k3, prZ.mpr rfl, b2, l1, _, l2, prZ.mpr rfl, fun y hy => ⟨(mem_tr.mp hy).1, (fs (mem_tr.mp hy).1).mpr (mem_tr.mp hy).2⟩, fun y hy k => mem_tr.mpr ⟨hy, (fs hy).mp k⟩⟩

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- The set of the traces, with ranks. -/
theorem exists_P : ∃ E, ∃ P ∈ Lev (fam U) E, ∃ K : ZFSet.{u}, (∀ z, z ∈ K ↔ KP (fam U) (typeLT Ω) z) ∧ ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z := by
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  obtain ⟨E0, K, hK, eK⟩ := exists_K hV Lκ
  obtain ⟨E1, F, hF, eF⟩ := rank_graph hV E0
  let ν := Order.succ (max (max E0.card E1.card) ℵ₀)
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let b := ν.ord
  have Lb : Order.IsSuccLimit b := isSuccLimit_ord ν0.le
  have b0 : E0 < b := lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have b1 : E1 < b := lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have t := lev_transitive (V := fam U) b
  have mK := lev_mono b0.le hK
  have mF := lev_mono b1.le hF
  obtain ⟨P, hP, eP⟩ := Dl.cut (V := fam U) (a := b) (Q := fun w => ∃ z o : Lev (fam U) b, z.1 ∈ K ∧ ZFSet.pair z.1 o.1 ∈ F ∧ w = ZFSet.pair o.1 z.1)
    (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) b) (z : Lev (fam U) b) => ∃ o : Lev (fam U) b, z.1 ∈ K ∧ ZFSet.pair z.1 o.1 ∈ F ∧ (v 0).1 = ZFSet.pair o.1 z.1)
      (Df.ex (Q := fun (v : Fin 2 → Lev (fam U) b) (o : Lev (fam U) b) => (v 1).1 ∈ K ∧ ZFSet.pair (v 1).1 o.1 ∈ F ∧ (v 0).1 = ZFSet.pair o.1 (v 1).1)
        ((Dl.memc mK 1).and (Df.and (((Dl.at t (3 : Fin 4) 1 2).fix (⟨F, mF⟩ : Lev (fam U) b)).congr fun v => Iff.rfl) (Dl.pair t 0 2 1)))))
  refine ⟨_, P, hP, K, eK, fun w => (eP w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, z, o, h1, h2, rfl⟩
    obtain ⟨z', -, e⟩ := (eF _).mp h2
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    exact ⟨z.1, h1, by rw [e2, ← e1]⟩
  · rintro ⟨z, hz, rfl⟩
    have h0 := lev_transitive (V := fam U) _ _ hK _ hz
    have mz := lev_mono b0.le h0
    have mr : z.rank.toZFSet ∈ Lev (fam U) b := (ord_mem _ _).mpr ((rank_lt h0).trans b0)
    exact ⟨pair_lim Lb mr mz, ⟨z, mz⟩, ⟨_, mr⟩, hz, (eF _).mpr ⟨z, h0, rfl⟩, rfl⟩

/-- **Small levels do not agree at almost all ξ.** -/
theorem no_agr : {x : Ω | Agr.{u} (place x)} ∉ U.U := by
  intro G
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  obtain ⟨E, P, hE, K, eK, eP⟩ := exists_P U
  -- the least long level with P
  have ex : ∃ d, LongC (typeLT Ω) d ∧ P ∈ Lev (fam U) d := by
    obtain ⟨μ, h1, h2⟩ := exists_limit (max (max (typeLT Ω).card ℵ₀) E.card)
    exact ⟨μ.ord, long_card (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1) h2 (lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1)), lev_mono (lt_ord.mpr ((le_max_right _ _).trans_lt h1)).le hE⟩
  obtain ⟨d, ⟨ld, mP⟩, mn⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {d | LongC (typeLT Ω) d ∧ P ∈ Lev (fam U) d} ex
  have lst : Lst (fam U) (typeLT Ω) d P := ⟨ld, fun e he l m => mn e ⟨l, m⟩ he⟩
  have d0 : 0 < d := pos_of_gt (rank_lt mP)
  have κd := ld.lt d0
  have Ld := (ld.ample.closed d0).limit
  have t := lev_transitive (V := fam U) d
  have κm : (typeLT Ω).toZFSet ∈ Lev (fam U) d := (ord_mem _ _).mpr κd
  have sub : ∀ z ∈ P, z.rank < typeLT Ω := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (eP w).mp hw
    have := kp_rank Lκ ((eK z).mp hz)
    exact pair_rank Lκ (by rwa [Ordinal.rank_toZFSet]) this
  -- the formula that is false at itself
  have UF3 : UF.{u} 3 fun V δ v => ¬ ∃ u : Lev V δ, u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1 := by
    have b : Bd.{u+1} 4 fun S x => ∀ ξ, S.E ξ (x 3) → Rl S (x 1) ξ (x 2) := Bd.all (Q := fun S x ξ => Rl S (x 1) ξ (x 2)) ⟨3, fun _ _ => rfl⟩ ((bd_rl.rename (![1, 4, 2] : Fin 3 → Fin 5)).congr fun S x => Iff.rfl)
    exact (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (u : Lev V δ) => u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1) ((UF.big 3).and ((UF.bd b).congr fun V δ _ v => Iff.rfl))).not
  obtain ⟨φ, hφ⟩ := UF3
  obtain ⟨c, hc⟩ := Tru.exists_pg 3 φ
  have gm : gc c ∈ Lev (fam U) d := (mem_lz _ d).mp (Tru.gc_mem (goo_lz (V := fam U) Ld) c)
  have self : ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c)) ↔ ¬ ∃ u : Lev (fam U) d, u.1 ∈ fam U ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV (fam U)) P ξ (gc c) :=
    (hc (fam U) (Lev (fam U) d) (lz (fam U) d) (fun z => mem_lz _ d) ![⟨_, κm⟩, ⟨P, mP⟩, ⟨_, gm⟩]).trans (hφ (fam U) d Ld _).symm
  -- for almost all ξ the truth is read from P
  have key : ∀ x ∈ {x : Ω | Agr.{u} (place x)} ∩ {x : Ω | ω ≤ place x ∧ Order.IsSuccLimit (place x) ∧ ∀ y ∈ Sp (Gs (fam U) (typeLT Ω) d P (place x)), y.rank < typeLT Ω → y.rank < place x},
      (Rl (ZV (fam U)) P (place x).toZFSet (gc c) ↔ ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))) := by
    rintro x ⟨ag, inf, Lx, cl⟩
    have ξκ : place x < typeLT Ω := typein_lt_type _ x
    have w : Wt (fam U) (typeLT Ω) (place x) d P := ⟨lst, mP, sub, cl⟩
    rw [rl_iff eP Lx, eK]
    constructor
    · rintro ⟨ξ, -, -, e, p, c', w', e1, h⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e1
      obtain ⟨e4, e3⟩ := pair_iff.mp e2
      obtain rfl := Ordinal.toZFSet_injective e1
      obtain rfl := Tru.gc_inj e3
      exact (trace_iff U ag inf ξκ w w' e4 c).mpr h
    · intro h
      exact ⟨_, ξκ, inf, d, P, c, w, rfl, h⟩
  have big := Filter.inter_mem G (closure_ae U (fam U) d P)
  by_cases h : ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))
  · refine self.mp h ?_
    obtain ⟨b1, l1, m1⟩ := gen_lim Ld mP
    obtain ⟨b2, l2, m2⟩ := gen_lim Ld gm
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
  · obtain ⟨u, hu, k⟩ := not_not.mp fun no => h (self.mpr no)
    obtain ⟨x, hx, h1⟩ := U.U.nonempty_of_mem (Filter.inter_mem big hu.2)
    exact h ((key x hx).mp (k _ h1))

/-- **At almost all ξ < κ two small levels disagree.** -/
theorem disagree_ae : {x : Ω | ∃ W d W' d', SmG.{u} W (place x) d ∧ SmG W' (place x) d' ∧ ∃ y, y ∈ Lev W d ∧ y ∈ Lev W' d' ∧ y ∈ W ∧ y ∉ W'} ∈ U.U := by
  refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (no_agr U)) fun x hx => ?_
  have hx : ¬ Agr (place x) := hx
  unfold Agr at hx
  push Not at hx
  obtain ⟨W, d, W', d', s, s', y, h⟩ := hx
  exact ⟨W, d, W', d', s, s', y, h⟩

end Main

end Dis
end LogicUnity.CrossRepo.MainCoitPart
