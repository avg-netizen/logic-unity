import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisForm

/-!
# The set of the traces

`k1_iff`: what the formula says at one level. `exists_K`: **the set {z : KP V κ z} is an element of some L_E[V].**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

theorem vt2 (a b : ZFSet.{u}) : vt ![a, b] = ZFSet.pair (ZFSet.pair ∅ a) b := rfl

theorem gen_lim {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d) {x : ZFSet.{u}} (hx : x ∈ Lev V d) : ∃ b < d, x ∈ Lev V b := by
  rw [lev_limit hd] at hx
  simpa only [mem_iUnion, mem_Iio, exists_prop] using hx

theorem pair_rank {a b : ZFSet.{u}} {o : Ordinal.{u}} (L : Order.IsSuccLimit o) (ha : a.rank < o) (hb : b.rank < o) : (ZFSet.pair a b).rank < o := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (L.succ_lt (L.succ_lt ha)) (L.succ_lt (max_lt (L.succ_lt ha) (L.succ_lt hb)))

theorem gc_rank (c : Pg) : (gc.{u} c).rank < ω := by
  have L : Order.IsSuccLimit (ω : Ordinal.{u}) := isSuccLimit_omega0
  have pr {a b : ZFSet.{u}} (ha : a.rank < ω) (hb : b.rank < ω) : (ZFSet.pair a b).rank < ω := pair_rank L ha hb
  have nu (n : ℕ) : (Tru.nu.{u} n).rank < ω := by rw [Tru.nu, Ordinal.rank_toZFSet]; exact Ordinal.natCast_lt_omega0 n
  induction c with
  | skip p ih => exact pr (nu _) (pr (nu _) ih)
  | all p ih => exact pr (nu _) (pr (nu _) ih)
  | imp p q ih ih' => exact pr (nu _) (pr (nu _) (pr ih ih'))
  | _ => exact pr (nu _) (pr (nu _) (nu _))

theorem long_fix {κ e : Ordinal.{u}} (l : LongC κ e) (h0 : 0 < e) : e ∈ fixC κ :=
  ⟨l.ample.limC h0, l.lt h0, fun x hx => by obtain ⟨f, hf, h1, h2⟩ := l x hx; exact (hf.2.2 x h1).trans h2⟩

theorem fix_ample {κ e : Ordinal.{u}} (h : e ∈ fixC κ) : Ample e := fixC_ample h

/-! ### What the formula says at one level -/

section Level
variable {V : Set ZFSet.{u}} {F : ZFSet.{u}} (gF : RkG F)
include gF

theorem rin_iff {a : ZFSet.{u}} (m : rp a ∈ F) {ξ : Ordinal.{u}} : Rin (ZV V) F ξ.toZFSet a ↔ a.rank < ξ := by
  constructor
  · rintro ⟨o, ho, k⟩
    have k := vlZ.mp k
    have e := rp_eq gF k
    have ho : o ∈ ξ.toZFSet := ho
    rw [e] at ho; exact Ordinal.toZFSet_mem_toZFSet_iff.mp ho
  · exact fun h => ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr h, vlZ.mpr m⟩

variable {e κ : Ordinal.{u}} (Le : Order.IsSuccLimit e) (κe : κ < e) (cF : ∀ a ∈ Lev V e, rp a ∈ F) {C T : ZFSet.{u}} (hT : Full (ZV V) (fun i => nu i) (lz V e) C T)
include Le κe cF hT

omit gF κe cF in
theorem vl_iff {c x : ZFSet.{u}} : (ZV V).Vl T c x ↔ ∃ p, c = gc p ∧ x ∈ Lev V e ∧ ev V (lz V e) p x := by
  have h := ((Tru.full_iff (goo_lz Le)).mp hT).2
  refine vlZ.trans ((h _).trans ⟨?_, ?_⟩)
  · rintro ⟨p, y, hy, e, k⟩
    obtain ⟨rfl, rfl⟩ := pair_iff.mp e
    exact ⟨p, rfl, (mem_lz V _).mp hy, k⟩
  · rintro ⟨p, rfl, hx, k⟩; exact ⟨p, x, (mem_lz V _).mpr hx, rfl, k⟩

theorem xr_iff {ξ : Ordinal.{u}} (ξ0 : 0 < ξ) {p x : ZFSet.{u}} (hp : p ∈ Lev V e) (hx : x ∈ Lev V e) :
    Xr (ZV V) (lz V e) C T F ξ.toZFSet (vt ![κ.toZFSet, p]) x ↔ x ∈ Sp (Gs V κ e p ξ) := by
  have t := lev_transitive (V := V) e
  have ce := ((Tru.full_iff (goo_lz Le)).mp hT).1
  let N : Set ZFSet.{u} := {u | u ∈ Lev V e ∧ u.rank < ξ}
  let k' : Lev V e := ⟨κ.toZFSet, (ord_mem _ _).mpr κe⟩
  let p' : Lev V e := ⟨p, hp⟩
  have eG : Gs V κ e p ξ = {y : Lev V e | y = k' ∨ y = p' ∨ y.1 ∈ N} := by
    ext y
    exact or_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ (or_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩)
  have ne : N.Nonempty := ⟨∅, by simpa using (ord_mem (V := V) e 0).mpr Le.bot_lt, by simpa using ξ0⟩
  rw [eG, sp_iff Le k' p' (N := N) (fun _ h => h.1) ne hx]
  have ch (Y : ZFSet.{u}) : Ch (ZV V) (lz V e) F ξ.toZFSet (vt ![κ.toZFSet, p]) Y ↔ ChG N (vt ![κ.toZFSet, p]) Y := by
    refine forall_congr' fun s => imp_congr_right fun _ => or_congr Iff.rfl (exists_congr fun s' => and_congr_right fun _ => exists_congr fun a => ?_)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1 := (mem_lz V e).mp h1
      exact ⟨⟨h1, (rin_iff gF (cF _ h1)).mp h3⟩, prZ.mp h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨(mem_lz V e).mpr h1, prZ.mpr h2, (rin_iff gF (cF _ h1)).mpr h3⟩
  have ap {c : Pg} {s x' : ZFSet.{u}} (hs : s ∈ Lev V e) (hx' : x' ∈ Lev V e) : (∃ u, (ZV V).E u (lz V e) ∧ (ZV V).Pr u s x' ∧ (ZV V).Vl T (gc c) u) ↔ ev V (lz V e) c (ZFSet.pair s x') := by
    constructor
    · rintro ⟨u, -, h1, h2⟩
      obtain ⟨c', e1, -, h3⟩ := (vl_iff Le hT).mp h2
      obtain rfl := Tru.gc_inj e1
      rw [← prZ.mp h1]; exact h3
    · intro h
      have m := pair_lim Le hs hx'
      exact ⟨_, (mem_lz V e).mpr m, prZ.mpr rfl, (vl_iff Le hT).mpr ⟨c, rfl, m, h⟩⟩
  constructor
  · rintro ⟨c, hc, Y, hY, s, hs, h1, h2⟩
    obtain ⟨c, rfl⟩ := (ce c).mp hc
    have hY := (mem_lz V e).mp hY
    exact ⟨c, Y, hY, s, hs, (ch Y).mp h1, fun x' hx' => (ap (t _ hY _ hs) hx').symm.trans (h2 x' ((mem_lz V e).mpr hx'))⟩
  · rintro ⟨c, Y, hY, s, hs, h1, h2⟩
    exact ⟨gc c, (ce _).mpr ⟨c, rfl⟩, Y, (mem_lz V e).mpr hY, s, hs, (ch Y).mpr h1, fun x' hx' => (ap (t _ hY _ hs) ((mem_lz V e).mp hx')).trans (h2 x' ((mem_lz V e).mp hx'))⟩

variable {B : Ordinal.{u}} (eB : e < B) {cf : Pg} (hcf : ∀ p ∈ Lev V e, ev V (lz V e) cf (vt ![κ.toZFSet, p]) ↔ Lst V κ e p)
include eB hcf

/-- **The conditions at one level.** -/
theorem k1_iff {ξ : Ordinal.{u}} (ξ0 : 0 < ξ) {q c : ZFSet.{u}} : K1 (ZV V) (lz V B) κ.toZFSet (gc cf) (ZFSet.pair ∅ κ.toZFSet) ξ.toZFSet q c (lz V e) C T F ↔
    ∃ p, Wt V κ ξ e p ∧ q = tr p ξ ∧ ∃ c' : Pg, c = gc c' ∧ ev V (lz V e) c' (ZFSet.pair (vt ![κ.toZFSet, p]) (gc c')) := by
  have t := lev_transitive (V := V) e
  have κm : κ.toZFSet ∈ Lev V e := (ord_mem _ _).mpr κe
  have pm : ∀ p ∈ Lev V e, vt ![κ.toZFSet, p] ∈ Lev V e := fun p hp => Tru.vt_lev Le _ fun i => by fin_cases i; exacts [κm, hp]
  constructor
  · rintro ⟨(p : ZFSet.{u}), hp, s0, -, e0, h1, h2, h3, h4, h5, s2, -, e2, h6⟩
    have hp := (mem_lz V e).mp hp
    have e0 : s0 = vt ![κ.toZFSet, p] := prZ.mp e0
    subst e0
    have e2 := prZ.mp e2
    subst e2
    have cp {z : ZFSet.{u}} (hz : z ∈ p) : rp z ∈ F := cF _ (t _ hp _ hz)
    obtain ⟨c', e1, -, k⟩ := (vl_iff Le hT).mp h1
    obtain rfl := Tru.gc_inj e1
    obtain ⟨c, rfl, -, k'⟩ := (vl_iff Le hT).mp h6
    refine ⟨p, ⟨(hcf p hp).mp k, hp, fun z hz => (rin_iff gF (cp hz)).mp (h2 z hz), fun x hx l => ?_⟩, ?_, c, rfl, k'⟩
    · obtain ⟨_, _, _, hx', _⟩ := id hx
      exact (rin_iff gF (cF _ hx')).mp (h5 x ((mem_lz V e).mpr hx') ((xr_iff gF Le κe cF hT ξ0 hp hx').mpr hx) ((rin_iff gF (cF _ hx')).mpr l))
    · ext z
      rw [mem_tr]
      constructor
      · intro hz
        obtain ⟨k1, k2⟩ := h3 z hz
        exact ⟨k1, (rin_iff gF (cp k1)).mp k2⟩
      · rintro ⟨k1, k2⟩; exact h4 z k1 ((rin_iff gF (cp k1)).mpr k2)
  · rintro ⟨p, h, rfl, c, rfl, k⟩
    have hp := h.mem
    have cp {z : ZFSet.{u}} (hz : z ∈ p) : rp z ∈ F := cF _ (t _ hp _ hz)
    have m0 := pm p hp
    have m2 := pair_lim Le m0 ((mem_lz V e).mp (Tru.gc_mem (goo_lz (V := V) Le) c))
    have up {z : ZFSet.{u}} (h : z ∈ Lev V e) : z ∈ lz V B := (mem_lz V B).mpr (lev_mono eB.le h)
    refine ⟨p, (mem_lz V e).mpr hp, _, up m0, prZ.mpr rfl, (vl_iff Le hT).mpr ⟨cf, rfl, m0, (hcf p hp).mpr h.lst⟩, fun z hz => (rin_iff gF (cp hz)).mpr (h.sub z hz), fun z hz => ?_, fun z hz k => ?_, fun x hx k1 k2 => ?_,
      _, up m2, prZ.mpr rfl, (vl_iff Le hT).mpr ⟨c, rfl, m2, k⟩⟩
    · obtain ⟨k1, k2⟩ := mem_tr.mp hz
      exact ⟨k1, (rin_iff gF (cp k1)).mpr k2⟩
    · exact mem_tr.mpr ⟨hz, (rin_iff gF (cp hz)).mp k⟩
    · have hx := (mem_lz V e).mp hx
      exact (rin_iff gF (cF _ hx)).mpr (h.cl x ((xr_iff gF Le κe cF hT ξ0 hp hx).mp k1) ((rin_iff gF (cF _ hx)).mp k2))

end Level

/-! ### The set -/

section Set
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet)
include hV

/-- **The set of the levels L_e[V]**, e ∈ `fixC κ` below B. -/
theorem exists_LL {B : Ordinal.{u}} (hB : Ample B) (κB : κ < B) : ∃ L ∈ Lev V (Order.succ B), ∀ M, M ∈ L ↔ ∃ e ∈ fixC κ, e < B ∧ M = lz V e := by
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨h1, h2⟩ := hΘ V κ hV
  have LB := (hB.closed (pos_of_gt κB)).limit
  have t := lev_transitive (V := V) B
  have U : UF.{u} 2 fun V δ v => ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ ∀ z : Lev V δ, z.1 ∈ (v 1).1 ↔ ∃ D w : Lev V δ, D.1 ∈ e.1 ∧ Θ.Sat (ZV V) ![z.1, D.1, (v 0).1, w.1] := by
    refine UF.ex (Q := fun V δ (v : Fin 2 → Lev V δ) (e : Lev V δ) => FxX (Lev V δ) (v 0).1 e.1 ∧ ∀ z : Lev V δ, z.1 ∈ (v 1).1 ↔ ∃ D w : Lev V δ, D.1 ∈ e.1 ∧ Θ.Sat (ZV V) ![z.1, D.1, (v 0).1, w.1]) ((uf_fix 0 2).and
      (UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (z : Lev V δ) => z.1 ∈ (v 1).1 ↔ ∃ D w : Lev V δ, D.1 ∈ (v 2).1 ∧ Θ.Sat (ZV V) ![z.1, D.1, (v 0).1, w.1]) ((UF.mem 3 1).iff
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (D : Lev V δ) => ∃ w : Lev V δ, D.1 ∈ (v 2).1 ∧ Θ.Sat (ZV V) ![(v 3).1, D.1, (v 0).1, w.1]) (UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (w : Lev V δ) => (v 4).1 ∈ (v 2).1 ∧ Θ.Sat (ZV V) ![(v 3).1, (v 4).1, (v 0).1, w.1])
        ((UF.mem 4 2).and ?_))))))
    have b : Bd.{u+1} 4 fun S x => Θ.Sat S x := ⟨Θ, fun _ _ => Iff.rfl⟩
    refine ((UF.bd b).rename (![3, 4, 0, 5] : Fin 4 → Fin 6)).congr fun V δ _ v => iff_of_eq (congrArg (Θ.Sat (ZV V)) (funext fun i => ?_))
    fin_cases i <;> rfl
  obtain ⟨φ, hφ⟩ := U
  obtain ⟨L, hL, eL⟩ := lev_cut (V := V) (a := B) φ ![⟨κ.toZFSet, (ord_mem _ _).mpr κB⟩]
  -- the elements of the level
  have key {e : Ordinal.{u}} (he : e ∈ fixC κ) (eB : e < B) (z : ZFSet.{u}) : z ∈ Lev V e ↔ ∃ D w : Lev V B, D.1 ∈ e.toZFSet ∧ Θ.Sat (ZV V) ![z, D.1, κ.toZFSet, w.1] := by
    constructor
    · intro hz
      obtain ⟨b, hb, m⟩ := gen_lim he.1.1.limit hz
      obtain ⟨D, k1, k2, w, hw, k3⟩ := h2 e (fix_ample he) he.2.1 b hb
      exact ⟨⟨D.toZFSet, (ord_mem _ _).mpr (k2.trans eB)⟩, ⟨w, lev_mono eB.le hw⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr k2, k3 z (lev_mono k1.le m)⟩
    · rintro ⟨⟨D, hD⟩, w, k1, k2⟩
      obtain ⟨-, D', T, rfl, -, -, -, m, -⟩ := h1 _ _ _ k2
      exact lev_mono (Ordinal.toZFSet_mem_toZFSet_iff.mp k1).le m
  refine ⟨L, hL, fun M => (eL M).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hM, h⟩
    obtain ⟨⟨e, me⟩, k1, k2⟩ := (hφ V B LB _).mpr h
    obtain ⟨o, rfl, ho⟩ := FxX.fixC t me k1
    have oB := (ord_mem _ _).mp me
    refine ⟨o, ho, oB, ?_⟩
    ext z
    rw [mem_lz, key ho oB]
    exact ⟨fun hz => (k2 ⟨z, t _ hM _ hz⟩).mp hz, fun hz => (k2 ⟨z, lev_mono oB.le ((key ho oB z).mpr hz)⟩).mpr hz⟩
  · rintro ⟨e, he, eB, rfl⟩
    refine ⟨lev_mono (LB.succ_lt eB).le (lz_mem V e), (hφ V B LB _).mp ⟨⟨e.toZFSet, (ord_mem _ _).mpr eB⟩, fxX_lev hV LB he eB, fun z => ?_⟩⟩
    exact (mem_lz V e).trans (key he eB z.1)

omit hV in
theorem tr_lev {B : Ordinal.{u}} (LB : Order.IsSuccLimit B) {p F : ZFSet.{u}} (hp : p ∈ Lev V B) (hF : F ∈ Lev V B) (gF : RkG F) (cF : ∀ z ∈ p, rp z ∈ F) {ξ : Ordinal.{u}} (hξ : ξ < B) : tr p ξ ∈ Lev V B := by
  obtain ⟨b1, l1, m1⟩ := gen_lim LB hp
  obtain ⟨b2, l2, m2⟩ := gen_lim LB hF
  let b := max (max b1 b2) (Order.succ ξ)
  have bB : b < B := max_lt (max_lt l1 l2) (LB.succ_lt hξ)
  have t := lev_transitive (V := V) b
  have n1 : p ∈ Lev V b := lev_mono ((le_max_left _ _).trans (le_max_left _ _)) m1
  have n2 : F ∈ Lev V b := lev_mono ((le_max_right _ _).trans (le_max_left _ _)) m2
  have n3 : ξ.toZFSet ∈ Lev V b := (ord_mem _ _).mpr ((Order.lt_succ ξ).trans_le (le_max_right _ _))
  obtain ⟨y, hy, e⟩ := Dl.cut (V := V) (a := b) (Q := fun z => z ∈ p ∧ ∃ o : Lev V b, o.1 ∈ ξ.toZFSet ∧ ZFSet.pair z o.1 ∈ F) ((Dl.memc n1 0).and
    (Df.ex (Q := fun (v : Fin 1 → Lev V b) (o : Lev V b) => o.1 ∈ ξ.toZFSet ∧ ZFSet.pair (v 0).1 o.1 ∈ F) ((Dl.memc n3 1).and
      (((Dl.at t (Fin.last 2) (((0 : Fin 1)↟)↟) ((Fin.last 1)↟)).fix (⟨F, n2⟩ : Lev V b)).congr fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl))))
  have : tr p ξ = y := by
    ext z
    rw [mem_tr, e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨t _ n1 _ h1, h1, ⟨z.rank.toZFSet, t _ n3 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h2)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h2, cF z h1⟩
    · rintro ⟨-, h1, o, h2, h3⟩
      refine ⟨h1, ?_⟩
      rw [rp_eq gF h3] at h2; exact Ordinal.toZFSet_mem_toZFSet_iff.mp h2
  rw [this]
  exact lev_mono (LB.succ_lt bB).le hy

omit hV in
theorem kp_rank (Lκ : Order.IsSuccLimit κ) {z : ZFSet.{u}} (h : KP V κ z) : z.rank < κ := by
  obtain ⟨ξ, ξκ, inf, e, p, c, -, rfl, -⟩ := h
  have pr {a b : ZFSet.{u}} (ha : a.rank < κ) (hb : b.rank < κ) : (ZFSet.pair a b).rank < κ := pair_rank Lκ ha hb
  refine pr (by rwa [Ordinal.rank_toZFSet]) (pr (lt_of_le_of_lt ?_ ξκ) ((gc_rank c).trans_le (inf.trans ξκ.le)))
  exact ZFSet.rank_le_iff.mpr fun y hz => (mem_tr.mp hz).2

/-- **The set of the traces is in the hierarchy.** -/
theorem exists_K (Lκ : Order.IsSuccLimit κ) : ∃ E, ∃ K ∈ Lev V E, ∀ z, z ∈ K ↔ KP V κ z := by
  obtain ⟨Q, ⟨φ, hφ⟩, hQ⟩ := exists_lst.{u}
  obtain ⟨cf, hcf⟩ := Tru.exists_pg 2 φ
  have hcf (e : Ordinal.{u}) (Le : Order.IsSuccLimit e) (κe : κ < e) : ∀ p ∈ Lev V e, ev V (lz V e) cf (vt ![κ.toZFSet, p]) ↔ Lst V κ e p := fun p hp => by
    have h := (hcf V (Lev V e) (lz V e) (fun z => mem_lz V e) ![⟨κ.toZFSet, (ord_mem _ _).mpr κe⟩, ⟨p, hp⟩]).trans ((hφ V e Le _).symm.trans (hQ V κ e hV Le _ rfl))
    have e0 : (fun i => ((![⟨κ.toZFSet, (ord_mem _ _).mpr κe⟩, ⟨p, hp⟩] : Fin 2 → Lev V e) i).1) = ![κ.toZFSet, p] := by funext i; fin_cases i <;> rfl
    rw [e0] at h; exact h
  -- a bound
  choose ξ ξκ inf e p c wt ez tz using fun z : {z | KP V κ z} => z.2
  choose E F hF eF using fun z : {z | KP V κ z} => rank_graph hV (e z)
  have sm : Small.{u} {z | KP V κ z} := by
    haveI : Small.{u} ((ZFSet.vonNeumann κ : ZFSet.{u}) : Set ZFSet.{u}) := ZFSet.small_coe _
    refine small_subset (s := ((ZFSet.vonNeumann κ : ZFSet.{u}) : Set ZFSet.{u})) (t := {z | KP V κ z}) fun z hz => ZFSet.mem_vonNeumann.mpr (kp_rank Lκ hz)
  let ν := max (max κ.card ℵ₀) (max (⨆ z, e z).card (⨆ z, E z).card)
  obtain ⟨μ, h1, h2⟩ := exists_limit ν
  let B := μ.ord
  have μ0 : ℵ₀ < μ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1
  have κB : κ < B := Cardinal.lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1)
  have hB : Ample B := ample_card μ0
  have LB : Order.IsSuccLimit B := isSuccLimit_ord μ0.le
  have eB (z) : e z < B := (le_ciSup (f := e) (Ordinal.bddAbove_of_small) z).trans_lt (Cardinal.lt_ord.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1))
  have EB (z) : E z < B := (le_ciSup (f := E) (Ordinal.bddAbove_of_small) z).trans_lt (Cardinal.lt_ord.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1))
  obtain ⟨L, hL, eL⟩ := exists_LL hV hB κB
  let a := Order.succ B
  have up {x : ZFSet.{u}} (h : x ∈ Lev V B) : x ∈ Lev V a := lev_mono (Order.le_succ B) h
  have t := lev_transitive (V := V) B
  have κm : κ.toZFSet ∈ Lev V B := (ord_mem _ _).mpr κB
  have ωκ : ω ≤ κ := omega0_le_of_isSuccLimit Lκ
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V B := by simpa using (ord_mem (V := V) B 0).mpr LB.bot_lt
  have nuB (n : ℕ) : nu n ∈ Lev V B := Tru.nu_lev LB n
  have cfB (c : Pg) : gc c ∈ Lev V B := (mem_lz V B).mp (Tru.gc_mem (goo_lz (V := V) LB) c)
  let P : Fin 13 → Lev V a := ![⟨nu 0, up (nuB 0)⟩, ⟨nu 1, up (nuB 1)⟩, ⟨nu 2, up (nuB 2)⟩, ⟨nu 3, up (nuB 3)⟩, ⟨nu 4, up (nuB 4)⟩, ⟨nu 5, up (nuB 5)⟩, ⟨nu 6, up (nuB 6)⟩, ⟨lz V B, lz_mem V B⟩, ⟨κ.toZFSet, up κm⟩,
    ⟨(ω : Ordinal.{u}).toZFSet, up ((ord_mem _ _).mpr (ωκ.trans_lt κB))⟩, ⟨L, hL⟩, ⟨gc cf, up (cfB cf)⟩, ⟨ZFSet.pair ∅ κ.toZFSet, up (pair_lim LB m0 κm)⟩]
  let QK : ZFSet.{u} → Prop := fun z => KF (ZV V) (fun i => nu i) (lz V B) κ.toZFSet (ω : Ordinal.{u}).toZFSet L (gc cf) (ZFSet.pair ∅ κ.toZFSet) z
  have D : Dl V (Lev V a) 1 fun v => QK (v 0).1 := by
    have h := (bd_kf.{u+1}.dl (V := V) a).rename (![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0] : Fin 14 → Fin (1+13))
    refine (Df.fixN (n := 1) (k := 13) h P).congr fun v => ?_
    refine iff_of_eq (congrArg (fun t => KF (ZV V) t (lz V B) κ.toZFSet (ω : Ordinal.{u}).toZFSet L (gc cf) (ZFSet.pair ∅ κ.toZFSet) (v 0).1) (funext fun i => ?_))
    fin_cases i <;> rfl
  obtain ⟨K, hK, eK⟩ := Dl.cut (V := V) (a := a) (Q := QK) D
  have tH : ∀ x ∈ lz V B, ∀ y ∈ x, y ∈ lz V B := (goo_lz LB).tr
  refine ⟨_, K, hK, fun z => (eK z).trans ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨-, (ξ : ZFSet.{u}), hξ, oξ, r, -, q, -, c, -, e1, e2, (M : ZFSet.{u}), hM, C, -, T, -, (F : ZFSet.{u}), hF, hT, ⟨rF, cF⟩, k⟩
    obtain ⟨ξ, ξκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show ξ ∈ κ.toZFSet from hξ)
    obtain ⟨e, he, eB, rfl⟩ := (eL M).mp hM
    have inf : ω ≤ ξ := by
      rcases oξ with h | h
      · exact (Ordinal.toZFSet_injective h).le
      · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le
    have gF := (rf_iff tH fun w hw => tH _ hF _ hw).mp rF
    have cF : ∀ a ∈ Lev V e, rp a ∈ F := fun a ha => by
      obtain ⟨o, -, k⟩ := cF a ((mem_lz V e).mpr ha)
      have k := vlZ.mp k
      have := rp_eq gF k
      rw [this] at k; exact k
    have Le := he.1.1.limit
    obtain ⟨p, w, rfl, c, rfl, k9⟩ := (k1_iff gF Le he.2.1 cF hT eB (hcf e Le he.2.1) (omega0_pos.trans_le inf)).mp k
    exact ⟨ξ, ξκ, inf, e, p, c, w, by rw [prZ.mp e1, prZ.mp e2], k9⟩
  · let z' : {z | KP V κ z} := ⟨z, hz⟩
    have w := wt z'
    have e0 : 0 < e z' := pos_of_gt (rank_lt w.mem)
    have he := long_fix w.lst.1 e0
    have Le := he.1.1.limit
    obtain ⟨C, hC, T, hT, hF'⟩ := Tru.truth_mem (V := V) Le
    have e2 : Order.succ (Order.succ (e z')) < B := LB.succ_lt (LB.succ_lt (eB z'))
    have FB : F z' ∈ Lev V B := lev_mono (EB z').le (hF z')
    have gF : RkG (F z') := fun w hw => by
      obtain ⟨u, hu, e⟩ := (eF z' w).mp hw
      exact ⟨u, e, fun v hv => (eF z' _).mpr ⟨v, lev_transitive (V := V) _ _ hu _ hv, rfl⟩⟩
    have cF : ∀ a ∈ Lev V (e z'), rp a ∈ F z' := fun a ha => (eF z' _).mpr ⟨a, ha, rfl⟩
    have pB := lev_mono (eB z').le w.mem
    have ξB := (ξκ z').trans κB
    have qB : tr (p z') (ξ z') ∈ Lev V B := tr_lev LB pB FB gF (fun x hx => cF x (lev_transitive (V := V) _ _ w.mem _ hx)) ξB
    have rB := pair_lim LB qB (cfB (c z'))
    have eq : z = _ := ez z'
    refine ⟨by rw [eq]; exact up (pair_lim LB ((ord_mem _ _).mpr ξB) rB), _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (ξκ z'), ?_, _, (mem_lz V B).mpr rB, _, (mem_lz V B).mpr qB, _, (mem_lz V B).mpr (cfB (c z')), prZ.mpr eq, prZ.mpr rfl,
      _, (eL _).mpr ⟨e z', he, eB z', rfl⟩, C, (mem_lz V B).mpr (lev_mono e2.le hC), T, (mem_lz V B).mpr (lev_mono e2.le hT), F z', (mem_lz V B).mpr FB, hF', ⟨(rf_iff tH fun w hw => (mem_lz V B).mpr (t _ FB _ hw)).mpr gF, fun a ha => ?_⟩, ?_⟩
    · rcases (inf z').lt_or_eq with h | h
      · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      · exact .inl (congrArg Ordinal.toZFSet h)
    · have m := cF a ((mem_lz V _).mp ha)
      exact ⟨_, (mem_lz V B).mpr ((ord_mem _ _).mpr ((rank_lt ((mem_lz V _).mp ha)).trans (eB z'))), vlZ.mpr m⟩
    · exact (k1_iff gF Le he.2.1 cF hF' (eB z') (hcf _ Le he.2.1) (omega0_pos.trans_le (inf z'))).mpr ⟨p z', w, rfl, c z', rfl, tz z'⟩

end Set

end Dis
end LogicUnity.CrossRepo.MainCoitPart
