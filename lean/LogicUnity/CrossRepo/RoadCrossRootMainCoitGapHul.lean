import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapRnk

/-!
# Hulls as a relation in L[V]

V = `fam U`, U a normal measure on all subsets of κ, m a long ordinal above κ. `Hl U m ξ p`: the elements of L_m[V] that are definable from κ, p and the elements of rank < ξ.
`HR U m x p z`: x is a limit ordinal ξ, ω ≤ ξ < κ, p ∈ L_m[V] and z ∈ `Hl U m ξ p`. `ev_hr`: **this relation is definable in L[V].**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (Sol dl_sol kap_lim om_kap)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

/-- A definable element is in each elementary part that contains the parameters. -/
theorem elm_df {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (E : Elm V (Lev V δ) X) {n : ℕ} {q : Fin n → Lev V δ} (hq : ∀ i, (q i).1 ∈ X) {y : ZFSet.{u}} (hy : y ∈ dfS q) : y ∈ X := by
  obtain ⟨s, E⟩ := E
  obtain ⟨hy, φ, k⟩ := hy
  have h1 := (E n (ex' fun _ => φ) fun i => ⟨(q i).1, hq i⟩).mpr ((in_ex _ _).mpr ⟨⟨y, hy⟩, (k _).mpr rfl⟩)
  obtain ⟨z, hz⟩ := (in_ex _ _).mp h1
  have h2 := (E _ φ _).mp hz
  have e : (fun i => (⟨((Fin.snoc (fun i => ⟨(q i).1, hq i⟩) z : Fin (n+1) → X) i).1, s ((Fin.snoc (fun i => ⟨(q i).1, hq i⟩) z : Fin (n+1) → X) i).2⟩ : Lev V δ)) = Fin.snoc q ⟨z.1, s z.2⟩ := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [e] at h2
  have : z.1 = y := congrArg Subtype.val ((k _).mp h2)
  exact this ▸ z.2

theorem elm_sp {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (E : Elm V (Lev V δ) X) {G : Set (Lev V δ)} (h : ∀ y ∈ G, y.1 ∈ X) : Sp G ⊆ X := fun _ ⟨_, _, hq, k⟩ => elm_df E (fun i => h _ (hq i)) k

/-- The two members of a pair in an elementary part. -/
theorem elm_pair {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (L : Order.IsSuccLimit δ) (E : Elm V (Lev V δ) X) {a b : ZFSet.{u}} (ha : a ∈ Lev V δ) (hb : b ∈ Lev V δ) (h : ZFSet.pair a b ∈ X) : a ∈ X ∧ b ∈ X := by
  have k := df_pair L ⟨_, pair_lim L ha hb⟩ ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨elm_df E (Fin.forall_fin_two.mpr ⟨h, h⟩) k.1, elm_df E (Fin.forall_fin_two.mpr ⟨h, h⟩) k.2⟩

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) (m : Ordinal.{u})

/-- **The hull** of p and the elements of rank < ξ. -/
def Hl (ξ : Ordinal.{u}) (p : ZFSet.{u}) : Set ZFSet.{u} := Sp (Gs (fam U) (typeLT Ω) m p ξ)

/-- ξ is a limit ordinal, ω ≤ ξ < κ. -/
def Pt (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] (ξ : Ordinal.{u}) : Prop := ω ≤ ξ ∧ Order.IsSuccLimit ξ ∧ ξ < typeLT Ω

/-- The hull as a relation of sets. -/
def HR (x p z : ZFSet.{u}) : Prop := ∃ ξ : Ordinal.{u}, x = ξ.toZFSet ∧ Pt Ω ξ ∧ p ∈ Lev (fam U) m ∧ z ∈ Hl U m ξ p

theorem hr_iff {ξ : Ordinal.{u}} {p z : ZFSet.{u}} : HR U m ξ.toZFSet p z ↔ Pt Ω ξ ∧ p ∈ Lev (fam U) m ∧ z ∈ Hl U m ξ p :=
  ⟨fun ⟨_, e, h⟩ => Ordinal.toZFSet_injective e ▸ h, fun h => ⟨ξ, rfl, h⟩⟩

variable {m} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m)
include lm κm

theorem lim_m : Order.IsSuccLimit m := (lm.ample.closed (pos_of_gt κm)).limit

theorem hl_elm (ξ : Ordinal.{u}) (p : ZFSet.{u}) : Elm (fam U) (Lev (fam U) m) (Hl U m ξ p) := sp_elm lm.ample κm (fam_normal U m) _

omit lm κm in
theorem hl_par {ξ : Ordinal.{u}} {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : p ∈ Hl U m ξ p := Sp.self (y := ⟨p, hp⟩) (.inr (.inl rfl))

omit lm κm in
theorem hl_low {ξ : Ordinal.{u}} {p x : ZFSet.{u}} (hx : x ∈ Lev (fam U) m) (r : x.rank < ξ) : x ∈ Hl U m ξ p := Sp.self (y := ⟨x, hx⟩) (.inr (.inr r))

omit lm in
theorem hl_kap (ξ : Ordinal.{u}) (p : ZFSet.{u}) : (typeLT Ω).toZFSet ∈ Hl U m ξ p := Sp.self (y := ⟨_, (ord_mem _ _).mpr κm⟩) (.inl rfl)

/-- **Hulls grow with the parameter.** -/
theorem hl_mono {ξ : Ordinal.{u}} {p p' : ZFSet.{u}} (h : p ∈ Hl U m ξ p') : Hl U m ξ p ⊆ Hl U m ξ p' := elm_sp (hl_elm U lm κm ξ p') fun y hy => by
  rcases hy with e | e | r
  · rw [e]; exact hl_kap U κm ξ p'
  · rw [e]; exact h
  · exact hl_low U y.2 r

/-- **The hull by the truth relation.** -/
theorem hl_sol {ξ : Ordinal.{u}} (oξ : ω ≤ ξ) (Lξ : Order.IsSuccLimit ξ) {C T : ZFSet.{u}} (hT : Full (ZV (fam U)) (fun i => nu i) (lz (fam U) m) C T) {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) {y : ZFSet.{u}} :
    y ∈ Hl U m ξ p ↔ ∃ c o, (c ∈ Lev (fam U) m ∧ c.rank < ξ) ∧ (o ∈ Lev (fam U) m ∧ o.rank < ξ) ∧ Sol T (lz (fam U) m) (ZFSet.pair ∅ (typeLT Ω).toZFSet) p c o y := by
  have Lm := (lm.ample.closed (pos_of_gt κm)).limit
  have g := goo_lz (V := fam U) Lm
  have κM : (typeLT Ω).toZFSet ∈ Lev (fam U) m := (ord_mem _ _).mpr κm
  have vt4 (a b c d : ZFSet.{u}) : vt ![a, b, c, d] = ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a) b) c) d := rfl
  have fT := (Tru.full_iff g).mp hT
  have m0 : (∅ : ZFSet.{u}) ∈ Lev (fam U) m := by simpa using (ord_mem (V := fam U) m 0).mpr Lm.bot_lt
  constructor
  · rintro ⟨n, q, hq, hy, φ, hφ⟩
    classical
    -- the entries of rank < κ, in one tuple
    let w (i : Fin n) : Lev (fam U) m := if (q i).1.rank < ξ then q i else ⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr Lm.bot_lt⟩
    have hw (i) : (w i).1.rank < ξ := by
      by_cases h : (q i).1.rank < ξ
      · simp only [w, if_pos h]; exact h
      · simp only [w, if_neg h, Ordinal.rank_toZFSet]; exact Lξ.bot_lt
    let o : Lev (fam U) m := ⟨ztup fun i => (w i).1, ztup_mem Lm fun i => (w i).2⟩
    -- which entry is meant
    let σ (i : Fin n) : Fin (4+n) := if (q i).1.rank < ξ then Fin.natAdd 4 i else if (q i).1 = (typeLT Ω).toZFSet then Fin.castAdd n 0 else Fin.castAdd n 2
    have Uf : UF.{u} 4 fun V δ v => ∃ z : Fin n → Lev V δ, (v 1).1 = ztup (fun i => (z i).1) ∧ In' V (Lev V δ) φ (Fin.snoc (fun i => (Fin.append v z : Fin (4+n) → Lev V δ) (σ i)) (v 3) : Fin (n+1) → Lev V δ) := by
      refine (UF.exN (n := 4) n (Q := fun V δ v => (v (Fin.castAdd n 1)).1 = ztup (fun i => (v (Fin.natAdd 4 i)).1) ∧ In' V (Lev V δ) φ (Fin.snoc (fun i => v (σ i)) (v (Fin.castAdd n 3)) : Fin (n+1) → Lev V δ))
        ((UF.tup _ _).and (((UF.of φ).rename (Fin.snoc σ (Fin.castAdd n 3) : Fin (n+1) → Fin (4+n))).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_))))).congr fun V δ _ v => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Function.comp_apply, Fin.snoc_last]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
      · simp only [Fin.append_left, Fin.append_right]
    obtain ⟨χ, hχ⟩ := Uf
    obtain ⟨c, hc⟩ := Tru.truth_iff Lm hT χ
    have pick (i : Fin n) (x : Lev (fam U) m) : (Fin.append (![⟨_, κM⟩, o, ⟨p, hp⟩, x] : Fin 4 → Lev (fam U) m) w : Fin (4+n) → Lev (fam U) m) (σ i) = q i := by
      by_cases h : (q i).1.rank < ξ
      · simp only [σ, if_pos h, Fin.append_right, w]
      · by_cases h' : (q i).1 = (typeLT Ω).toZFSet
        · simp only [σ, if_neg h, if_pos h', Fin.append_left]; exact Subtype.ext h'.symm
        · simp only [σ, if_neg h, if_neg h', Fin.append_left]
          rcases hq i with k | k | k
          · exact absurd k h'
          · exact Subtype.ext k.symm
          · exact absurd k h
    refine ⟨gc c, o.1, ⟨(mem_lz _ _).mp (Tru.gc_mem g c), (gc_rank c).trans_le oξ⟩, ⟨o.2, Mny.ztup_rank Lξ _ hw⟩, (mem_lz _ _).mpr hy, fun x hx => ?_⟩
    let x' : Lev (fam U) m := ⟨x, (mem_lz _ _).mp hx⟩
    have h1 := hc ![⟨_, κM⟩, o, ⟨p, hp⟩, x']
    have h1 : In' (fam U) (Lev (fam U) m) χ ![⟨_, κM⟩, o, ⟨p, hp⟩, x'] ↔ ZFSet.pair (gc c) (vt ![(typeLT Ω).toZFSet, o.1, p, x]) ∈ T := h1.trans (iff_of_eq (by
      congr 2))
    rw [← vt4, ← h1, ← hχ _ _ Lm]
    have h2 := hφ x'
    constructor
    · rintro ⟨z, e, k⟩
      obtain rfl : w = z := funext fun i => Subtype.ext (congrFun (ztup_inj e) i)
      simp only [pick] at k
      exact congrArg Subtype.val (h2.mp k)
    · intro e
      refine ⟨w, rfl, ?_⟩
      simp only [pick]
      exact h2.mpr (Subtype.ext e)
  · rintro ⟨c, o, ⟨hc, rc⟩, ⟨ho, ro⟩, hy, h⟩
    obtain ⟨q, x0, -, e, -⟩ := (fT.2 _).mp ((h y hy).mpr rfl)
    obtain ⟨rfl, -⟩ := pair_iff.mp e
    have key (x) (hx : x ∈ Lev (fam U) m) : ev (fam U) (lz (fam U) m) q (vt ![(typeLT Ω).toZFSet, o, p, x]) ↔ x = y := by
      rw [← h x ((mem_lz _ _).mpr hx), fT.2]
      constructor
      · exact fun k => ⟨q, _, (mem_lz _ _).mpr (by exact pair_lim Lm (pair_lim Lm (pair_lim Lm (pair_lim Lm m0 κM) ho) hp) hx), rfl, k⟩
      · rintro ⟨q', x', -, e, k⟩
        obtain ⟨e1, e2⟩ := pair_iff.mp e
        obtain rfl := Tru.gc_inj e1
        rw [vt4, e2]; exact k
    obtain ⟨φ, hφ⟩ := uf_evv.{u} q 4
    refine ⟨3, ![⟨_, κM⟩, ⟨o, ho⟩, ⟨p, hp⟩], fun i => ?_, (mem_lz _ _).mp hy, φ, fun z => ?_⟩
    · fin_cases i
      · exact .inl rfl
      · exact .inr (.inr ro)
      · exact .inr (.inl rfl)
    · refine (hφ _ _ Lm _).symm.trans (Iff.trans (iff_of_eq ?_) ((key z.1 z.2).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩))
      exact congrArg (fun w => ev (fam U) (lz (fam U) m) q (vt w)) (Mny.snoc_val _ _ _ _)

/-- **The hulls are a definable relation in L[V].** -/
theorem ev_hr : Ev (fam U) 3 fun v => HR U m (v 0) (v 1) (v 2) := by
  have Lm := lim_m lm κm
  obtain ⟨C, -, T, hT, fT⟩ := Tru.truth_mem (V := fam U) Lm
  obtain ⟨E, F, hF, eF⟩ := rank_graph (fam_normal U 0).sub m
  have iF := inl_lev hF
  have iT := inl_lev hT
  have ik : InL (fam U) (ZFSet.pair (∅ : ZFSet.{u}) (typeLT Ω).toZFSet) := inl_pair (by simpa using inl_ord (V := fam U) (0 : Ordinal.{u})) (inl_ord _)
  obtain ⟨P0, iP, eP⟩ := Ev.sep (V := fam U) (P := fun x => (ω : Ordinal.{u}).toZFSet ∈ x ∨ (ω : Ordinal.{u}).toZFSet = x) (by evt) (inl_ord (typeLT Ω))
  obtain ⟨P1, iP1, eP1⟩ := Ev.sep (V := fam U) (P := fun x => ∀ a ∈ x, ∃ b ∈ x, a ∈ b) (by evt) iP
  have pt (x : ZFSet.{u}) : x ∈ P1 ↔ ∃ ξ : Ordinal.{u}, x = ξ.toZFSet ∧ Pt Ω ξ := by
    rw [eP1, eP]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      have o : ω ≤ ξ := h2.elim (fun h => (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le) fun h => (Ordinal.toZFSet_injective h).le
      refine ⟨ξ, rfl, o, ⟨not_isMin_iff.mpr ⟨0, omega0_pos.trans_le o⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun a ha => ?_⟩, hξ⟩
      obtain ⟨b, hb, k⟩ := h3 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      exact (Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp k)).trans_lt hb'
    · rintro ⟨ξ, rfl, o, L, hξ⟩
      refine ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, o.lt_or_eq.imp (fun h => Ordinal.toZFSet_mem_toZFSet_iff.mpr h) fun h => congrArg _ h⟩, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (L.succ_lt hb), Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ b)⟩
  have dS : Ev (fam U) 4 fun v => Sol T (lz (fam U) m) (ZFSet.pair ∅ (typeLT Ω).toZFSet) (v 0) (v 1) (v 2) (v 3) := by
    obtain ⟨a1, h1⟩ := iT
    obtain ⟨a2, h2⟩ := ik
    refine ⟨max (max a1 a2) (Order.succ m), fun b l L => dl_sol L (lev_mono ?_ h1) (lev_mono ?_ (lz_mem _ m)) (lev_mono ?_ h2)⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans l.le
    · exact (le_max_right _ _).trans l.le
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans l.le
  have dS' {n : ℕ} (i j k l : Fin n) : Ev (fam U) n fun v => Sol T (lz (fam U) m) (ZFSet.pair ∅ (typeLT Ω).toZFSet) (v i) (v j) (v k) (v l) :=
    dS.sub (t := ![fun v => v i, fun v => v j, fun v => v k, fun v => v l]) (Fin.forall_fin_succ.mpr ⟨Tm.var _, Fin.forall_fin_succ.mpr ⟨Tm.var _, Fin.forall_fin_two.mpr ⟨Tm.var _, Tm.var _⟩⟩⟩)
  have rk {x : ZFSet.{u}} (hx : x ∈ Lev (fam U) m) (ξ : Ordinal.{u}) : (∃ a ∈ ξ.toZFSet, ZFSet.pair x a ∈ F) ↔ x.rank < ξ := by
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨u, -, e⟩ := (eF _).mp h
      obtain ⟨rfl, rfl⟩ := pair_iff.mp e
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp ha
    · exact fun h => ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr h, (eF _).mpr ⟨x, hx, rfl⟩⟩
  have h : Ev (fam U) 3 fun v => v 0 ∈ P1 ∧ v 1 ∈ lz (fam U) m ∧ ∃ c ∈ lz (fam U) m, ∃ o ∈ lz (fam U) m, (∃ a ∈ v 0, ZFSet.pair c a ∈ F) ∧ (∃ a ∈ v 0, ZFSet.pair o a ∈ F) ∧
      Sol T (lz (fam U) m) (ZFSet.pair ∅ (typeLT Ω).toZFSet) (v 1) c o (v 2) := by
    evt
    exact dS' _ _ _ _
  refine h.congr fun v => ?_
  rw [pt]
  constructor
  · rintro ⟨ξ, e, q, hp, hz⟩
    obtain ⟨c, o, ⟨hc, rc⟩, ⟨ho, ro⟩, k⟩ := (hl_sol U lm κm q.1 q.2.1 fT hp).mp hz
    exact ⟨⟨ξ, e, q⟩, (mem_lz _ _).mpr hp, c, (mem_lz _ _).mpr hc, o, (mem_lz _ _).mpr ho, by rw [e]; exact (rk hc ξ).mpr rc, by rw [e]; exact (rk ho ξ).mpr ro, k⟩
  · rintro ⟨⟨ξ, e, q⟩, hp, c, hc, o, ho, rc, ro, k⟩
    rw [e] at rc ro
    have hc := (mem_lz _ _).mp hc
    have ho := (mem_lz _ _).mp ho
    exact ⟨ξ, e, q, (mem_lz _ _).mp hp, (hl_sol U lm κm q.1 q.2.1 fT ((mem_lz _ _).mp hp)).mpr ⟨c, o, ⟨hc, (rk hc ξ).mp rc⟩, ⟨ho, (rk ho ξ).mp ro⟩, k⟩⟩

end Main
end Gap
end LogicUnity.CrossRepo.MainCoitPart
