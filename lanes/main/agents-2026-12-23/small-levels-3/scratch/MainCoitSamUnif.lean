import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamDiag

/-!
# A level with names in which witnesses cannot be chosen

`Unif` says that witnesses can be chosen by functions of the structure, almost everywhere. `no_unif_level`: from a normal measure on all subsets of one set there are a countable d and W, W normal on κ at the ample d, with well-founded iterates and each
element of L_d[W] definable, such that **`Unif` fails along every nonempty linear order**. The reason is a definable unbounded function κ → d (`CofK`).

The length δ above is the supremum of the first κ members of `fixC κ`. "h is an increasing function from x into the members of `fixC κ` below e" is one formula; the least such e, for x < κ, is a definable unbounded function of x.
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

/-- There is an increasing function from x into the members of `fixC k` below e. -/
def Pq (V : Set ZFSet.{u}) (δ : Ordinal.{u}) (k x e : ZFSet.{u}) : Prop := ∃ h : Lev V δ, (∀ a : Lev V δ, a.1 ∈ x → ∃ z : Lev V δ, z.1 ∈ e ∧ ZFSet.pair a.1 z.1 ∈ h.1 ∧ FxX (Lev V δ) k z.1) ∧ MonX (Lev V δ) h.1

theorem uf_pq {n : ℕ} (k x e : Fin n) : UF.{u} n fun V δ v => Pq V δ (v k).1 (v x).1 (v e).1 := by
  refine UF.ex (Q := fun V δ (v : Fin n → Lev V δ) (h : Lev V δ) => (∀ a : Lev V δ, a.1 ∈ (v x).1 → ∃ z : Lev V δ, z.1 ∈ (v e).1 ∧ ZFSet.pair a.1 z.1 ∈ h.1 ∧ FxX (Lev V δ) (v k).1 z.1) ∧ MonX (Lev V δ) h.1) (UF.and ?_ ?_)
  · refine UF.all (Q := fun V δ (v : Fin (n+1) → Lev V δ) (a : Lev V δ) => a.1 ∈ (v x↟).1 → ∃ z : Lev V δ, z.1 ∈ (v e↟).1 ∧ ZFSet.pair a.1 z.1 ∈ (v (Fin.last n)).1 ∧ FxX (Lev V δ) (v k↟).1 z.1) ((UF.mem (Fin.last (n+1)) x↟↟).imp ?_)
    exact UF.ex (Q := fun V δ (v : Fin (n+2) → Lev V δ) (z : Lev V δ) => z.1 ∈ (v e↟↟).1 ∧ ZFSet.pair (v (Fin.last (n+1))).1 z.1 ∈ (v (Fin.last n)↟).1 ∧ FxX (Lev V δ) (v k↟↟).1 z.1)
      ((UF.mem (Fin.last (n+2)) e↟↟↟).and ((UF.at (Fin.last n)↟↟ (Fin.last (n+1))↟ (Fin.last (n+2))).and (uf_fix k↟↟↟ (Fin.last (n+2)))))
  · exact ⟨monF (Fin.last n), fun V δ _ v => (tr_monF (lev_transitive (V := V) δ) (Fin.last n) v).symm⟩

theorem Pq.anti {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {k x x' e : ZFSet.{u}} (s : x ⊆ x') (h : Pq V δ k x' e) : Pq V δ k x e := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun a ha => h1 a (s ha), h2⟩

/-- The two statements that make the least e an unbounded function on κ. -/
def Two (V : Set ZFSet.{u}) (δ : Ordinal.{u}) (k : ZFSet.{u}) : Prop := (∀ x : Lev V δ, x.1 ∈ k → ∃ e : Lev V δ, e.1.IsOrdinal ∧ Pq V δ k x.1 e.1) ∧
  ∀ b : Lev V δ, b.1.IsOrdinal → ∃ x : Lev V δ, x.1 ∈ k ∧ ∀ e : Lev V δ, e.1.IsOrdinal → Pq V δ k x.1 e.1 → b.1 ∈ e.1

theorem uf_two {n : ℕ} (k : Fin n) : UF.{u} n fun V δ v => Two V δ (v k).1 := by
  refine UF.and ?_ ?_
  · refine UF.all (Q := fun V δ (v : Fin n → Lev V δ) (x : Lev V δ) => x.1 ∈ (v k).1 → ∃ e : Lev V δ, e.1.IsOrdinal ∧ Pq V δ (v k).1 x.1 e.1) ((UF.mem (Fin.last n) k↟).imp ?_)
    exact UF.ex (Q := fun V δ (v : Fin (n+1) → Lev V δ) (e : Lev V δ) => e.1.IsOrdinal ∧ Pq V δ (v k↟).1 (v (Fin.last n)).1 e.1) ((uf_ord (Fin.last (n+1))).and (uf_pq k↟↟ (Fin.last n)↟ (Fin.last (n+1))))
  · refine UF.all (Q := fun V δ (v : Fin n → Lev V δ) (b : Lev V δ) => b.1.IsOrdinal → ∃ x : Lev V δ, x.1 ∈ (v k).1 ∧ ∀ e : Lev V δ, e.1.IsOrdinal → Pq V δ (v k).1 x.1 e.1 → b.1 ∈ e.1) ((uf_ord (Fin.last n)).imp ?_)
    refine UF.ex (Q := fun V δ (v : Fin (n+1) → Lev V δ) (x : Lev V δ) => x.1 ∈ (v k↟).1 ∧ ∀ e : Lev V δ, e.1.IsOrdinal → Pq V δ (v k↟).1 x.1 e.1 → (v (Fin.last n)).1 ∈ e.1) ((UF.mem (Fin.last (n+1)) k↟↟).and ?_)
    exact UF.all (Q := fun V δ (v : Fin (n+2) → Lev V δ) (e : Lev V δ) => e.1.IsOrdinal → Pq V δ (v k↟↟).1 (v (Fin.last (n+1))).1 e.1 → (v (Fin.last n)↟).1 ∈ e.1)
      ((uf_ord (Fin.last (n+2))).imp ((uf_pq k↟↟↟ (Fin.last (n+1))↟ (Fin.last (n+2))).imp (UF.mem (Fin.last n)↟↟ (Fin.last (n+2)))))

/-- **So there is a definable unbounded function κ → δ.** -/
theorem two_cofK {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (h : Two V (typeLT A) (place c).toZFSet) : CofK c V := by
  have LE := (hE.closed (pos_type c)).limit
  have κE : place c < typeLT A := typein_lt_type _ c
  let P (x : Iio c) (e : Ordinal.{u}) : Prop := e < typeLT A ∧ Pq V (typeLT A) (place c).toZFSet (place x.1).toZFSet e.toZFSet
  have ox (x : Iio c) : (place x.1).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr ((place_lt.mpr x.2).trans κE)
  have ex (x : Iio c) : {e | P x e}.Nonempty := by
    obtain ⟨⟨e, me⟩, o, k⟩ := h.1 ⟨_, ox x⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2))
    obtain ⟨a, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp o
    exact ⟨a, (ord_mem _ _).mp me, k⟩
  let g : Iio c → Ordinal.{u} := fun x => sInf {e | P x e}
  have hg (x) : P x (g x) := csInf_mem (ex x)
  refine ⟨g, fun x => (hg x).1, fun x y l => csInf_le' ⟨(hg y).1, (hg y).2.anti (Ordinal.toZFSet_subset_toZFSet_iff.mpr (not_lt.mp fun k => absurd (place_lt.mp k) (not_lt.mpr l)))⟩, fun b hb => ?_, ?_⟩
  · obtain ⟨⟨x, mx⟩, h1, h2⟩ := h.2 ⟨b.toZFSet, (ord_mem _ _).mpr hb⟩ (ZFSet.isOrdinal_toZFSet b)
    obtain ⟨y, rfl⟩ := mem_kap.mp h1
    exact ⟨y, (Ordinal.toZFSet_mem_toZFSet_iff.mp (h2 ⟨_, (ord_mem _ _).mpr (hg y).1⟩ (ZFSet.isOrdinal_toZFSet _) (hg y).2)).le⟩
  · have U : UF.{u} 3 fun V δ v => ((v 0).1 ∈ (v 2).1 ∧ (v 1).1.IsOrdinal ∧ Pq V δ (v 2).1 (v 0).1 (v 1).1) ∧ ∀ e : Lev V δ, e.1 ∈ (v 1).1 → ¬ Pq V δ (v 2).1 (v 0).1 e.1 :=
      ((UF.mem 0 2).and ((uf_ord 1).and (uf_pq 2 0 1))).and (UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (e : Lev V δ) => e.1 ∈ (v 1).1 → ¬ Pq V δ (v 2).1 (v 0).1 e.1) ((UF.mem 3 1).imp (uf_pq 2 0 3).not))
    obtain ⟨φ, hφ⟩ := U
    refine ((Dl.form (V := V) (X := Lev V (typeLT A)) φ).fix (⟨(place c).toZFSet, (ord_mem _ _).mpr κE⟩ : Lev V (typeLT A))).congr fun v => ?_
    refine Iff.trans ?_ (hφ V _ LE _)
    change _ ↔ ((v 0).1 ∈ (place c).toZFSet ∧ (v 1).1.IsOrdinal ∧ Pq V _ (place c).toZFSet (v 0).1 (v 1).1) ∧ ∀ e : Lev V (typeLT A), e.1 ∈ (v 1).1 → ¬ Pq V _ (place c).toZFSet (v 0).1 e.1
    constructor
    · rintro ⟨x, e0, e1⟩
      rw [e0, e1]
      refine ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2), ZFSet.isOrdinal_toZFSet _, (hg x).2⟩, fun ⟨e, me⟩ he k => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp he
      exact not_lt.mpr (csInf_le' (show a ∈ {e | P x e} from ⟨(ord_mem _ _).mp me, k⟩)) ha
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      obtain ⟨x, e0⟩ := mem_kap.mp h1
      obtain ⟨a, ea⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp h2
      refine ⟨x, e0, ?_⟩
      rw [← ea, e0] at h3
      have ma : a < typeLT A := (ord_mem _ _).mp (ea ▸ (v 1).2)
      have : a = g x := le_antisymm (not_lt.mp fun k => h4 ⟨_, (ord_mem _ _).mpr (hg x).1⟩ (by rw [← ea]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr k) (by rw [e0]; exact (hg x).2)) (csInf_le' (show a ∈ {e | P x e} from ⟨ma, h3⟩))
      rw [← ea, this]

/-! ### The length -/

/-- The supremum of the first κ members of `fixC κ`. -/
theorem exists_two {κ : Ordinal.{u}} (Lκ : Order.IsSuccLimit κ) : ∃ δ : Ordinal.{u}, LongC κ δ ∧ κ < δ ∧ ∀ V : Set ZFSet.{u}, (∀ x ∈ V, x ⊆ κ.toZFSet) → Two V δ κ.toZFSet := by
  let e := enumOrd (fixC κ)
  have eS : StrictMono e := enumOrd_strictMono (fixC_unbounded κ)
  have eM (a) : e a ∈ fixC κ := enumOrd_mem (fixC_unbounded κ) a
  let δ := ⨆ a : Iio κ, e a.1
  have lt {a : Ordinal.{u}} (ha : a < κ) : e a < δ := (eS (Order.lt_succ a)).trans_le (Ordinal.le_iSup (fun a : Iio κ => e a.1) ⟨_, Lκ.succ_lt ha⟩)
  have cf {b : Ordinal.{u}} (hb : b < δ) : ∃ a < κ, b < e a := by
    obtain ⟨a, ha⟩ := Ordinal.lt_iSup_iff.mp hb; exact ⟨a.1, a.2, ha⟩
  have l : LongC κ δ := fun x hx => by
    obtain ⟨a, ha, h⟩ := cf hx; exact ⟨e a, eM a, h, lt ha⟩
  have κδ : κ < δ := (eM 0).2.1.trans (lt Lκ.bot_lt)
  refine ⟨δ, l, κδ, fun V hV => ?_⟩
  have hδ := l.ample
  have L := (hδ.closed (pos_of_gt κδ)).limit
  have t := lev_transitive (V := V) δ
  constructor
  · rintro ⟨x, mx⟩ hx
    obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨⟨g, mg⟩, h1, h2⟩ := seqX_lev hV L (α := x) (lt hx')
    obtain ⟨b, hb, mb⟩ : ∃ b < δ, g ∈ Lev V b := by
      rw [lev_limit L] at mg
      simpa only [mem_iUnion, mem_Iio, exists_prop] using mg
    refine ⟨⟨b.toZFSet, (ord_mem _ _).mpr hb⟩, ZFSet.isOrdinal_toZFSet _, ⟨g, mg⟩, fun a ha => ?_, h2⟩
    obtain ⟨z, h3, h4⟩ := h1 a ha
    obtain ⟨o, ho, -⟩ := FxX.fixC t z.2 h4
    refine ⟨z, ?_, h3, h4⟩
    rw [ho]
    refine Ordinal.toZFSet_mem_toZFSet_iff.mpr ((ord_mem (V := V) _ _).mp ?_)
    rw [← ho]; exact right_mem (lev_transitive _) (lev_transitive _ _ mb _ h3)
  · rintro ⟨b, mb⟩ ob
    obtain ⟨b, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ob
    obtain ⟨a, ha, hb⟩ := cf ((ord_mem _ _).mp mb)
    have sa := Lκ.succ_lt ha
    refine ⟨⟨(Order.succ a).toZFSet, (ord_mem _ _).mpr (sa.trans κδ)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr sa, fun ⟨o, mo⟩ oo ⟨g, h1, h2⟩ => ?_⟩
    obtain ⟨o, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp oo
    have om {a' : Ordinal.{u}} (h : a' < Order.succ a) : a'.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr ((h.trans sa).trans κδ)
    have ex : ∀ a' < Order.succ a, ∃ z ∈ fixC κ, z < o ∧ ZFSet.pair a'.toZFSet z.toZFSet ∈ g.1 ∧ a'.toZFSet ∈ Lev V δ ∧ z.toZFSet ∈ Lev V δ := by
      intro a' h
      obtain ⟨z, h3, h4, h5⟩ := h1 ⟨_, om h⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      obtain ⟨y, hy, k⟩ := FxX.fixC t z.2 h5
      rw [hy] at h3 h4
      exact ⟨y, k, Ordinal.toZFSet_mem_toZFSet_iff.mp h3, h4, om h, hy ▸ z.2⟩
    obtain ⟨z, h3, h4, h5, -, h6⟩ := ex a (Order.lt_succ a)
    have := enum_le (X := Lev V δ) t (C := fixC κ) h2 (fun a' h => by obtain ⟨z, k1, -, k2⟩ := ex a' h; exact ⟨z, k1, k2⟩) a (Order.lt_succ a) z h3 h6 h5
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hb.trans_le this).trans h4)

/-- **A level with names without a choice of witnesses.** The only hypothesis is a normal measure on all subsets of one well-ordered set. -/
theorem no_unif_level {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U0 : NormalMeasure Ω) : ∃ (W : Set ZFSet.{u}) (κ d : Ordinal.{u}), κ < d ∧ d.card ≤ ℵ₀ ∧ Ample d ∧ NormalAt W κ d ∧ WfAll W κ d ∧ Ptw W d (Fin.elim0 : Fin 0 → _) ∧
    ∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A) (hE : Ample (typeLT A)) (H : NormalAt W (place c) (typeLT A)), typeLT A = d → place c = κ → ∀ (I : Type u) [LinearOrder I] [Nonempty I], ¬ Unif hE H I := by
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by
    have up (a : Ω) : ∃ b, a < b := U0.U.nonempty_of_mem (U0.tail a)
    obtain ⟨a0, -⟩ := U0.U.nonempty_of_mem Filter.univ_mem
    refine ⟨not_isMin_iff.mpr ⟨_, typein_lt_type _ a0⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => ?_⟩
    obtain ⟨x, rfl⟩ := place_onto (A := Ω) ho
    obtain ⟨y, hy⟩ := up x
    exact (Order.succ_le_of_lt (place_lt.mpr hy)).trans_lt (typein_lt_type _ y)
  obtain ⟨δ, l, κδ, tw⟩ := exists_two Lκ
  let A := δ.ToType
  have tA : typeLT A = δ := Ordinal.type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by rw [tA]; exact κδ)
  obtain ⟨r0⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm.trans (type_below c).symm)
  let U : NormalMeasure (Iio c) := U0.along (OrderIso.ofRelIsoLT r0)
  rw [← hc] at l tw
  replace l : LongC (place c) (typeLT A) := by rw [tA]; exact l
  replace tw : ∀ V : Set ZFSet.{u}, (∀ x ∈ V, x ⊆ (place c).toZFSet) → Two V (typeLT A) (place c).toZFSet := by rw [tA]; exact tw
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨W, κ, d, J, q, h, -, -, Ld, cL, N, WL, ⟨kd, hk⟩, -, P, -⟩ := exists_ptw hE (typein_lt_type _ c) H (Fin.elim0 : Fin 0 → _)
  obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
  refine ⟨W, κ, d, kd, card_level cL, (h.long Ld LE H.sub kd hk l).ample, N, fun A' _ _ c' hE' H' eA ec I _ _ => ?_, P, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩
  · subst eA ec
    exact wf_down hE H hE' H' h (Subtype.ext hk) I (siter_wf_of_common hE H I fun S hS => by
      choose Y h1 _ h2 using hS
      obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
      exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  · subst eA ec
    refine cofK_not_unif hE' H' (two_cofK hE' ?_) I
    refine (h.uf Ld LE (uf_two (0 : Fin 1)) ![⟨(place c').toZFSet, (ord_mem _ _).mpr kd⟩]).mpr ?_
    change Two _ _ (J ⟨(place c').toZFSet, _⟩).1
    rw [hk]; exact tw _ H.sub

end Sam
end LogicUnity.CrossRepo.MainCoitPart
