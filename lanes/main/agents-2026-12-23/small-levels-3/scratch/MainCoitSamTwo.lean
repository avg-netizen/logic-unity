import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamDiag

/-!
# Two levels generated over all ordinals below κ

U is a normal measure on all subsets of κ with the family V, and each subset of κ × κ is in L[V]. `levels_two`: there are d < d' < κ⁺ such that L_d[V] and L_d'[V] are small levels at κ, each element of L_d[V] is definable from ordinals below κ,
and each element of L_d'[V] from these and one more element. So κ does not determine a level that is generated in this way. Here the first level is an initial part of the second.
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

section Pull
variable {W V : Set ZFSet.{u}} {d δ κ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J)
include h

/-- Definability from finitely many members of G goes down. -/
theorem sp_down {G : Set (Lev V δ)} {G' : Set (Lev W d)} (hG : ∀ p ∈ G, ∃ q ∈ G', J q = p) {y : Lev W d} (hy : (J y).1 ∈ Sp G) : y.1 ∈ Sp G' := by
  obtain ⟨m, p, hp, _, φ, k⟩ := hy
  choose q hq eq using fun i => hG (p i) (hp i)
  refine ⟨m, q, hq, y.2, φ, fun z => (h _ φ _).trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => ?_))) ((k (J z)).trans h.inj.eq_iff))⟩
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [eq]

variable (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) (fx : ∀ x : Lev W d, x.1 ∈ κ.toZFSet → (J x).1 = x.1) (kd : κ < d)
include hd hδ fx

/-- Parts of κ do not move. -/
theorem fix_part (hk : (J ⟨κ.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet) {x : Lev W d} (hx : x.1 ⊆ κ.toZFSet) : (J x).1 = x.1 := by
  have t := lev_transitive (V := W) d
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ : ∃ a < κ, a.toZFSet = z := by
      refine Ordinal.mem_toZFSet_iff.mp ?_
      -- J x is a part of κ
      have U : UF.{u} 2 fun V δ v => (v 0).1 ⊆ (v 1).1 := (UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (z : Lev V δ) => z.1 ∈ (v 0).1 → z.1 ∈ (v 1).1) ((UF.mem 2 0).imp (UF.mem 2 1))).congr fun V δ _ v =>
        ⟨fun h z hz => h hz, fun h z hz => h ⟨z, lev_transitive (V := V) δ _ (v 0).2 _ hz⟩ hz⟩
      have := (h.uf hd hδ U ![x, ⟨κ.toZFSet, (ord_mem _ _).mpr kd⟩]).mp hx
      have : (J x).1 ⊆ (J ⟨κ.toZFSet, (ord_mem _ _).mpr kd⟩).1 := this
      rw [hk] at this; exact this hz
    have m : a.toZFSet ∈ Lev W d := (ord_mem _ _).mpr (ha.trans kd)
    exact (h.mem ⟨_, m⟩ x).mpr (by rw [fx ⟨_, m⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)]; exact hz)
  · intro hz
    have := (h.mem ⟨z, t _ x.2 _ hz⟩ x).mp hz
    rwa [fx ⟨z, t _ x.2 _ hz⟩ (hx hz)] at this

include kd in
/-- Nor do elements that go to parts of κ × κ. -/
theorem fix_prod {x : Lev W d} (hx : (J x).1 ⊆ κ.toZFSet.prod κ.toZFSet) : (J x).1 = x.1 := by
  have t := lev_transitive (V := W) d
  have pf {a b : ZFSet.{u}} (ha : a ∈ κ.toZFSet) (hb : b ∈ κ.toZFSet) : ∃ m : ZFSet.pair a b ∈ Lev W d, (J ⟨_, m⟩).1 = ZFSet.pair a b := by
    have k := (ord_mem (V := W) _ _).mpr kd
    have m := pair_lim hd (t _ k _ ha) (t _ k _ hb)
    refine ⟨m, ?_⟩
    have := (h.uf hd hδ (UF.pair (0 : Fin 3) 1 2) ![⟨_, m⟩, ⟨a, t _ k _ ha⟩, ⟨b, t _ k _ hb⟩]).mp rfl
    have : (J ⟨_, m⟩).1 = ZFSet.pair (J ⟨a, t _ k _ ha⟩).1 (J ⟨b, t _ k _ hb⟩).1 := this
    rw [this, fx ⟨a, _⟩ ha, fx ⟨b, _⟩ hb]
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hx hz)
    obtain ⟨m, e⟩ := pf ha hb
    exact (h.mem ⟨_, m⟩ x).mpr (by rw [e]; exact hz)
  · intro hz
    have h1 := (h.mem ⟨z, t _ x.2 _ hz⟩ x).mp hz
    obtain ⟨a, ha, b, hb, e⟩ := ZFSet.mem_prod.mp (hx h1)
    obtain ⟨m, e'⟩ := pf ha hb
    have : (⟨z, t _ x.2 _ hz⟩ : Lev W d) = ⟨_, m⟩ := h.inj (Subtype.ext (e.trans e'.symm))
    have e2 : z = ZFSet.pair a b := congrArg (fun y : Lev W d => y.1) this
    rw [e2, ← e, e2] at *
    exact h1

end Pull

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) (l : LongC (place c) (typeLT A))
include l

/-- The level at κ itself is a level of the same hierarchy. -/
theorem level_kap {P : Set (Lev (ofZ U) (typeLT A))} (cP : P.Countable) :
    ∃ (d : Ordinal.{u}) (J : Lev (ofZ U) d → Lev (ofZ U) (typeLT A)), EMap (ofZ U) d (ofZ U) (typeLT A) J ∧ SmL (ofZ U) (place c) d ∧
      (∀ x : Lev (ofZ U) d, x.1 ∈ (place c).toZFSet → (J x).1 = x.1) ∧ ∀ y : Lev (ofZ U) (typeLT A), y ∈ range J ↔ y.1 ∈ Sp (Gn P (place c)) := by
  have hE := l.ample
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨θ, r, hθ, eθ⟩ := nm_card U
  have inf : ω ≤ place c := by rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr hθ.le
  obtain ⟨W, d, J, h, s, WL, ⟨kd, hk⟩, fx, rg⟩ := small_at U l cP inf le_rfl fun a ha _ => ha
  have Ld := (s.ample.closed (pos_of_gt s.lt)).limit
  have sub : W ⊆ ofZ U := fun w hw => by
    have := (h.big ⟨w, WL hw⟩).mp hw
    rwa [fix_part h Ld LE fx kd hk (s.normal.sub w hw)] at this
  obtain ⟨ag, eL⟩ := lev_extend s.normal (normalAt_ofZ U d) le_rfl Ld kd sub
  have eL := eL d le_rfl
  have m {x : ZFSet.{u}} (hx : x ∈ Lev (ofZ U) d) : x ∈ Lev W d := by rw [eL]; exact hx
  let J' : Lev (ofZ U) d → Lev (ofZ U) (typeLT A) := fun x => J ⟨x.1, m x.2⟩
  have h' : EMap (ofZ U) d (ofZ U) (typeLT A) J' := fun n φ x => (Tru.in_same eL ag φ (fun i => ⟨(x i).1, m (x i).2⟩) x fun i => rfl).symm.trans (h n φ _)
  refine ⟨d, J', h', ⟨kd, s.card, s.ample, normalAt_ofZ U d, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩, fun x hx => fx _ hx, fun y => ?_⟩
  · subst eA
    have hz : ∀ z : Lev (ofZ U) (typeLT A'), z.1 = (place c).toZFSet → (J' z).1 = (place c).toZFSet := fun z e => by
      have : (⟨z.1, m z.2⟩ : Lev W (typeLT A')) = ⟨(place c).toZFSet, (ord_mem _ _).mpr kd⟩ := Subtype.ext e
      change (J ⟨z.1, m z.2⟩).1 = _
      rw [this]; exact hk
    exact wf_down hE (normalAt_ofZ U _) hE' H' h' (Subtype.ext (hz _ (congrArg Ordinal.toZFSet ec))) I (siter_wf_of_common hE _ I fun S hS => by
      choose Y h1 _ h2 using hS
      obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
      exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  · rw [← rg]
    exact ⟨fun ⟨x, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ => ⟨⟨x.1, by rw [← eL]; exact x.2⟩, e⟩⟩

/-- **Two levels generated over the ordinals below κ.** -/
theorem two_generated (hyp : ∀ y, y ⊆ (place c).toZFSet.prod (place c).toZFSet → y ∈ Lev (ofZ U) (typeLT A)) :
    ∃ d d', d < d' ∧ SmL (ofZ U) (place c) d ∧ SmL (ofZ U) (place c) d' ∧ (∀ y : Lev (ofZ U) d, y.1 ∈ Sp (Gn (∅ : Set (Lev (ofZ U) d)) (place c))) ∧
      ∃ s : Lev (ofZ U) d', ∀ y : Lev (ofZ U) d', y.1 ∈ Sp (Gn {s} (place c)) := by
  have hE := l.ample
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨d, J, h, s, fx, rg⟩ := level_kap U l (P := ∅) countable_empty
  have down {d : Ordinal.{u}} {J : Lev (ofZ U) d → Lev (ofZ U) (typeLT A)} (s : SmL (ofZ U) (place c) d) (fx : ∀ x : Lev (ofZ U) d, x.1 ∈ (place c).toZFSet → (J x).1 = x.1) {p : Lev (ofZ U) (typeLT A)}
      {a : Ordinal.{u}} (ha : a < place c) (e : p.1 = a.toZFSet) : ∃ q : Lev (ofZ U) d, q.1 = a.toZFSet ∧ J q = p :=
    ⟨⟨_, (ord_mem _ _).mpr (ha.trans s.lt)⟩, rfl, Subtype.ext ((fx _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)).trans e.symm)⟩
  -- a set of pairs that is not in the first level
  obtain ⟨θ, r, hθ, eθ⟩ := nm_card U
  have inf : ω ≤ place c := by rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr hθ.le
  have : Infinite (place c).ToType := by rw [Cardinal.infinite_iff, Cardinal.mk_toType]; simpa using Ordinal.card_le_card inf
  obtain ⟨f, hf⟩ := few_lev (Ω := (place c).ToType) (ofZ U) d (by rw [Cardinal.mk_toType]; exact s.card)
  let o : (place c).ToType → Ordinal.{u} := fun x => (ToType.mk.symm x).1
  have oi : Function.Injective o := fun x y e => ToType.mk.symm.injective (Subtype.ext e)
  let S := ZFSet.sep (fun p => ∃ x, p = ZFSet.pair (o x).toZFSet (o x).toZFSet ∧ p ∉ f x) ((place c).toZFSet.prod (place c).toZFSet)
  have hS : S ⊆ (place c).toZFSet.prod (place c).toZFSet := fun z hz => (ZFSet.mem_sep.mp hz).1
  have no : S ∉ Lev (ofZ U) d := fun k => by
    obtain ⟨x, hx⟩ := hf k
    have mo : (o x).toZFSet ∈ (place c).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (ToType.mk.symm x).2
    have : ZFSet.pair (o x).toZFSet (o x).toZFSet ∈ S ↔ ZFSet.pair (o x).toZFSet (o x).toZFSet ∉ S := by
      refine ⟨fun h => ?_, fun h => ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨mo, mo⟩, x, rfl, hx ▸ h⟩⟩
      obtain ⟨-, y, e, h2⟩ := ZFSet.mem_sep.mp h
      obtain rfl := oi (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp e).1)
      exact hx ▸ h2
    exact (iff_not_self this)
  obtain ⟨d', J', h', s', fx', rg'⟩ := level_kap U l (P := {⟨S, hyp S hS⟩}) (countable_singleton _)
  have Ld' := (s'.ample.closed (pos_of_gt s'.lt)).limit
  obtain ⟨S', eS⟩ := (rg' ⟨S, hyp S hS⟩).mpr (Sp.self (.inl rfl))
  have e1 : (J' S').1 = S := congrArg Subtype.val eS
  have e2 : S'.1 = S := (fix_prod h' Ld' LE fx' s'.lt (by rw [e1]; exact hS)).symm.trans e1
  refine ⟨d, d', not_le.mp fun k => no (lev_mono k (e2 ▸ S'.2)), s, s', fun y => sp_down h ?_ ((rg _).mp ⟨y, rfl⟩), S', fun y => sp_down h' ?_ ((rg' _).mp ⟨y, rfl⟩)⟩
  · rintro p (hp | ⟨a, ha, e⟩)
    · exact absurd hp (notMem_empty _)
    · obtain ⟨q, h1, h2⟩ := down s fx ha e; exact ⟨q, .inr ⟨a, ha, h1⟩, h2⟩
  · rintro p (hp | ⟨a, ha, e⟩)
    · exact ⟨S', .inl rfl, eS.trans (mem_singleton_iff.mp hp).symm⟩
    · obtain ⟨q, h1, h2⟩ := down s' fx' ha e; exact ⟨q, .inr ⟨a, ha, h1⟩, h2⟩

end Main

/-- **κ does not determine a level that is generated over all ordinals below κ and one more element.** -/
theorem levels_two {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) (hyp : ∀ y, y ⊆ (typeLT Ω).toZFSet.prod (typeLT Ω).toZFSet → ∃ a, y ∈ Lev (fam U) a) :
    ∃ d d', d < d' ∧ SmL (fam U) (typeLT Ω) d ∧ SmL (fam U) (typeLT Ω) d' ∧ (∀ y : Lev (fam U) d, y.1 ∈ Sp (Gn (∅ : Set (Lev (fam U) d)) (typeLT Ω))) ∧
      ∃ s : Lev (fam U) d', ∀ y : Lev (fam U) d', y.1 ∈ Sp (Gn {s} (typeLT Ω)) := by
  obtain ⟨A, _, _, c, U', hc, ef, l, h⟩ := exists_long U hyp
  rw [← hc, ← ef]; exact two_generated U' l h

end Sam
end LogicUnity.CrossRepo.MainCoitPart
