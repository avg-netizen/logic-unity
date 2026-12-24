import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruGen
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondUniq
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapSmall

/-!
# Levels with a finite generator and the same κ

Two structures (L_δ[V], ∈, V), (L_δ'[V'], ∈, V'), normal on the same κ, with well-founded iterates; witnesses can be chosen by functions (`Unif`), so the maps into the stages keep all formulas. a is a stage of agreement.

`gen_into`: an element from which, with ordinals below κ, all of L_δ[V] is definable goes to such an element of the stage a, with κ_a for κ. `gen_same`: **if both have such an element and the stages a have the same height, the structures are the same.**
`not_shorter`: **if each ordinal below κ is definable over L_δ[V] from a finite tuple, the stage a of L_δ[V] is not shorter than the one of L_δ'[V'].**
`ptw_kap_unique`: **so if in both all elements are definable from a finite tuple, they are the same.** The tuples need not correspond.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

theorem ts_tup {k : ZFSet.{u}} (h0 : ∅ ∈ k) : ∀ {n : ℕ} (w : Fin n → ZFSet.{u}), (∀ i, w i ∈ k) → ∃ sh, TS k sh (ztup w)
  | 0, _, _ => ⟨.leaf, h0⟩
  | 1, _, h => ⟨.leaf, h 0⟩
  | n+2, w, h => by
    obtain ⟨sh, hs⟩ := ts_tup h0 (n := n+1) (Fin.init w) fun i => h i.castSucc
    exact ⟨.node sh .leaf, _, _, rfl, hs, h _⟩

/-- All elements are definable from a finite tuple, so there is a generator. -/
theorem gen_ptw {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (h0 : 0 < κ) {m : ℕ} {q : Fin m → Lev V δ} (P : Ptw V δ q) : ∃ g, GenO V κ δ g := by
  refine ⟨⟨_, ztup_mem hδ fun i => (q i).2⟩, fun y => ?_⟩
  obtain ⟨φ, h⟩ := P y
  have U : UF.{u} 3 fun V δ v => ∃ w : Fin m → Lev V δ, (v 1).1 = ztup (fun i => (w i).1) ∧ In' V (Lev V δ) φ (Fin.snoc w (v 2) : Fin (m+1) → Lev V δ) := by
    refine (UF.exN (n := 3) m (Q := fun V δ v => (v (Fin.castAdd m 1)).1 = ztup (fun i => (v (Fin.natAdd 3 i)).1) ∧ In' V (Lev V δ) φ (Fin.snoc (fun i => v (Fin.natAdd 3 i)) (v (Fin.castAdd m 2)) : Fin (m+1) → Lev V δ))
      ((UF.tup _ _).and (((UF.of φ).rename (Fin.snoc (Fin.natAdd 3) (Fin.castAdd m 2) : Fin (m+1) → Fin (3+m))).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_))))).congr fun V δ _ v => ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
    · simp only [Fin.append_left, Fin.append_right]
  obtain ⟨χ, hχ⟩ := U
  refine ⟨.leaf, ⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr hδ.bot_lt⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h0, χ, fun z => (hχ V δ hδ _).symm.trans ?_⟩
  constructor
  · rintro ⟨w, e, k⟩
    obtain rfl : q = w := funext fun i => Subtype.ext (congrFun (ztup_inj e) i)
    exact (h z).mp k
  · rintro rfl; exact ⟨q, rfl, (h z).mpr rfl⟩

section Stage
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

theorem dl_limit (a : W) : Order.IsSuccLimit (dl hE H a) := ((ampI hE H (Iio a)).closed (pos_type (cI hE H (Iio a)))).limit
theorem kp_dl (a : W) : kp hE H a < dl hE H a := typein_lt_type _ _
omit wf in
include hE H in
theorem kap_pos : 0 < place c := omega0_pos.trans (not_le.mp fun h => not_omega hE h H)

/-- **The map into a stage keeps all formulas**, if witnesses can be chosen. -/
theorem into_elem (a : W) (un : Unif hE H (Iio a)) : EMap V (typeLT A) (vv hE H a) (dl hE H a) (into hE H a) := fun _ φ x =>
  (cst_elem hE H un φ x).symm.trans (tr_equiv (col hE H (Iio a)).e (col hE H (Iio a)).mem (col hE H (Iio a)).big _ φ _)

/-- **Each element of a stage is the value of the image of a function at finitely many ordinals below κ_a.** -/
theorem stage_gen (a : W) (un : Unif hE H (Iio a)) (y : Lev (vv hE H a) (dl hE H a)) : ∃ (sh : Sh) (o : Lev (vv hE H a) (dl hE H a)) (x : Lev V (typeLT A)), TS (kp hE H a).toZFSet sh o.1 ∧
    ∀ z : Lev (vv hE H a) (dl hE H a), ZFSet.pair o.1 z.1 ∈ (into hE H a x).1 ↔ z = y := by
  have L := (hE.closed (pos_type c)).limit
  have L' := dl_limit hE H a
  obtain ⟨p, rfl⟩ := exists_col hE H y
  obtain ⟨F, rfl⟩ := exists_cl hE H p
  obtain ⟨n, f, i, ⟨x0, hx0, k0⟩, e⟩ := id F.2
  let x : Lev V (typeLT A) := ⟨x0, hx0⟩
  have kx : IsCode x f := k0
  let pn (j : Fin n) : SName c V (Iio a) := ⟨fun s => (place (s (i j)).1).toZFSet, 1, _, fun _ => i j, sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩
  let G : Fin (n+2) → SName c V (Iio a) := Fin.append pn ![F, cname hE x]
  let Q : LvR.{u} (n+2) := fun V δ v => ∃ w : Lev V δ, w.1 = ztup (fun j => (v (Fin.castAdd 2 j)).1) ∧ ZFSet.pair w.1 (v (Fin.natAdd n 0)).1 ∈ (v (Fin.natAdd n 1)).1
  have hQ : UF (n+2) Q := UF.ex (Q := fun V δ (v : Fin (n+2) → Lev V δ) (w : Lev V δ) => w.1 = ztup (fun j => (v (Fin.castAdd 2 j)).1) ∧ ZFSet.pair w.1 (v (Fin.natAdd n 0)).1 ∈ (v (Fin.natAdd n 1)).1)
    ((UF.tup (Fin.last _) fun j => (Fin.castAdd 2 j)↟).and (UF.at _ (Fin.last _) _))
  obtain ⟨φ, hφ⟩ := hQ
  have h1 : TrI hE H (Iio a) φ fun j => SIter.cl hE H (G j) := by
    refine ((los_all_iff hE H).mpr un _ φ G).mpr (ae_of_forall _ fun s => (hφ V _ L _).mp ?_)
    refine ⟨⟨ztup fun j => (place (s (i j)).1).toZFSet, ztup_mem L fun j => (ord_mem _ _).mpr (typein_lt_type _ _)⟩, ?_, ?_⟩
    · refine congrArg _ (funext fun j => ?_)
      change _ = (G (Fin.castAdd 2 j)).1 s
      simp only [G, Fin.append_left]; rfl
    · change ZFSet.pair _ ((G (Fin.natAdd n 0)).1 s) ∈ (G (Fin.natAdd n 1)).1 s
      simp only [G, Fin.append_right]
      change ZFSet.pair _ (F.1 s) ∈ x0
      rw [e]
      exact (k0 _).mpr ⟨s ∘ i, rfl⟩
  have h2 := (hφ _ _ L' _).mpr ((tr_equiv (col hE H (Iio a)).e (col hE H (Iio a)).mem (col hE H (Iio a)).big _ φ _).mp h1)
  obtain ⟨w, e1, h3⟩ := h2
  have eF : SIter.cl hE H (G (Fin.natAdd n 0)) = SIter.cl hE H F := by simp only [G, Fin.append_right]; rfl
  have ex : (col hE H (Iio a)).e (SIter.cl hE H (G (Fin.natAdd n 1))) = into hE H a x := by simp only [G, Fin.append_right]; rfl
  have h3 : ZFSet.pair w.1 ((col hE H (Iio a)).e (SIter.cl hE H F)).1 ∈ (into hE H a x).1 := by rw [← eF, ← ex]; exact h3
  have h0 : (∅ : ZFSet.{u}) ∈ (kp hE H a).toZFSet := by
    have := Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos (ampI hE H (Iio a)) (norI hE H (Iio a)))
    rwa [Ordinal.toZFSet_zero] at this
  obtain ⟨sh, hs⟩ := ts_tup h0 (fun j => ((col hE H (Iio a)).e (SIter.cl hE H (G (Fin.castAdd 2 j)))).1) fun j => by
    refine (mem_k hE H _).mpr ?_
    have : SIter.cl hE H (G (Fin.castAdd 2 j)) = SIter.pt hE H (i j) := by simp only [G, Fin.append_left]; rfl
    rw [this]
    exact ae_of_forall _ fun s => Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (s (i j)).2)
  refine ⟨sh, w, x, e1 ▸ hs, fun z => ⟨fun h => ?_, fun h => h ▸ h3⟩⟩
  -- the image of a function is a function
  have fu : UF.{u} 1 fun V δ v => ∀ b y z : Lev V δ, ZFSet.pair b.1 y.1 ∈ (v 0).1 → ZFSet.pair b.1 z.1 ∈ (v 0).1 → y.1 = z.1 :=
    UF.all (Q := fun V δ (v : Fin 1 → Lev V δ) (b : Lev V δ) => ∀ y z : Lev V δ, ZFSet.pair b.1 y.1 ∈ (v 0).1 → ZFSet.pair b.1 z.1 ∈ (v 0).1 → y.1 = z.1)
      (UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (y : Lev V δ) => ∀ z : Lev V δ, ZFSet.pair (v 1).1 y.1 ∈ (v 0).1 → ZFSet.pair (v 1).1 z.1 ∈ (v 0).1 → y.1 = z.1)
        (UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (z : Lev V δ) => ZFSet.pair (v 1).1 (v 2).1 ∈ (v 0).1 → ZFSet.pair (v 1).1 z.1 ∈ (v 0).1 → (v 2).1 = z.1) ((UF.at 0 1 2).imp ((UF.at 0 1 3).imp (UF.eq 2 3)))))
  refine Subtype.ext (((into_elem hE H a un).uf L L' fu fun _ => x).mp (fun b y z hy hz => ?_) w z _ h h3)
  obtain ⟨s, es⟩ := (k0 _).mp hy
  obtain ⟨s', es'⟩ := (k0 _).mp hz
  obtain ⟨a1, a2⟩ := pair_iff.mp es
  obtain ⟨b1, b2⟩ := pair_iff.mp es'
  have : pl c s = pl c s' := otup_inj (a1.symm.trans b1)
  have : s = s' := funext fun j => Subtype.ext (place_inj (congrFun this j))
  rw [a2, b2, this]

/-- **A generator goes to a generator.** -/
theorem gen_into (a : W) (un : Unif hE H (Iio a)) {g : Lev V (typeLT A)} (hg : GenO V (place c) (typeLT A) g) : GenO (vv hE H a) (kp hE H a) (dl hE H a) (into hE H a g) := by
  have L := (hE.closed (pos_type c)).limit
  have L' := dl_limit hE H a
  have em := into_elem hE H a un
  intro y
  obtain ⟨sh, o, x, ho, k⟩ := stage_gen hE H a un y
  obtain ⟨sh', o', ho', φ, h⟩ := hg x
  have h' : ∀ z, In' (vv hE H a) (Lev (vv hE H a) (dl hE H a)) φ ![into hE H a o', into hE H a g, z] ↔ z = into hE H a x := (em.uf L L' (uf_only φ (0 : Fin 3) 1 2) ![o', g, x]).mp h
  have ho2 : TS (kp hE H a).toZFSet sh' (into hE H a o').1 := by
    have := (em.uf L L' (uf_ts sh' (0 : Fin 2) 1) ![kapL c V hE, o']).mp ho'
    have : TS (into hE H a (kapL c V hE)).1 sh' (into hE H a o').1 := this
    rwa [into_kap hE H a _ rfl] at this
  have U : UF.{u} 3 fun V δ v => ∃ b d x : Lev V δ, (v 0).1 = ZFSet.pair b.1 d.1 ∧ (∀ z, In' V (Lev V δ) φ ![d, v 1, z] ↔ z = x) ∧ ZFSet.pair b.1 (v 2).1 ∈ x.1 :=
    UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (b : Lev V δ) => ∃ d x : Lev V δ, (v 0).1 = ZFSet.pair b.1 d.1 ∧ (∀ z, In' V (Lev V δ) φ ![d, v 1, z] ↔ z = x) ∧ ZFSet.pair b.1 (v 2).1 ∈ x.1)
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (d : Lev V δ) => ∃ x : Lev V δ, (v 0).1 = ZFSet.pair (v 3).1 d.1 ∧ (∀ z, In' V (Lev V δ) φ ![d, v 1, z] ↔ z = x) ∧ ZFSet.pair (v 3).1 (v 2).1 ∈ x.1)
        (UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (x : Lev V δ) => (v 0).1 = ZFSet.pair (v 3).1 (v 4).1 ∧ (∀ z, In' V (Lev V δ) φ ![v 4, v 1, z] ↔ z = x) ∧ ZFSet.pair (v 3).1 (v 2).1 ∈ x.1)
          ((UF.pair 0 3 4).and ((uf_only φ 4 1 5).and (UF.at 5 3 2)))))
  obtain ⟨χ, hχ⟩ := U
  refine ⟨.node sh sh', ⟨_, pair_lim L' o.2 (into hE H a o').2⟩, ⟨_, _, rfl, ho, ho2⟩, χ, fun z => (hχ _ _ L' _).symm.trans ?_⟩
  constructor
  · rintro ⟨b, d, x', e, h1, h2⟩
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    obtain rfl : o = b := Subtype.ext e1
    obtain rfl : into hE H a o' = d := Subtype.ext e2
    obtain rfl : into hE H a x = x' := (h1 _).mp ((h' _).mpr rfl)
    exact (k z).mp h2
  · rintro rfl
    exact ⟨o, into hE H a o', into hE H a x, rfl, h', (k z).mpr rfl⟩

end Stage

/-- The same level with another name of the family. -/
theorem gen_congr {V V' : Set ZFSet.{u}} {κ δ δ' : Ordinal.{u}} (e : Lev V' δ' = Lev V δ) (ag : ∀ y ∈ Lev V' δ', y ∈ V' ↔ y ∈ V) {P : Lev V' δ'} (h : GenO V' κ δ' P) {P' : Lev V δ} (eP : P'.1 = P.1) : GenO V κ δ P' := by
  intro y
  obtain ⟨sh, o, ho, φ, k⟩ := h ⟨y.1, by rw [e]; exact y.2⟩
  refine ⟨sh, ⟨o.1, by rw [← e]; exact o.2⟩, ho, φ, fun z => ?_⟩
  refine ((in_same e ag φ ![o, P, ⟨z.1, by rw [e]; exact z.2⟩] _ fun i => ?_).symm.trans (k ⟨z.1, by rw [e]; exact z.2⟩)).trans ⟨fun h => Subtype.ext (congrArg (fun y : Lev V' δ' => y.1) h), fun h => Subtype.ext (congrArg (fun y : Lev V δ => y.1) h)⟩
  fin_cases i
  · rfl
  · exact eP.symm
  · rfl

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {θ : Cardinal.{u}} [wf : ∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))] [wf' : ∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))]

/-- **The same κ, a generator over κ in each, the same height of the stage a: the structures are the same.** There is no hypothesis on the images of the generators. -/
theorem gen_same (ec : place c = place c') (a : Stage θ) (ha : place a ∈ agr hE H hE' H' (θ := θ)) (ed : dl hE H a = dl hE' H' a) (un : Unif hE H (Iio a)) (un' : Unif hE' H' (Iio a))
    {g : Lev V (typeLT A)} {g' : Lev V' (typeLT B)} (hg : GenO V (place c) (typeLT A) g) (hg' : GenO V' (place c') (typeLT B) g') :
    typeLT A = typeLT B ∧ Lev V (typeLT A) = Lev V' (typeLT B) ∧ ∀ y ∈ Lev V (typeLT A), y ∈ V ↔ y ∈ V' := by
  obtain ⟨k1, k2, ag⟩ := agree_at hE H hE' H' a ha
  have eL : Lev (vv hE' H' a) (dl hE' H' a) = Lev (vv hE H a) (dl hE H a) := by rw [levels_at hE H hE' H' a ha _ le_rfl ed.le, ed]
  have ag' : ∀ y ∈ Lev (vv hE' H' a) (dl hE' H' a), y ∈ vv hE' H' a ↔ y ∈ vv hE H a := fun y hy => (ag y (eL ▸ hy) hy).symm
  let j : Lev V' (typeLT B) → Lev (vv hE H a) (dl hE H a) := fun x => ⟨(into hE' H' a x).1, by rw [← eL]; exact (into hE' H' a x).2⟩
  have hj : EMap V' (typeLT B) (vv hE H a) (dl hE H a) j := fun n φ x => (into_elem hE' H' a un' n φ x).trans (in_same eL ag' φ _ _ fun i => rfl)
  have kd : place c < typeLT A := typein_lt_type _ c
  have kd' : place c < typeLT B := ec ▸ typein_lt_type _ c'
  refine same_common (κ := kp hE H a) (κ' := place c) (hE.closed (pos_type c)).limit (hE'.closed (pos_type c')).limit (ampI hE H (Iio a)) (kp_dl hE H a) (norI hE H (Iio a)) kd kd' (into_elem hE H a un) hj
    (fun x hx => into_fix hE H a x hx) (fun x hx => into_fix hE' H' a x (ec ▸ hx)) (into_kap hE H a _ rfl) ?_ (gen_into hE H a un hg) (g' := g') ?_
  · exact (into_kap hE' H' a _ (congrArg Ordinal.toZFSet ec)).trans (by rw [k1, k2])
  · have := gen_into hE' H' a un' hg'
    rw [show kp hE' H' a = kp hE H a from k2.trans k1.symm] at this
    exact gen_congr eL ag' this rfl

/-- **The stage a of a structure in which each ordinal below κ is definable from a finite tuple is not shorter.** -/
theorem not_shorter (ec : place c = place c') (a : Stage θ) (ha : place a ∈ agr hE H hE' H' (θ := θ)) (un : Unif hE H (Iio a)) {m : ℕ} (q : Fin m → Lev V (typeLT A))
    (hq : ∀ x (h : x < place c), DfE q ⟨x.toZFSet, (ord_mem _ _).mpr (h.trans (typein_lt_type _ c))⟩) : ¬ dl hE H a < dl hE' H' a := by
  intro lt
  have L := (hE.closed (pos_type c)).limit
  have LE := dl_limit hE H a
  have LE' := dl_limit hE' H' a
  obtain ⟨-, -, ag⟩ := agree_at hE H hE' H' a ha
  have eL : Lev (vv hE H a) (dl hE H a) = Lev (vv hE' H' a) (dl hE H a) := levels_at hE H hE' H' a ha _ le_rfl lt.le
  have ag' : ∀ y ∈ Lev (vv hE H a) (dl hE H a), y ∈ vv hE H a ↔ y ∈ vv hE' H' a := fun y hy => ag y hy (lev_mono lt.le (eL ▸ hy))
  have em := into_elem hE H a un
  have cd : place c < dl hE H a := (typein_lt_type _ c).trans_le (em.le L LE)
  -- the ordinals below κ are definable over the stage
  let Q : Fin m → Lev (vv hE' H' a) (dl hE H a) := fun i => ⟨(into hE H a (q i)).1, by rw [← eL]; exact (into hE H a (q i)).2⟩
  have hQ : ∀ x (h : x < place c), DfE Q ⟨x.toZFSet, (ord_mem _ _).mpr (h.trans cd)⟩ := by
    intro x hx
    obtain ⟨φ, h⟩ := hq x hx
    refine ⟨φ, fun z => ?_⟩
    let x0 : Lev V (typeLT A) := ⟨x.toZFSet, (ord_mem _ _).mpr (hx.trans (typein_lt_type _ c))⟩
    have U : UF.{u} (m+1) fun V δ v => ∀ z, In' V (Lev V δ) φ (Fin.snoc (Fin.init v) z : Fin (m+1) → Lev V δ) ↔ z = v (Fin.last m) := by
      refine UF.all (Q := fun V δ (v : Fin (m+1) → Lev V δ) (z : Lev V δ) => In' V (Lev V δ) φ (Fin.snoc (Fin.init v) z : Fin (m+1) → Lev V δ) ↔ z = v (Fin.last m))
        ((((UF.of φ).rename (Fin.snoc (fun i => i↟↟) (Fin.last (m+1)) : Fin (m+1) → Fin (m+2))).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_))).iff ((UF.eq (Fin.last (m+1)) (Fin.last m)↟).congr fun _ _ _ _ => Subtype.ext_iff))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.init]
    have h1 := (em.uf L LE U (Fin.snoc q x0)).mp (by simpa only [Fin.init_snoc, Fin.snoc_last] using h)
    have e1 : (fun i => into hE H a ((Fin.snoc q x0 : Fin (m+1) → Lev V (typeLT A)) i)) = Fin.snoc (fun i => into hE H a (q i)) (into hE H a x0) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rw [e1] at h1
    simp only [Fin.init_snoc, Fin.snoc_last] at h1
    have h2 := h1 ⟨z.1, by rw [eL]; exact z.2⟩
    refine ((in_same eL ag' φ _ _ fun i => ?_).symm.trans h2).trans ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]; rfl
    · have fx : (into hE H a x0).1 = x.toZFSet := into_fix hE H a x0 (Ordinal.toZFSet_mem_toZFSet_iff.mpr hx)
      exact ⟨fun h => Subtype.ext ((congrArg Subtype.val h).trans fx), fun h => Subtype.ext ((congrArg (fun y : Lev (vv hE' H' a) (dl hE H a) => y.1) h).trans fx.symm)⟩
  obtain ⟨S, hS, S1, S2, S3⟩ := exists_thin LE Q cd hQ
  have le2 : Order.succ (Order.succ (dl hE H a)) ≤ dl hE' H' a := (LE'.succ_lt (LE'.succ_lt lt)).le
  rw [ec] at S1 S2 S3
  have S4 : S ∈ Lev V' (typeLT B) := (sub_stage hE' H' a S1).mpr (lev_mono le2 hS)
  have L2 := (hE'.closed (pos_type c')).limit
  obtain ⟨d0, d1, d2, d3⟩ := hE'.lt_closed (typein_lt_type (α := B) (· < ·) c')
  rw [lev_limit L2] at S4
  simp only [mem_iUnion, mem_Iio, exists_prop] at S4
  obtain ⟨b, hb, S4⟩ := S4
  refine thin_not_normal d3.limit d1 (le_max_left d0 b) (max_lt d2 hb) H' (kap_pos hE' H') (S := fun x => x.toZFSet ∈ S) ((Dl.memc (lev_mono (le_max_right d0 b) S4) 0).congr fun v => ?_) S2 S3
  constructor
  · rintro ⟨x, -, e, h⟩; rw [e]; exact h
  · intro h
    obtain ⟨x, hx, e⟩ := Ordinal.mem_toZFSet_iff.mp (S1 h)
    exact ⟨x, hx, e.symm, by rw [e]; exact h⟩

omit wf' in
/-- The other order of the two structures. -/
theorem agr_symm [wf' : ∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))] {l : Ordinal.{u}} (h : l ∈ agr hE H hE' H' (θ := θ)) : l ∈ agr hE' H' hE H (θ := θ) :=
  ⟨h.1, h.2.1, fun o ho => by obtain ⟨m, a, b, e, e'⟩ := h.2.2 o ho; exact ⟨m, a, b, e', e⟩⟩

/-- **At most one level for each κ.** In both structures all elements are definable from a finite tuple, κ is the same, the iterates of length < θ are well-founded and witnesses can be chosen by functions: then the structures are the same. The two
tuples need not have the same length, or correspond in any way. -/
theorem ptw_kap_unique (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) (ec : place c = place c') (un : ∀ a : Stage θ, Unif hE H (Iio a)) (un' : ∀ a : Stage θ, Unif hE' H' (Iio a))
    {m m' : ℕ} {q : Fin m → Lev V (typeLT A)} {q' : Fin m' → Lev V' (typeLT B)} (P : Ptw V (typeLT A) q) (P' : Ptw V' (typeLT B) q') :
    typeLT A = typeLT B ∧ Lev V (typeLT A) = Lev V' (typeLT B) ∧ ∀ y ∈ Lev V (typeLT A), y ∈ V ↔ y ∈ V' := by
  obtain ⟨⟨l, hl⟩, k, -⟩ := (agr_club hE H hE' H' r h hA hB).2.2 ⟨0, (isSuccLimit_ord h.le).bot_lt⟩
  obtain ⟨a, rfl⟩ := pl_onto hl
  have h1 := not_shorter hE H hE' H' ec a k (un a) q fun x _ => P _
  have h2 := not_shorter hE' H' hE H ec.symm a (agr_symm hE H hE' H' k) (un' a) q' fun x _ => P' _
  obtain ⟨g, hg⟩ := gen_ptw (hE.closed (pos_type c)).limit (kap_pos hE H) P
  obtain ⟨g', hg'⟩ := gen_ptw (hE'.closed (pos_type c')).limit (kap_pos hE' H') P'
  exact gen_same hE H hE' H' ec a k (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) (un a) (un' a) hg hg'

end Two
end Tru
end LogicUnity.CrossRepo.MainCoitPart
