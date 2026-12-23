import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimAmple
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal

/-!
# Normal measures over L_δ[V] for a closed limit δ

`tuples_mem`: the half of `tuples` that goes from numbers to sets needs only a closed limit δ. `NormalAt.isMeasure`: **if V is a normal
measure on κ for the sets and functions of L_δ[V], and δ is a closed limit of closed ordinals, then V is a normal measure for the sets and
functions with numbers below δ.** So the theorems about iterates with numbers (`iter_limC`, `stage_limC`) apply to V.

The converse needs numbers for all subsets of κ in L_δ[V]. `exists_flip`: if one subset of κ in L_δ[V] has no number below δ, then some V'
that differs from V in one or two sets satisfies `IsMeasure`, but not `NormalAt`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder
open Rel (Lev cls os Dl low)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- **Sets of tuples, from numbers to sets.** -/
theorem tuples_mem {N : Set (Set Ordinal.{u})} {E e : Ordinal.{u}} {n : ℕ} (hE : LimC E) (he : e < E) (P : Set (Fin n → Ordinal.{u}))
    (bd : ∀ s ∈ P, ∀ i, s i < e) (h : ∃ b < E, T N b = {o | ∃ s ∈ P, o = cod s}) :
    ∃ y ∈ Lev (cls N) E, ∀ z, z ∈ y ↔ ∃ s ∈ P, z = otup s := by
  obtain ⟨b, hb, eb⟩ := h
  obtain ⟨d, d1, d2, hd⟩ := hE.2 _ (max_lt hb he)
  obtain ⟨a, a1, a2, ha⟩ := hE.2 _ d2
  have two : d + 2 ≤ a := by exact_mod_cast (ha.nat a1 2).le
  have hbd : b < d := (le_max_left _ _).trans_lt d1
  have hQ := dt_dl hd two (Dt.mem (N := N) (Fnc.cod hd fun i : Fin n => .proj i fun _ => rfl) (.const hbd))
  have t := Rel.lev_transitive (V := cls N) a
  have h1 : Dl (cls N) (Lev (cls N) a) 1 fun z => ∃ w : Fin n → Lev (cls N) a, (z 0).1 = ztup (fun i => (w i).1) ∧
      ∃ v : Fin n → Iio d, (∀ i, (w i).1 = (v i).1.toZFSet) ∧ cod (fun i => (v i).1) ∈ T N b := by
    refine (Df.exN (n := 1) (k := n) ((Dl.tup ha.limit (Fin.castAdd n 0) (Fin.natAdd 1)).and
      (hQ.rename (Fin.natAdd 1)))).congr fun v => ?_
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  obtain ⟨y, hy, k⟩ := Dl.cut (Q := fun z => ∃ w : Fin n → Lev (cls N) a, z = ztup (fun i => (w i).1) ∧
      ∃ v : Fin n → Iio d, (∀ i, (w i).1 = (v i).1.toZFSet) ∧ cod (fun i => (v i).1) ∈ T N b) h1
  refine ⟨y, Rel.lev_mono (hE.1.limit.succ_lt a2).le hy, fun z => (k z).trans ?_⟩
  rw [eb]
  constructor
  · rintro ⟨-, w, rfl, v, hv, s, hs, e⟩
    refine ⟨s, hs, ?_⟩
    rw [← cod_inj e, otup]
    exact congrArg ztup (funext hv)
  · rintro ⟨s, hs, rfl⟩
    have l (i) : s i < d := ((bd s hs i).trans_le (le_max_right _ _)).trans d1
    have m (i) : (s i).toZFSet ∈ Lev (cls N) a := (Rel.ord_mem _ _).mpr ((l i).trans a1)
    exact ⟨ztup_mem ha.limit m, fun i => ⟨_, m i⟩, rfl, fun i => ⟨_, l i⟩, fun i => rfl, s, hs, rfl⟩

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem os_cut {b b' : Ordinal.{u}} {Y : Set Ordinal.{u}} (h : Y ⊆ Iio b) (h' : Y ⊆ Iio b') : os b Y = os b' Y := by
  ext z
  rw [Rel.mem_os, Rel.mem_os]
  exact exists_congr fun a => ⟨fun ⟨_, k, e⟩ => ⟨h' k, k, e⟩, fun ⟨_, k, e⟩ => ⟨h k, k, e⟩⟩

/-- A subset of κ with a number is a set of L_δ[V]. -/
theorem numb_mem (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Closed (typeLT A)) {X : Set (Iio c)} (h : Numb c (low (place c) V) X) :
    os (place c) (im c X) ∈ Lev V (typeLT A) := by
  obtain ⟨b, hb, e⟩ := h
  have := number_mem (N := lift c (low (place c) V)) hE hb
  rw [lev_lift_low hV, e] at this
  rwa [os_cut (im_sub X) (e ▸ T_sub b)]

/-- The graph of a function κ → κ with a number is a set of L_δ[V]. -/
theorem numF_mem (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : LimC (typeLT A)) {f : (Fin 1 → Iio c) → Iio c}
    (h : NumF c (low (place c) V) fun s => (f s).1) : ∃ F ∈ Lev V (typeLT A), Gr F f := by
  have := tuples_mem (N := lift c (low (place c) V)) hE (typein_lt_type _ c)
    (range fun s => (Fin.snoc (pl c s) (place (f s).1) : Fin 2 → Ordinal.{u})) (by
      rintro _ ⟨s, rfl⟩ i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; exact place_lt.mpr (f s).2
      · simp only [Fin.snoc_castSucc]; exact place_lt.mpr (s i).2) (by
      simp only [exists_range_iff, cod_snoc]; exact h)
  simp only [exists_range_iff, lev_lift_low hV] at this
  obtain ⟨F, hF, k⟩ := this
  refine ⟨F, hF, fun z => (k z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    have : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
    exact ⟨s 0, by rw [← this]; rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨fun _ => x, rfl⟩

/-- **A normal measure for the sets of L_δ[V] is one for the sets with numbers**, if δ is a closed limit of closed ordinals. -/
theorem NormalAt.isMeasure (hE : LimC (typeLT A)) (h : NormalAt V (place c) (typeLT A)) : IsMeasure c (low (place c) V) := by
  refine ⟨fun k => h.empty ?_, fun X Y hX hY k k' => ?_, fun X hX => ?_, fun a => ?_, fun f hf k => ?_⟩
  · have : os (place c) ∅ = ∅ := by ext z; simp [Rel.mem_os]
    exact this ▸ k
  · change os _ _ ∈ V
    rw [oim_inter]
    exact h.inter _ (numb_mem h.sub hE.1 hX) _ (numb_mem h.sub hE.1 hY) k k'
  · change os _ _ ∈ V ∨ os _ _ ∈ V
    rw [oim_compl]
    refine h.ultra _ (numb_mem h.sub hE.1 hX) fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := mem_oim.mp hz
    exact mem_kap.mpr ⟨x, rfl⟩
  · change os _ _ ∈ V
    rw [oim_tail]
    exact h.tail _ (place_lt.mpr a.2)
  · obtain ⟨F, hF, g⟩ := numF_mem h.sub hE hf
    obtain ⟨a, ha, r⟩ := h.normal F hF g.func (by rw [g.regr]; exact k)
    obtain ⟨y, rfl⟩ := below ha
    rw [g.fiber] at r
    exact ⟨y, r⟩

/-! ### The converse -/

/-- Definable subsets of κ have numbers. -/
theorem numb_dt {U : Set (Set Ordinal.{u})} (hE : LimC (typeLT A)) {b : Ordinal.{u}} (hb : b < typeLT A) {Q : Ordinal.{u} → Prop}
    (hQ : ∀ d, Closed d → b < d → place c < d → Dt (lift c U) d 1 fun v => Q (v 0).1) {X : Set (Iio c)} (hX : ∀ x : Iio c, x ∈ X ↔ Q (place x.1)) :
    Numb c U X := by
  obtain ⟨d, d1, d2, hd⟩ := hE.2 _ (max_lt hb (typein_lt_type _ c : place c < typeLT A))
  obtain ⟨a, a1, a2, ha⟩ := hE.2 _ d2
  have cd : place c < d := (le_max_right _ _).trans_lt d1
  have q := (hQ d hd ((le_max_left _ _).trans_lt d1) cd).and (Dt.lt (N := lift c U) (.proj (0 : Fin 1) fun _ => rfl) (.const cd))
  obtain ⟨n, hn, e⟩ := Dt.num hd ha a1 (Q := fun x => Q x ∧ x < place c) q
  refine ⟨n, hn.trans a2, e.trans ?_⟩
  ext o
  constructor
  · rintro ⟨-, h, l⟩
    obtain ⟨x, rfl⟩ := below l
    exact ⟨x, (hX x).mpr h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(place_lt.mpr x.2).trans cd, (hX x).mp hx, place_lt.mpr x.2⟩

theorem Numb.compl {U : Set (Set Ordinal.{u})} (hE : LimC (typeLT A)) {X : Set (Iio c)} (h : Numb c U X) : Numb c U Xᶜ := by
  obtain ⟨b, hb, e⟩ := h
  refine numb_dt hE hb (Q := fun x => ¬ x ∈ T (lift c U) b) (fun d hd bd _ => (Dt.mem (.proj _ fun _ => rfl) (.const bd)).not) fun x => ?_
  rw [e, mem_im]; exact Iff.rfl

/-- **One set without a number spoils the converse.** V satisfies `IsMeasure` for the closed limit δ, and some subset of κ in L_δ[V] has no
number below δ. Then some V' satisfies `IsMeasure`, but it is not a normal measure for the sets of L_δ[V']. -/
theorem exists_flip (hE : LimC (typeLT A)) (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (m : IsMeasure c (low (place c) V))
    (no : ∃ X : Set (Iio c), os (place c) (im c X) ∈ Lev V (typeLT A) ∧ ¬ Numb c (low (place c) V) X) :
    ∃ V' ⊆ V, IsMeasure c (low (place c) V') ∧ ¬ NormalAt V' (place c) (typeLT A) := by
  classical
  -- the first level with a subset of κ without a number
  obtain ⟨X₀, h₀, n₀⟩ := no
  let S : Set Ordinal.{u} := {a | ∃ X : Set (Iio c), os (place c) (im c X) ∈ Lev V a ∧ ¬ Numb c (low (place c) V) X}
  have neS : S.Nonempty := ⟨_, X₀, h₀, n₀⟩
  obtain ⟨X, hX, nX⟩ := csInf_mem neS
  have least (b : Ordinal.{u}) (hb : b < sInf S) (Y : Set (Iio c)) (hY : os (place c) (im c Y) ∈ Lev V b) : Numb c (low (place c) V) Y :=
    by_contra fun k => absurd (csInf_le' (show b ∈ S from ⟨Y, hY, k⟩)) (not_le.mpr hb)
  have aE : sInf S ≤ typeLT A := csInf_le' ⟨X₀, h₀, n₀⟩
  have inj {Y Z : Set (Iio c)} (h : os (place c) (im c Y) = os (place c) (im c Z)) : Y = Z := by
    ext x
    have := congrArg ((place x.1).toZFSet ∈ ·) h
    simpa only [Rel.ord_os, mem_im, place_lt.mpr x.2, true_and, eq_iff_iff] using this
  let V' : Set ZFSet.{u} := {y | y ∈ V ∧ y ≠ os (place c) (im c X) ∧ y ≠ os (place c) (im c Xᶜ)}
  have hV' : ∀ x ∈ V', x ⊆ (place c).toZFSet := fun x hx => hV x hx.1
  -- on sets with numbers the two families agree
  have same {Y : Set (Iio c)} (h : Numb c (low (place c) V) Y) : im c Y ∈ low (place c) V' ↔ im c Y ∈ low (place c) V := by
    refine ⟨fun k => k.1, fun k => ⟨k, fun e => nX (inj e ▸ h), fun e => nX ?_⟩⟩
    have := (inj e ▸ h : Numb c (low (place c) V) Xᶜ).compl hE
    rwa [compl_compl] at this
  have T_eq (b : Ordinal.{u}) (hb : b < typeLT A) : T (lift c (low (place c) V)) b = T (lift c (low (place c) V')) b := by
    refine T_agree fun z hz => ?_
    have num : Numb c (low (place c) V) {x | place x.1 ∈ T (lift c (low (place c) V)) z} :=
      numb_dt hE (hz.trans hb) (Q := fun x => x ∈ T (lift c (low (place c) V)) z)
        (fun d hd bd _ => Dt.mem (.proj _ fun _ => rfl) (.const bd)) fun x => Iff.rfl
    have e : T (lift c (low (place c) V)) z ∩ Iio (place c) = im c {x | place x.1 ∈ T (lift c (low (place c) V)) z} := by
      ext o
      constructor
      · rintro ⟨h, l⟩
        obtain ⟨x, rfl⟩ := below l
        exact ⟨x, h, rfl⟩
      · rintro ⟨x, h, rfl⟩; exact ⟨h, place_lt.mpr x.2⟩
    change T (lift c (low (place c) V)) z ∩ Iio (place c) ∈ low (place c) V ↔ T (lift c (low (place c) V)) z ∩ Iio (place c) ∈ low (place c) V'
    rw [e]; exact (same num).symm
  have nb {Y : Set (Iio c)} : Numb c (low (place c) V') Y ↔ Numb c (low (place c) V) Y :=
    exists_congr fun b => and_congr_right fun hb => by rw [T_eq b hb]
  refine ⟨V', fun x h => h.1, ⟨fun k => m.empty k.1, fun Y Z hY hZ k k' => ?_, fun Y hY => ?_, fun a => ?_, fun f hf k => ?_⟩, fun h => ?_⟩
  · have hY := nb.mp hY
    have hZ := nb.mp hZ
    refine (same ?_).mpr (m.inter Y Z hY hZ k.1 k'.1)
    obtain ⟨b, hb, e⟩ := hY
    obtain ⟨b', hb', e'⟩ := hZ
    refine numb_dt hE (max_lt hb hb') (Q := fun x => x ∈ T (lift c (low (place c) V)) b ∧ x ∈ T (lift c (low (place c) V)) b')
      (fun d hd bd _ => (Dt.mem (.proj _ fun _ => rfl) (.const ((le_max_left _ _).trans_lt bd))).and
        (Dt.mem (.proj _ fun _ => rfl) (.const ((le_max_right _ _).trans_lt bd)))) fun x => ?_
    rw [e, e', mem_im, mem_im]; exact Iff.rfl
  · have hY := nb.mp hY
    exact (m.ultra Y hY).imp (same hY).mpr (same (hY.compl hE)).mpr
  · refine (same ?_).mpr (m.tail a)
    refine numb_dt hE (typein_lt_type _ c : place c < typeLT A) (Q := fun x => place a.1 < x)
      (fun d hd bd _ => Dt.lt (.const ((place_lt.mpr a.2).trans bd)) (.proj _ fun _ => rfl)) fun x => ?_
    exact (place_lt (a := a.1) (b := x.1)).symm
  · obtain ⟨b, hb, e⟩ := hf
    rw [← T_eq b hb] at e
    obtain ⟨y, hy⟩ := m.normal f ⟨b, hb, e⟩ k.1
    refine ⟨y, (same ?_).mpr hy⟩
    refine numb_dt hE hb (Q := fun x => pr (pr 0 x) (place y.1) ∈ T (lift c (low (place c) V)) b)
      (fun d hd bd cd => Dt.mem (Fnc.pr hd (Fnc.pr hd (.const hd.zero) (.proj _ fun _ => rfl)) (.const ((place_lt.mpr y.2).trans cd))) (.const bd)) fun x => ?_
    rw [e]
    constructor
    · intro h
      refine ⟨fun _ => x, ?_⟩
      change _ = pr (cod (pl c fun _ => x)) (place (f fun _ => x).1)
      rw [show f (fun _ => x) = y from h]; rfl
    · rintro ⟨s, h⟩
      obtain ⟨h1, h2⟩ := pr_inj h
      have : s = fun _ => x := funext fun i => by
        rw [Subsingleton.elim i 0]
        exact Subtype.ext (place_inj (pr_inj h1).2.symm)
      rw [this] at h2
      exact Subtype.ext (place_inj h2.symm)
  · -- X is still in the levels over V'
    have lev (b : Ordinal.{u}) (hb : b ≤ sInf S) : Lev V' b = Lev V b := by
      induction b using WellFoundedLT.induction with
      | ind b ih =>
        ext y
        rw [Rel.mem_lev, Rel.mem_lev]
        refine exists_congr fun a => and_congr_right fun ha => ?_
        rw [ih a ha (ha.le.trans hb), Rel.def_congr (V := V') (V' := V) fun y hy => (⟨fun k => k.1, fun k => ⟨k, ?_, ?_⟩⟩ : y ∈ V' ↔ y ∈ V)]
        · rintro rfl; exact nX (least a (ha.trans_le hb) X hy)
        · rintro rfl
          have := (least a (ha.trans_le hb) Xᶜ hy).compl hE
          rw [compl_compl] at this; exact nX this
    have hX' : os (place c) (im c X) ∈ Lev V' (typeLT A) := Rel.lev_mono aE (lev _ le_rfl ▸ hX)
    rcases h.ultra _ hX' fun z hz => (by obtain ⟨x, -, rfl⟩ := mem_oim.mp hz; exact mem_kap.mpr ⟨x, rfl⟩) with k | k
    · exact k.2.1 rfl
    · rw [← oim_compl] at k; exact k.2.2 rfl

/-- **For a closed limit δ the two definitions agree for all V iff the numbers reach all subsets of κ**, for each V that is a measure for the
sets with numbers. -/
theorem converse_numbers (hE : LimC (typeLT A)) (h : ∀ V : Set ZFSet.{u}, (∀ x ∈ V, x ⊆ (place c).toZFSet) →
    IsMeasure c (low (place c) V) → NormalAt V (place c) (typeLT A)) (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (m : IsMeasure c (low (place c) V))
    (X : Set (Iio c)) : Numb c (low (place c) V) X ↔ os (place c) (im c X) ∈ Lev V (typeLT A) := by
  refine ⟨numb_mem hV hE.1, fun k => by_contra fun n => ?_⟩
  obtain ⟨V', s, m', no⟩ := exists_flip hE hV m ⟨X, k, n⟩
  exact no (h V' (fun x hx => hV x (s hx)) m')

end Main
end LogicUnity.CrossRepo.MainCoitPart
