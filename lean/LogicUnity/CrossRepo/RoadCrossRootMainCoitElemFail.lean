import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemEnum

/-!
# An ample δ for which the maps are not elementary

`supC κ`: the supremum of the first κ members of `fixC κ`. It is ample (`supC_ample`) and depends only on κ.
`badF`: one bounded formula Φ(k, α, w). `Sent S k`: the sentence **∀α ∈ k ∃w Φ(k, α, w)**, one bounded quantifier and one unbounded quantifier.

`sent_true`: for δ = supC κ the sentence is true in (L_δ[V], ∈, V) at κ, for each normal V. `sent_false`: **it is false in every iterate M_I with I not
empty, at the image of κ.** So the maps M → M_I are not elementary (`cst_not_elem`), and Łoś's theorem fails: for all s there is a w in M with Φ(κ, s_i, w), but
there is no w in M_I with Φ(κ_I, κ_i, w) (`los_fails`). `not_unif`: no function in M chooses witnesses. `exists_bad`: such a δ for every limit κ.
`bad_measure`: with a normal measure on all subsets of κ; there all stages are well-founded and the maps N_0 → N_b are not elementary.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Cert

/-! ### The ordinal -/

/-- **The supremum of the first κ members of `fixC κ`.** -/
noncomputable def supC (κ : Ordinal.{u}) : Ordinal.{u} := ⨆ i : κ.ToType, enumOrd (fixC κ) (ToType.mk.symm i).1

theorem lt_supC {κ x : Ordinal.{u}} : x < supC κ ↔ ∃ b < κ, x < enumOrd (fixC κ) b := by
  rw [supC, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, (ToType.mk.symm i).2, hi⟩
  · rintro ⟨b, hb, h⟩; exact ⟨ToType.mk ⟨b, hb⟩, by simpa using h⟩

theorem supC_ample (κ : Ordinal.{u}) : Ample (supC κ) := by
  intro D hD
  obtain ⟨b, hb, h⟩ := lt_supC.mp hD
  have nb := fixC_unbounded κ
  obtain ⟨s, hs⟩ := fixC_ample (enumOrd_mem nb b) D h
  exact ⟨s, hs.lo, fun x hx => lt_supC.mpr ⟨b, hb, hs.hi x hx⟩, hs.lim, hs.mono⟩

theorem lt_supC_self {κ : Ordinal.{u}} (h : 0 < κ) : κ < supC κ := lt_supC.mpr ⟨0, h, (enumOrd_mem (fixC_unbounded κ) 0).2.1⟩

/-! ### The formula -/

theorem exists_badF : ∃ Φ : Fm 3, ∀ (V : Set ZFSet.{u}) (k a w : ZFSet.{u}), Φ.Sat (ZV V) ![k, a, w] ↔
    Trans' {z | z ∈ w} ∧ k ∈ w ∧ a ∈ w ∧ SeqX {z | z ∈ w} k a := by
  obtain ⟨ψ, hψ⟩ := exists_rel.{u} 2 (seqF 0 1) 3 ![0, 1] 2
  have hQ : Bd.{u+1} 3 fun S x => (∀ y, S.E y (x 2) → ∀ z, S.E z y → S.E z (x 2)) ∧ S.E (x 0) (x 2) ∧ S.E (x 1) (x 2) ∧ ψ.Sat S x := by
    refine Bd.and (Bd.all ⟨2, fun _ _ => rfl⟩ (Bd.all ⟨Fin.last 3, fun _ _ => rfl⟩ (Bd.mem ⟨Fin.last 4, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)))
      (Bd.and (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) (Bd.and (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ⟨ψ, fun _ _ => Iff.rfl⟩))
  obtain ⟨Φ, hΦ⟩ := hQ
  refine ⟨Φ, fun V k a w => (hΦ (ZV V) ![k, a, w]).symm.trans ?_⟩
  refine and_congr_right fun t => and_congr_right fun hk => and_congr_right fun ha => ?_
  have t : Trans' {z | z ∈ w} := t
  exact (hψ V {z | z ∈ w} ![k, a, w] ![⟨k, hk⟩, ⟨a, ha⟩] (fun z => Iff.rfl) (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)).trans (tr_seqF t 0 1 _)

/-- **The bounded formula Φ(k, α, w)**: w is transitive, k and α are elements of w, and w has a strictly increasing function from α to `fixC k` with certificates. -/
noncomputable def badF : Fm 3 := exists_badF.{u}.choose

theorem sat_badF (V : Set ZFSet.{u}) (k a w : ZFSet.{u}) : badF.{u}.Sat (ZV V) ![k, a, w] ↔
    Trans' {z | z ∈ w} ∧ k ∈ w ∧ a ∈ w ∧ SeqX {z | z ∈ w} k a := exists_badF.{u}.choose_spec V k a w

/-- **∀α ∈ k ∃w Φ(k, α, w).** -/
def Sent (S : Str.{u+1}) (k : S.M) : Prop := ∀ a, S.E a k → ∃ w, badF.{u}.Sat S ![k, a, w]

/-- A bounded formula as a formula in ∈ and V. -/
theorem exists_full : ∀ {n : ℕ} (φ : Fm n), ∃ χ : F n, ∀ (S : Str.{v}) (x : Fin n → S.M), Tr S.E S.P χ x ↔ φ.Sat S x
  | _, .bot => ⟨bot', fun _ _ => Iff.rfl⟩
  | _, .mem i j => ⟨mem' i j, fun _ _ => Iff.rfl⟩
  | _, .eq i j => ⟨eq' i j, fun _ _ => Iff.rfl⟩
  | _, .big i => ⟨big' i, fun _ _ => Iff.rfl⟩
  | _, .imp φ ψ => by
    obtain ⟨a, ha⟩ := exists_full φ
    obtain ⟨b, hb⟩ := exists_full ψ
    exact ⟨imp' a b, fun S x => imp_congr (ha S x) (hb S x)⟩
  | _, .all j φ => by
    obtain ⟨a, ha⟩ := exists_full φ
    refine ⟨all' fun y => imp' (mem' y j.castSucc) a, fun S x => (tr_all _ _ _ _).trans (forall_congr' fun y => ?_)⟩
    refine imp_congr ?_ (ha S _)
    refine (tr_mem _ _ _ _ _).trans ?_
    rw [Fin.snoc_last, Fin.snoc_castSucc]

/-- The sentence as a formula in ∈ and V with one free variable. -/
theorem exists_sentF : ∃ χ : F 1, ∀ (S : Str.{u+1}) (k : S.M), Tr S.E S.P χ ![k] ↔ Sent S k := by
  obtain ⟨a, ha⟩ := exists_full.{u+1} badF.{u}
  refine ⟨all' fun y => imp' (mem' y 0) (ex' fun _ => a), fun S k => (tr_all _ _ _ _).trans (forall_congr' fun y => ?_)⟩
  refine imp_congr Iff.rfl ((tr_ex_all _ _ a _).trans (exists_congr fun w => (ha S _).trans (iff_of_eq (congrArg _ ?_))))
  exact funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)

/-! ### Truth and failure -/

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (e : typeLT A = supC (place c))

include hE H in
/-- κ is a limit. -/
theorem kap_succ {a : Ordinal.{u}} (h : a < place c) : Order.succ a < place c := by
  have M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  obtain ⟨b, rfl⟩ := below h
  haveI := M.neBot
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (M.tail b)
  exact (Order.succ_le_of_lt (place_lt.mpr hx)).trans_lt (place_lt.mpr x.2)

include hE H e in
/-- For each α < κ there is a w in L_δ[V]. -/
theorem exists_w {a : Ordinal.{u}} (h : a < place c) : ∃ w ∈ Lev V (typeLT A), badF.{u}.Sat (ZV V) ![(place c).toZFSet, a.toZFSet, w] := by
  have nb := fixC_unbounded (place c)
  have m := enumOrd_mem nb (Order.succ a)
  have l := m.1.1.limit
  have al : enumOrd (fixC (place c)) a < enumOrd (fixC (place c)) (Order.succ a) := enumOrd_strictMono nb (Order.lt_succ a)
  obtain ⟨W, hW, kW⟩ := lev_set V (enumOrd (fixC (place c)) (Order.succ a))
  have eW : {z | z ∈ W} = Lev V (enumOrd (fixC (place c)) (Order.succ a)) := Set.ext kW
  have LE := (hE.closed (pos_type c)).limit
  refine ⟨W, lev_mono (LE.succ_lt (e ▸ lt_supC.mpr ⟨_, kap_succ hE H (kap_succ hE H h), enumOrd_strictMono nb (Order.lt_succ _)⟩)).le hW, (sat_badF _ _ _ _).mpr ?_⟩
  rw [kW, kW, eW]
  exact ⟨lev_transitive _, (ord_mem _ _).mpr m.2.1, (ord_mem _ _).mpr ((le_enumOrd_self nb).trans_lt al), seqX_lev ((normalAt_iff hE).mp H).1 l al⟩

variable (I : Type u) [LinearOrder I]

theorem vec3 {S : Type v} {T : Type w} (f : S → T) (x y z : S) : (fun i => f (![x, y, z] i)) = ![f x, f y, f z] :=
  funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)

include e in
/-- The sentence is true in M_I for the empty order I. -/
theorem sent_empty [IsEmpty I] : Sent (siterS hE H I) (SIter.kap hE H I) := by
  intro p hp
  obtain ⟨x, rfl⟩ := (cst_bijective hE H I).2 p
  have hx : x.1 ∈ (place c).toZFSet := (cst_mem hE H x _).mp hp
  obtain ⟨a, ha, ex⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨w, hw, k⟩ := exists_w hE H e ha
  refine ⟨SIter.cst hE H I ⟨w, hw⟩, ?_⟩
  have := cst_sat hE H (I := I) badF.{u} ![⟨(place c).toZFSet, lev_kap (c := c) hE⟩, x, ⟨w, hw⟩]
  rw [vec3 (SIter.cst hE H I), vec3 (Subtype.val : Lev V (typeLT A) → ZFSet.{u})] at this
  refine this.mpr ?_
  rw [← ex]; exact k

/-- M as the iterate along the empty order. -/
noncomputable def cstIso [IsEmpty I] : Iso (levS A V) (siterS hE H I) :=
  ⟨Equiv.ofBijective _ (cst_bijective hE H I), fun x y => (cst_mem hE H x y).symm, fun x => (cst_big hE H x).symm⟩

include hE H e in
/-- **The sentence is true in (L_δ[V], ∈, V) at κ.** -/
theorem sent_true : Sent (levS A V) (kapL c V hE) := by
  intro a ha
  let i := cstIso hE H PEmpty.{u+1}
  obtain ⟨w, hw⟩ := sent_empty hE H e PEmpty.{u+1} (i.e a) ((i.mem _ _).mp ha)
  refine ⟨i.e.symm w, (i.sat _ _).mpr ?_⟩
  have : i.e ∘ ![kapL c V hE, a, i.e.symm w] = ![SIter.kap hE H PEmpty.{u+1}, i.e a, w] :=
    funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, i.e.apply_symm_apply w⟩⟩)
  rw [this]; exact hw

variable {I}
include e in
/-- **There is no w in M_I with Φ(κ_I, κ_i, w).** -/
theorem no_w (i : I) (p : SIter hE H I) : ¬ badF.{u}.Sat (siterS hE H I) ![SIter.kap hE H I, SIter.pt hE H i, p] := by
  intro h
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  have nb := fixC_unbounded (place c)
  obtain ⟨F, rfl⟩ := exists_cl hE H p
  obtain ⟨n, f, a, hf, eF⟩ := F.2
  obtain ⟨d, hd⟩ := hf.bounded ((normalAt_iff hE).mp H).1 hE
  obtain ⟨b, hb, l⟩ := lt_supC.mp (e ▸ typein_lt_type (α := A) (· < ·) d)
  obtain ⟨b, rfl⟩ := below hb
  let Fk : SName c V I := cname hE ⟨(place c).toZFSet, lev_kap (c := c) hE⟩
  obtain ⟨Fp, ep⟩ : ∃ Fp : SName c V I, SIter.cl hE H Fp = SIter.pt hE H i ∧ ∀ s, Fp.1 s = (place (s i).1).toZFSet := ⟨_, rfl, fun _ => rfl⟩
  have h1 : badF.{u}.Sat (siterS hE H I) fun j => SIter.cl hE H (![Fk, Fp, F] j) := by
    rw [vec3 (SIter.cl hE H), ep.1]; exact h
  have h2 := (los hE H _ _).mp h1
  have h3 : M.ae {s : I → Iio c | b < s i} := M.ae_snoc (a := (Fin.elim0 : Fin 0 → I)) (i := i) (fun k => k.elim0) (fun _ => Ioi b) (ae_of_forall _ fun s => M.tail _)
  obtain ⟨s, k1, k2⟩ := M.ae_ne (AE.inter h2 h3)
  have k1 : badF.{u}.Sat (ZV V) fun j => (![Fk, Fp, F] j).1 s := k1
  have e3 : (fun j => (![Fk, Fp, F] j).1 s) = ![(place c).toZFSet, (place (s i).1).toZFSet, F.1 s] :=
    funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨ep.2 s, rfl⟩⟩)
  obtain ⟨t, -, m2, q⟩ := (sat_badF V _ _ _).mp ((iff_of_eq (congrArg (Fm.Sat (ZV V) badF.{u}) e3)).mp k1)
  obtain ⟨z, z1, z2⟩ := q.bound t m2 (place b.1) (place_lt.mpr k2)
  have z1 : z.toZFSet ∈ F.1 s := z1
  have hF : F.1 s ∈ Lev V (place d) := by rw [eF]; exact hd _
  have : z < place d := (ord_mem (V := V) _ _).mp (lev_transitive (V := V) (place d) _ hF _ z1)
  exact absurd (this.trans l) (not_lt.mpr z2)

variable (I)
include e in
/-- **The sentence is false in each iterate along an order that is not empty**, at the image of κ. -/
theorem sent_false [Nonempty I] : ¬ Sent (siterS hE H I) (SIter.kap hE H I) := fun h => by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨w, hw⟩ := h (SIter.pt hE H i) (pt_kap hE H i)
  exact no_w hE H e i w hw

include e in
/-- **M → M_I is not elementary**: one formula with one bounded and one unbounded quantifier before a bounded formula. -/
theorem cst_not_elem [Nonempty I] : ∃ χ : F 1, TrM A V χ ![kapL c V hE] ∧ ¬ TrI hE H I χ ![SIter.cst hE H I (kapL c V hE)] := by
  obtain ⟨χ, hχ⟩ := exists_sentF.{u}
  exact ⟨χ, (hχ (levS A V) _).mpr (sent_true hE H e), fun h => sent_false hE H e I ((hχ (siterS hE H I) _).mp h)⟩

include e in
/-- **No choice of witnesses, no Łoś theorem.** -/
theorem not_unif [Nonempty I] : ¬ Unif hE H I := fun U => by
  obtain ⟨χ, h1, h2⟩ := cst_not_elem hE H e I
  refine h2 (?_ : TrI hE H I χ _)
  have := (cst_elem hE H U χ ![kapL c V hE]).mpr h1
  refine Eq.mp (congrArg (TrI hE H I χ) ?_) this
  exact funext (Fin.forall_fin_one.mpr rfl)

include e in
/-- **Łoś's theorem fails for ∃w Φ**, with Φ bounded: true for all s, false in M_I. The maps keep such formulas (`map_sigma`). -/
theorem los_fails {I : Type u} [LinearOrder I] (i : I) :
    (∀ s : I → Iio c, ∃ w ∈ Lev V (typeLT A), badF.{u}.Sat (ZV V) ![(place c).toZFSet, (place (s i).1).toZFSet, w]) ∧
      ¬ ∃ p, badF.{u}.Sat (siterS hE H I) ![SIter.kap hE H I, SIter.pt hE H i, p] :=
  ⟨fun s => exists_w hE H e (place_lt.mpr (s i).2), fun ⟨p, hp⟩ => no_w hE H e i p hp⟩

/-! ### The stages -/

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

theorem stage_tr (d : W) (χ : F 1) : TrI hE H (Iio d) χ ![SIter.kap hE H (Iio d)] ↔ In' (vv hE H d) (Lev (vv hE H d) (dl hE H d)) χ ![kl hE H d] := by
  refine (tr_equiv (col hE H (Iio d)).e (col hE H (Iio d)).mem (col hE H (Iio d)).big _ χ _).trans (iff_of_eq (congrArg _ ?_))
  exact funext (Fin.forall_fin_one.mpr (col_k hE H d))

include e in
/-- **The map N_a → N_b from the first stage to a later stage is not elementary**, although all stages are well-founded. -/
theorem pi_not_elem {a b : W} (ha : IsMin a) (h : a < b) : ∃ χ : F 1, In' (vv hE H a) (Lev (vv hE H a) (dl hE H a)) χ ![kl hE H a] ∧
    ¬ In' (vv hE H b) (Lev (vv hE H b) (dl hE H b)) χ ![pi hE H h.le (kl hE H a)] := by
  obtain ⟨χ, hχ⟩ := exists_sentF.{u}
  haveI : IsEmpty (Iio a) := ⟨fun i => ha.not_lt i.2⟩
  haveI : Nonempty (Iio b) := ⟨⟨a, h⟩⟩
  refine ⟨χ, (stage_tr hE H a χ).mp ((hχ (siterS hE H (Iio a)) _).mpr (sent_empty hE H e _)), fun k => ?_⟩
  rw [pi_kap] at k
  exact sent_false hE H e _ ((hχ (siterS hE H (Iio b)) _).mp ((stage_tr hE H b χ).mpr k))

end Main

/-- **For every limit κ there is an ample δ > κ such that for no normal V the map M → M_I is elementary**, for every order I that is not empty. -/
theorem exists_bad {κ : Ordinal.{u}} (h : 0 < κ) : ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)),
    place c = κ ∧ ∀ (V : Set ZFSet.{u}) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [Nonempty I],
      ∃ χ : F 1, TrM A V χ ![kapL c V hE] ∧ ¬ TrI hE H I χ ![SIter.cst hE H I (kapL c V hE)] := by
  have tA : typeLT (supC κ).ToType = supC κ := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := (supC κ).ToType) (o := κ) (by rw [tA]; exact lt_supC_self h)
  exact ⟨(supC κ).ToType, inferInstance, inferInstance, c, by rw [tA]; exact supC_ample κ, hc, fun V H I _ _ => cst_not_elem _ H (by rw [tA, hc]) I⟩

/-- **The case of a normal measure on all subsets of κ.** All stages along the well-order W are well-founded, δ is ample, and the maps from the first stage to
the later ones are not elementary. -/
theorem bad_measure {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (e : typeLT A = supC (place c)) (U : SubtleOmega.NormalMeasure (Iio c))
    (W : Type u) [LinearOrder W] [WellFoundedLT W] : ∃ (hE : Ample (typeLT A)) (_ : ∀ a : W, WellFoundedLT (OI hE (normalAt_ofZ U (typeLT A)) (Iio a))),
      ∀ (a b : W) (_ : IsMin a) (h : a < b), ∃ χ : F 1,
        In' (vv hE (normalAt_ofZ U (typeLT A)) a) (Lev (vv hE (normalAt_ofZ U (typeLT A)) a) (dl hE (normalAt_ofZ U (typeLT A)) a)) χ ![kl hE _ a] ∧
        ¬ In' (vv hE (normalAt_ofZ U (typeLT A)) b) (Lev (vv hE (normalAt_ofZ U (typeLT A)) b) (dl hE (normalAt_ofZ U (typeLT A)) b)) χ
          ![pi hE _ h.le (kl hE (normalAt_ofZ U (typeLT A)) a)] := by
  have hE : Ample (typeLT A) := by rw [e]; exact supC_ample _
  exact ⟨hE, fun a => ofZ_wf hE U (Iio a), fun a b ha h => by
    haveI := fun a : W => ofZ_wf hE U (Iio a)
    exact pi_not_elem hE _ e ha h⟩

end Cert
end LogicUnity.CrossRepo.MainCoitPart
