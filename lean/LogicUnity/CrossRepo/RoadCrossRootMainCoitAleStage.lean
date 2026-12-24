import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleStep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# Stages of stages, for each limit δ

`Stg hE H I`: the well-founded iterate M_I of (L_δ[V], ∈, V) along I, as a level (L_δ'[V'], ∈, V') for a limit δ' (`exists_stage`).

`stage_add`: **for a well-order J the iterate of the stage along J is isomorphic to the iterate of (L_δ[V], ∈, V) along I + J.** `iterOf_add`: the same for iterated ultrapowers.
`stage_theta`: so for |I| < θ the stage and (L_δ[V], ∈, V) have the same iterated ultrapowers of length θ; `stage_compare`: the comparison of two stages.
The proofs are those of `CoitStageAdd` and `CoitStageComp`; the only thing that is used about the stage is that it is a level with a normal measure.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (il ir sm il_mono ir_mono sm_mono sum_cases sm_comp tp tp_mono tp_onto theta_absorb)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Maps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem map_id (x : DIter hE H I) : map hE H (strictMono_id : StrictMono (id : I → I)) x = x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl
theorem map_comp {σ : I → J} {τ : J → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (x : DIter hE H I) :
    map hE H hτ (map hE H hσ x) = map hE H (hτ.comp hσ) x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl

/-- The map depends on the function only. -/
theorem map_congr {σ τ : I → J} (hσ : StrictMono σ) (hτ : StrictMono τ) (e : σ = τ) (x : DIter hE H I) : map hE H hσ x = map hE H hτ x := by
  subst e; rfl

theorem map_comp' {σ : I → J} {τ : J → K} {ρ : I → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (hρ : StrictMono ρ) (e : τ ∘ σ = ρ) (x : DIter hE H I) :
    map hE H hτ (map hE H hσ x) = map hE H hρ x := (map_comp hE H hσ hτ x).trans (map_congr hE H _ _ e x)
end Maps

/-! ### Stages -/

/-- **The stage M_I as a level**: an isomorphism of M_I and (L_δ'[V'], ∈, V') that takes the image of κ to κ'. Here δ' is the order type of B and κ' the place of b. -/
structure Stg {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] where
  B : Type u
  [lo : LinearOrder B]
  [wo : WellFoundedLT B]
  b : B
  V : Set ZFSet.{u}
  omc : Order.IsSuccLimit (typeLT B)
  le : typeLT A ≤ typeLT B
  nor : NormalAt V (place b) (typeLT B)
  inn : V ⊆ Lev V (typeLT B)
  i : Iso (dS hE H I) (levS B V)
  kap : i.e (kap hE H I) = Ale.kp V b

attribute [instance] Stg.lo Stg.wo

/-- **Each well-founded M_I is a stage.** -/
theorem exists_stage {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] (wf : WellFounded (mem hE H I)) : Nonempty (Stg hE H I) := by
  obtain ⟨δ', κ', V', e, h1, h2, h3, h8, h4, h5, h6, h7, -⟩ := iterate_map hE H I wf
  obtain ⟨B, _, _, rfl⟩ : ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B), typeLT B = δ' := ⟨δ'.ToType, inferInstance, inferInstance, type_toType δ'⟩
  obtain ⟨b, rfl⟩ := place_onto h3
  exact ⟨⟨B, b, V', h1, h2, h4, h8, ⟨e, h5, h6⟩, Subtype.ext h7⟩⟩

/-! ### The tail of an iteration -/

section Tail
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] (S : Stg hE H I)
variable (W : Type u) [LinearOrder W]

/-- **The structures M_{I + W_a}.** -/
noncomputable def tailD : IterData (levS S.B S.V) W where
  S a := dS hE H (I ⊕ₗ Iio a)
  map h := map hE H (sm_mono I (incl_mono h))
  j₀ a x := map hE H (il_mono I (Iio a)) (S.i.e.symm x)
  pt {a b} h := pt hE H (ir (⟨a, h.lt⟩ : Iio b))

theorem col_symm_kap : S.i.e.symm (Ale.kp S.V S.b) = kap hE H I := by
  rw [← S.kap]; exact S.i.e.symm_apply_apply _

theorem tail_isIter : IsIter (Ale.kp S.V S.b) (tailD hE H I S W) where
  map_refl a x := (map_congr hE H (sm_mono I (incl_mono le_rfl)) strictMono_id (funext fun x => by rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl) x).trans (map_id hE H x)
  map_trans h k x := map_comp' hE H (sm_mono I (incl_mono h)) (sm_mono I (incl_mono k)) (sm_mono I (incl_mono (h.trans k))) (sm_comp I _ _) x
  map_j₀ {a b} h x := map_comp' hE H (il_mono I (Iio a)) (sm_mono I (incl_mono h)) (il_mono I (Iio b)) rfl _
  zero a h := by
    have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
    obtain ⟨i, hi⟩ := iso_of_surj hE H (il_mono I (Iio a)) fun x => by
      rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨i, rfl⟩
      · exact this.elim j
    have e : (tailD hE H I S W).j₀ a = (S.i.symm.trans i).e := funext fun x => (hi _).symm
    rw [e]
    exact ⟨(S.i.symm.trans i).e.bijective, (S.i.symm.trans i).mem, (S.i.symm.trans i).big⟩
  succ {a b} h := by
    obtain ⟨ev, k, -⟩ := iter_succ hE H (I := I ⊕ₗ Iio a) (J := I ⊕ₗ Iio b) (sm_mono I (incl_mono h.le)) (l := ir ⟨a, h.lt⟩)
      (fun x => by
        rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Sum.Lex.inl_lt_inr _ _
        · exact Sum.Lex.inr_lt_inr_iff.mpr j.2) fun x => by
        rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact .inr ⟨il I _ i, rfl⟩
        · rcases (not_lt.mp fun k => h.2 k j.2 : j.1 ≤ a).eq_or_lt with e | l
          · exact .inl (congrArg ir (Subtype.ext e))
          · exact .inr ⟨ir ⟨j.1, l⟩, rfl⟩
    have e : (tailD hE H I S W).j₀ a (Ale.kp S.V S.b) = kap hE H (I ⊕ₗ Iio a) := by
      change map hE H (il_mono I (Iio a)) (S.i.e.symm _) = _
      rw [col_symm_kap hE H I S]; rfl
    rw [e]
    exact ⟨ev, k⟩
  lim_onto b mn sc z := by
    obtain ⟨a₀, h₀⟩ := not_isMin_iff.mp mn
    obtain ⟨F, rfl⟩ := exists_cl z
    obtain ⟨n, f, a, hf, e⟩ := F.2
    have bd : ∀ {n : ℕ} (a : Fin n → I ⊕ₗ Iio b), ∃ d < b, ∀ i (j : Iio b), a i = ir j → j.1 < d := by
      intro n a
      induction n with
      | zero => exact ⟨a₀, h₀, fun i => i.elim0⟩
      | succ n ih =>
        obtain ⟨d, h1, h2⟩ := ih fun i => a i.castSucc
        obtain ⟨d', h4, h3⟩ : ∃ d' < b, ∀ j : Iio b, a (Fin.last n) = ir j → j.1 < d' := by
          rcases sum_cases I (a (Fin.last n)) with ⟨i, hi⟩ | ⟨j, hj⟩
          · exact ⟨a₀, h₀, fun j hj => by have := congrArg ofLex (hi.trans hj); cases this⟩
          · obtain ⟨d', h3, h4⟩ : ∃ d', j.1 < d' ∧ d' < b := by
              by_contra k; push Not at k
              exact sc _ ⟨j.2, fun x hx => not_lt.mpr (k x hx)⟩
            exact ⟨d', h4, fun j' hj' => by
              have := (ir_mono I).injective (hj.trans hj')
              subst this; exact h3⟩
        exact ⟨max d d', max_lt h1 h4, Fin.forall_fin_succ'.mpr ⟨fun i j hj => (h2 i j hj).trans_le (le_max_left _ _),
          fun j hj => (h3 j hj).trans_le (le_max_right _ _)⟩⟩
    obtain ⟨d, h1, h2⟩ := bd a
    obtain ⟨x, hx⟩ := map_range hE H (sm_mono I (incl_mono h1.le)) F f a hf e fun i => by
      rcases sum_cases I (a i) with ⟨i', hi⟩ | ⟨j, hj⟩
      · exact ⟨il I _ i', hi⟩
      · exact ⟨ir ⟨j.1, h2 i j hj.symm⟩, hj⟩
    exact ⟨d, h1, x, hx⟩
  lim_eq b mn sc a h x y := ⟨fun k => ⟨a, le_rfl, h, congrArg _ (map_inj hE H (sm_mono I (incl_mono h.le)) k)⟩,
    fun ⟨d, h1, h2, k⟩ => congrArg _ (map_inj hE H (sm_mono I (incl_mono h1)) k)⟩
  lim_mem b mn sc a h x y := (map_mem hE H (sm_mono I (incl_mono h.le)) x y).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_mem hE H (sm_mono I (incl_mono le_rfl)) x y).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_mem hE H (sm_mono I (incl_mono h1)) x y).mp k⟩
  lim_big b mn sc a h x := (map_big hE H (sm_mono I (incl_mono h.le)) x).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_big hE H (sm_mono I (incl_mono le_rfl)) x).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_big hE H (sm_mono I (incl_mono h1)) x).mp k⟩

end Tail

/-! ### Addition -/

section Add
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] (S : Stg hE H I)
variable (J : Type u) [LinearOrder J]

/-- **Addition.** J is a well-order. The iterate along J of the stage (L_δ'[V'], ∈, V') ≅ M_I is the iterate of (L_δ[V], ∈, V) along I + J. -/
theorem stage_add [WellFoundedLT J] : ∃ i : Iso (dS S.omc S.nor J) (dS hE H (I ⊕ₗ J)),
    (∀ x, i.e (cst (S.omc) (S.nor) J (S.i.e x)) = map hE H (il_mono I J) x) ∧
      ∀ j, i.e (pt (S.omc) (S.nor) j) = pt hE H (ir j) := by
  let hE' := S.omc
  let H' := S.nor
  obtain ⟨e, e1, e2, e3⟩ := iter_unique (iter_isIter hE' H' (WithTop J)) (tail_isIter hE H I S (WithTop J))
  obtain ⟨p, hp⟩ := iso_of_surj hE' H' (tp_mono J) (tp_onto J)
  obtain ⟨q, hq⟩ := iso_of_surj hE H (sm_mono I (tp_mono J)) fun x => by
    rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨il I _ i, rfl⟩
    · obtain ⟨k, rfl⟩ := tp_onto J j; exact ⟨ir k, rfl⟩
  have key (x y) (h : (e ⊤).e (map hE' H' (tp_mono J) x) = map hE H (sm_mono I (tp_mono J)) y) : ((p.trans (e ⊤)).trans q.symm).e x = y := by
    refine q.e.injective ?_
    change q.e (q.e.symm ((e ⊤).e (p.e x))) = q.e y
    rw [q.e.apply_symm_apply, hp, hq]; exact h
  refine ⟨(p.trans (e ⊤)).trans q.symm, fun x => key _ _ ?_, fun j => key _ _ ?_⟩
  · refine (e2 ⊤ (S.i.e x)).trans ?_
    change map hE H (il_mono I (Iio (⊤ : WithTop J))) (S.i.e.symm (S.i.e x)) = _
    rw [S.i.e.symm_apply_apply]
    exact (map_comp' hE H (il_mono I J) (sm_mono I (tp_mono J)) ((sm_mono I (tp_mono J)).comp (il_mono I J)) rfl x).symm
  · -- the point j comes from the stage after j
    obtain ⟨b, hb⟩ : ∃ b : WithTop J, (j : WithTop J) ⋖ b := by
      have ne : ({b : WithTop J | (j : WithTop J) < b}).Nonempty := ⟨⊤, WithTop.coe_lt_top j⟩
      obtain ⟨b, h1, h2⟩ := (wellFounded_lt (α := WithTop J)).has_min _ ne
      exact ⟨b, h1, fun x k1 k2 => h2 x k1 k2⟩
    have k := e1 b ⊤ le_top (pt hE' H' (⟨(j : WithTop J), hb.lt⟩ : Iio b))
    have k3 := e3 _ _ hb
    change (e b).e (pt hE' H' _) = pt hE H _ at k3
    refine k.trans ?_
    exact congrArg (map hE H (sm_mono I (incl_mono le_top))) k3

/-- **The same with the abstract notion.** -/
theorem iterOf_add [WellFoundedLT I] [WellFoundedLT J] (N : Str.{u+1}) :
    IterOf (S₀ := levS S.B S.V) (Ale.kp S.V S.b) J N ↔ IterOf (S₀ := levS A V) (Ale.kp V c) (I ⊕ₗ J) N := by
  have : WellFoundedLT (I ⊕ₗ J) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  obtain ⟨i, -⟩ := stage_add hE H I S J
  rw [iter_iff (S.omc) (S.nor), iter_iff hE H]
  exact ⟨fun ⟨k⟩ => ⟨i.symm.trans k⟩, fun ⟨k⟩ => ⟨i.trans k⟩⟩

end Add
section Theta
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT I] (S : Stg hE H I)

include hE H in
/-- Isomorphic orders have the same iterates. -/
theorem iterOf_iso {I J : Type u} [LinearOrder I] [LinearOrder J] [WellFoundedLT I] [WellFoundedLT J] (r : I ≃o J) (N : Str.{u+1}) :
    IterOf (S₀ := levS A V) (Ale.kp V c) I N ↔ IterOf (S₀ := levS A V) (Ale.kp V c) J N := by
  obtain ⟨i, -⟩ := iso_of_surj hE H r.strictMono r.surjective
  rw [iter_iff hE H, iter_iff hE H]
  exact ⟨fun ⟨k⟩ => ⟨i.symm.trans k⟩, fun ⟨k⟩ => ⟨i.trans k⟩⟩

/-- **A stage has the same iterates of length θ.** -/
theorem stage_theta {θ : Cardinal.{u}} (h : ℵ₀ < θ) (hI : #I < θ) (N : Str.{u+1}) :
    IterOf (S₀ := levS S.B S.V) (Ale.kp S.V S.b) (Stage θ) N ↔ IterOf (S₀ := levS A V) (Ale.kp V c) (Stage θ) N := by
  have : WellFoundedLT (I ⊕ₗ Stage θ) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  obtain ⟨r⟩ := theta_absorb h I hI
  exact (iterOf_add hE H I S (Stage θ) N).trans (iterOf_iso hE H r N)

/-- **The iterate of a stage along θ.** The bound is on δ and I, not on δ'. -/
theorem stage_ultrapower {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hI : #I < θ) {N : Str.{u+1}}
    (hN : IterOf (S₀ := levS S.B S.V) (Ale.kp S.V S.b) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ E : Ordinal.{u}, Order.IsSuccLimit E ∧ typeLT A ≤ E ∧ θ.ord < E ∧ NormalAt (clubZ θ) θ.ord E ∧ Nonempty (Iso N (levZ (clubZ θ) E)) ∧
      (typeLT A = place c + ω → E = θ.ord + ω) :=
  ultrapower_theta hE H r h hA ((stage_theta hE H I S h hI N).mp hN) wf

end Theta

/-- **Comparison of stages.** The stage of the first structure at I and the stage of the second one at I', with |δ|, |δ'|, |I|, |I'| < θ; N and N' are well-founded
iterated ultrapowers of length θ of the two stages. Then one of them is isomorphic to an initial part of the other one. -/
theorem stage_compare {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A))
    (H : NormalAt V (place c) (typeLT A)) {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B))
    (H' : NormalAt V' (place c') (typeLT B)) (I I' : Type u) [LinearOrder I] [WellFoundedLT I] [LinearOrder I'] [WellFoundedLT I']
    (S : Stg hE H I) (S' : Stg hE' H' I') {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ)
    (hI : #I < θ) (hI' : #I' < θ) {N N' : Str.{u+1}} (hN : IterOf (S₀ := levS S.B S.V) (Ale.kp S.V S.b) (Stage θ) N)
    (hN' : IterOf (S₀ := levS S'.B S'.V) (Ale.kp S'.V S'.b) (Stage θ) N') (wf : WellFounded N.E) (wf' : WellFounded N'.E) :
    (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j :=
  compare_theta hE H r h hE' H' hA hB ((stage_theta hE H I S h hI N).mp hN) ((stage_theta hE' H' I' S' h hI' N').mp hN') wf wf'


end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
