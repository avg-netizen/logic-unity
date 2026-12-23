import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageNormal

/-!
# Iterating a stage further

(L_δ[V], ∈, V) has the iterates M_I. Let M_I be well-founded, so M_I ≅ N = (L_δ'[V'], ∈, V') by `stage`. `tail_isIter`: the structures M_{I + J_a}, for the initial
parts J_a = {i : i < a} of J, form an iterated ultrapower of N in the sense of `IsIter`.

`stage_add`: **for a well-order J the iterate of N along J is isomorphic to the iterate of (L_δ[V], ∈, V) along I + J**; the isomorphism takes the image of an element
of N to the image of the corresponding element of M_I, and the point κ_j of N to the point κ_j of M_{I+J}. `iterOf_add`: the same with the abstract
notion of an iterated ultrapower: N' is an iterated ultrapower of N of length J iff it is one of (L_δ[V], ∈, V) of length I + J.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### Sums of orders -/

section Sum
variable (I : Type u) {J K L : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- The first summand. -/
def il (J : Type u) (i : I) : I ⊕ₗ J := toLex (.inl i)
variable {I} in
/-- The second summand. -/
def ir (j : J) : I ⊕ₗ J := toLex (.inr j)
/-- A map of the second summand. -/
def sm (τ : J → K) (x : I ⊕ₗ J) : I ⊕ₗ K := toLex ((ofLex x).map id τ)

variable (J) in
theorem il_mono : StrictMono (il I J) := fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h
theorem ir_mono : StrictMono (ir (I := I) (J := J)) := fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h
theorem sm_mono {τ : J → K} (h : StrictMono τ) : StrictMono (sm I τ) := by
  intro x y l
  rcases hx : ofLex x with i | j <;> rcases hy : ofLex y with i' | j'
  all_goals
    obtain rfl := (congrArg toLex hx : x = toLex _)
    obtain rfl := (congrArg toLex hy : y = toLex _)
  · exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp l)
  · exact Sum.Lex.inl_lt_inr _ _
  · exact absurd l Sum.Lex.not_inr_lt_inl
  · exact Sum.Lex.inr_lt_inr_iff.mpr (h (Sum.Lex.inr_lt_inr_iff.mp l))
theorem sum_cases (x : I ⊕ₗ J) : (∃ i, il I J i = x) ∨ ∃ j, ir j = x := by
  rcases hx : ofLex x with i | j
  · exact .inl ⟨i, (congrArg toLex hx).symm⟩
  · exact .inr ⟨j, (congrArg toLex hx).symm⟩
theorem sm_comp (τ : J → K) (τ' : K → L) : sm I τ' ∘ sm I τ = sm I (τ' ∘ τ) := by
  funext x; rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl
end Sum

section Maps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J K : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- The map depends on the function only. -/
theorem map_congr {σ τ : I → J} (hσ : StrictMono σ) (hτ : StrictMono τ) (e : σ = τ) (x : SIter hE H I) : SIter.map hE H hσ x = SIter.map hE H hτ x := by
  subst e; rfl

theorem map_comp' {σ : I → J} {τ : J → K} {ρ : I → K} (hσ : StrictMono σ) (hτ : StrictMono τ) (hρ : StrictMono ρ) (e : τ ∘ σ = ρ) (x : SIter hE H I) :
    SIter.map hE H hτ (SIter.map hE H hσ x) = SIter.map hE H hρ x := (map_comp hE H hσ hτ x).trans (map_congr hE H _ _ e x)
end Maps

/-! ### The tail of an iteration -/

section Tail
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT (OI hE H I)]
variable (W : Type u) [LinearOrder W]

/-- **The structures M_{I + W_a}.** -/
noncomputable def tailD : IterData (levS (OI hE H I) (VI hE H I)) W where
  S a := siterS hE H (I ⊕ₗ Iio a)
  map h := SIter.map hE H (sm_mono I (incl_mono h))
  j₀ a x := SIter.map hE H (il_mono I (Iio a)) ((col hE H I).e.symm x)
  pt {a b} h := SIter.pt hE H (ir (⟨a, h.lt⟩ : Iio b))

theorem col_symm_kap : (col hE H I).e.symm (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) = SIter.kap hE H I := by
  rw [← col_kap]; exact (col hE H I).e.symm_apply_apply _

theorem tail_isIter : IsIter (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) (tailD hE H I W) where
  map_refl a x := (map_congr hE H (sm_mono I (incl_mono le_rfl)) strictMono_id (funext fun x => by rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl) x).trans (map_id hE H x)
  map_trans h k x := map_comp' hE H (sm_mono I (incl_mono h)) (sm_mono I (incl_mono k)) (sm_mono I (incl_mono (h.trans k))) (sm_comp I _ _) x
  map_j₀ {a b} h x := map_comp' hE H (il_mono I (Iio a)) (sm_mono I (incl_mono h)) (il_mono I (Iio b)) rfl _
  zero a h := by
    have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
    obtain ⟨i, hi⟩ := iso_of_surj hE H (il_mono I (Iio a)) fun x => by
      rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨i, rfl⟩
      · exact this.elim j
    have e : (tailD hE H I W).j₀ a = ((col hE H I).symm.trans i).e := funext fun x => (hi _).symm
    rw [e]
    exact ⟨((col hE H I).symm.trans i).e.bijective, ((col hE H I).symm.trans i).mem, ((col hE H I).symm.trans i).big⟩
  succ {a b} h := by
    obtain ⟨ev, k, -⟩ := siter_succ hE H (I := I ⊕ₗ Iio a) (J := I ⊕ₗ Iio b) (sm_mono I (incl_mono h.le)) (l := ir ⟨a, h.lt⟩)
      (fun x => by
        rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Sum.Lex.inl_lt_inr _ _
        · exact Sum.Lex.inr_lt_inr_iff.mpr j.2) fun x => by
        rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact .inr ⟨il I _ i, rfl⟩
        · rcases (not_lt.mp fun k => h.2 k j.2 : j.1 ≤ a).eq_or_lt with e | l
          · exact .inl (congrArg ir (Subtype.ext e))
          · exact .inr ⟨ir ⟨j.1, l⟩, rfl⟩
    have e : (tailD hE H I W).j₀ a (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) = SIter.kap hE H (I ⊕ₗ Iio a) := by
      change SIter.map hE H (il_mono I (Iio a)) ((col hE H I).e.symm _) = _
      rw [col_symm_kap]; rfl
    rw [e]
    exact ⟨ev, k⟩
  lim_onto b mn sc z := by
    obtain ⟨a₀, h₀⟩ := not_isMin_iff.mp mn
    obtain ⟨F, rfl⟩ := exists_cl hE H z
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
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT (OI hE H I)]
variable (J : Type u) [LinearOrder J]

/-- J is the part of J ∪ {⊤} below ⊤. -/
def tp (j : J) : Iio (⊤ : WithTop J) := ⟨(j : WithTop J), WithTop.coe_lt_top j⟩
theorem tp_mono : StrictMono (tp J) := fun _ _ k => WithTop.coe_lt_coe.mpr k
theorem tp_onto : Function.Surjective (tp J) := fun j => by
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
  exact ⟨i, Subtype.ext hi⟩

/-- **Addition.** J is a well-order. The iterate along J of the stage (L_δ'[V'], ∈, V') ≅ M_I is the iterate of (L_δ[V], ∈, V) along I + J. -/
theorem stage_add [WellFoundedLT J] : ∃ i : Iso (siterS (ampI hE H I) (norI hE H I) J) (siterS hE H (I ⊕ₗ J)),
    (∀ x, i.e (SIter.cst (ampI hE H I) (norI hE H I) J ((col hE H I).e x)) = SIter.map hE H (il_mono I J) x) ∧
      ∀ j, i.e (SIter.pt (ampI hE H I) (norI hE H I) j) = SIter.pt hE H (ir j) := by
  let hE' := ampI hE H I
  let H' := norI hE H I
  obtain ⟨e, e1, e2, e3⟩ := iter_unique (siter_isIter hE' H' (WithTop J)) (tail_isIter hE H I (WithTop J))
  obtain ⟨p, hp⟩ := iso_of_surj hE' H' (tp_mono J) (tp_onto J)
  obtain ⟨q, hq⟩ := iso_of_surj hE H (sm_mono I (tp_mono J)) fun x => by
    rcases sum_cases I x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨il I _ i, rfl⟩
    · obtain ⟨k, rfl⟩ := tp_onto J j; exact ⟨ir k, rfl⟩
  have key (x y) (h : (e ⊤).e (SIter.map hE' H' (tp_mono J) x) = SIter.map hE H (sm_mono I (tp_mono J)) y) : ((p.trans (e ⊤)).trans q.symm).e x = y := by
    refine q.e.injective ?_
    change q.e (q.e.symm ((e ⊤).e (p.e x))) = q.e y
    rw [q.e.apply_symm_apply, hp, hq]; exact h
  refine ⟨(p.trans (e ⊤)).trans q.symm, fun x => key _ _ ?_, fun j => key _ _ ?_⟩
  · refine (e2 ⊤ ((col hE H I).e x)).trans ?_
    change SIter.map hE H (il_mono I (Iio (⊤ : WithTop J))) ((col hE H I).e.symm ((col hE H I).e x)) = _
    rw [(col hE H I).e.symm_apply_apply]
    exact (map_comp' hE H (il_mono I J) (sm_mono I (tp_mono J)) ((sm_mono I (tp_mono J)).comp (il_mono I J)) rfl x).symm
  · -- the point j comes from the stage after j
    obtain ⟨b, hb⟩ : ∃ b : WithTop J, (j : WithTop J) ⋖ b := by
      have ne : ({b : WithTop J | (j : WithTop J) < b}).Nonempty := ⟨⊤, WithTop.coe_lt_top j⟩
      obtain ⟨b, h1, h2⟩ := (wellFounded_lt (α := WithTop J)).has_min _ ne
      exact ⟨b, h1, fun x k1 k2 => h2 x k1 k2⟩
    have k := e1 b ⊤ le_top (SIter.pt hE' H' (⟨(j : WithTop J), hb.lt⟩ : Iio b))
    have k3 := e3 _ _ hb
    change (e b).e (SIter.pt hE' H' _) = SIter.pt hE H _ at k3
    refine k.trans ?_
    exact congrArg (SIter.map hE H (sm_mono I (incl_mono le_top))) k3

/-- **The same with the abstract notion.** -/
theorem iterOf_add [WellFoundedLT I] [WellFoundedLT J] (N : Str.{u+1}) :
    IterOf (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) J N ↔ IterOf (kapL c V hE) (I ⊕ₗ J) N := by
  have : WellFoundedLT (I ⊕ₗ J) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  obtain ⟨i, -⟩ := stage_add hE H I J
  rw [iterOf_iff (ampI hE H I) (norI hE H I), iterOf_iff hE H]
  exact ⟨fun ⟨k⟩ => ⟨i.symm.trans k⟩, fun ⟨k⟩ => ⟨i.trans k⟩⟩

end Add
end Stg
end LogicUnity.CrossRepo.MainCoitPart
