import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisCtb

/-!
# The limit of the levels at ξ, for almost all ξ < κ

U is a normal measure on all subsets of Ω, a well-order of type κ. For each x ∈ Ω there is a level L_{d x}[W x], and for almost all x a map s x from Ω to it such that the points below x already give all elements. Then the points of Ω are names: `Tru` φ α says that φ is true at
s x ∘ α for almost all x. `los`: **this is the truth in one transitive set `Lim` with a family `LimW`**. Each element of a level at ξ, chosen for almost all ξ, has a constant name, because a function with values below x is constant almost everywhere (`press'`). So no ultrapower of the universe is needed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

section Press
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **A choice below x is constant almost everywhere.** -/
theorem press' {Q : Ω → Ω → Prop} (h : ∀ᶠ x in (U.U : Filter Ω), ∃ a < x, Q x a) : ∃ a, ∀ᶠ x in (U.U : Filter Ω), Q x a := by
  by_contra no
  push Not at no
  have D := U.diag (fun a => {x | ¬ Q x a}) no
  obtain ⟨x, ⟨a, l, k⟩, h2⟩ := U.U.nonempty_of_mem (Filter.inter_mem h D)
  exact h2 a l k

theorem diag' {Q : Ω → Ω → Prop} (h : ∀ a, ∀ᶠ x in (U.U : Filter Ω), Q x a) : ∀ᶠ x in (U.U : Filter Ω), ∀ a < x, Q x a := U.diag (fun a => {x | Q x a}) h

/-- The same for finite tuples. -/
theorem diagN : ∀ {n : ℕ} {Q : Ω → (Fin n → Ω) → Prop}, (∀ a, ∀ᶠ x in (U.U : Filter Ω), Q x a) → ∀ᶠ x in (U.U : Filter Ω), ∀ a : Fin n → Ω, (∀ i, a i < x) → Q x a
  | 0, _, h => by filter_upwards [h Fin.elim0] with _ hx a _; rwa [Subsingleton.elim a Fin.elim0]
  | n+1, Q, h => by
    have h1 (b : Ω) := diagN (n := n) (Q := fun x a => Q x (Fin.snoc a b : Fin (n+1) → Ω)) fun a => h _
    filter_upwards [diag' U h1] with x hx a ha
    have := hx (a (Fin.last n)) (ha _) (Fin.init a) fun i => ha _
    rwa [Fin.snoc_init_self] at this

theorem evn {Q : ℕ → Ω → Prop} (h : ∀ n, ∀ᶠ x in (U.U : Filter Ω), Q n x) : ∀ᶠ x in (U.U : Filter Ω), ∀ n, Q n x :=
  Filter.mem_of_superset (U.countable (fun n => {x | Q n x}) h) fun x hx n => mem_iInter.mp hx n

end Press

section Lim
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {W : Ω → Set ZFSet.{u}} {d : Ω → Ordinal.{u}} (s : ∀ x, Ω → Lev (W x) (d x))

/-- Membership of the names. -/
def E (a b : Ω) : Prop := ∀ᶠ x in (U.U : Filter Ω), (s x a).1 ∈ (s x b).1

theorem e_wf : WellFounded (E U s) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (evn U hf)
  obtain ⟨z, ⟨n, rfl⟩, k⟩ := ZFSet.mem_wf.has_min (range fun n => (s x (f n)).1) ⟨_, 0, rfl⟩
  exact k _ ⟨n+1, rfl⟩ (hx n)

/-- **The set with the name b.** -/
noncomputable def rep : Ω → ZFSet.{u} := (e_wf U s).fix fun b r => ZFSet.range fun a : {a // E U s a b} => r a.1 a.2

theorem rep_eq (b : Ω) : rep U s b = ZFSet.range fun a : {a // E U s a b} => rep U s a.1 := (e_wf U s).fix_eq _ b

theorem mem_rep {z : ZFSet.{u}} {b : Ω} : z ∈ rep U s b ↔ ∃ a, E U s a b ∧ rep U s a = z := by
  rw [rep_eq, ZFSet.mem_range]
  exact ⟨fun ⟨a, e⟩ => ⟨a.1, a.2, e⟩, fun ⟨a, h, e⟩ => ⟨⟨a, h⟩, e⟩⟩

/-- The points below x give all elements. -/
def Onto : Prop := ∀ᶠ x in (U.U : Filter Ω), ∀ z : Lev (W x) (d x), ∃ a < x, s x a = z

variable {s} (on : Onto U s)
include on

/-- **A choice of elements has a constant name.** -/
theorem name {Q : ∀ x, Lev (W x) (d x) → Prop} (h : ∀ᶠ x in (U.U : Filter Ω), ∃ z, Q x z) : ∃ a, ∀ᶠ x in (U.U : Filter Ω), Q x (s x a) := by
  refine press' U ?_
  filter_upwards [on, h] with x h1 ⟨z, hz⟩
  obtain ⟨a, l, rfl⟩ := h1 z
  exact ⟨a, l, hz⟩

/-- **Equal sets have equal names**, almost everywhere. -/
theorem rep_inj : ∀ {a b : Ω}, rep U s a = rep U s b ↔ ∀ᶠ x in (U.U : Filter Ω), s x a = s x b := by
  have mp : ∀ a b : Ω, rep U s a = rep U s b → ∀ᶠ x in (U.U : Filter Ω), s x a = s x b := by
    intro a
    induction a using (e_wf U s).induction with
    | _ a ih =>
    intro b e
    by_contra no
    have no := Ultrafilter.eventually_not.mpr no
    have : ∀ᶠ x in (U.U : Filter Ω), ∃ z : Lev (W x) (d x), ¬ (z.1 ∈ (s x a).1 ↔ z.1 ∈ (s x b).1) := by
      filter_upwards [no] with x hx
      by_contra k
      push Not at k
      refine hx (Subtype.ext (ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩))
      · exact (k ⟨z, lev_transitive (V := W x) _ _ (s x a).2 _ hz⟩).mp hz
      · exact (k ⟨z, lev_transitive (V := W x) _ _ (s x b).2 _ hz⟩).mpr hz
    obtain ⟨c, hc⟩ := name U on this
    by_cases h : E U s c a
    · have : rep U s c ∈ rep U s b := e ▸ (mem_rep U s).mpr ⟨c, h, rfl⟩
      obtain ⟨c', h', e'⟩ := (mem_rep U s).mp this
      obtain ⟨x, h1, h2, h3, h4⟩ := (hc.and (h.and (h'.and (ih c h c' e'.symm)))).exists
      exact h1 ⟨fun _ => h4 ▸ h3, fun _ => h2⟩
    · have h := Ultrafilter.eventually_not.mpr h
      have hb : E U s c b := by filter_upwards [hc, h] with x h1 h2; tauto
      have : rep U s c ∈ rep U s a := e ▸ (mem_rep U s).mpr ⟨c, hb, rfl⟩
      obtain ⟨c', h', e'⟩ := (mem_rep U s).mp this
      obtain ⟨x, h1, h2, h3⟩ := ((ih c' h' c e').and (h'.and h)).exists
      exact h3 (h1 ▸ h2)
  refine fun {a b} => ⟨mp a b, fun h => ZFSet.ext fun z => ?_⟩
  rw [mem_rep, mem_rep]
  refine exists_congr fun c => and_congr_left fun _ => ⟨fun k => ?_, fun k => ?_⟩
  · unfold E; filter_upwards [h, k] with x h1 h2; exact h1 ▸ h2
  · unfold E; filter_upwards [h, k] with x h1 h2; exact h1 ▸ h2

theorem rep_mem {a b : Ω} : rep U s a ∈ rep U s b ↔ E U s a b := by
  refine ⟨fun h => ?_, fun h => (mem_rep U s).mpr ⟨a, h, rfl⟩⟩
  obtain ⟨c, h1, h2⟩ := (mem_rep U s).mp h
  unfold E; filter_upwards [h1, (rep_inj U on).mp h2] with x k1 k2; exact k2 ▸ k1

omit on in
variable (s) in
/-- The family of the limit. -/
def LimW : Set ZFSet.{u} := {z | ∃ a, rep U s a = z ∧ ∀ᶠ x in (U.U : Filter Ω), (s x a).1 ∈ W x}

theorem rep_big {a : Ω} : rep U s a ∈ LimW U s ↔ ∀ᶠ x in (U.U : Filter Ω), (s x a).1 ∈ W x := by
  refine ⟨fun ⟨b, e, h⟩ => ?_, fun h => ⟨a, rfl, h⟩⟩
  filter_upwards [(rep_inj U on).mp e, h] with x k1 k2; exact k1 ▸ k2

/-- The name a as an element of the limit. -/
noncomputable def el (s : ∀ x, Ω → Lev (W x) (d x)) (a : Ω) : range (rep U s) := ⟨rep U s a, a, rfl⟩

/-- **Truth in the limit is truth almost everywhere.** -/
theorem los : ∀ (n : ℕ) (φ : F n) (a : Fin n → Ω), In' (LimW U s) (range (rep U s)) φ (fun i => el U s (a i)) ↔ ∀ᶠ x in (U.U : Filter Ω), In' (W x) (Lev (W x) (d x)) φ fun i => s x (a i) := by
  refine Rel.formula_ind (fun n a => ?_) (fun n i j a => ?_) (fun n i j a => ?_) (fun n i a => ?_) (fun n φ ψ h k a => ?_) fun n φ h a => ?_
  · change False ↔ ∀ᶠ x in (U.U : Filter Ω), False
    exact ⟨False.elim, fun h => h.exists.choose_spec⟩
  · exact Subtype.ext_iff.trans (rep_inj U on)
  · exact rep_mem U on
  · exact rep_big U on
  · refine (imp_congr (h a) (k a)).trans ?_
    exact Ultrafilter.eventually_imp.symm
  · refine (tr_all _ _ _ _).trans ?_
    have e (b : Ω) : (Fin.snoc (fun i => el U s (a i)) (el U s b) : Fin (n+1) → range (rep U s)) = fun i => el U s ((Fin.snoc a b : Fin (n+1) → Ω) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have e' (b x : Ω) : (Fin.snoc (fun i => s x (a i)) (s x b) : Fin (n+1) → Lev (W x) (d x)) = fun i => s x ((Fin.snoc a b : Fin (n+1) → Ω) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro k
      by_contra no
      have no := Ultrafilter.eventually_not.mpr no
      obtain ⟨b, hb⟩ := name U on (Q := fun x z => ¬ In' (W x) (Lev (W x) (d x)) φ (Fin.snoc (fun i => s x (a i)) z : Fin (n+1) → Lev (W x) (d x))) (by
        filter_upwards [no] with x hx
        by_contra k; push Not at k
        exact hx ((tr_all _ _ _ _).mpr k))
      have := (h (Fin.snoc a b)).mp (by rw [← e]; exact k _)
      obtain ⟨x, h1, h2⟩ := (hb.and this).exists
      exact h1 (by rw [e']; exact h2)
    · rintro k ⟨_, b, rfl⟩
      have := (h (Fin.snoc a b)).mpr (by
        filter_upwards [k] with x hx
        rw [← e']; exact (tr_all _ _ _ _).mp hx _)
      rw [← e] at this; exact this

end Lim

end Mix
end LogicUnity.CrossRepo.MainCoitPart
