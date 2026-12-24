import LogicUnity.CrossRepo.RoadWeakBaseClnOrd
import LogicUnity.CrossRepo.RoadWeakBaseRetNam
import LogicUnity.CrossRepo.RoadWeakBaseLsnList

/-!
# WEAK BASE: on the usual numbers `ResC m` is the theorem on the finite list of types

The well-orders (D, L) of the model ℕ are the well-orders on sets of numbers. The coded types are the types `Ty m` of the level `clos`, one to one (`Tq`).

* `tyc_true`: a coded tuple has the coded type t iff the tuple of points has the type of t. `minT_true`, `leaT_true`: minimal tuples and least tuples of a type are the same.
* **`srv_true`**: a set A of codes serves for Θ along (D, L), in the sense of `ResC`, iff the set of the types of A serves for the types of Θ, in the sense of `clos_list`.
* **`resC_exact`**: a coded list serves for Θ over all well-orders on ℕ iff it serves along ω iff its types serve for the types of Θ in all worlds.
* **`resC_iff`**: `ResC m` on ℕ is the statement of `clos_list` for m (worlds in the universe 0). **`resC_nat`**: so `ResC` holds on ℕ for every m, 0 included.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cln
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Ret LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase.Res (Abv Plc Has)
open LogicUnity.CrossRepo.MainMeasOt (Nor)
open LogicUnity.CrossRepo.MainMeasStr (ClN CopN it reg1 unc1 copy_names closed_names pull)
open LogicUnity.CrossRepo.MainMeasClos (Cl)
open LogicUnity.CrossRepo.MainMeasSum (plus)
open LogicUnity.CrossRepo.MainBench (Ax ax_iff Iterate)
open LogicUnity.CrossRepo.MainBench.Cln
open Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- **The coded type t is the type q.** -/
def Tq (m t : ℕ) (q : Ty m) : Prop := t = pr (f1 t) (f2 t) ∧ AxD (𝔐 := standard) (f1 t) ∧ Dp (f1 t) q.1.1 ∧ IsSeq (𝔐 := standard) (f2 t) ∧ ln (f2 t) = m ∧ ∀ i : Fin m, en (f2 t) i.1 = (q.2 i).1

theorem tq_ex {m : ℕ} (q : Ty m) : ∃ t, Tq m t q := by
  obtain ⟨⟨P, hP⟩, s⟩ := q
  obtain ⟨E, ⟨A, d⟩, -⟩ := dp_ax ((ax_iff P).mpr hP)
  obtain ⟨σ, h1, h2, h3⟩ := num_ex (List.ofFn fun i => (s i).1)
  have a : f1 (pr E σ) = E := fst_pair (𝔐 := standard) _ _
  have b : f2 (pr E σ) = σ := snd_pair (𝔐 := standard) _ _
  refine ⟨pr E σ, by rw [a, b], by rw [a]; exact A, by rw [a]; exact d, by rw [b]; exact h1, by rw [b, h2, List.length_ofFn], fun i => ?_⟩
  rw [b, h3 i.1 (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem tq_left {m t t' : ℕ} {q : Ty m} (H : Tq m t q) (H' : Tq m t' q) : t = t' := by
  obtain ⟨e, A, d, a1, a2, a3⟩ := H; obtain ⟨e', A', d', b1, b2, b3⟩ := H'
  obtain ⟨E, -, u⟩ := dp_ax ((ax_iff _).mpr q.1.2)
  have e1 : f1 t = f1 t' := (u _ A d).trans (u _ A' d').symm
  have e2 : f2 t = f2 t' := seq_ext (𝔐 := standard) a1 b1 (a2.trans b2.symm) fun i hi => by
    have hi : i < m := a2 ▸ hi
    exact (a3 ⟨i, hi⟩).trans (b3 ⟨i, hi⟩).symm
  rw [e, e', e1, e2]

theorem tq_right {m t : ℕ} {q q' : Ty m} (H : Tq m t q) (H' : Tq m t q') : q = q' := by
  obtain ⟨⟨P, hP⟩, s⟩ := q; obtain ⟨⟨P', hP'⟩, s'⟩ := q'
  obtain ⟨-, A, d, -, -, a3⟩ := H; obtain ⟨-, -, d', -, -, b3⟩ := H'
  obtain ⟨Q, -, u⟩ := ax_dp A
  obtain rfl : P = P' := (u _ ((ax_iff _).mpr hP) d).trans (u _ ((ax_iff _).mpr hP') d').symm
  obtain rfl : s = s' := funext fun i => Fin.ext ((a3 i).symm.trans (b3 i))
  rfl

/-- The types of a set of codes. -/
def Im (m : ℕ) (A : Set ℕ) : Set (Ty m) := {q | ∃ t ∈ A, Tq m t q}

/-! ### One well-order -/

section
variable {X : Type} [LinearOrder X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L) (inj : Function.Injective c) {m : ℕ}
include C inj

/-- The coded m-tuples are the codes of the m-tuples of names. -/
theorem ptn_true (s : ℕ) : Ptn (𝔐 := standard) D L m s ↔ ∃ x : Fin m → Nor X, Tp c s x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    choose x hx using fun i : Fin m => (C.dom_iff inj _).mp (h3 i.1 i.2)
    exact ⟨x, h1, h2, hx⟩
  · rintro ⟨x, h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => (C.dom_iff inj _).mpr ⟨_, h3 ⟨i, hi⟩⟩⟩

theorem tp_inj {s : ℕ} {x x' : Fin m → Nor X} (h : Tp c s x) (h' : Tp c s x') : x = x' := funext fun i => (C.order inj (h.2.2 i) (h'.2.2 i)).2.mp rfl
theorem tp_left {s s' : ℕ} {x : Fin m → Nor X} (h : Tp c s x) (h' : Tp c s' x) : s = s' :=
  seq_ext (𝔐 := standard) h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun i hi => by
    have hi : i < m := h.2.1 ▸ hi
    exact (C.order inj (h.2.2 ⟨i, hi⟩) (h'.2.2 ⟨i, hi⟩)).2.mpr rfl

theorem abv_true {s s' : ℕ} {x x' : Fin m → Nor X} (h : Tp c s x) (h' : Tp c s' x') : Abv (𝔐 := standard) (TL L) m s s' ↔ x ≤ x' := by
  have k (i : Fin m) : LexS (𝔐 := standard) (TL L) (en s' i.1) (en s i.1) ↔ x' i < x i := lexL.symm.trans (C.order inj (h'.2.2 i) (h.2.2 i)).1
  exact ⟨fun H i => not_lt.mp fun l => H i.1 i.2 ((k i).mpr l), fun H i hi l => absurd ((k ⟨i, hi⟩).mp l) (not_lt.mpr (H ⟨i, hi⟩))⟩

/-- A closed set of names with the points of x has a code. -/
theorem tyc_of {s t : ℕ} {q : Ty m} {x : Fin m → Nor X} (h : Tp c s x) (e : Tq m t q) (H : HasTy reg1 unc1 q (it reg1 unc1 ∘ x)) : Tyc (𝔐 := standard) D L s t := by
  obtain ⟨e0, A, d, a1, a2, a3⟩ := e
  have AP := (ax_iff _).mpr q.1.2
  obtain ⟨y, hy, exy, l⟩ := H
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin q.1.1.1 → Nor X, it reg1 unc1 ∘ Y = y := ⟨_, pull y⟩
  have cY := (copy_names reg1 unc1 AP.1 Y).mp hy
  have exy : x = Y ∘ q.2 := funext fun i => (it reg1 unc1).injective (congrFun exy i)
  obtain ⟨z, hz⟩ := tp_ex c Y
  have hc := (copD_true C inj d hz).mpr cY
  have ez (i : Fin m) : en z (q.2 i).1 = en s i.1 := (C.order inj (hz.2.2 (q.2 i)) (h.2.2 i)).2.mpr (by rw [exy]; rfl)
  have zl : ln z = q.1.1.1 := hz.2.1
  have plc : Plc (𝔐 := standard) z s (f2 t) := ⟨a1, a2.trans h.2.1.symm, fun i hi => by
    have hi : i < m := h.2.1 ▸ hi
    have := a3 ⟨i, hi⟩
    refine ⟨?_, ?_⟩
    · change en (f2 t) i < ln z; rw [this, zl]; exact (q.2 ⟨i, hi⟩).2
    · change en z (en (f2 t) i) = en s i; rw [this]; exact ez ⟨i, hi⟩⟩
  refine ⟨z, ⟨⟨copD_closed C.lin A hc, fun i hi => ⟨_, plc.2.2 i hi⟩⟩, fun z' hz' has p hp => ?_⟩, e0, ⟨A, hc⟩, plc⟩
  -- another closed set with these points contains z
  obtain ⟨Y', hY'⟩ := C.tup_ex inj (n := ln z') hz'.1
  have cl := (closed_names reg1 unc1 _).mpr ((pat_true C inj hY').mp hz').2
  have sub := l _ cl (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, e⟩ := has i.1 (h.2.1.symm ▸ i.2)
    exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, congrArg _ ((C.order inj (hY'.2.2 ⟨p, hp⟩) (h.2.2 i)).2.mp e)⟩)
  have hp : p < q.1.1.1 := zl ▸ hp
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := sub ⟨⟨p, hp⟩, rfl⟩
  exact ⟨a.1, a.2, (C.order inj (hY'.2.2 a) (hz.2.2 ⟨p, hp⟩)).2.mpr ((it reg1 unc1).injective e)⟩

variable [WellFoundedLT X]

/-- **The coded type of a coded tuple is the type of the tuple.** -/
theorem tyc_true {s t : ℕ} {q : Ty m} {x : Fin m → Nor X} (h : Tp c s x) (e : Tq m t q) : Tyc (𝔐 := standard) D L s t ↔ HasTy reg1 unc1 q (it reg1 unc1 ∘ x) := by
  refine ⟨fun H => ?_, tyc_of C inj h e⟩
  obtain ⟨q', H'⟩ := hasTy_ex reg1 unc1 (it reg1 unc1 ∘ x)
  obtain ⟨t', e'⟩ := tq_ex q'
  obtain rfl : t = t' := tyc_uniq C.lin H (tyc_of C inj h e' H')
  exact tq_right e e' ▸ H'

/-- Each coded type of a coded tuple is the code of a type. -/
theorem tyc_q {s t : ℕ} {x : Fin m → Nor X} (h : Tp c s x) (H : Tyc (𝔐 := standard) D L s t) : ∃ q, Tq m t q := by
  obtain ⟨q', H'⟩ := hasTy_ex reg1 unc1 (it reg1 unc1 ∘ x)
  obtain ⟨t', e'⟩ := tq_ex q'
  exact ⟨q', tyc_uniq C.lin H (tyc_of C inj h e' H') ▸ e'⟩

theorem in_true {Θ : Set ℕ} {s : ℕ} {x : Fin m → Nor X} (h : Tp c s x) : TycIn (𝔐 := standard) D L Θ s ↔ InTy reg1 unc1 (Im m Θ) (it reg1 unc1 ∘ x) := by
  constructor
  · rintro ⟨t, ht, H⟩
    obtain ⟨q, e⟩ := tyc_q C inj h H
    exact ⟨q, ⟨t, ht, e⟩, (tyc_true C inj h e).mp H⟩
  · rintro ⟨q, ⟨t, ht, e⟩, H⟩
    exact ⟨t, ht, (tyc_true C inj h e).mpr H⟩

theorem it_le {x x' : Fin m → Nor X} : it reg1 unc1 ∘ x ≤ it reg1 unc1 ∘ x' ↔ x ≤ x' := forall_congr' fun _ => (it reg1 unc1).le_iff_le

/-- **The minimal tuples are the same.** -/
theorem minT_true {Θ : Set ℕ} {s : ℕ} {x : Fin m → Nor X} (h : Tp c s x) : MinT (𝔐 := standard) D L m Θ s ↔ Minimal (InTy reg1 unc1 (Im m Θ)) (it reg1 unc1 ∘ x) := by
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨(in_true C inj h).mp h1, fun z hz l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ Y : Fin m → Nor X, it reg1 unc1 ∘ Y = z := ⟨_, pull z⟩
    obtain ⟨s', h'⟩ := tp_ex c z
    obtain rfl := h2 s' ((ptn_true C inj s').mpr ⟨z, h'⟩) ((in_true C inj h').mpr hz) ((abv_true C inj h' h).mpr ((it_le C inj).mp l))
    rw [tp_inj C inj h h']
  · intro M
    refine ⟨⟨(ptn_true C inj s).mpr ⟨x, h⟩, (in_true C inj h).mpr M.1⟩, fun s' p' H' l => ?_⟩
    obtain ⟨z, h'⟩ := (ptn_true C inj s').mp p'
    have l := (it_le C inj).mpr ((abv_true C inj h' h).mp l)
    have : z = x := le_antisymm ((it_le C inj).mp l) ((it_le C inj).mp (M.2 ((in_true C inj h').mp H') l))
    exact tp_left C inj h' (this ▸ h)

/-- **The least tuples of a type are the same.** -/
theorem leaT_true {s t : ℕ} {q : Ty m} {x : Fin m → Nor X} (h : Tp c s x) (e : Tq m t q) : Ret.LeaT (𝔐 := standard) D L m t s ↔ LeaTy reg1 unc1 q (it reg1 unc1 ∘ x) := by
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨(tyc_true C inj h e).mp h1, fun z hz => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ Y : Fin m → Nor X, it reg1 unc1 ∘ Y = z := ⟨_, pull z⟩
    obtain ⟨s', h'⟩ := tp_ex c z
    exact (it_le C inj).mpr ((abv_true C inj h h').mp (h2 s' ((ptn_true C inj s').mpr ⟨z, h'⟩) ((tyc_true C inj h' e).mpr hz)))
  · intro H
    refine ⟨⟨(ptn_true C inj s).mpr ⟨x, h⟩, (tyc_true C inj h e).mpr H.1⟩, fun s' p' H' => ?_⟩
    obtain ⟨z, h'⟩ := (ptn_true C inj s').mp p'
    exact (abv_true C inj h h').mpr ((it_le C inj).mp (H.2 _ ((tyc_true C inj h' e).mp H')))

/-- For a set of codes. -/
theorem leaA_true {A : Set ℕ} {s : ℕ} {x : Fin m → Nor X} (h : Tp c s x) : (∃ t ∈ A, Ret.LeaT (𝔐 := standard) D L m t s) ↔ ∃ q ∈ Im m A, LeaTy reg1 unc1 q (it reg1 unc1 ∘ x) := by
  constructor
  · rintro ⟨t, ht, H⟩
    obtain ⟨q, e⟩ := tyc_q C inj h H.1.2
    exact ⟨q, ⟨t, ht, e⟩, (leaT_true C inj h e).mp H⟩
  · rintro ⟨q, ⟨t, ht, e⟩, H⟩
    exact ⟨t, ht, (leaT_true C inj h e).mpr H⟩
end

/-! ### All well-orders on ℕ -/

/-- The set A of codes serves for Θ along (D, L): the two halves of `ResC`. -/
def SrvN (D L : Set ℕ) (m : ℕ) (Θ A : Set ℕ) : Prop := (∀ ρ : ℕ, MinT (𝔐 := standard) D L m Θ ρ ↔ ∃ t ∈ A, Ret.LeaT (𝔐 := standard) D L m t ρ) ∧
  ∀ s : ℕ, Ptn (𝔐 := standard) D L m s → TycIn (𝔐 := standard) D L Θ s → ∃ t ∈ A, ∃ ρ : ℕ, Ret.LeaT (𝔐 := standard) D L m t ρ ∧ Abv (𝔐 := standard) (TL L) m ρ s

/-- **A set of codes serves in the sense of `ResC` iff its types serve in the sense of `clos_list`.** -/
theorem srv_true {X : Type} [LinearOrder X] [WellFoundedLT X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L) (inj : Function.Injective c) {m : ℕ} (Θ A : Set ℕ) :
    SrvN D L m Θ A ↔ Srv reg1 unc1 X (Im m Θ) (Im m A) := by
  constructor
  · rintro ⟨H, -⟩
    refine srv_of reg1 unc1 fun x => ?_
    obtain ⟨x, rfl⟩ : ∃ Y : Fin m → Nor X, it reg1 unc1 ∘ Y = x := ⟨_, pull x⟩
    obtain ⟨s, h⟩ := tp_ex c x
    exact (minT_true C inj h).symm.trans ((H s).trans (leaA_true C inj h))
  · rintro ⟨H, K⟩
    refine ⟨fun ρ => ?_, fun s p T => ?_⟩
    · by_cases p : Ptn (𝔐 := standard) D L m ρ
      · obtain ⟨x, h⟩ := (ptn_true C inj ρ).mp p
        exact (minT_true C inj h).trans ((H _).trans (leaA_true C inj h).symm)
      · exact iff_of_false (fun M => p M.1.1) fun ⟨_, _, M⟩ => p M.1.1
    · obtain ⟨x, h⟩ := (ptn_true C inj s).mp p
      obtain ⟨q, hq, z, hz, l⟩ := K _ ((in_true C inj h).mp T)
      obtain ⟨z, rfl⟩ : ∃ Y : Fin m → Nor X, it reg1 unc1 ∘ Y = z := ⟨_, pull z⟩
      obtain ⟨ρ, h'⟩ := tp_ex c z
      obtain ⟨t, ht, M⟩ := (leaA_true C inj h').mpr ⟨q, hq, hz⟩
      exact ⟨t, ht, ρ, M, (abv_true C inj h' h).mpr ((it_le C inj).mp l)⟩

/-- Every linear order of the model ℕ is a linear order on a set of numbers. -/
theorem cod_of {D L : Set ℕ} (l : Lin (𝔐 := standard) D L) : ∃ _ : LinearOrder {n : ℕ // n ∈ D}, Cod {n : ℕ // n ∈ D} Subtype.val D L := by
  classical
  haveI : IsStrictTotalOrder {n : ℕ // n ∈ D} fun x y => Lt L x.1 y.1 := {
    irrefl := fun x => l.irr _ x.2
    trans := fun x y z => l.tr _ _ _ x.2 y.2 z.2
    trichotomous := fun x y a b => by
      rcases l.tot _ _ x.2 y.2 with k | k | k
      exacts [absurd k a, Subtype.ext k, absurd k b] }
  let i : LinearOrder {n : ℕ // n ∈ D} := linearOrderOfSTO fun x y => Lt L x.1 y.1
  exact ⟨i, fun n => ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩, fun _ _ => Iff.rfl⟩

/-- A set of codes that serves along ω serves in all worlds: all regular uncountable θ and all well-orders. -/
theorem srv_worlds {m : ℕ} {Θ A : Set ℕ} (H : SrvN Set.univ (NLt standard) m Θ A) (w : Iterate.{0, v}) : Srv w.reg w.unc w.I (Im m Θ) (Im m A) :=
  srv_all reg1 unc1 w.reg w.unc ((srv_true cod_nat Function.injective_id Θ A).mp H)

theorem wo_nat : WO (𝔐 := standard) Set.univ (NLt standard) := (wo_true cod_nat).mpr inferInstance

/-- **What `ResC` says of a list on ℕ is what `clos_list` says.** For sets Θ, A of codes the following are equivalent: A serves for Θ along all well-orders of the model ℕ; along ω; the types of A serve for the types of Θ in all worlds. -/
theorem resC_exact {m : ℕ} (Θ A : Set ℕ) : ((∀ D L : Set ℕ, WO (𝔐 := standard) D L → SrvN D L m Θ A) ↔ SrvN Set.univ (NLt standard) m Θ A) ∧
    (SrvN Set.univ (NLt standard) m Θ A ↔ ∀ w : Iterate.{0, 0}, Srv w.reg w.unc w.I (Im m Θ) (Im m A)) := by
  have back (H : ∀ w : Iterate.{0, 0}, Srv w.reg w.unc w.I (Im m Θ) (Im m A)) (D L : Set ℕ) (w : WO (𝔐 := standard) D L) : SrvN D L m Θ A := by
    obtain ⟨i, C⟩ := cod_of w.toLin
    haveI := (wo_true C).mp w
    exact (srv_true C Subtype.val_injective Θ A).mpr (H ⟨_, reg1, unc1, {n : ℕ // n ∈ D}⟩)
  exact ⟨⟨fun H => H _ _ wo_nat, fun H => back (srv_worlds H)⟩, srv_worlds, fun H => back H _ _ wo_nat⟩

/-- The types of the entries of a coded list. -/
def Ent (T : ℕ) : Set ℕ := {t | ∃ a < ln T, en T a = t}

theorem resC_srv {m : ℕ} : ResC standard m ↔ ∀ Θ : Set ℕ, ∃ T : ℕ, Ent T ⊆ Θ ∧ ∀ D L : Set ℕ, WO (𝔐 := standard) D L → SrvN D L m Θ (Ent T) := by
  have e (T : ℕ) (P : ℕ → Prop) : (∃ t ∈ Ent T, P t) ↔ ∃ a < ln T, P (en T a) := ⟨fun ⟨_, ⟨a, ha, e⟩, h⟩ => ⟨a, ha, e ▸ h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
  refine ⟨fun H Θ => ?_, fun H Θ _ => ?_⟩
  · obtain ⟨T, h1, h2⟩ := H Θ (Set.mem_univ _)
    exact ⟨T, by rintro _ ⟨a, ha, rfl⟩; exact h1 a ha, fun D L w => ⟨fun ρ => ((h2 D L w).1 ρ).trans (e T fun t => Ret.LeaT (𝔐 := standard) D L m t ρ).symm, fun s p q => (e T fun t => ∃ ρ : ℕ, Ret.LeaT (𝔐 := standard) D L m t ρ ∧ Abv (𝔐 := standard) (TL L) m ρ s).mpr ((h2 D L w).2 s p q)⟩⟩
  · obtain ⟨T, h1, h2⟩ := H Θ
    exact ⟨T, fun a ha => h1 ⟨a, ha, rfl⟩, fun D L w => ⟨fun ρ => ((h2 D L w).1 ρ).trans (e T fun t => Ret.LeaT (𝔐 := standard) D L m t ρ), fun s p q => (e T fun t => ∃ ρ : ℕ, Ret.LeaT (𝔐 := standard) D L m t ρ ∧ Abv (𝔐 := standard) (TL L) m ρ s).mp ((h2 D L w).2 s p q)⟩⟩

/-- **`ResC m` on ℕ and `clos_list` for m are the same statement**, by the translation of the types and the lists; the proof does not use that they are true. The worlds are all regular uncountable θ and all well-orders of the universe 0, countable or not. -/
theorem resC_iff (m : ℕ) : ResC standard m ↔ ∀ Θ : Set (Ty m), ∃ T : Set (Ty m), T.Finite ∧ T ⊆ Θ ∧ ∀ w : Iterate.{0, 0}, Srv w.reg w.unc w.I Θ T := by
  rw [resC_srv]
  constructor
  · intro H Θ
    obtain ⟨T, sub, h⟩ := H {t | ∃ q ∈ Θ, Tq m t q}
    have eΘ : Im m {t | ∃ q ∈ Θ, Tq m t q} = Θ := by
      ext q; constructor
      · rintro ⟨t, ⟨q', hq', e'⟩, e⟩; exact tq_right e e' ▸ hq'
      · intro hq; obtain ⟨t, e⟩ := tq_ex q; exact ⟨t, ⟨q, hq, e⟩, e⟩
    refine ⟨Im m (Ent T), ?_, ?_, fun w => ?_⟩
    · have fE : (Ent T).Finite := ((Set.finite_Iio (ln T)).image (en T)).subset (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
      refine (fE.biUnion (t := fun t => {q | Tq m t q}) fun t _ => Set.Subsingleton.finite fun q e q' e' => tq_right e e').subset ?_
      rintro q ⟨t, ht, e⟩; exact mem_biUnion ht e
    · rintro q ⟨t, ht, e⟩; rw [← eΘ]; exact ⟨t, sub ht, e⟩
    · rw [← eΘ]; exact srv_worlds (h _ _ wo_nat) w
  · intro H Θ
    obtain ⟨T, fin, sub, h⟩ := H (Im m Θ)
    choose f hf using fun q : Ty m => tq_ex q
    obtain ⟨K, k1, k2⟩ := Lsn.fin_code (fin.image f)
    have eT : Ent K = f '' T := Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact k1 a ha) fun t ht => k2 t ht
    have eI : Im m (Ent K) = T := by
      rw [eT]; ext q; constructor
      · rintro ⟨_, ⟨q', hq', rfl⟩, e⟩; exact tq_right e (hf q') ▸ hq'
      · intro hq; exact ⟨_, ⟨q, hq, rfl⟩, hf q⟩
    refine ⟨K, ?_, (resC_exact Θ (Ent K)).1.mpr ((resC_exact Θ (Ent K)).2.mpr fun w => eI.symm ▸ h w)⟩
    rw [eT]; rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, e⟩ := sub hq
    exact tq_left (hf q) e ▸ ht

/-- **`ResC` on ℕ, from `clos_list`**, for every number m of points, 0 included. -/
theorem resC_nat (m : ℕ) : ResC standard m := (resC_iff m).mpr fun Θ => clos_list Θ

end LogicUnity.CrossRepo.WeakBase.Cln

#print axioms LogicUnity.CrossRepo.WeakBase.Cln.resC_exact
#print axioms LogicUnity.CrossRepo.WeakBase.Cln.resC_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Cln.resC_nat
