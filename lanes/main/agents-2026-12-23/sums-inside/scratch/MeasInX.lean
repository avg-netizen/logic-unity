import MeasInCol
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColRec

/-!
# A set from L_δ[V] together with addition and the points

X is a set of indecomposable ordinals below κ, X ∈ L_δ[V]. The world `xSW X I`: the image of κ in M_I with order, addition, and the colours "x is in the image of X" and
"x is a point". `Fit X`: the elements of X are limits of indecomposable ordinals, and the point of M_1 is in the image of X (so κ is in the image of X
under the map of the measure).

* `x_grid`: the coloured order of the indecomposable elements has the names (j, a, b): the j-th point, then a times the next element of X, then b times the next
  indecomposable element.
* `x_occ`, `x_least`, `x_compare`, `x_tests`, `x_agree`: occurrence for all I, with one program; least copies and comparison exactly for good I; **the program for comparison
  does not depend on X**, nor on I, κ, V. So all fitting sets give the same names in the same order.
* `der_fit`: if κ is in the image of X, then the set of the limits of X in X fits. `pw_fit`, `mem_pwS`: so the sets X_k = {ω^α < κ : α a nonzero multiple of ω^k}, k ≥ 1, are in L_δ[V]
  and fit.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench
open LogicUnity.CrossRepo.MainMeasIn (Sums ido_iff ido_pow sums SW tS tS_comp sums_occ sums_least sums_compare sums_tests least_good WP)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- x is in the image of X. -/
def Xi (X : Lev V (typeLT A)) {I : Type u} [LinearOrder I] (x : KI hE H I) : Prop := SIter.mem hE H I x.1 (SIter.cst hE H I X)

/-- X consists of indecomposable ordinals below κ, and κ is in its image. -/
structure Pre (X : Lev V (typeLT A)) : Prop where
  ind : ∀ z ∈ X.1, ∃ b < place c, z = b.toZFSet ∧ Ido b
  pts : Xi hE H X (kpt hE H PUnit.unit.{u+1})

/-- The elements of X are also limits of indecomposable ordinals. -/
structure Fit (X : Lev V (typeLT A)) : Prop extends Pre hE H X where
  lim : ∀ b < place c, b.toZFSet ∈ X.1 → ∀ a < b, ∃ e < b, a < e ∧ Ido e

section Sets
variable {X : Lev V (typeLT A)} {I J : Type u} [LinearOrder I] [LinearOrder J]

theorem kmap_xi {σ : I → J} (hσ : StrictMono σ) (x : KI hE H I) : Xi hE H X (kmap hE H hσ x) ↔ Xi hE H X x :=
  map_bd hE H hσ (n := 2) (Q := fun S t => S.E (t 0) (t 1)) (Bd.mem (vr 0) (vr 1)) ![x.1, SIter.cst hE H I X]

theorem xi_pt (P : Pre hE H X) (i : I) : Xi hE H X (kpt hE H i) := by
  let σ : PUnit.{u+1} → I := fun _ => i
  have hσ : StrictMono σ := fun a b l => absurd l (lt_irrefl _)
  exact (kmap_xi hE H hσ (kpt hE H PUnit.unit.{u+1})).mpr P.pts

theorem xi_ind (P : Pre hE H X) (x : KI hE H I) (h : Xi hE H X x) : (kiS hE H I).Ind x := by
  have b : Bd.{u+1} 4 fun S t => S.E (t 3) (t 1) → S.In (t 0) (t 3) := (Bd.mem (vr 3) (vr 1)).imp (bd_in (vr 0) (vr 3))
  refine (ki_ind hE H x).mpr (law2 hE H (n := 1) b (addS hE H) X (fun a ha h => ?_) ![x] h)
  obtain ⟨b, hb, e, d⟩ := P.ind _ h
  have e : a 0 = b := Ordinal.toZFSet_injective e
  exact ((addS_spec hE H).ind (V := V) (ha 0).le).mpr (by rw [e]; exact d)

/-- X is unbounded in κ. -/
theorem x_unb (P : Pre hE H X) : ∀ a < place c, ∃ b < place c, a < b ∧ b.toZFSet ∈ X.1 := by
  intro a ha
  have h2 : SIter.mem hE H _ (Cs hE H _ ha) (SIter.pt hE H PUnit.unit.{u+1}) := (pt_elem hE H _).mpr ⟨a, ha, rfl⟩
  have b : Bd.{u+1} 3 fun S t => S.E (t 1) (t 2) ∧ S.E (t 2) (t 0) := (Bd.mem (vr 1) (vr 2)).and (Bd.mem (vr 2) (vr 0))
  let K (Y : Lev V (typeLT A)) : SName c V PUnit.{u+1} := ⟨fun _ => Y.1, 0, fun _ => Y.1, Fin.elim0, sfun_const₀ hE Y.2, rfl⟩
  have h3 := (los_bd hE H b (I := PUnit.{u+1}) ![K X, K ⟨_, below_lev ha⟩, ⟨fun s => (place (s PUnit.unit).1).toZFSet, 1, _, fun _ => PUnit.unit,
      sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩]).mp ⟨h2, P.pts⟩
  obtain ⟨s, h4, h5⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne h3
  exact ⟨_, place_lt.mpr (s PUnit.unit).2, Ordinal.toZFSet_mem_toZFSet_iff.mp h4, h5⟩

theorem ex_xx (P : Pre hE H X) (x : KI hE H I) : ∃ y : KI hE H I, x < y ∧ Xi hE H X y ∧ ∀ z : KI hE H I, x < z → Xi hE H X z → y ≤ z := by
  have b : Bd.{u+1} 3 fun S t => ∃ y, S.E y (t 1) ∧ ((S.E (t 2) y ∧ S.E y (t 0)) ∧ ∀ z, S.E z y → S.E (t 2) z → ¬ S.E z (t 0)) :=
    Bd.ex (Q := fun S t y => (S.E (t 2) y ∧ S.E y (t 0)) ∧ ∀ z, S.E z y → S.E (t 2) z → ¬ S.E z (t 0)) (vr 1)
      (((Bd.mem (vr 2) (vr 3)).and (Bd.mem (vr 3) (vr 0))).and (Bd.all (n := 4) (Q := fun S t z => S.E (t 2) z → ¬ S.E z (t 0)) (vr 3)
        ((Bd.mem (vr 2) (vr 4)).imp (Bd.mem (vr 4) (vr 0)).not)))
  obtain ⟨y, hy, ⟨l, d⟩, k⟩ := law hE H (n := 1) b X (fun a ha => by
    obtain ⟨b, hb, l, d⟩ := x_unb hE H P (a 0) (ha 0)
    let T : Set Ordinal.{u} := {b | a 0 < b ∧ b.toZFSet ∈ X.1}
    have hT : T.Nonempty := ⟨b, l, d⟩
    have m := csInf_mem hT
    have lt := (csInf_le' (show b ∈ T from ⟨l, d⟩)).trans_lt hb
    refine ⟨(sInf T).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr lt, ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr m.1, m.2⟩, fun z hz k1 k => ?_⟩
    obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact notMem_of_lt_csInf' he ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp k1, k⟩) ![x]
  exact ⟨⟨y, hy⟩, l, d, fun z l' hz => not_lt.mp fun l2 => k z.1 l2 l' hz⟩

/-- **The next element of X.** -/
noncomputable def kxx (P : Pre hE H X) (x : KI hE H I) : KI hE H I := (ex_xx hE H P x).choose
theorem kxx_spec (P : Pre hE H X) (x : KI hE H I) : x < kxx hE H P x ∧ Xi hE H X (kxx hE H P x) ∧ ∀ z : KI hE H I, x < z → Xi hE H X z → kxx hE H P x ≤ z :=
  (ex_xx hE H P x).choose_spec

theorem kxx_pt (P : Pre hE H X) (x : KI hE H I) (i : I) (l : x < kpt hE H i) : kxx hE H P x < kpt hE H i := by
  obtain ⟨y, h1, h2, h3⟩ := pt_two hE H (I := I) (Q := fun S t => S.E (t 1) (t 3) ∧ S.E (t 3) (t 0)) ((Bd.mem (vr 1) (vr 3)).and (Bd.mem (vr 3) (vr 0))) X
    (fun a ha _ _ => by
      obtain ⟨b, hb, l, d⟩ := x_unb hE H P a ha
      exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, d⟩) i x.1 l x.1 l
  exact ((kxx_spec hE H P x).2.2 (KI.mk' hE H (x := kpt hE H i) h1) h2 h3).trans_lt h1

/-- The next indecomposable element is not in X. -/
theorem knx_xi (P : Fit hE H X) (x : KI hE H I) : ¬ Xi hE H X (knx hE H x) := by
  intro h
  have b : Bd.{u+1} 5 fun S t => S.E (t 4) (t 1) → S.E (t 3) (t 4) → ∃ e, S.E e (t 4) ∧ (S.E (t 3) e ∧ S.In (t 0) e) :=
    (Bd.mem (vr 4) (vr 1)).imp ((Bd.mem (vr 3) (vr 4)).imp (Bd.ex (Q := fun S t e => S.E (t 3) e ∧ S.In (t 0) e) (vr 4) ((Bd.mem (vr 3) (vr 5)).and (bd_in (vr 0) (vr 5)))))
  obtain ⟨k1, k2, k3⟩ := knx_spec hE H x
  obtain ⟨e, h1, h2, h3⟩ := law2 hE H (n := 2) b (addS hE H) X (fun a ha h1 h2 => by
    obtain ⟨e, he, l, d⟩ := P.lim (a 1) (ha 1) h1 (a 0) (Ordinal.toZFSet_mem_toZFSet_iff.mp h2)
    exact ⟨e.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr he, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, ((addS_spec hE H).ind (V := V) (he.trans (ha 1)).le).mpr d⟩) ![x, knx hE H x] h k1
  exact absurd (k3 (KI.mk' hE H (x := knx hE H x) h1) h2 ((ki_ind hE H _).mpr h3)) (not_le.mpr h1)
end Sets

/-! ### The calculus -/

section Level
variable (X : Lev V (typeLT A))

open Classical in
/-- **The world**: the image of κ in M_I with order, addition, X and the points. -/
noncomputable def xSW (I : Type u) [LinearOrder I] : SW.{u+1} (Bool × Bool) := { O := KI hE H I, S := kiS hE H I, col := fun x => (decide (Xi hE H X x), decide (∃ i, x = kpt hE H i)) }

variable {X} (P : Fit hE H X) (I : Type u) [LinearOrder I]

noncomputable def xsc (x : WithBot (xSW hE H X I).W.O) : (xSW hE H X I).W.O := ⟨knx hE H (x.recBotCoe (kz hE H I) Subtype.val), (knx_spec hE H _).2.1⟩
noncomputable def xnl (x : WithBot (xSW hE H X I).W.O) : (xSW hE H X I).W.O :=
  ⟨kxx hE H P.toPre (x.recBotCoe (kz hE H I) Subtype.val), xi_ind hE H P.toPre _ (kxx_spec hE H P.toPre _).2.1⟩
variable (X) in
noncomputable def xpt (i : I) : (xSW hE H X I).W.O := ⟨kpt hE H i, pt_ind hE H i⟩

/-- **Points, elements of X, other indecomposable elements.** -/
theorem x_grid : Grid (fun x : (xSW hE H X I).W.O => Xi hE H X (I := I) x.1) (fun x => ∃ i, x.1 = kpt hE H i) (xsc hE H I) (xnl hE H P I) := by
  have b (x : WithBot (xSW hE H X I).W.O) (y : (xSW hE H X I).W.O) (l : x < y) : (x.recBotCoe (kz hE H I) Subtype.val : KI hE H I) < y.1 := by
    induction x using WithBot.recBotCoe with
    | bot => exact y.2.1
    | coe x => have l' := WithBot.coe_lt_coe.mp l; exact l'
  constructor
  · intro x
    induction x using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe _
    | coe x => exact WithBot.coe_lt_coe.mpr (knx_spec hE H _).1
  · exact fun x y l => (knx_spec hE H _).2.2 y.1 (b x y l) y.2
  · exact fun x => knx_xi hE H P _
  · intro x
    induction x using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe _
    | coe x => exact WithBot.coe_lt_coe.mpr (kxx_spec hE H P.toPre _).1
  · exact fun x y l hy => (kxx_spec hE H P.toPre _).2.2 y.1 (b x y l) hy
  · exact fun x => (kxx_spec hE H P.toPre _).2.1
  · rintro ⟨y, hy⟩ ⟨i, hi⟩
    obtain rfl : y = kpt hE H i := hi
    exact xi_pt hE H P.toPre i
  · rintro x ⟨y, hy⟩ ⟨i, hi⟩ l
    obtain rfl : y = kpt hE H i := hi
    exact kxx_pt hE H P.toPre _ i (b x _ l)

theorem x_greedy (g : MainBench.Good I) : Greedy (xSW hE H X I).W.col stepT (fun s => Has I s.1) (valT (xsc hE H I) (xnl hE H P I) (xpt hE H X I)) :=
  grid_greedy (x_grid hE H P I) (fun _ _ l => kpt_mono hE H l) (fun _ => exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩) g

include P in
/-- **One program compares names**, for all fitting X, all good I, and all κ, V. -/
theorem x_tests (g : MainBench.Good I) : (sums (Bool × Bool)).Tests (tS limT) (xSW hE H X I) :=
  sums_tests _ (greedy_tests (x_greedy hE H P I g) (s := (0, 0, 0)) has_zero rfl fun a b ha hb =>
    grid_le (x_grid hE H P I) (fun _ _ l => kpt_mono hE H l) (fun _ => exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩) g a b ha hb)

theorem xT_comp : Computable (tS limT) := tS_comp limT_comp

open Classical in
include P in
theorem x_col_pt (i : I) : (xSW hE H X I).W.col (xpt hE H X I i) = (true, true) :=
  Prod.ext (decide_eq_true (xi_pt hE H P.toPre i)) (decide_eq_true ⟨i, rfl⟩)
open Classical in
theorem x_pt_col {x : (xSW hE H X I).W.O} (h : ((xSW hE H X I).W.col x).2 = true) : ∃ i, x = xpt hE H X I i := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 = kpt hE H i := of_decide_eq_true h
  exact ⟨i, Subtype.ext hi⟩

include P in
theorem x_occ_good (g : MainBench.Good I) (p : List (Bool × Bool)) : (words (Bool × Bool)).Occurs p (xSW hE H X I).W ↔ Clean p ∧ Has I (p.countP fun c => c.2) := by
  rw [greedy_occ (x_greedy hE H P I g) (s := (0, 0, 0)) has_zero rfl, (run_some p _).1]
  refine and_congr_right fun cl => ⟨fun h => ?_, fun h n s' hs => ?_⟩
  · obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp ((run_some p (0, 0, 0)).1.mpr cl)
    have := h p.length s' (by rwa [List.take_length])
    rwa [(run_some p _).2 s' hs, Nat.zero_add] at this
  · rw [(run_some _ _).2 s' hs, Nat.zero_add]
    exact h.mono ((List.take_sublist n p).countP_le)

include P in
/-- **Occurrence**, for every linear order I. -/
theorem x_occ (p : WP (Bool × Bool)) : (sums (Bool × Bool)).Occurs p (xSW hE H X I) ↔ Clean p.1 ∧ Has I (p.1.countP fun c => c.2) := by
  classical
  rw [sums_occ]
  obtain ⟨p, -⟩ := p
  change (words (Bool × Bool)).Occurs p (xSW hE H X I).W ↔ Clean p ∧ Has I (p.countP fun c => c.2)
  constructor
  · intro h
    constructor
    · rintro x hx rfl
      obtain ⟨d, -, hd⟩ := h
      obtain ⟨k, hk⟩ := List.get_of_mem hx
      have e := (hd k).trans hk
      obtain ⟨i, hi⟩ := x_pt_col hE H I (congrArg Prod.snd e)
      rw [hi, x_col_pt hE H P] at e; simp at e
    · obtain ⟨d, h1, h2⟩ := occ_sub (List.filter_sublist (p := fun c : Bool × Bool => c.2) (l := p)) h
      rw [List.countP_eq_length_filter]
      let q : List (Bool × Bool) := p.filter fun c => c.2
      have m (k : Fin q.length) : (q.get k).2 = true := (List.mem_filter.mp (List.get_mem q k)).2
      have pt (k : Fin ((words.{u+1} (Bool × Bool)).size q)) : ∃ i, d k = xpt hE H X I i := x_pt_col hE H I ((congrArg Prod.snd (h2 k)).trans (m k))
      choose f hf using pt
      refine ⟨f, fun a b l => ?_⟩
      have := h1 l
      rw [hf a, hf b] at this
      exact (kpt_mono hE H).lt_iff_lt.mp this
  · rintro ⟨cl, f, hf⟩
    let F := ULift.{u} (Fin (p.countP fun c => c.2))
    have g : MainBench.Good F := good_wo
    have h1 : Has F (p.countP fun c => c.2) := ⟨ULift.up, fun a b l => l⟩
    obtain ⟨d, h2, h3⟩ := (x_occ_good hE H P F g p).mpr ⟨cl, h1⟩
    have hs : StrictMono fun x : F => f x.down := fun a b l => hf l
    refine ⟨fun k => ⟨kmap hE H hs (d k).1, (kmap_ind hE H hs _).mpr (d k).2⟩, fun a b l => kmap_mono hE H hs (h2 l), fun i => Eq.trans ?_ (h3 i)⟩
    exact Prod.ext (decide_eq_decide.mpr (kmap_xi hE H hs _)) (decide_eq_decide.mpr (kmap_point hE H hs _))

include P in
/-- One program for occurrence, from the number of elements of I. -/
theorem x_occ_prog (p : WP (Bool × Bool)) : occT (numIx I, p.1) = true ↔ (sums (Bool × Bool)).Occurs p (xSW hE H X I) := by
  rw [x_occ hE H P, has_num, occT, Bool.and_eq_true, (run_some p.1 _).1]

include P in
/-- **Least copies: exactly the good I.** -/
theorem x_least : (sums (Bool × Bool)).Least (xSW hE H X I) ↔ MainBench.Good I := by
  classical
  rw [sums_least]
  constructor
  · intro h
    let W' : CW.{u+1} Bool := { O := (xSW hE H X I).W.O, col := fun x => ((xSW hE H X I).W.col x).2 }
    refine least_good (W := W') (pt := xpt hE H X I) (fun _ _ l => kpt_mono hE H l) (fun x => ⟨x_pt_col hE H I, ?_⟩) fun j o => ?_
    · rintro ⟨i, rfl⟩; exact congrArg Prod.snd (x_col_pt hE H P I i)
    · have len : (List.replicate (j+1) true).length = (List.replicate (j+1) (true, true)).length := by simp
      have cp (d : Fin (List.replicate (j+1) true).length → (xSW hE H X I).W.O) : (words Bool).Copy (List.replicate (j+1) true) W' d ↔
          (words (Bool × Bool)).Copy (List.replicate (j+1) (true, true)) (xSW hE H X I).W (d ∘ Fin.cast len.symm) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun a b l => h1 l, fun i => ?_⟩
          have := h2 (Fin.cast len.symm i)
          obtain ⟨k, hk⟩ := x_pt_col hE H I (this.trans (by simp))
          change (xSW hE H X I).W.col (d (Fin.cast len.symm i)) = _
          rw [hk, x_col_pt hE H P]; simp
        · rintro ⟨h1, h2⟩
          refine ⟨fun a b l => h1 (show Fin.cast len a < Fin.cast len b from l), fun i => ?_⟩
          have := h2 (Fin.cast len i)
          exact (congrArg Prod.snd this).trans (by simp)
      obtain ⟨d, hd⟩ := o
      obtain ⟨e, he, k⟩ := h _ ⟨_, (cp d).mp hd⟩
      exact ⟨e ∘ Fin.cast len, (cp _).mpr he, fun d' hd' i => k _ ((cp d').mp hd') (Fin.cast len i)⟩
  · intro g p hp
    obtain ⟨c, -, hc, -⟩ := greedy_tests (x_greedy hE H P I g) (s := (0, 0, 0)) has_zero rfl (fun a b ha hb =>
      grid_le (x_grid hE H P I) (fun _ _ l => kpt_mono hE H l) (fun _ => exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩) g a b ha hb) p p hp hp
    exact ⟨c, hc⟩

include P in
/-- **Comparison: exactly the good I.** -/
theorem x_compare : (sums (Bool × Bool)).Compare (xSW hE H X I) ↔ MainBench.Good I := by
  constructor
  · rintro ⟨t, -, h⟩
    refine (x_least hE H P I).mp fun p hp => ?_
    obtain ⟨c, -, hc, -⟩ := h p p hp hp
    exact ⟨c, hc⟩
  · exact fun g => ⟨_, xT_comp, x_tests hE H P I g⟩

include P in
/-- **Agreement**, for two fitting sets and two good orders. -/
theorem x_agree {Y : Lev V (typeLT A)} (P' : Fit hE H Y) (J : Type u) [LinearOrder J] (g : MainBench.Good I) (g' : MainBench.Good J) :
    (sums (Bool × Bool)).Agree (xSW hE H X I) (xSW hE H Y J) := agree_of_tests (x_tests hE H P I g) (x_tests hE H P' J g')
end Level

/-! ### Examples -/

section Examples

include hE c in
/-- Separation with one parameter. -/
theorem sep_lev {Q : ∀ S : Str.{u+1}, (Fin 2 → S.M) → Prop} (hQ : Bd 2 Q) (Y K : Lev V (typeLT A)) : ∃ X : Lev V (typeLT A), ∀ z, z ∈ X.1 ↔ z ∈ Y.1 ∧ Q (ZV V) ![K.1, z] := by
  obtain ⟨g, hg, eg⟩ := sfun_sep (c := c) (n := 0) (k := 1) hE (F := fun _ _ => K.1) (fun _ => sfun_const₀ hE K.2) (sfun_const₀ hE Y.2) hQ
  refine ⟨⟨g Fin.elim0, hg.into _⟩, fun z => (eg _ z).trans (and_congr_right fun _ => iff_of_eq (congrArg (Q (ZV V)) (funext fun i => ?_)))⟩
  fin_cases i <;> rfl

/-- z is a limit of elements of X. -/
def Str.Lx (S : Str.{v}) (X z : S.M) : Prop := ∀ a, S.E a z → ∃ e, S.E e z ∧ (S.E a e ∧ S.E e X)
theorem bd_lx {n : ℕ} {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) : Bd n fun S t => S.Lx (f S t) (g S t) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  have : Bd.{v} 2 fun S t => S.Lx (t 0) (t 1) := Bd.all (Q := fun S t a => ∃ e, S.E e (t 1) ∧ (S.E a e ∧ S.E e (t 0))) (vr 1)
    (Bd.ex (n := 3) (Q := fun S t e => S.E (t 2) e ∧ S.E e (t 0)) (vr 1) ((Bd.mem (vr 2) (vr 3)).and (Bd.mem (vr 3) (vr 0))))
  exact (this.rename ![i, j]).congr fun S x => by rw [hi, hj]; exact Iff.rfl

/-- **The limits of X in X.** -/
noncomputable def derS (X : Lev V (typeLT A)) : Lev V (typeLT A) := (sep_lev (c := c) hE (Q := fun S t => S.Lx (t 0) (t 1)) (bd_lx (vr 0) (vr 1)) X X).choose
theorem mem_derS (X : Lev V (typeLT A)) (z) : z ∈ (derS (c := c) hE X).1 ↔ z ∈ X.1 ∧ (ZV V).Lx X.1 z :=
  (sep_lev (c := c) hE (Q := fun S t => S.Lx (t 0) (t 1)) (bd_lx (vr 0) (vr 1)) X X).choose_spec z

/-- **If κ is in the image of X, the limits of X in X fit.** -/
theorem der_fit {X : Lev V (typeLT A)} (P : Pre hE H X) : Fit hE H (derS (c := c) hE X) := by
  refine ⟨⟨fun z hz => P.ind z ((mem_derS hE X z).mp hz).1, ?_⟩, fun b hb hz a ha => ?_⟩
  · have b : Bd.{u+1} 4 fun S t => S.E (t 3) (t 1) → S.Lx (t 1) (t 3) → S.E (t 3) (t 0) := (Bd.mem (vr 3) (vr 1)).imp ((bd_lx (vr 1) (vr 3)).imp (.mem (vr 3) (vr 0)))
    refine law2 hE H (n := 1) b (derS (c := c) hE X) X (fun a ha h1 h2 => (mem_derS hE X _).mpr ⟨h1, h2⟩) ![kpt hE H PUnit.unit.{u+1}] P.pts fun x hx => ?_
    let x' : KI hE H PUnit.{u+1} := KI.mk' hE H (x := kpt hE H PUnit.unit.{u+1}) hx
    exact ⟨(kxx hE H P x').1, kxx_pt hE H P x' _ hx, (kxx_spec hE H P x').1, (kxx_spec hE H P x').2.1⟩
  · obtain ⟨e, h1, h2, h3⟩ := ((mem_derS hE X _).mp hz).2 a.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show e ∈ b.toZFSet from h1)
    obtain ⟨e', -, k, d⟩ := P.ind _ h3
    exact ⟨e, he, Ordinal.toZFSet_mem_toZFSet_iff.mp h2, by rw [Ordinal.toZFSet_injective k]; exact d⟩

/-- All indecomposable ordinals below κ. -/
noncomputable def indS : Lev V (typeLT A) := (sep_lev (c := c) hE (Q := fun S t => S.In (t 0) (t 1)) (bd_in (vr 0) (vr 1)) ⟨_, lev_kap (c := c) hE⟩ (addS hE H)).choose
theorem mem_indS (z) : z ∈ (indS hE H).1 ↔ ∃ b < place c, z = b.toZFSet ∧ Ido b := by
  refine ((sep_lev (c := c) hE (Q := fun S t => S.In (t 0) (t 1)) (bd_in (vr 0) (vr 1)) ⟨_, lev_kap (c := c) hE⟩ (addS hE H)).choose_spec z).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
    exact ⟨b, hb, rfl, ((addS_spec hE H).ind (V := V) hb.le).mp h2⟩
  · rintro ⟨b, hb, rfl, d⟩
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, ((addS_spec hE H).ind (V := V) hb.le).mpr d⟩

theorem indS_pre : Pre hE H (indS hE H) := by
  refine ⟨fun z hz => (mem_indS hE H z).mp hz, ?_⟩
  have b : Bd.{u+1} 4 fun S t => S.In (t 0) (t 3) → S.E (t 3) (t 1) := (bd_in (vr 0) (vr 3)).imp (.mem (vr 3) (vr 1))
  exact law2 hE H (n := 1) b (addS hE H) (indS hE H) (fun a ha h => (mem_indS hE H _).mpr ⟨a 0, ha 0, rfl, ((addS_spec hE H).ind (V := V) (ha 0).le).mp h⟩)
    ![kpt hE H PUnit.unit.{u+1}] ((ki_ind hE H _).mp (pt_ind hE H _))

/-- X_0 is the set of all indecomposable ordinals below κ, X_{k+1} the set of the limits of X_k in X_k. -/
noncomputable def pwS : ℕ → Lev V (typeLT A)
  | 0 => indS hE H
  | k+1 => derS (c := c) hE (pwS k)

theorem pw_pre : ∀ k, Pre hE H (pwS hE H k)
  | 0 => indS_pre hE H
  | k+1 => (der_fit hE H (pw_pre k)).toPre

/-- **The sets X_k fit**, for k ≥ 1. -/
theorem pw_fit (k : ℕ) : Fit hE H (pwS hE H (k+1)) := der_fit hE H (pw_pre hE H k)

/-- **X_k consists of the ω^α < κ with α a nonzero multiple of ω^k**, for k ≥ 1. -/
theorem mem_pwS (k : ℕ) (z) : z ∈ (pwS hE H (k+1)).1 ↔ ∃ α : Ordinal.{u}, ω ^ α < place c ∧ z = (ω ^ α).toZFSet ∧ α ≠ 0 ∧ ω ^ (k+1) ∣ α := by
  have op {α β : Ordinal.{u}} : ω ^ α < ω ^ β ↔ α < β := opow_lt_opow_iff_right one_lt_omega0
  have key (k : ℕ) : ∀ z, z ∈ (pwS hE H (k+1)).1 ↔ ∃ α : Ordinal.{u}, ω ^ α < place c ∧ z = (ω ^ α).toZFSet ∧ Der (k+1) α := by
    have step (X : Lev V (typeLT A)) (D : Ordinal.{u} → Prop) (hX : ∀ z, z ∈ X.1 ↔ ∃ α : Ordinal.{u}, ω ^ α < place c ∧ z = (ω ^ α).toZFSet ∧ D α) (z) :
        z ∈ (derS (c := c) hE X).1 ↔ ∃ α : Ordinal.{u}, ω ^ α < place c ∧ z = (ω ^ α).toZFSet ∧ D α ∧ (∃ y, y < α) ∧ ∀ y < α, ∃ z < α, y < z ∧ D z := by
      rw [mem_derS, hX]
      constructor
      · rintro ⟨⟨α, hα, rfl, d⟩, h⟩
        have h (a : Ordinal.{u}) (ha : a < ω ^ α) : ∃ γ < α, a < ω ^ γ ∧ D γ := by
          obtain ⟨e, h1, h2, h3⟩ := h a.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
          obtain ⟨γ, -, rfl, dγ⟩ := (hX e).mp h3
          exact ⟨γ, op.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h1), Ordinal.toZFSet_mem_toZFSet_iff.mp h2, dγ⟩
        refine ⟨α, hα, rfl, d, ?_, fun y hy => ?_⟩
        · obtain ⟨γ, hγ, -⟩ := h 0 (opow_pos _ omega0_pos); exact ⟨γ, hγ⟩
        · obtain ⟨γ, hγ, l, dγ⟩ := h (ω ^ y) (op.mpr hy)
          exact ⟨γ, hγ, op.mp l, dγ⟩
      · rintro ⟨α, hα, rfl, d, ⟨y₀, hy₀⟩, h⟩
        refine ⟨⟨α, hα, rfl, d⟩, fun a ha => ?_⟩
        obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show a ∈ (ω ^ α).toZFSet from ha)
        have lm : Order.IsSuccLimit α := by
          refine ⟨fun m => absurd hy₀ (not_lt.mpr (m hy₀.le)), fun y k => ?_⟩
          obtain ⟨z, h1, h2, -⟩ := h y k.1
          exact k.2 h2 h1
        obtain ⟨y, hy, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lm).mp ha'
        obtain ⟨γ, h1, h2, dγ⟩ := h y hy
        exact ⟨(ω ^ γ).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (op.mpr h1), Ordinal.toZFSet_mem_toZFSet_iff.mpr (l.trans (op.mpr h2)), (hX _).mpr ⟨γ, (op.mpr h1).trans hα, rfl, dγ⟩⟩
    induction k with
    | zero =>
      intro z
      refine (step (indS hE H) (fun _ => True) (fun z => (mem_indS hE H z).trans ?_) z).trans ?_
      · constructor
        · rintro ⟨b, hb, rfl, d⟩
          obtain ⟨α, rfl⟩ := (ido_iff b).mp d
          exact ⟨α, hb, rfl, trivial⟩
        · rintro ⟨α, h, rfl, -⟩; exact ⟨_, h, rfl, ido_pow α⟩
      · refine exists_congr fun α => and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [true_and]
        exact and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ => exists_congr fun z => and_congr_right fun _ =>
          and_congr_right fun l => iff_of_true trivial ⟨y, l⟩
    | succ k ih =>
      intro z
      refine (step (pwS hE H (k+1)) (Der (k+1)) ih z).trans ?_
      refine exists_congr fun α => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      -- a limit of multiples is a multiple
      have := (der_iff (k+2) α).mp h
      exact (der_iff (k+1) α).mpr ⟨this.1, (pow_dvd_pow ω (Nat.le_succ (k+1))).trans this.2⟩
  rw [key]
  exact exists_congr fun α => and_congr_right fun _ => and_congr_right fun _ => der_iff (k+1) α
end Examples
end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.x_compare
#print axioms LogicUnity.CrossRepo.MainCoitPart.x_agree
#print axioms LogicUnity.CrossRepo.MainCoitPart.x_occ_prog
#print axioms LogicUnity.CrossRepo.MainCoitPart.mem_pwS
#print axioms LogicUnity.CrossRepo.MainCoitPart.pw_fit
