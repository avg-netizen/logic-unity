import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldOrd
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruSet
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl

/-!
# Every element of L_d[V] is definable from finitely many ordinals below d and the set of the levels

d < e, e is a limit, and Y = {L_β[V] : β < d} is an element of L_e[V]. `od_all`: for each x in L_d[V] there are a finite set a of ordinals below d and one formula Q without
other parameters such that x is the only element v of L_e[V] with Q(a, Y, v).

No closure of d is used.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (IsY S)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### More closure properties -/

section Closure
variable {n : ℕ}

theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Dir.Ud.ren {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} (h : Ud n Q) {k : ℕ} (ρ : Fin n → Fin k) : Ud k fun V X v => Q V X fun i => v (ρ i) :=
  h.sub (f := fun i _ _ v => v (ρ i)) fun i => ⟨ρ i, fun _ _ _ => rfl⟩

theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Dir.Ud.const (a : Prop) : Ud.{u} n fun _ _ _ => a := by
  by_cases h : a
  · exact (Ud.false.not).congr fun _ _ _ _ => by simp [h]
  · exact Ud.false.congr fun _ _ _ _ => by simp [h]

theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Dir.Ud.allFin : ∀ {k : ℕ} {R : Fin k → ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop}, (∀ i, Ud n (R i)) → Ud n fun V X v => ∀ i, R i V X v
  | 0, _, _ => (Ud.const True).congr fun _ _ _ _ => iff_true_intro fun i => i.elim0
  | _+1, _, h => ((Ud.allFin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ _ _ _ => Fin.forall_fin_succ'

theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Dir.Ud.exFin {k : ℕ} {R : Fin k → ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} (h : ∀ i, Ud n (R i)) : Ud n fun V X v => ∃ i, R i V X v :=
  (Ud.allFin fun i => (h i).not).not.congr fun _ _ _ _ => by simp

theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Dir.Ud.exN : ∀ {k : ℕ} {R : ∀ (_ X : Set ZFSet.{u}), (Fin (n+k) → X) → Prop}, Ud (n+k) R → Ud n fun V X v => ∃ x : Fin k → X, R V X (Fin.append v x)
  | 0, R, h => by
    refine h.congr fun V X _ v => ?_
    have e (x : Fin 0 → X) : Fin.append v x = v := by
      rw [Subsingleton.elim x Fin.elim0]; exact Fin.append_elim0 v
    exact ⟨fun ⟨x, hx⟩ => e x ▸ hx, fun hv => ⟨Fin.elim0, by rw [e]; exact hv⟩⟩
  | k+1, R, h => by
    have h' : Ud (n+k) fun V X v => ∃ y : X, R V X (Fin.snoc v y : Fin (n+k+1) → X) :=
      Ud.ex (n := n+k) (Q := fun V X v y => R V X (Fin.snoc v y : Fin (n+k+1) → X))
        (h.congr fun V X _ v => iff_of_eq (congrArg (R V X) (Fin.snoc_init_self (n := n+k) v)))
    refine (Ud.exN h').congr fun V X _ v => ?_
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, x (Fin.last k), ?_⟩
      rw [← append_last, Fin.snoc_init_self]; exact hx
    · rintro ⟨x, y, hx⟩
      exact ⟨Fin.snoc x y, by rw [append_last]; exact hx⟩

/-- A bounded formula. -/
theorem _root_.LogicUnity.CrossRepo.MainCoitPart.Fm.ud (φ : Fm n) : Ud.{u} n fun V X v => φ.Sat (ZV V) fun i => (v i).1 := by
  induction φ with
  | bot => exact Ud.false
  | mem i j => exact Ud.mem ⟨i, fun _ _ _ => rfl⟩ ⟨j, fun _ _ _ => rfl⟩
  | eq i j => exact Ud.eq ⟨i, fun _ _ _ => rfl⟩ ⟨j, fun _ _ _ => rfl⟩
  | big i => exact Ud.big ⟨i, fun _ _ _ => rfl⟩
  | imp φ ψ h h' => exact h.imp h'
  | @all n j φ h =>
    refine (Ud.all (Q := fun V X (x : Fin n → X) (y : X) => y.1 ∈ (x j).1 → φ.Sat (ZV V) (Fin.snoc (fun i => (x i).1) y.1))
      (Ud.imp (Ud.mem ⟨Fin.last n, fun _ _ _ => rfl⟩ ⟨j.castSucc, fun _ _ _ => rfl⟩) (h.congr fun V X _ x => iff_of_eq (congrArg _ ?_)))).congr fun V X t x => ?_
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; rfl
    · exact ⟨fun k y hy => k y.1 hy, fun k y hy => k ⟨y, t _ (x j).2 _ hy⟩ hy⟩
end Closure

/-! ### Elements that are definable from one finite set -/

section Od
variable {V : Set ZFSet.{u}} {e d : Ordinal.{u}} {Y : Lev V e}

variable (Y) in
/-- x is the only v in L_e[V] with Q(a, Y, v). -/
def Od (a : Lev V e) (x : ZFSet.{u}) : Prop := x ∈ Lev V e ∧ ∃ Q : ∀ (_ X : Set ZFSet.{u}), (Fin 3 → X) → Prop, Ud 3 Q ∧ ∀ v : Lev V e, Q V (Lev V e) ![a, Y, v] ↔ v.1 = x

/-- **One step.** -/
theorem od_step {a : Lev V e} {m : ℕ} {x : Fin m → Lev V e} (hx : ∀ i, Od Y a (x i).1) {y : ZFSet.{u}} (hy : y ∈ Lev V e)
    {P : ∀ (_ X : Set ZFSet.{u}), (Fin (3+m) → X) → Prop} (hP : Ud (3+m) P) (k : ∀ v : Lev V e, P V (Lev V e) (Fin.append ![a, Y, v] x) ↔ v.1 = y) : Od Y a y := by
  choose _ Q hQ kQ using hx
  refine ⟨hy, fun V X v => ∃ z : Fin m → X, (∀ i, Q i V X ![v 0, v 1, z i]) ∧ P V X (Fin.append v z), ?_, fun v => ?_⟩
  · refine (Ud.exN (n := 3) (k := m) (R := fun V X w => (∀ i, Q i V X ![w (Fin.castAdd m 0), w (Fin.castAdd m 1), w (Fin.natAdd 3 i)]) ∧ P V X w)
      (Ud.and (Ud.allFin fun i => ?_) hP)).congr fun V X _ v => by simp only [Fin.append_left, Fin.append_right]
    refine ((hQ i).ren (![Fin.castAdd m 0, Fin.castAdd m 1, Fin.natAdd 3 i] : Fin 3 → Fin (3+m))).congr fun V X _ v => iff_of_eq (congrArg _ (funext fun j => ?_))
    fin_cases j <;> rfl
  · constructor
    · rintro ⟨z, h1, h2⟩
      obtain rfl : z = x := funext fun i => Subtype.ext ((kQ i _).mp (h1 i))
      exact (k v).mp h2
    · exact fun h => ⟨x, fun i => (kQ i _).mpr rfl, (k v).mpr h⟩

theorem fin3 {a Y v : Lev V e} {m : ℕ} (x : Fin m → Lev V e) : (Fin.append ![a, Y, v] x (Fin.castAdd m 0) = a ∧ Fin.append ![a, Y, v] x (Fin.castAdd m 1) = Y) ∧
    Fin.append ![a, Y, v] x (Fin.castAdd m 2) = v ∧ ∀ i, Fin.append ![a, Y, v] x (Fin.natAdd 3 i) = x i :=
  ⟨⟨by rw [Fin.append_left]; rfl, by rw [Fin.append_left]; rfl⟩, by rw [Fin.append_left]; rfl, fun i => Fin.append_right _ _ i⟩

/-- **The elements of a are definable from a.** -/
theorem od_elt {a : Lev V e} (h : Fos d a.1) (o : Ordinal.{u}) : o.toZFSet ∈ a.1 → Od Y a o.toZFSet := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro ho
    have t := lev_transitive (V := V) e
    obtain ⟨m, x, hx⟩ : ∃ (m : ℕ) (x : Fin m → Ordinal.{u}), ∀ y, (∃ i, x i = y) ↔ y.toZFSet ∈ a.1 ∧ y < o := by
      have f : {y : Ordinal.{u} | y.toZFSet ∈ a.1 ∧ y < o}.Finite := h.fin.subset fun y hy => hy.1
      obtain ⟨m, x, hx⟩ := f.fin_embedding
      exact ⟨m, x, fun y => iff_of_eq (congrArg (fun s : Set Ordinal.{u} => y ∈ s) hx)⟩
    have mx (i) := (hx (x i)).mp ⟨i, rfl⟩
    refine od_step (x := fun i => ⟨(x i).toZFSet, t _ a.2 _ (mx i).1⟩) (fun i => ih _ (mx i).2 (mx i).1) (t _ a.2 _ ho)
      (P := fun _ X w => (w (Fin.castAdd m 2)).1 ∈ (w (Fin.castAdd m 0)).1 ∧ (∀ i, (w (Fin.natAdd 3 i)).1 ∈ (w (Fin.castAdd m 2)).1) ∧
        ∀ z : X, z.1 ∈ (w (Fin.castAdd m 0)).1 → z.1 ∈ (w (Fin.castAdd m 2)).1 → ∃ i, z.1 = (w (Fin.natAdd 3 i)).1) ?_ fun v => ?_
    · refine Ud.and ?_ (Ud.and (Ud.allFin fun i => ?_) (Ud.all (Ud.imp ?_ (Ud.imp ?_ (Ud.exFin fun i => ?_))))) <;> udf
    · obtain ⟨⟨e0, -⟩, e2, e3⟩ := fin3 (a := a) (Y := Y) (v := v) (fun i => (⟨(x i).toZFSet, t _ a.2 _ (mx i).1⟩ : Lev V e))
      simp only [e0, e2, e3]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨o', -, eo⟩ := h.ord h1
        rw [eo] at h1 h2 h3 ⊢
        rcases lt_trichotomy o' o with l | rfl | l
        · obtain ⟨i, hi⟩ := (hx o').mpr ⟨h1, l⟩
          have := ozm.mp (h2 i); rw [hi] at this; exact absurd this (lt_irrefl _)
        · rfl
        · obtain ⟨i, hi⟩ := h3 ⟨_, t _ a.2 _ ho⟩ ho (ozm.mpr l)
          have := (mx i).2; rw [← Ordinal.toZFSet_injective hi] at this; exact absurd this (lt_irrefl _)
      · intro ev
        rw [ev]
        refine ⟨ho, fun i => ozm.mpr (mx i).2, fun z h1 h2 => ?_⟩
        obtain ⟨o', -, eo⟩ := h.ord h1
        rw [eo] at h1 h2 ⊢
        obtain ⟨i, hi⟩ := (hx o').mpr ⟨h1, ozm.mp h2⟩
        exact ⟨i, by rw [hi]⟩

/-- The subsets of a are definable from a. -/
theorem od_sub {a : Lev V e} (h : Fos d a.1) {b : ZFSet.{u}} (hb : b ∈ Lev V e) (s : ∀ z ∈ b, z ∈ a.1) : Od Y a b := by
  have t := lev_transitive (V := V) e
  obtain ⟨m, x, hx⟩ : ∃ (m : ℕ) (x : Fin m → Ordinal.{u}), ∀ y, (∃ i, x i = y) ↔ y.toZFSet ∈ b := by
    have f : {y : Ordinal.{u} | y.toZFSet ∈ b}.Finite := h.fin.subset fun y (hy : y.toZFSet ∈ b) => s _ hy
    obtain ⟨m, x, hx⟩ := f.fin_embedding
    exact ⟨m, x, fun y => iff_of_eq (congrArg (fun s : Set Ordinal.{u} => y ∈ s) hx)⟩
  have mx (i) := (hx (x i)).mp ⟨i, rfl⟩
  refine od_step (x := fun i => ⟨(x i).toZFSet, t _ hb _ (mx i)⟩) (fun i => od_elt h _ (s _ (mx i))) hb
    (P := fun _ X w => (∀ i, (w (Fin.natAdd 3 i)).1 ∈ (w (Fin.castAdd m 2)).1) ∧ ∀ z : X, z.1 ∈ (w (Fin.castAdd m 2)).1 → ∃ i, z.1 = (w (Fin.natAdd 3 i)).1) ?_ fun v => ?_
  · refine Ud.and (Ud.allFin fun i => ?_) (Ud.all (Ud.imp ?_ (Ud.exFin fun i => ?_))) <;> udf
  · obtain ⟨-, e2, e3⟩ := fin3 (a := a) (Y := Y) (v := v) (fun i => (⟨(x i).toZFSet, t _ hb _ (mx i)⟩ : Lev V e))
    simp only [e2, e3]
    constructor
    · rintro ⟨h2, h3⟩
      refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨i, hi⟩ := h3 ⟨z, t _ v.2 _ hz⟩ hz
        have hi : z = _ := hi
        rw [hi]; exact mx i
      · obtain ⟨o, -, rfl⟩ := h.ord (s z hz)
        obtain ⟨i, rfl⟩ := (hx o).mpr hz; exact h2 i
    · intro ev
      rw [ev]
      refine ⟨mx, fun z hz => ?_⟩
      obtain ⟨o, -, eo⟩ := h.ord (s z hz)
      rw [eo] at hz ⊢
      obtain ⟨i, hi⟩ := (hx o).mpr hz; exact ⟨i, by rw [hi]⟩

/-- A larger finite set. -/
theorem Od.up {a b : Lev V e} (h : Fos d a.1) (s : ∀ z ∈ b.1, z ∈ a.1) {x : ZFSet.{u}} (k : Od Y b x) : Od Y a x := by
  obtain ⟨hx, Q, hQ, kQ⟩ := k
  refine od_step (m := 1) (x := fun _ => b) (fun _ => od_sub h b.2 s) hx (P := fun V X w => Q V X ![w (Fin.natAdd 3 0), w (Fin.castAdd 1 1), w (Fin.castAdd 1 2)]) ?_ fun v => ?_
  · refine (hQ.ren (![Fin.natAdd 3 0, Fin.castAdd 1 1, Fin.castAdd 1 2] : Fin 3 → Fin (3+1))).congr fun V X _ v => iff_of_eq (congrArg _ (funext fun j => ?_))
    fin_cases j <;> rfl
  · obtain ⟨⟨-, e1⟩, e2, e3⟩ := fin3 (a := a) (Y := Y) (v := v) (fun _ : Fin 1 => b)
    rw [e1, e2, e3]; exact kQ v

/-- The finite set with the elements o ∈ s. -/
noncomputable def fz (d : Ordinal.{u}) (s : Set Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (fun z => ∃ o ∈ s, z = o.toZFSet) d.toZFSet

theorem mem_fz {s : Set Ordinal.{u}} (hd : ∀ o ∈ s, o < d) {z : ZFSet.{u}} : z ∈ fz d s ↔ ∃ o ∈ s, z = o.toZFSet := by
  rw [fz, ZFSet.mem_sep]; exact and_iff_right_of_imp fun ⟨o, h, e⟩ => e ▸ ozm.mpr (hd o h)
theorem fos_fz {s : Set Ordinal.{u}} (f : s.Finite) (hd : ∀ o ∈ s, o < d) : Fos d (fz d s) := fos_fin f hd fun _ => mem_fz hd

/-- Finite sets of ordinals below d are in the next level. -/
theorem fz_lev {s : Set Ordinal.{u}} (f : s.Finite) (hd : ∀ o ∈ s, o < d) : fz d s ∈ Lev V (Order.succ d) := by
  obtain ⟨y, hy, k⟩ := Dl.cut (V := V) (a := d) (Q := fun z => ∃ o ∈ f.toFinset.toList, z = Ordinal.toZFSet o) (by
    have : ∀ l : List Ordinal.{u}, (∀ o ∈ l, o < d) → Dl V (Lev V d) 1 fun v => ∃ o ∈ l, (v 0).1 = Ordinal.toZFSet o := by
      intro l
      induction l with
      | nil => exact fun _ => Df.false.congr fun v => by simp
      | cons o l ih => exact fun h => ((Dl.eqc ((ord_mem _ _).mpr (h o (by simp))) 0).or (ih fun o' h' => h o' (by simp [h']))).congr fun v => by simp
    exact this _ fun o ho => hd o (by simpa using ho))
  have : fz d s = y := ZFSet.ext fun z => by
    rw [mem_fz hd, k]
    simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨o, h, e⟩ => ⟨e ▸ (ord_mem _ _).mpr (hd o h), o, h, e⟩, fun h => h.2⟩
  rw [this]; exact hy

variable (he : Order.IsSuccLimit e) (hd : d < e) (hY : IsY (Lev V) Y.1 d)
include he hd hY

/-- The level L_β[V] is definable from β. -/
theorem od_lev {a : Lev V e} {β : Ordinal.{u}} (hβ : β < d) (h : Od Y a β.toZFSet) {B : ZFSet.{u}} (hB : ∀ z, z ∈ B ↔ z ∈ Lev V β) : Od Y a B := by
  have t := lev_transitive (V := V) e
  have BY : B ∈ Y.1 := (hY B).mpr ⟨β, hβ, hB⟩
  refine od_step (m := 1) (x := fun _ => ⟨_, h.1⟩) (fun _ => h) (t _ Y.2 _ BY)
    (P := fun _ X w => (w (Fin.castAdd 1 2)).1 ∈ (w (Fin.castAdd 1 1)).1 ∧ ¬ (w (Fin.natAdd 3 0)).1 ∈ (w (Fin.castAdd 1 2)).1 ∧
      ∀ z : X, z.1 ∈ (w (Fin.natAdd 3 0)).1 → z.1 ∈ (w (Fin.castAdd 1 2)).1) ?_ fun v => ?_
  · udf
  · obtain ⟨⟨-, e1⟩, e2, e3⟩ := fin3 (a := a) (Y := Y) (v := v) (fun _ : Fin 1 => (⟨_, h.1⟩ : Lev V e))
    rw [e1, e2, e3]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨γ, hγ, kγ⟩ := (hY _).mp h1
      have : γ = β := by
        refine le_antisymm (not_lt.mp fun l => h2 ((kγ _).mpr ((ord_mem _ _).mpr l))) (not_lt.mp fun l => ?_)
        exact lt_irrefl γ ((ord_mem _ _).mp ((kγ _).mp (h3 ⟨γ.toZFSet, (ord_mem _ _).mpr (hγ.trans hd)⟩ (ozm.mpr l))))
      subst this
      exact ZFSet.ext fun z => (kγ z).trans (hB z).symm
    · intro ev
      rw [ev]
      exact ⟨BY, fun c => lt_irrefl _ ((ord_mem _ _).mp ((hB _).mp c)), fun z hz => by
        obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hz
        rw [← e]; exact (hB _).mpr ((ord_mem _ _).mpr ho)⟩

/-- **Every element of L_d[V] is definable from a finite set of ordinals below d.** -/
theorem od_all (β : Ordinal.{u}) : β ≤ d → ∀ x ∈ Lev V β, ∃ a : Lev V e, Fos d a.1 ∧ Od Y a x := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ x hx
    have t := lev_transitive (V := V) e
    obtain ⟨γ, hγ, n, χ, p, k⟩ := mem_lev.mp hx
    have γd := hγ.trans_le hβ
    choose a fa oa using fun i => ih γ hγ γd.le _ (p i).2
    let s : Set Ordinal.{u} := insert γ (⋃ i, {o | o.toZFSet ∈ (a i).1})
    have fs : s.Finite := (Set.finite_iUnion fun i => (fa i).fin).insert γ
    have ds : ∀ o ∈ s, o < d := by
      rintro o (rfl | ho)
      · exact γd
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ho; exact ozm.mp ((fa i).1 _ hi)
    let b : Lev V e := ⟨fz d s, lev_mono (Order.succ_le_of_lt hd) (fz_lev fs ds)⟩
    have fb : Fos d b.1 := fos_fz fs ds
    refine ⟨b, fb, ?_⟩
    obtain ⟨B, hB, kB⟩ := lev_set V γ
    have Be : B ∈ Lev V e := lev_mono (Order.succ_le_of_lt (γd.trans hd)) hB
    have oB : Od Y b B := od_lev he hd hY γd (od_elt fb γ ((mem_fz ds).mpr ⟨γ, .inl rfl, rfl⟩)) kB
    have op (i) : Od Y b (p i).1 := (oa i).up fb fun z hz => by
      obtain ⟨o, -, rfl⟩ := (fa i).ord hz
      exact (mem_fz ds).mpr ⟨o, .inr (Set.mem_iUnion.mpr ⟨i, hz⟩), rfl⟩
    obtain ⟨ψ, hψ⟩ := exists_rel (n+1) χ (n+2) Fin.castSucc (Fin.last _)
    let y : Fin (n+1) → Lev V e := Fin.snoc (fun i => ⟨(p i).1, (op i).1⟩) ⟨B, Be⟩
    -- the formula at p, z and L_γ[V]
    have key (z : ZFSet.{u}) (hz : z ∈ Lev V γ) : ψ.Sat (ZV V) (Fin.snoc (Fin.snoc (fun i => (p i).1) z : Fin (n+1) → ZFSet.{u}) B : Fin (n+2) → ZFSet.{u}) ↔ z ∈ x := by
      refine (hψ V (Lev V γ) _ (Fin.snoc p ⟨z, hz⟩) (fun w => ?_) fun i => ?_).trans ((k z).trans ⟨fun ⟨_, q⟩ => q, fun q => ⟨hz, q⟩⟩).symm
      · rw [Fin.snoc_last]; exact kB w
      · rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
    let ρ : Fin (n+2) → Fin (3+(n+1)+1) := Fin.snoc (Fin.snoc (fun i => (Fin.natAdd 3 i.castSucc).castSucc) (Fin.last _) : Fin (n+1) → _) (Fin.natAdd 3 (Fin.last n)).castSucc
    refine od_step (x := y) (fun i => ?_) (lev_mono (hβ.trans hd.le) hx)
      (P := fun V X w => ∀ z : X, z.1 ∈ (w (Fin.castAdd (n+1) 2)).1 ↔ z.1 ∈ (w (Fin.natAdd 3 (Fin.last n))).1 ∧
        ψ.Sat (ZV V) fun i => ((Fin.snoc w z : Fin (3+(n+1)+1) → X) (ρ i)).1) ?_ fun v => ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [y, Fin.snoc_last]; exact oB
      · simp only [y, Fin.snoc_castSucc]; exact op i
    · refine Ud.all (Q := fun V X w (z : X) => z.1 ∈ (w (Fin.castAdd (n+1) 2)).1 ↔ z.1 ∈ (w (Fin.natAdd 3 (Fin.last n))).1 ∧
        ψ.Sat (ZV V) fun i => ((Fin.snoc w z : Fin (3+(n+1)+1) → X) (ρ i)).1) (Ud.iff ?_ (Ud.and ?_ (((Fm.ud ψ).ren ρ).congr fun V X _ v => ?_)))
      · udf
      · udf
      · rw [Fin.snoc_init_self]
    · obtain ⟨-, e2, e3⟩ := fin3 (a := b) (Y := Y) (v := v) y
      have eB : (y (Fin.last n)).1 = B := by simp only [y, Fin.snoc_last]
      have es (z : Lev V e) : (fun i => ((Fin.snoc (Fin.append ![b, Y, v] y : Fin (3+(n+1)) → Lev V e) z : Fin (3+(n+1)+1) → Lev V e) (ρ i)).1) =
          (Fin.snoc (Fin.snoc (fun i => (p i).1) z.1 : Fin (n+1) → ZFSet.{u}) B : Fin (n+2) → ZFSet.{u}) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [ρ, Fin.snoc_last, Fin.snoc_castSucc, e3]; exact eB
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [ρ, Fin.snoc_last, Fin.snoc_castSucc]
          · simp only [ρ, Fin.snoc_castSucc, e3, y]
      simp only [e2, e3, es, eB]
      constructor
      · intro h
        refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨h1, h2⟩ := (h ⟨z, t _ v.2 _ hz⟩).mp hz
          exact (key z ((kB z).mp h1)).mp h2
        · obtain ⟨h1, -⟩ := (k z).mp hz
          exact (h ⟨z, lev_mono (γd.trans hd).le h1⟩).mpr ⟨(kB z).mpr h1, (key z h1).mpr hz⟩
      · intro ev z
        rw [ev]
        exact ⟨fun hz => by obtain ⟨h1, -⟩ := (k z.1).mp hz; exact ⟨(kB _).mpr h1, (key _ h1).mpr hz⟩, fun ⟨h1, h2⟩ => (key _ ((kB _).mp h1)).mp h2⟩

end Od

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
