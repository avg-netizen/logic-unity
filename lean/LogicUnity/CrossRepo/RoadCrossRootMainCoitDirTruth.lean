import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirRel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitGraph
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimPair

/-!
# Truth in the levels below D as an element of L_δ[N], without numbers

D is a closed ordinal below a closed δ. The recursion `Val D (step N D eo)` of `CoitLevRec` gives truth in all levels below D for the names below D.
In `CoitLevRec` its parts have numbers, for which δ must be ample. Here the parts are sets of ordinals: `cr_iff` says with one formula that a set c
is the part of the recursion before x; `truth_set`: **the whole recursion is an element of level D' + ω·(D·D) + 1**, for each closed D' > D, so
of L_δ[N] for every closed δ > D'. For the function from names to sets see `nam_set` in `CoitDirName`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Relations between ordinals below D and one set -/

section Os
variable {N : Set (Set Ordinal.{u})} {D : Ordinal.{u}} {S : Set Ordinal.{u}} {n : ℕ}

variable (N D S) in
/-- Q is a relation between n ordinals below D and one set, definable over the level at every a in S. -/
def Os (n : ℕ) (Q : (Fin n → Iio D) → ZFSet.{u} → Prop) : Prop :=
  ∀ a ∈ S, Dl (cls N) (Lev (cls N) a) (n+1) fun v => ∃ w : Fin n → Iio D, (∀ i, (v i.castSucc).1 = (w i).1.toZFSet) ∧ Q w (v (Fin.last n)).1

theorem w_uniq {ι : Type} {w w' : ι → Iio D} {f : ι → ZFSet.{u}} (h : ∀ i, f i = (w i).1.toZFSet) (h' : ∀ i, f i = (w' i).1.toZFSet) : w = w' :=
  funext fun i => Subtype.ext (Ordinal.toZFSet_injective ((h i).symm.trans (h' i)))

variable {Q R : (Fin n → Iio D) → ZFSet.{u} → Prop}

theorem Os.congr (h : Os N D S n Q) (e : ∀ w A, R w A ↔ Q w A) : Os N D S n R := fun a ha =>
  (h a ha).congr fun v => exists_congr fun w => and_congr_right fun _ => e _ _
theorem Os.mono {S' : Set Ordinal.{u}} (h : Os N D S n Q) (s : S' ⊆ S) : Os N D S' n Q := fun a ha => h a (s ha)

section
variable (hc : Closed D) (hS : ∀ a ∈ S, D + 2 ≤ a)
include hc hS

theorem Os.dt {P : (Fin n → Iio D) → Prop} (h : Dt N D n P) : Os N D S n fun w _ => P w := fun a ha => by
  refine ((dt_dl hc (hS a ha) h).rename Fin.castSucc).congr fun v => ?_
  exact Iff.rfl
theorem Os.imp (h : Os N D S n Q) (k : Os N D S n R) : Os N D S n fun w A => Q w A → R w A := fun a ha => by
  refine ((Os.dt hc hS (Dt.const True) a ha).and ((h a ha).imp (k a ha))).congr fun v => ?_
  constructor
  · rintro ⟨w, hw, q⟩
    exact ⟨⟨w, hw, trivial⟩, fun ⟨w', hw', q'⟩ => ⟨w, hw, q (by rwa [w_uniq hw hw'])⟩⟩
  · rintro ⟨⟨w, hw, -⟩, q⟩
    refine ⟨w, hw, fun q' => ?_⟩
    obtain ⟨w', hw', r⟩ := q ⟨w, hw, q'⟩
    rwa [w_uniq hw hw']
theorem Os.const (p : Prop) : Os N D S n fun _ _ => p := Os.dt hc hS (Dt.const p)
theorem Os.not (h : Os N D S n Q) : Os N D S n fun w A => ¬ Q w A := Os.imp hc hS h (Os.const hc hS False)
theorem Os.and (h : Os N D S n Q) (k : Os N D S n R) : Os N D S n fun w A => Q w A ∧ R w A :=
  (Os.not hc hS (Os.imp hc hS h (Os.not hc hS k))).congr fun _ _ => by tauto
theorem Os.or (h : Os N D S n Q) (k : Os N D S n R) : Os N D S n fun w A => Q w A ∨ R w A :=
  (Os.imp hc hS (Os.not hc hS h) k).congr fun _ _ => by tauto
theorem Os.iff (h : Os N D S n Q) (k : Os N D S n R) : Os N D S n fun w A => (Q w A ↔ R w A) :=
  (Os.and hc hS (Os.imp hc hS h k) (Os.imp hc hS k h)).congr fun _ _ => by tauto

theorem Os.exD {Q : (Fin n → Iio D) → Ordinal.{u} → ZFSet.{u} → Prop} (h : Os N D S (n+1) fun w A => Q (Fin.init w) (w (Fin.last n)).1 A) :
    Os N D S n fun w A => ∃ x, x < D ∧ Q w x A := fun a ha => by
  have h1 := (h a ha).rename (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))) (Fin.last n).castSucc : Fin (n+1+1) → Fin (n+1+1))
  refine (Df.ex (Q := fun (v : Fin (n+1) → Lev (cls N) a) (x : Lev (cls N) a) => ∃ w : Fin n → Iio D, (∀ i, (v i.castSucc).1 = (w i).1.toZFSet) ∧
    ∃ y, y < D ∧ x.1 = y.toZFSet ∧ Q w y (v (Fin.last n)).1) (h1.congr fun v => ?_)).congr fun v => ?_
  · simp only [Function.comp_apply, Fin.snoc_last]
    constructor
    · rintro ⟨w, hw, y, hy, e, q⟩
      refine ⟨Fin.snoc w ⟨y, hy⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e
        · simp only [Fin.snoc_castSucc]; exact hw i
      · simp only [Fin.init_snoc, Fin.snoc_last]; exact q
    · rintro ⟨w, hw, q⟩
      refine ⟨Fin.init w, fun i => ?_, (w (Fin.last n)).1, (w (Fin.last n)).2, ?_, q⟩
      · have := hw i.castSucc
        simp only [Fin.snoc_castSucc] at this; exact this
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hw (Fin.last n)
  · have Da : D ≤ a := le_self_add.trans (hS a ha)
    constructor
    · rintro ⟨w, hw, y, hy, q⟩
      exact ⟨⟨y.toZFSet, (ord_mem _ _).mpr (hy.trans_le Da)⟩, w, hw, y, hy, rfl, q⟩
    · rintro ⟨x, w, hw, y, hy, -, q⟩; exact ⟨w, hw, y, hy, q⟩
theorem Os.allD {Q : (Fin n → Iio D) → Ordinal.{u} → ZFSet.{u} → Prop} (h : Os N D S (n+1) fun w A => Q (Fin.init w) (w (Fin.last n)).1 A) :
    Os N D S n fun w A => ∀ x, x < D → Q w x A :=
  (Os.not hc hS (Os.exD hc hS (Q := fun w x A => ¬ Q w x A) (Os.not hc hS h))).congr fun _ _ => by push Not; rfl

variable {f g : (Fin n → Iio D) → Ordinal.{u}}

theorem Os.eq (hf : Fnc N D n f) (hg : Fnc N D n g) : Os N D S n fun w _ => f w = g w := Os.dt hc hS (Dt.eq hf hg)
theorem Os.lt (hf : Fnc N D n f) (hg : Fnc N D n g) : Os N D S n fun w _ => f w < g w := Os.dt hc hS (Dt.lt hf hg)
/-- An ordinal of the set. -/
theorem Os.mem (hf : Fnc N D n f) : Os N D S n fun w A => (f w).toZFSet ∈ A := by
  have h0 : Os N D S (n+1) fun w A => (w (Fin.last n)).1.toZFSet ∈ A := fun a ha => by
    refine ((Os.dt hc hS (Dt.const True) a ha).and (Dl.mem (Fin.last n).castSucc (Fin.last (n+1)))).congr fun v => ?_
    constructor
    · rintro ⟨w, hw, q⟩; exact ⟨⟨w, hw, trivial⟩, by rw [hw]; exact q⟩
    · rintro ⟨⟨w, hw, -⟩, q⟩; exact ⟨w, hw, by rw [hw] at q; exact q⟩
  refine (Os.exD hc hS (Q := fun w x A => x = f w ∧ x.toZFSet ∈ A) (Os.and hc hS (Os.dt hc hS hf.2) h0)).congr fun w A => ?_
  exact ⟨fun q => ⟨_, hf.1 w, rfl, q⟩, fun ⟨x, _, e, q⟩ => e ▸ q⟩
theorem Os.exB {Q : (Fin n → Iio D) → Ordinal.{u} → ZFSet.{u} → Prop} (hf : Fnc N D n f)
    (h : Os N D S (n+1) fun w A => Q (Fin.init w) (w (Fin.last n)).1 A) : Os N D S n fun w A => ∃ x, x < f w ∧ Q w x A := by
  refine (Os.exD hc hS (Q := fun w x A => x < f w ∧ Q w x A) (Os.and hc hS (Os.lt hc hS (.proj (Fin.last n) fun _ => rfl) hf.init) h)).congr fun w A => ?_
  exact ⟨fun ⟨x, hx, q⟩ => ⟨x, hx.trans (hf.1 w), hx, q⟩, fun ⟨x, _, q⟩ => ⟨x, q⟩⟩
theorem Os.allB {Q : (Fin n → Iio D) → Ordinal.{u} → ZFSet.{u} → Prop} (hf : Fnc N D n f)
    (h : Os N D S (n+1) fun w A => Q (Fin.init w) (w (Fin.last n)).1 A) : Os N D S n fun w A => ∀ x, x < f w → Q w x A :=
  (Os.not hc hS (Os.exB hc hS (Q := fun w x A => ¬ Q w x A) hf (Os.not hc hS h))).congr fun _ _ => by push Not; rfl

omit hS in
/-- **The predicate for a definable set of ordinals**, over limit levels. -/
theorem Os.big {S' : Set Ordinal.{u}} (hS' : ∀ a ∈ S', Order.IsSuccLimit a ∧ D < a) {Q : (Fin n → Iio D) → Ordinal.{u} → ZFSet.{u} → Prop}
    (h : Os N D {a | D + 2 ≤ a} (n+1) fun w A => Q (Fin.init w) (w (Fin.last n)).1 A) :
    Os N D S' n fun w A => {o | o < D ∧ Q w o A} ∈ N := fun a ha => by
  obtain ⟨lim, Da⟩ := hS' a ha
  have two {b : Ordinal.{u}} (hb : b < a) : b + 2 < a := by exact_mod_cast lim.add_natCast_lt hb 2
  have t := lev_transitive (V := cls N) a
  have oD (x : Iio D) : x.1.toZFSet ∈ Lev (cls N) a := (ord_mem _ _).mpr (x.2.trans Da)
  have DD : D.toZFSet ∈ Lev (cls N) a := (ord_mem _ _).mpr Da
  have h0 := h a (two Da).le
  -- the set as an element of the level
  have ex (w : Fin n → Iio D) (A : ZFSet.{u}) (hA : A ∈ Lev (cls N) a) : os D {o | o < D ∧ Q w o A} ∈ Lev (cls N) a := by
    obtain ⟨b, hb, hA'⟩ := lev_lt lim hA
    let b' := max b D + 2
    have b1 : b' < a := two (max_lt hb Da)
    have b2 : D + 2 ≤ b' := add_le_add_left (le_max_right _ _) 2
    have b3 : D < b' := (lt_add_of_pos_right _ two_pos).trans_le b2
    have b4 : b ≤ b' := (le_max_left _ _).trans le_self_add
    have k := h b' b2
    have k1 := (Df.fixN (n := 1) (k := n+1) (k.rename (Fin.snoc (Fin.snoc (fun i : Fin n => Fin.natAdd 1 i.castSucc) (Fin.castAdd (n+1) 0)) (Fin.natAdd 1 (Fin.last n)) :
      Fin (n+1+1) → Fin (1+(n+1)))) (Fin.snoc (fun i => ⟨(w i).1.toZFSet, (ord_mem _ _).mpr ((w i).2.trans b3)⟩) ⟨A, lev_mono b4 hA'⟩))
    obtain ⟨q, hq, kq⟩ := Dl.cut (Q := fun z => ∃ o, o < D ∧ z = o.toZFSet ∧ Q w o A) (k1.congr fun v => by
      simp only [Function.comp_apply, Fin.snoc_last, Fin.append_right]
      constructor
      · rintro ⟨o, ho, e, r⟩
        refine ⟨Fin.snoc w ⟨o, ho⟩, fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left] using e
          · simp only [Fin.snoc_castSucc, Fin.append_right]
        · simpa only [Fin.init_snoc, Fin.snoc_last] using r
      · rintro ⟨w', hw, r⟩
        refine ⟨_, (w' (Fin.last n)).2, by simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left] using hw (Fin.last n), ?_⟩
        rwa [show w = Fin.init w' from w_uniq (f := fun i => (w i).1.toZFSet) (fun i => rfl) fun i => by
          have := hw i.castSucc
          simp only [Fin.snoc_castSucc, Fin.append_right] at this; exact this])
    convert lev_mono (lim.succ_lt b1).le hq using 1
    ext z
    rw [mem_os, kq]
    constructor
    · rintro ⟨o, -, ⟨ho, r⟩, rfl⟩; exact ⟨(ord_mem _ _).mpr (ho.trans b3), o, ho, rfl, r⟩
    · rintro ⟨-, o, ho, rfl, r⟩; exact ⟨o, ho, ⟨ho, r⟩, rfl⟩
  have h1 := (h a (two Da).le).rename (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) (Fin.last (n+2))) (Fin.last n).castSucc.castSucc : Fin (n+1+1) → Fin (n+1+1+1))
  have h2 : Dl (cls N) (Lev (cls N) a) (n+1) fun v => (∃ w : Fin n → Iio D, (∀ i, (v i.castSucc).1 = (w i).1.toZFSet) ∧ True) ∧
      ∃ y : Lev (cls N) a, y.1 ∈ cls N ∧ ∀ x : Lev (cls N) a, x.1 ∈ y.1 ↔ ∃ w : Fin (n+1) → Iio D,
        (∀ i, ((Fin.snoc (Fin.snoc (fun i => v (Fin.castSucc i)) x) (v (Fin.last n)) : Fin (n+1+1) → Lev (cls N) a) i.castSucc).1 = (w i).1.toZFSet) ∧
          Q (Fin.init w) (w (Fin.last n)).1 (v (Fin.last n)).1 := by
    refine (Os.dt (S := {a | D + 2 ≤ a}) hc (fun _ h => h) (Dt.const True) a (two Da).le).and ?_
    refine Df.ex (Q := fun (v : Fin (n+1) → Lev (cls N) a) (y : Lev (cls N) a) => y.1 ∈ cls N ∧ ∀ x : Lev (cls N) a, x.1 ∈ y.1 ↔ ∃ w : Fin (n+1) → Iio D,
        (∀ i, ((Fin.snoc (Fin.snoc (fun i => v (Fin.castSucc i)) x) (v (Fin.last n)) : Fin (n+1+1) → Lev (cls N) a) i.castSucc).1 = (w i).1.toZFSet) ∧
          Q (Fin.init w) (w (Fin.last n)).1 (v (Fin.last n)).1) ((Dl.big _).and ?_)
    refine Df.all (Q := fun (v : Fin (n+2) → Lev (cls N) a) (x : Lev (cls N) a) => x.1 ∈ (v (Fin.last _)).1 ↔ ∃ w : Fin (n+1) → Iio D,
        (∀ i, ((Fin.snoc (Fin.snoc (fun i => v (Fin.castSucc (Fin.castSucc i))) x) (v (Fin.last n).castSucc) : Fin (n+1+1) → Lev (cls N) a) i.castSucc).1 = (w i).1.toZFSet) ∧
          Q (Fin.init w) (w (Fin.last n)).1 (v (Fin.last n).castSucc).1) ((Dl.mem (Fin.last _) (Fin.last _).castSucc).iff (h1.congr fun v => ?_))
    refine exists_congr fun w => and_congr (forall_congr' fun i => ?_) ?_
    · refine iff_of_eq (congrArg (fun t : Lev (cls N) a => t.1 = _) ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]; rfl
    · simp only [Function.comp_apply, Fin.snoc_last]; rfl
  refine h2.congr fun v => ?_
  have char (w : Fin n → Iio D) (hw : ∀ i, (v i.castSucc).1 = (w i).1.toZFSet) (x : Lev (cls N) a) : (∃ w : Fin (n+1) → Iio D,
      (∀ i, ((Fin.snoc (Fin.snoc (fun i => v (Fin.castSucc i)) x) (v (Fin.last n)) : Fin (n+1+1) → Lev (cls N) a) i.castSucc).1 = (w i).1.toZFSet) ∧
        Q (Fin.init w) (w (Fin.last n)).1 (v (Fin.last n)).1) ↔ x.1 ∈ os D {o | o < D ∧ Q w o (v (Fin.last n)).1} := by
    rw [mem_os]
    constructor
    · rintro ⟨w', hw', r⟩
      refine ⟨_, (w' (Fin.last n)).2, ⟨(w' (Fin.last n)).2, ?_⟩, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hw' (Fin.last n)).symm⟩
      rwa [show w = Fin.init w' from w_uniq hw fun i => by
        have := hw' i.castSucc
        simp only [Fin.snoc_castSucc] at this; exact this]
    · rintro ⟨o, ho, ⟨-, r⟩, e⟩
      refine ⟨Fin.snoc w ⟨o, ho⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e.symm
        · simpa only [Fin.snoc_castSucc] using hw i
      · simpa only [Fin.init_snoc, Fin.snoc_last] using r
  have oc (w : Fin n → Iio D) (A : ZFSet.{u}) : os D {o | o < D ∧ Q w o A} ∈ cls N ↔ {o | o < D ∧ Q w o A} ∈ N := os_cls fun o ho => ho.1
  constructor
  · rintro ⟨w, hw, r⟩
    refine ⟨⟨w, hw, trivial⟩, ⟨_, ex w _ (v (Fin.last n)).2⟩, (oc _ _).mpr r, fun x => (char w hw x).symm⟩
  · rintro ⟨⟨w, hw, -⟩, y, hy, k⟩
    refine ⟨w, hw, (oc _ _).mp ?_⟩
    convert hy using 1
    ext z
    constructor
    · intro hz
      exact (k ⟨z, t _ (ex w _ (v (Fin.last n)).2) _ hz⟩).mpr ((char w hw _).mpr hz)
    · intro hz
      exact (char w hw _).mp ((k ⟨z, t _ y.2 _ hz⟩).mp hz)


/-- "(m, e, w) is in A, before y". -/
def Ta (A : ZFSet.{u}) (y m e w : Ordinal.{u}) : Prop := (pr (pr m e) w).toZFSet ∈ A ∧ Bef (pr m e) y

theorem Os.ta {y m e z : (Fin n → Iio D) → Ordinal.{u}} (hy : Fnc N D n y) (hm : Fnc N D n m) (he : Fnc N D n e) (hz : Fnc N D n z) :
    Os N D S n fun w A => Ta A (y w) (m w) (e w) (z w) := by
  refine Os.and hc hS (Os.mem hc hS (Fnc.pr hc (Fnc.pr hc hm he) hz)) (Os.dt hc hS ?_)
  unfold Bef
  simp only [pi1_pr, pi2_pr]
  exact (Dt.lt hm (.pi1 hc hy)).or ((Dt.eq hm (.pi1 hc hy)).and (Dt.lt he (.pi2 hc hy)))

end
end Os

/-- Proves `Os`. -/
macro "ofn " hc:term:max hS:term:max : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Os.const $hc $hS _
  | with_reducible apply Os.iff $hc $hS
  | with_reducible apply Os.and $hc $hS
  | with_reducible apply Os.or $hc $hS
  | with_reducible apply Os.not $hc $hS
  | with_reducible apply Os.allD $hc $hS
  | with_reducible apply Os.exD $hc $hS
  | with_reducible apply Os.allB $hc $hS
  | with_reducible apply Os.exB $hc $hS
  | with_reducible apply Os.imp $hc $hS
  | with_reducible apply Os.eq $hc $hS
  | with_reducible apply Os.lt $hc $hS
  | with_reducible apply Os.mem $hc $hS
  | with_reducible apply Os.ta $hc $hS
  | with_reducible apply Fnc.pi1 $hc
  | with_reducible apply Fnc.pi2 $hc
  | with_reducible apply Fnc.pr $hc
  | with_reducible apply Fnc.max
  | with_reducible exact Fnc.const (by assumption)
  | exact Fnc.proj _ fun _ => rfl)

section Truth
variable {N : Set (Set Ordinal.{u})} {D eo : Ordinal.{u}}

/-- The part of the set A before y. -/
def Pt' (A : ZFSet.{u}) (y : Ordinal.{u}) : Set Ordinal.{u} := {q | q.toZFSet ∈ A ∧ Bef (pi1 q) y}

theorem tri_pt (A : ZFSet.{u}) (y : Ordinal.{u}) : tri (Pt' A y) = Ta A y := by
  funext m e w; simp only [tri, Pt', Ta, mem_setOf_eq, pi1_pr]

/-- The levels in use. -/
def LS (D : Ordinal.{u}) : Set Ordinal.{u} := {a | Order.IsSuccLimit a ∧ D < a}

theorem LS.two {a : Ordinal.{u}} (h : a ∈ LS D) : D + 2 ≤ a := by exact_mod_cast (h.1.add_natCast_lt h.2 2).le

/-- **The step of the recursion**, for the part of A before y. -/
theorem os_step (hc : Closed D) (he : eo < D) : Os N D (LS D) 2 fun v A => (v 1).1 ∈ step N D eo (v 0).1 (Pt' A (v 0).1) := by
  have h0 : (0 : Ordinal.{u}) < D := hc.zero
  have hk (k : ℕ) : (k : Ordinal.{u}) < D := by simpa using hc.nat hc.zero k
  have h1 : (1 : Ordinal.{u}) < D := by simpa using hk 1
  have h2 : (2 : Ordinal.{u}) < D := by simpa using hk 2
  have h3 : (3 : Ordinal.{u}) < D := by simpa using hk 3
  have h4 : (4 : Ordinal.{u}) < D := by simpa using hk 4
  have h5 : (5 : Ordinal.{u}) < D := by simpa using hk 5
  have h6 : (6 : Ordinal.{u}) < D := by simpa using hk 6
  have h7 : (7 : Ordinal.{u}) < D := by simpa using hk 7
  have h8 : (8 : Ordinal.{u}) < D := by simpa using hk 8
  have ords : Os N D (LS D) 2 fun v A => OrdN D eo (tri (Pt' A (v 0).1)) (pi2 (v 1).1) ∈ N := by
    have k : Os N D {a | D + 2 ≤ a} (2+1) fun w A => (w (Fin.last 2)).1 < pi1 (pi2 (Fin.init w 1).1) ∧
        In1 (tri (Pt' A (Fin.init w 0).1)) (pi2 (Fin.init w 1).1) (nm eo (w (Fin.last 2)).1) := by
      have hS : ∀ a ∈ {a : Ordinal.{u} | D + 2 ≤ a}, D + 2 ≤ a := fun _ h => h
      simp only [In1, nm, tri_pt]
      ofn hc hS
    exact Os.big hc (S' := LS D) (fun a ha => ha) (Q := fun w o A => o < pi1 (pi2 (w 1).1) ∧ In1 (tri (Pt' A (w 0).1)) (pi2 (w 1).1) (nm eo o)) k
  have main : Os N D (LS D) 2 fun v A => Clause N D eo (tri (Pt' A (v 0).1)) (pi1 (v 0).1) (pi2 (v 0).1) (v 1).1 := by
    have hS : ∀ a ∈ LS D, D + 2 ≤ a := fun a h => LS.two h
    simp only [tri_pt] at ords ⊢
    unfold Clause OnlyN MemN EqN MemC In1 nm
    ofn hc hS
  exact main

theorem os_step3 (hc : Closed D) (he : eo < D) : Os N D (LS D) 3 fun v A => (v 2).1 ∈ step N D eo (v 1).1 (Pt' A (v 1).1) := fun a ha => by
  refine (((os_step (N := N) hc he a ha).rename (![1, 2, 3] : Fin 3 → Fin 4)).and (Os.dt hc (fun a h => LS.two h) (Dt.const True) a ha)).congr fun v => ?_
  constructor
  · rintro ⟨w, hw, q⟩; exact ⟨⟨![w 1, w 2], Fin.forall_fin_two.mpr ⟨hw 1, hw 2⟩, q⟩, w, hw, trivial⟩
  · rintro ⟨⟨w', hw', q⟩, w, hw, -⟩
    refine ⟨w, hw, ?_⟩
    have e1 : w 1 = w' 0 := Subtype.ext (Ordinal.toZFSet_injective ((hw 1).symm.trans (hw' 0)))
    have e2 : w 2 = w' 1 := Subtype.ext (Ordinal.toZFSet_injective ((hw 2).symm.trans (hw' 1)))
    change (w 2).1 ∈ step N D eo (w 1).1 (Pt' _ (w 1).1)
    rw [e1, e2]; exact q

variable (N D eo) in
/-- **c is the part of the recursion before x.** -/
def Cr (x : Ordinal.{u}) (c : ZFSet.{u}) : Prop :=
  (∀ p, p < D → p.toZFSet ∈ c → ∃ y, y < D ∧ Bef y x ∧ ∃ w, w < D ∧ p = pr y w) ∧
    ∀ y, y < D → Bef y x → ∀ w, w < D → ((pr y w).toZFSet ∈ c ↔ w ∈ step N D eo y (Pt' c y))

theorem os_cr (hc : Closed D) (he : eo < D) : Os N D (LS D) 1 fun v A => Cr N D eo (v 0).1 A := by
  have hS : ∀ a ∈ LS D, D + 2 ≤ a := fun a h => LS.two h
  have st := os_step3 (N := N) hc he
  unfold Cr Bef
  ofn hc hS

/-- The ordinals of c. -/
def oc (c : ZFSet.{u}) : Set Ordinal.{u} := {q | q.toZFSet ∈ c}

theorem upto_lt (hc : Closed D) {x p : Ordinal.{u}} {G : Ordinal.{u} → Set Ordinal.{u} → Set Ordinal.{u}} (h : p ∈ Upto D G x) : p < D := by
  obtain ⟨z, hz, -, w, hw, rfl⟩ := h
  rw [Val_eq] at hw; exact hc.pr hz hw.1

theorem cr_iff (hc : Closed D) {x : Ordinal.{u}} {c : ZFSet.{u}} (hcD : ∀ q ∈ oc c, q < D) : Cr N D eo x c ↔ oc c = Upto D (step N D eo) x := by
  constructor
  · rintro ⟨h1, h2⟩
    have val : ∀ y, y < D → Bef y x → ∀ w, (pr y w).toZFSet ∈ c ↔ w ∈ Val D (step N D eo) y := by
      intro y
      induction y using bef_wf.induction with
      | h y ih =>
        intro hy hyx w
        have : Pt' c y = Upto D (step N D eo) y := by
          ext q
          constructor
          · rintro ⟨hq, k⟩
            obtain ⟨z, hz, hzx, w, hw, rfl⟩ := h1 q (hcD q hq) hq
            rw [pi1_pr] at k
            exact mem_upto.mpr ⟨hz, k, (ih z k hz hzx w).mp hq⟩
          · rintro ⟨z, hz, k, w, hw, rfl⟩
            exact ⟨(ih z k hz (k.trans hyx) w).mpr hw, by rwa [pi1_pr]⟩
        rw [Val_eq, mem_setOf_eq, ← this]
        constructor
        · intro hm
          have hw : w < D := by
            obtain ⟨y', -, -, w', hw', e⟩ := h1 _ (hcD _ hm) hm
            exact (pr_inj e).2 ▸ hw'
          exact ⟨hw, (h2 y hy hyx w hw).mp hm⟩
        · rintro ⟨hw, hm⟩; exact (h2 y hy hyx w hw).mpr hm
    ext p
    constructor
    · intro hp
      obtain ⟨y, hy, hyx, w, -, rfl⟩ := h1 p (hcD p hp) hp
      exact mem_upto.mpr ⟨hy, hyx, (val y hy hyx w).mp hp⟩
    · rintro ⟨y, hy, hyx, w, hw, rfl⟩; exact (val y hy hyx w).mpr hw
  · intro e
    have m (q : Ordinal.{u}) : q.toZFSet ∈ c ↔ q ∈ Upto D (step N D eo) x := by rw [← e]; exact Iff.rfl
    refine ⟨fun p _ hp => ?_, fun y hy hyx w hw => ?_⟩
    · obtain ⟨y, hy, hyx, w, hw, rfl⟩ := (m p).mp hp
      rw [Val_eq] at hw
      exact ⟨y, hy, hyx, w, hw.1, rfl⟩
    · have : Pt' c y = Upto D (step N D eo) y := by
        ext q; exact ((cut_upto hyx).trans (and_congr_left fun _ => (m q).symm)).symm
      rw [m, this, mem_upto, Val_eq]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hy, hyx, hw, h⟩⟩

/-- One step: over a level that contains the parts before all z that are used. -/
theorem part_next (hc : Closed D) (he : eo < D) {b : Ordinal.{u}} (hb : b ∈ LS D) {Z : Ordinal.{u} → Prop} (hZ : Dt N D 1 fun v => Z (v 0).1)
    (h : ∀ z < D, Z z → ∃ c ∈ Lev (cls N) b, c = os D (Upto D (step N D eo) z)) :
    ∃ c ∈ Lev (cls N) (Order.succ b), c = os D {p | ∃ z, z < D ∧ Z z ∧ ∃ w, w ∈ Val D (step N D eo) z ∧ p = pr z w} := by
  have hS : ∀ a ∈ LS D, D + 2 ≤ a := fun a h => LS.two h
  have Db := hb.2
  have ocs (z) : oc (os D (Upto D (step N D eo) z)) = Upto D (step N D eo) z := by
    ext q
    change q.toZFSet ∈ os D _ ↔ _
    rw [mem_os]
    exact ⟨fun ⟨a, _, h2, e⟩ => Ordinal.toZFSet_injective e ▸ h2, fun h => ⟨q, upto_lt hc h, h, rfl⟩⟩
  have cD {z c} (e : c = os D (Upto D (step N D eo) z)) : ∀ q ∈ oc c, q < D := by
    subst e; intro q hq; rw [ocs] at hq; exact upto_lt hc hq
  have R : Os N D (LS D) 1 fun v A => ∃ z, z < D ∧ (Z z ∧ ∃ w, w < D ∧ (v 0).1 = pr z w ∧ Cr N D eo z A ∧ w ∈ step N D eo z (Pt' A z)) := by
    have hz : Os N D (LS D) 2 fun v _ => Z (v (Fin.last 1)).1 := Os.dt hc hS (hZ.rename fun _ => Fin.last 1)
    have h1 : Os N D (LS D) 3 fun v A => Cr N D eo (v 1).1 A := fun a ha => by
      refine (((os_cr (N := N) hc he a ha).rename (![1, 3] : Fin 2 → Fin 4)).and (Os.dt hc hS (Dt.const True) a ha)).congr fun v => ?_
      constructor
      · rintro ⟨w, hw, q⟩; exact ⟨⟨fun _ => w 1, fun i => by rw [Subsingleton.elim i 0]; exact hw 1, q⟩, w, hw, trivial⟩
      · rintro ⟨⟨w', hw', q⟩, w, hw, -⟩
        refine ⟨w, hw, ?_⟩
        change Cr N D eo (w 1).1 _
        rw [show w 1 = w' 0 from Subtype.ext (Ordinal.toZFSet_injective ((hw 1).symm.trans (hw' 0)))]; exact q
    have h2 := os_step3 (N := N) hc he
    ofn hc hS
  have oD {o : Ordinal.{u}} (ho : o < D) : o.toZFSet ∈ Lev (cls N) b := (ord_mem _ _).mpr (ho.trans Db)
  -- the elements of c are ordinals below D
  have P : Dl (cls N) (Lev (cls N) b) 1 fun v => ∃ A : Lev (cls N) b, (∀ x : Lev (cls N) b, x.1 ∈ A.1 → x.1 ∈ D.toZFSet) ∧
      ∃ w : Fin 1 → Iio D, (∀ i, (v i).1 = (w i).1.toZFSet) ∧
        ∃ z, z < D ∧ (Z z ∧ ∃ w', w' < D ∧ (w 0).1 = pr z w' ∧ Cr N D eo z A.1 ∧ w' ∈ step N D eo z (Pt' A.1 z)) := by
    refine Df.ex (Q := fun (v : Fin 1 → Lev (cls N) b) (A : Lev (cls N) b) => (∀ x : Lev (cls N) b, x.1 ∈ A.1 → x.1 ∈ D.toZFSet) ∧
      ∃ w : Fin 1 → Iio D, (∀ i, (v i).1 = (w i).1.toZFSet) ∧
        ∃ z, z < D ∧ (Z z ∧ ∃ w', w' < D ∧ (w 0).1 = pr z w' ∧ Cr N D eo z A.1 ∧ w' ∈ step N D eo z (Pt' A.1 z))) (Df.and ?_ ((R b hb).congr fun v => Iff.rfl))
    exact Df.all (Q := fun (v : Fin 2 → Lev (cls N) b) (x : Lev (cls N) b) => x.1 ∈ (v (Fin.last 1)).1 → x.1 ∈ D.toZFSet)
      ((Dl.mem (Fin.last 2) (Fin.last 1).castSucc).imp (Dl.memc ((ord_mem _ _).mpr Db) _))
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := fun x => ∃ A : Lev (cls N) b, (∀ x : Lev (cls N) b, x.1 ∈ A.1 → x.1 ∈ D.toZFSet) ∧
      ∃ w : Fin 1 → Iio D, (∀ _ : Fin 1, x = (w 0).1.toZFSet) ∧
        ∃ z, z < D ∧ (Z z ∧ ∃ w', w' < D ∧ (w 0).1 = pr z w' ∧ Cr N D eo z A.1 ∧ w' ∈ step N D eo z (Pt' A.1 z))) (P.congr fun v =>
          exists_congr fun A => and_congr_right fun _ => exists_congr fun w => and_congr_left fun _ => forall_congr' fun i => by rw [Subsingleton.elim i 0])
  refine ⟨q, hq, ?_⟩
  have t := lev_transitive (V := cls N) b
  have pt {z A} (h : oc A = Upto D (step N D eo) z) : Pt' A z = Upto D (step N D eo) z := by
    ext q
    refine ⟨fun k => by rw [← h]; exact k.1, fun k => ⟨by rw [← h] at k; exact k, ?_⟩⟩
    obtain ⟨z', -, h', w, -, rfl⟩ := k
    rwa [pi1_pr]
  ext x
  rw [kq, mem_os]
  constructor
  · rintro ⟨-, A, hA, w, hw, z, hz, hZz, w', hw', e, k1, k2⟩
    have hAD : ∀ q ∈ oc A.1, q < D := fun q hq => Ordinal.toZFSet_mem_toZFSet_iff.mp (hA ⟨_, t _ A.2 _ hq⟩ hq)
    rw [cr_iff hc hAD] at k1
    rw [pt k1] at k2
    refine ⟨(w 0).1, (w 0).2, ⟨z, hz, hZz, w', by rw [Val_eq]; exact ⟨hw', k2⟩, e⟩, (hw 0).symm⟩
  · rintro ⟨p, hp, ⟨z, hz, hZz, w', hw', rfl⟩, rfl⟩
    obtain ⟨A, hA, eA⟩ := h z hz hZz
    have k1 : oc A = Upto D (step N D eo) z := by rw [eA, ocs]
    rw [Val_eq] at hw'
    refine ⟨oD hp, ⟨A, hA⟩, fun x hx => ?_, fun _ => ⟨_, hp⟩, fun _ => rfl, z, hz, hZz, w', hw'.1, rfl, (cr_iff hc (cD eA)).mpr k1, by rw [pt k1]; exact hw'.2⟩
    have hx : x.1 ∈ A := hx
    rw [eA, mem_os] at hx
    obtain ⟨o, ho, -, e⟩ := hx
    exact e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ho

/-- The levels B + ω·i. -/
noncomputable def lv (B i : Ordinal.{u}) : Ordinal.{u} := B + ω * i

theorem lv_limit {B : Ordinal.{u}} (h : Order.IsSuccLimit B) (i : Ordinal.{u}) : Order.IsSuccLimit (lv B i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [lv, mul_zero, add_zero]; exact h
  · refine isSuccLimit_add _ ?_
    exact ⟨not_isMin_iff.mpr ⟨0, mul_pos omega0_pos (pos_iff_ne_zero.mpr hi)⟩, isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)⟩
theorem lv_lt {B i j : Ordinal.{u}} (h : i < j) : lv B i < lv B j := by
  rw [lv, lv, add_lt_add_iff_left]; exact mul_lt_mul_of_pos_left h omega0_pos
theorem lv_le (B i : Ordinal.{u}) : B ≤ lv B i := le_self_add
theorem lv_hi {δ B i : Ordinal.{u}} (h : Closed δ) (hB : B < δ) (hi : i < δ) : lv B i < δ := h.add hB (h.mul h.omega_lt hi)

theorem truth_part (hc : Closed D) (he : eo < D) {B : Ordinal.{u}} (hB : B ∈ LS D) : ∀ x < D,
    ∃ c ∈ Lev (cls N) (Order.succ (lv B (rk D x))), c = os D (Upto D (step N D eo) x) := by
  intro x
  induction x using bef_wf.induction with
  | h x ih =>
    intro hx
    refine part_next hc he (Z := fun z => Bef z x) ⟨lv_limit hB.1 _, hB.2.trans_le (lv_le _ _)⟩ ?_ fun z hz k => ?_
    · unfold Bef; dfn hc
    · obtain ⟨c, h1, h2⟩ := ih z k hz
      exact ⟨c, lev_mono (Order.succ_le_of_lt (lv_lt (rk_lt hz k))) h1, h2⟩

/-- **The recursion is an element of the levels**: the set of the numbers of (z, w) with w ∈ Val z. -/
theorem truth_set (hc : Closed D) (he : eo < D) {B : Ordinal.{u}} (hB : B ∈ LS D) : ∃ c ∈ Lev (cls N) (Order.succ (lv B (D * D))),
    ∀ x, x ∈ c ↔ ∃ z < D, ∃ w ∈ Val D (step N D eo) z, x = (pr z w).toZFSet := by
  obtain ⟨c, h1, h2⟩ := part_next (N := N) hc he (Z := fun _ => True) (b := lv B (D*D)) ⟨lv_limit hB.1 _, hB.2.trans_le (lv_le _ _)⟩ (Dt.const True) fun z hz _ => by
    obtain ⟨c, h1, h2⟩ := truth_part (N := N) hc he hB z hz
    refine ⟨c, lev_mono (Order.succ_le_of_lt (lv_lt ?_)) h1, h2⟩
    have := rk_bd hc hz 1
    exact (lt_add_of_pos_right _ (by simp)).trans_le this
  refine ⟨c, h1, fun x => ?_⟩
  rw [h2, mem_os]
  constructor
  · rintro ⟨p, -, ⟨z, hz, -, w, hw, rfl⟩, rfl⟩; exact ⟨z, hz, w, hw, rfl⟩
  · rintro ⟨z, hz, w, hw, rfl⟩
    refine ⟨_, hc.pr hz ?_, ⟨z, hz, trivial, w, hw, rfl⟩, rfl⟩
    rw [Val_eq] at hw; exact hw.1

end Truth
end LogicUnity.CrossRepo.MainCoitPart
