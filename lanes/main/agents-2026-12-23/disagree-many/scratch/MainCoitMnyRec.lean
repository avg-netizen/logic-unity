import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixKap

/-!
# Recursion inside the levels

V is a family of subsets of κ, δ > κ an uncountable cardinal, N a function from sets to sets that is definable over L_δ[V], with values in one L_β[V], β < δ.
`sq N i = N ⟨sq N j : j < i⟩`: the sequence given by N. `fn_mem`: **for each i < δ the sequence ⟨sq N j : j < i⟩ is an element of L_δ[V].**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg
open Tru (pair_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Mny

/-- The sequence s up to i, as a set of pairs. -/
noncomputable def fn (s : Ordinal.{u} → ZFSet.{u}) (i : Ordinal.{u}) : ZFSet.{u} := ZFSet.range fun j : Iio i => ZFSet.pair j.1.toZFSet (s j.1)

theorem mem_fn {s : Ordinal.{u} → ZFSet.{u}} {i : Ordinal.{u}} {w : ZFSet.{u}} : w ∈ fn s i ↔ ∃ j < i, w = ZFSet.pair j.toZFSet (s j) := by
  rw [fn, ZFSet.mem_range]
  exact ⟨fun ⟨j, e⟩ => ⟨j.1, j.2, e.symm⟩, fun ⟨j, h, e⟩ => ⟨⟨j, h⟩, e.symm⟩⟩

theorem fn_congr {s s' : Ordinal.{u} → ZFSet.{u}} {i : Ordinal.{u}} (h : ∀ j < i, s j = s' j) : fn s i = fn s' i := by
  ext w; rw [mem_fn, mem_fn]
  exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]

/-- **The sequence given by N.** -/
noncomputable def sq (N : ZFSet.{u} → ZFSet.{u}) : Ordinal.{u} → ZFSet.{u} := (wellFounded_lt (α := Ordinal.{u})).fix fun i r => N (ZFSet.range fun j : Iio i => ZFSet.pair j.1.toZFSet (r j.1 j.2))

theorem sq_eq (N : ZFSet.{u} → ZFSet.{u}) (i : Ordinal.{u}) : sq N i = N (fn (sq N) i) := (wellFounded_lt (α := Ordinal.{u})).fix_eq _ i

section Rec
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} {ν : Cardinal.{u}} {N : ZFSet.{u} → ZFSet.{u}}

/-- F' is the part of F below k. -/
def Res (S : Set ZFSet.{u}) (F' F k : ZFSet.{u}) : Prop := ∀ u : S, u.1 ∈ F' ↔ u.1 ∈ F ∧ ∃ l z : S, l.1 ∈ k ∧ u.1 = ZFSet.pair l.1 z.1

/-- F is the sequence up to j. -/
def Sqn (S : Set ZFSet.{u}) (N : ZFSet.{u} → ZFSet.{u}) (j F : ZFSet.{u}) : Prop :=
  (∀ w : S, w.1 ∈ F → ∃ k F' z : S, k.1 ∈ j ∧ Res S F'.1 F k.1 ∧ z.1 = N F'.1 ∧ w.1 = ZFSet.pair k.1 z.1) ∧ ∀ k : S, k.1 ∈ j → ∃ z : S, ZFSet.pair k.1 z.1 ∈ F

variable {S : Set ZFSet.{u}} (t : Trans' S)
include t

theorem dl_res : Dl V S 3 fun v => Res S (v 0).1 (v 1).1 (v 2).1 :=
  Df.all (Q := fun (v : Fin 3 → S) (u : S) => u.1 ∈ (v 0).1 ↔ u.1 ∈ (v 1).1 ∧ ∃ l z : S, l.1 ∈ (v 2).1 ∧ u.1 = ZFSet.pair l.1 z.1)
    ((Dl.mem 3 0).iff ((Dl.mem 3 1).and (Df.ex (Q := fun (v : Fin 4 → S) (l : S) => ∃ z : S, l.1 ∈ (v 2).1 ∧ (v 3).1 = ZFSet.pair l.1 z.1)
      (Df.ex (Q := fun (v : Fin 5 → S) (z : S) => (v 4).1 ∈ (v 2).1 ∧ (v 3).1 = ZFSet.pair (v 4).1 z.1) ((Dl.mem 4 2).and (Dl.pair t 3 4 5))))))

theorem dl_sqn (dN : Dl V S 2 fun v => (v 1).1 = N (v 0).1) : Dl V S 2 fun v => Sqn S N (v 0).1 (v 1).1 := by
  refine Df.and ?_ ?_
  · refine Df.all (Q := fun (v : Fin 2 → S) (w : S) => w.1 ∈ (v 1).1 → ∃ k F' z : S, k.1 ∈ (v 0).1 ∧ Res S F'.1 (v 1).1 k.1 ∧ z.1 = N F'.1 ∧ w.1 = ZFSet.pair k.1 z.1) ((Dl.mem 2 1).imp ?_)
    refine Df.ex (Q := fun (v : Fin 3 → S) (k : S) => ∃ F' z : S, k.1 ∈ (v 0).1 ∧ Res S F'.1 (v 1).1 k.1 ∧ z.1 = N F'.1 ∧ (v 2).1 = ZFSet.pair k.1 z.1) ?_
    refine Df.ex (Q := fun (v : Fin 4 → S) (F' : S) => ∃ z : S, (v 3).1 ∈ (v 0).1 ∧ Res S F'.1 (v 1).1 (v 3).1 ∧ z.1 = N F'.1 ∧ (v 2).1 = ZFSet.pair (v 3).1 z.1) ?_
    refine Df.ex (Q := fun (v : Fin 5 → S) (z : S) => (v 3).1 ∈ (v 0).1 ∧ Res S (v 4).1 (v 1).1 (v 3).1 ∧ z.1 = N (v 4).1 ∧ (v 2).1 = ZFSet.pair (v 3).1 z.1) ?_
    exact (Dl.mem 3 0).and (((dl_res t).rename ![4, 1, 3]).and ((dN.rename ![4, 5]).and (Dl.pair t 2 3 5)))
  · refine Df.all (Q := fun (v : Fin 2 → S) (k : S) => k.1 ∈ (v 0).1 → ∃ z : S, ZFSet.pair k.1 z.1 ∈ (v 1).1) ((Dl.mem 2 0).imp ?_)
    exact Df.ex (Q := fun (v : Fin 3 → S) (z : S) => ZFSet.pair (v 2).1 z.1 ∈ (v 1).1) (Dl.at t 1 2 3)

/-- The formula determines the sequence. -/
theorem sqn_unique {J : Ordinal.{u}} (hJ : J.toZFSet ∈ S) {F : ZFSet.{u}} (hF : F ∈ S) (h : Sqn S N J.toZFSet F) : F = fn (sq N) J := by
  obtain ⟨h1, h2⟩ := h
  -- each member is a pair with first entry below J
  have form {w : ZFSet.{u}} (hw : w ∈ F) : ∃ k < J, ∃ z, w = ZFSet.pair k.toZFSet z := by
    obtain ⟨k, -, z, hk, -, -, e⟩ := h1 ⟨w, t _ hF _ hw⟩ hw
    obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp hk
    exact ⟨o, ho, z.1, by rw [eo]; exact e⟩
  have key : ∀ k < J, ∀ z, ZFSet.pair k.toZFSet z ∈ F → z = sq N k := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
    intro hk z hz
    obtain ⟨k', F', z', -, R, e1, e⟩ := h1 ⟨_, t _ hF _ hz⟩ hz
    obtain ⟨e2, e3⟩ := pair_iff.mp e
    rw [e3, e1, sq_eq]
    congr 1
    ext w
    rw [mem_fn]
    constructor
    · intro hw
      obtain ⟨hw', l, y, hl, ew⟩ := (R ⟨w, t _ F'.2 _ hw⟩).mp hw
      rw [← e2] at hl
      obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp hl
      have ew : w = ZFSet.pair o.toZFSet y.1 := by rw [eo]; exact ew
      exact ⟨o, ho, by rw [ew, ih o ho (ho.trans hk) y.1 (ew ▸ hw')]⟩
    · rintro ⟨o, ho, rfl⟩
      have ok : o.toZFSet ∈ S := by
        have : k.toZFSet ∈ S := by rw [e2]; exact k'.2
        exact t _ this _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ho)
      obtain ⟨y, hy⟩ := h2 ⟨_, ok⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans hk))
      have ey := ih o ho (ho.trans hk) y.1 hy
      rw [← ey]
      exact (R ⟨_, t _ hF _ hy⟩).mpr ⟨hy, ⟨_, ok⟩, y, by rw [← e2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ho, rfl⟩
  ext w
  rw [mem_fn]
  constructor
  · intro hw
    obtain ⟨k, hk, z, rfl⟩ := form hw
    exact ⟨k, hk, by rw [key k hk z hw]⟩
  · rintro ⟨k, hk, rfl⟩
    have mk : k.toZFSet ∈ S := t _ hJ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk)
    obtain ⟨z, hz⟩ := h2 ⟨_, mk⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk)
    rw [← key k hk z.1 hz]; exact hz

theorem sqn_fn {J : Ordinal.{u}} (hJ : J.toZFSet ∈ S) (hF : ∀ j ≤ J, fn (sq N) j ∈ S) : Sqn S N J.toZFSet (fn (sq N) J) := by
  constructor
  · rintro ⟨w, mw⟩ hw
    obtain ⟨j, hj, e⟩ := mem_fn.mp hw
    have e : w = ZFSet.pair j.toZFSet (sq N j) := e
    have mw' : ZFSet.pair j.toZFSet (sq N j) ∈ S := e ▸ mw
    refine ⟨⟨_, t _ hJ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)⟩, ⟨_, hF j hj.le⟩, ⟨sq N j, right_mem t mw'⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj, fun u => ?_, sq_eq N j, e⟩
    rw [mem_fn, mem_fn]
    constructor
    · rintro ⟨l, hl, e⟩
      have mu : ZFSet.pair l.toZFSet (sq N l) ∈ S := e ▸ u.2
      exact ⟨⟨l, hl.trans hj, e⟩, ⟨_, t _ hJ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hl.trans hj))⟩, ⟨_, right_mem t mu⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hl, e⟩
    · rintro ⟨⟨l, hl, e⟩, l', z, hl', e'⟩
      refine ⟨l, ?_, e⟩
      rw [e] at e'
      rw [← (pair_iff.mp e').1] at hl'
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp hl'
  · rintro ⟨k, mk⟩ hk
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
    have m : ZFSet.pair o.toZFSet (sq N o) ∈ fn (sq N) J := mem_fn.mpr ⟨o, ho, rfl⟩
    exact ⟨⟨_, right_mem t (t _ (hF J le_rfl) _ m)⟩, m⟩

omit t

/-- **The initial parts of the sequence are elements of L_δ[V].** -/
theorem fn_mem (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hν : ℵ₀ < ν) (κν : κ < ν.ord) {β : Ordinal.{u}} (βν : β < ν.ord) (hN : ∀ f ∈ Lev V ν.ord, N f ∈ Lev V β) (dN : Dl V (Lev V ν.ord) 2 fun v => (v 1).1 = N (v 0).1) :
    ∀ i < ν.ord, fn (sq N) i ∈ Lev V ν.ord := by
  have L : Order.IsSuccLimit ν.ord := isSuccLimit_ord hν.le
  have t := lev_transitive (V := V) ν.ord
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  intro hi
  have mi : i.toZFSet ∈ Lev V ν.ord := (ord_mem _ _).mpr hi
  have ih (j) (hj : j < i) := ih j hj (hj.trans hi)
  have mo {j} (hj : j < i) : j.toZFSet ∈ Lev V ν.ord := (ord_mem _ _).mpr (hj.trans hi)
  have ms {j} (hj : j < i) : sq N j ∈ Lev V β := by rw [sq_eq]; exact hN _ (ih j hj)
  obtain ⟨y, hy, ey⟩ := Dl.cut (V := V) (a := ν.ord) (Q := fun w => ∃ j F z : Lev V ν.ord, j.1 ∈ i.toZFSet ∧ Sqn (Lev V ν.ord) N j.1 F.1 ∧ z.1 = N F.1 ∧ w = ZFSet.pair j.1 z.1)
    (Df.ex (Q := fun (v : Fin 1 → Lev V ν.ord) (j : Lev V ν.ord) => ∃ F z : Lev V ν.ord, j.1 ∈ i.toZFSet ∧ Sqn (Lev V ν.ord) N j.1 F.1 ∧ z.1 = N F.1 ∧ (v 0).1 = ZFSet.pair j.1 z.1)
      (Df.ex (Q := fun (v : Fin 2 → Lev V ν.ord) (F : Lev V ν.ord) => ∃ z : Lev V ν.ord, (v 1).1 ∈ i.toZFSet ∧ Sqn (Lev V ν.ord) N (v 1).1 F.1 ∧ z.1 = N F.1 ∧ (v 0).1 = ZFSet.pair (v 1).1 z.1)
        (Df.ex (Q := fun (v : Fin 3 → Lev V ν.ord) (z : Lev V ν.ord) => (v 1).1 ∈ i.toZFSet ∧ Sqn (Lev V ν.ord) N (v 1).1 (v 2).1 ∧ z.1 = N (v 2).1 ∧ (v 0).1 = ZFSet.pair (v 1).1 z.1)
          ((Dl.memc mi 1).and (((dl_sqn t dN).rename ![1, 2]).and ((dN.rename ![2, 3]).and (Dl.pair t 0 1 3)))))))
  have e : y = fn (sq N) i := by
    ext w
    rw [ey, mem_fn]
    constructor
    · rintro ⟨-, ⟨j, mj⟩, F, z, hj, h1, h2, rfl⟩
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      have := sqn_unique t mj F.2 h1
      exact ⟨o, ho, by rw [h2, this, ← sq_eq N o]⟩
    · rintro ⟨j, hj, rfl⟩
      have m := lev_mono βν.le (ms hj)
      exact ⟨pair_lim L (mo hj) m, ⟨_, mo hj⟩, ⟨_, ih j hj⟩, ⟨_, m⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj, sqn_fn t (mo hj) fun l hl => ih l (hl.trans_lt hj), sq_eq N j, rfl⟩
  -- the elements are in one lower level
  let b := Order.succ (Order.succ (max i β))
  have hb : b < ν.ord := L.succ_lt (L.succ_lt (max_lt hi βν))
  rw [← e]
  refine acc_card hV hν κν b hb y hy fun w hw => ?_
  rw [e] at hw
  obtain ⟨j, hj, rfl⟩ := mem_fn.mp hw
  exact lev_pair ((ord_mem _ _).mpr (hj.trans_le (le_max_left _ _))) (lev_mono (le_max_right _ _) (ms hj))

end Rec
end Mny
end LogicUnity.CrossRepo.MainCoitPart
