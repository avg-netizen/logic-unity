import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyRec
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyBound

/-!
# The sets of rank < κ, listed inside L[V]

V = `fam U`, U a normal measure on all subsets of κ. `exists_enum`: **for each d there is a function in L[V] from κ onto the set of the elements of L_d[V] of rank < κ.**
It is defined by recursion: the next value is the first element, by rank and then by the definable well-order of a level, that is not a value so far. Fewer than κ sets have rank < ξ, if ξ < κ, so each element has its turn before κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz pair_iff)
open Sam (fam)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Mny

/-- A cardinal above given ordinals, closed under successors. -/
theorem exists_big (a b c d : Ordinal.{u}) : ∃ ν : Cardinal.{u}, ℵ₀ < ν ∧ (∀ x < ν, Order.succ x < ν) ∧ a < ν.ord ∧ b < ν.ord ∧ c < ν.ord ∧ d < ν.ord := by
  obtain ⟨μ, h1, h2⟩ := exists_limit (max ℵ₀ (max (max a.card b.card) (max c.card d.card)))
  refine ⟨μ, (le_max_left _ _).trans_lt h1, h2, lt_ord.mpr (lt_of_le_of_lt ?_ h1), lt_ord.mpr (lt_of_le_of_lt ?_ h1), lt_ord.mpr (lt_of_le_of_lt ?_ h1), lt_ord.mpr (lt_of_le_of_lt ?_ h1)⟩ <;> simp

section Enum
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}}

/-- x is not a value of f, and it is in A. -/
def Fr (A f x : ZFSet.{u}) : Prop := x ∈ A ∧ ¬ ∃ l, ZFSet.pair l x ∈ f

/-- x is the first one, for the order Q. -/
def Ft (Q : ZFSet.{u} → ZFSet.{u} → Prop) (A f x : ZFSet.{u}) : Prop := Fr A f x ∧ ∀ x', Fr A f x' → x' = x ∨ Q x x'

open Classical in
/-- The next value. -/
noncomputable def nxt (Q : ZFSet.{u} → ZFSet.{u} → Prop) (A f : ZFSet.{u}) : ZFSet.{u} := if h : ∃ x, Ft Q A f x then h.choose else ∅

theorem nxt_iff {Q : ZFSet.{u} → ZFSet.{u} → Prop} {A f : ZFSet.{u}} (as : ∀ x ∈ A, ∀ y ∈ A, Q x y → ¬ Q y x) {v : ZFSet.{u}} : v = nxt Q A f ↔ Ft Q A f v ∨ (¬ ∃ x, Ft Q A f x) ∧ v = ∅ := by
  have un {x y} (h : Ft Q A f x) (h' : Ft Q A f y) : x = y := by
    rcases h.2 y h'.1 with e | q
    · exact e.symm
    · rcases h'.2 x h.1 with e | q'
      · exact e
      · exact absurd q' (as x h.1.1 y h'.1.1 q)
  by_cases h : ∃ x, Ft Q A f x
  · rw [nxt, dif_pos h]
    exact ⟨fun e => .inl (e ▸ h.choose_spec), fun k => k.elim (fun k => un k h.choose_spec) fun k => absurd h k.1⟩
  · rw [nxt, dif_neg h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun k => k.elim (fun k => absurd ⟨_, k⟩ h) fun k => k.2⟩

end Enum

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

theorem kap_lim (U : NormalMeasure Ω) : Order.IsSuccLimit (typeLT Ω) := by obtain ⟨θ, r, hθ, eθ⟩ := fam_card U; rw [← eθ]; exact isSuccLimit_ord hθ.le

theorem om_kap (U : NormalMeasure Ω) : ω < typeLT Ω := by obtain ⟨θ, r, hθ, eθ⟩ := fam_card U; rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr hθ

/-- The elements of L_d[V] of rank < κ are a set of L[V]. -/
theorem exists_low (d : Ordinal.{u}) : ∃ E, ∃ A ∈ Lev (fam U) E, ∀ x, x ∈ A ↔ x ∈ Lev (fam U) d ∧ x.rank < typeLT Ω := by
  obtain ⟨E, F, hF, eF⟩ := rank_graph (fam_normal U 0).sub d
  obtain ⟨ν, ν0, νs, h1, h2, h3, -⟩ := exists_big E d (typeLT Ω) 0
  have L : Order.IsSuccLimit ν.ord := isSuccLimit_ord ν0.le
  have t := lev_transitive (V := fam U) ν.ord
  have mF := lev_mono h1.le hF
  obtain ⟨A, hA, eA⟩ := Dl.cut (V := fam U) (a := ν.ord) (Q := fun x => ∃ o : Lev (fam U) ν.ord, o.1 ∈ (typeLT Ω).toZFSet ∧ ZFSet.pair x o.1 ∈ F)
    (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) ν.ord) (o : Lev (fam U) ν.ord) => o.1 ∈ (typeLT Ω).toZFSet ∧ ZFSet.pair (v 0).1 o.1 ∈ F)
      ((Dl.memc ((ord_mem _ _).mpr h3) 1).and (((Dl.at t (2 : Fin 3) 0 1).fix (⟨F, mF⟩ : Lev (fam U) ν.ord)).congr fun v => Iff.rfl)))
  refine ⟨_, A, hA, fun x => (eA x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, o, ho, h⟩
    obtain ⟨u, hu, e⟩ := (eF _).mp h
    obtain ⟨rfl, e⟩ := pair_iff.mp e
    rw [e] at ho
    exact ⟨hu, Ordinal.toZFSet_mem_toZFSet_iff.mp ho⟩
  · rintro ⟨hx, r⟩
    exact ⟨lev_mono h2.le hx, ⟨x.rank.toZFSet, (ord_mem _ _).mpr (r.trans h3)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr r, (eF _).mpr ⟨x, hx, rfl⟩⟩

/-- **A function in L[V] from κ onto the elements of L_d[V] of rank < κ.** -/
theorem exists_enum {d : Ordinal.{u}} (d0 : 0 < d) : ∃ (E : Ordinal.{u}) (s : Ordinal.{u} → ZFSet.{u}), fn s (typeLT Ω) ∈ Lev (fam U) E ∧ (∀ a, s a ∈ Lev (fam U) d ∧ (s a).rank < typeLT Ω) ∧
    ∀ x ∈ Lev (fam U) d, x.rank < typeLT Ω → ∃ a < typeLT Ω, s a = x := by
  have hV := (fam_normal U 0).sub
  have Lκ := kap_lim U
  obtain ⟨E1, F, hF, eF⟩ := rank_graph hV d
  obtain ⟨E2, A, hA, eA⟩ := exists_low U d
  obtain ⟨ν, ν0, νs, h1, h2, h3, h4⟩ := exists_big E1 E2 (typeLT Ω) d
  have hE := (long_card ν0 νs h3).ample
  have L : Order.IsSuccLimit ν.ord := isSuccLimit_ord ν0.le
  have t := lev_transitive (V := fam U) ν.ord
  have mF := lev_mono h1.le hF
  have mA := lev_mono h2.le hA
  obtain ⟨R, ⟨φ, hφ⟩, w⟩ := Tru.exists_wo.{u}
  obtain ⟨ρ, ri, hρ⟩ := w (fam U) (typeLT Ω) ν.ord hE h3 (fam_normal U _)
  let S := Lev (fam U) ν.ord
  -- the order: by rank, then by the well-order of the level
  let Q (x y : ZFSet.{u}) : Prop := (∃ o o' : S, ZFSet.pair x o.1 ∈ F ∧ ZFSet.pair y o'.1 ∈ F ∧ o.1 ∈ o'.1) ∨ (∃ o : S, ZFSet.pair x o.1 ∈ F ∧ ZFSet.pair y o.1 ∈ F) ∧ ∃ (hx : x ∈ S) (hy : y ∈ S), R (fam U) ν.ord ![⟨x, hx⟩, ⟨y, hy⟩]
  have up {x} (h : x ∈ A) : x ∈ S := t _ mA _ h
  have Fr' {x o : ZFSet.{u}} (h : ZFSet.pair x o ∈ F) : o = x.rank.toZFSet := by
    obtain ⟨u, -, e⟩ := (eF _).mp h; obtain ⟨rfl, e⟩ := pair_iff.mp e; exact e
  have Fm {x} (h : x ∈ A) : ZFSet.pair x x.rank.toZFSet ∈ F := (eF _).mpr ⟨x, ((eA x).mp h).1, rfl⟩
  have ro {x} (h : x ∈ A) : x.rank.toZFSet ∈ S := right_mem t (t _ mF _ (Fm h))
  have Qi {x y} (hx : x ∈ A) (hy : y ∈ A) : Q x y ↔ x.rank < y.rank ∨ x.rank = y.rank ∧ ρ ⟨x, up hx⟩ < ρ ⟨y, up hy⟩ := by
    constructor
    · rintro (⟨o, o', k1, k2, k3⟩ | ⟨⟨o, k1, k2⟩, _, _, k3⟩)
      · rw [Fr' k1, Fr' k2] at k3; exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mp k3)
      · exact .inr ⟨Ordinal.toZFSet_injective ((Fr' k1).symm.trans (Fr' k2)), (hρ _ _).mp k3⟩
    · rintro (k | ⟨k, k'⟩)
      · exact .inl ⟨⟨_, ro hx⟩, ⟨_, ro hy⟩, Fm hx, Fm hy, Ordinal.toZFSet_mem_toZFSet_iff.mpr k⟩
      · exact .inr ⟨⟨⟨_, ro hx⟩, Fm hx, by have := Fm hy; rwa [← k] at this⟩, up hx, up hy, (hρ _ _).mpr k'⟩
  have as : ∀ x ∈ A, ∀ y ∈ A, Q x y → ¬ Q y x := fun x hx y hy h h' => by
    rcases (Qi hx hy).mp h with h | ⟨h, k⟩ <;> rcases (Qi hy hx).mp h' with h' | ⟨h', k'⟩
    · exact lt_asymm h h'
    · exact h.ne' h'
    · exact h'.ne' h
    · exact lt_asymm k k'
  -- a first element exists
  have ex (f : ZFSet.{u}) (h : ∃ x, Fr A f x) : ∃ x, Ft Q A f x := by
    have w : WellFounded fun x y : A.toSet => toLex (x.1.rank, ρ ⟨x.1, up x.2⟩) < toLex (y.1.rank, ρ ⟨y.1, up y.2⟩) := InvImage.wf (fun x : A.toSet => toLex (x.1.rank, ρ ⟨x.1, up x.2⟩)) wellFounded_lt
    obtain ⟨x, hx⟩ := h
    obtain ⟨⟨m, mA⟩, hm, mn⟩ := w.has_min {x | Fr A f x.1} ⟨⟨x, hx.1⟩, hx⟩
    refine ⟨m, hm, fun x' hx' => ?_⟩
    have := not_lt.mp (mn ⟨x', hx'.1⟩ hx')
    rcases this.lt_or_eq with l | e
    · exact .inr ((Qi mA hx'.1).mpr (Prod.Lex.toLex_lt_toLex.mp l))
    · have e : (m.rank, ρ ⟨m, up mA⟩) = (x'.rank, ρ ⟨x', up hx'.1⟩) := toLex.injective e
      exact .inl (congrArg Subtype.val (ri (Prod.mk.inj e).2)).symm
  -- definability
  have dQ : Dl (fam U) S 2 fun v => Q (v 0).1 (v 1).1 := by
    have at' {n : ℕ} (i j : Fin n) : Dl (fam U) S n fun v => ZFSet.pair (v i).1 (v j).1 ∈ F :=
      ((Dl.at t (Fin.last n) i.castSucc j.castSucc).fix (⟨F, mF⟩ : S)).congr fun v => by simp
    refine Df.or ?_ (Df.and ?_ ?_)
    · exact Df.ex (Q := fun (v : Fin 2 → S) (o : S) => ∃ o' : S, ZFSet.pair (v 0).1 o.1 ∈ F ∧ ZFSet.pair (v 1).1 o'.1 ∈ F ∧ o.1 ∈ o'.1)
        (Df.ex (Q := fun (v : Fin 3 → S) (o' : S) => ZFSet.pair (v 0).1 (v 2).1 ∈ F ∧ ZFSet.pair (v 1).1 o'.1 ∈ F ∧ (v 2).1 ∈ o'.1) ((at' 0 2).and ((at' 1 3).and (Dl.mem 2 3))))
    · exact Df.ex (Q := fun (v : Fin 2 → S) (o : S) => ZFSet.pair (v 0).1 o.1 ∈ F ∧ ZFSet.pair (v 1).1 o.1 ∈ F) ((at' 0 2).and (at' 1 2))
    · refine (Dl.form φ).congr fun v => ?_
      constructor
      · rintro ⟨_, _, k⟩
        refine (hφ _ _ L v).mp ?_
        convert k using 1; funext i; fin_cases i <;> rfl
      · intro k
        refine ⟨(v 0).2, (v 1).2, ?_⟩
        convert (hφ _ _ L v).mpr k using 1; funext i; fin_cases i <;> rfl
  have dFr : Dl (fam U) S 2 fun v => Fr A (v 0).1 (v 1).1 := by
    refine ((Dl.memc mA 1).and (Df.not (Df.ex (Q := fun (v : Fin 2 → S) (l : S) => ZFSet.pair l.1 (v 1).1 ∈ (v 0).1) (Dl.at t 0 2 1)))).congr fun v => ?_
    refine and_congr_right fun _ => not_congr ⟨fun ⟨l, h⟩ => ⟨⟨l, ?_⟩, h⟩, fun ⟨l, h⟩ => ⟨l.1, h⟩⟩
    have h1 := t _ (v 0).2 _ h
    have h2 : ({l} : ZFSet.{u}) ∈ S := t _ h1 _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
    exact t _ h2 _ (ZFSet.mem_singleton.mpr rfl)
  have dFt : Dl (fam U) S 2 fun v => Ft Q A (v 0).1 (v 1).1 := by
    refine (dFr.and (Df.all (Q := fun (v : Fin 2 → S) (x' : S) => Fr A (v 0).1 x'.1 → x'.1 = (v 1).1 ∨ Q (v 1).1 x'.1) ((dFr.rename ![0, 2]).imp ((Dl.eq 2 1).or (dQ.rename ![1, 2]))))).congr fun v => ?_
    exact and_congr_right fun _ => ⟨fun h x' hx' => h x'.1 hx', fun h x' hx' => h ⟨x', up hx'.1⟩ hx'⟩
  have dN : Dl (fam U) S 2 fun v => (v 1).1 = nxt Q A (v 0).1 := by
    have m0 : (∅ : ZFSet.{u}) ∈ S := by simpa using (ord_mem (V := fam U) ν.ord 0).mpr L.bot_lt
    refine (dFt.or ((Df.not (Df.ex (Q := fun (v : Fin 2 → S) (x : S) => Ft Q A (v 0).1 x.1) (dFt.rename ![0, 2]))).and (Dl.eqc m0 1))).congr fun v => ?_
    refine (nxt_iff as).trans (or_congr Iff.rfl (and_congr_left fun _ => not_congr ⟨fun ⟨x, h⟩ => ⟨⟨x, up h.1.1⟩, h⟩, fun ⟨x, h⟩ => ⟨x.1, h⟩⟩))
  have val (f : ZFSet.{u}) : nxt Q A f ∈ Lev (fam U) d ∧ (nxt Q A f).rank < typeLT Ω := by
    rcases (nxt_iff (f := f) as).mp rfl with h | ⟨-, h⟩
    · exact (eA _).mp h.1.1
    · rw [h, ZFSet.rank_empty]
      exact ⟨by simpa using (ord_mem (V := fam U) d 0).mpr d0, Lκ.bot_lt⟩
  refine ⟨ν.ord, sq (nxt Q A), fn_mem hV ν0 h3 h4 (fun f _ => (val f).1) dN _ h3, fun a => by rw [sq_eq]; exact val _, fun x hx hr => ?_⟩
  by_contra no
  push Not at no
  have xA : x ∈ A := (eA x).mpr ⟨hx, hr⟩
  have st (a : Ordinal.{u}) (ha : a < typeLT Ω) : Ft Q A (fn (sq (nxt Q A)) a) (sq (nxt Q A) a) := by
    have fr : Fr A (fn (sq (nxt Q A)) a) x := ⟨xA, fun ⟨l, h⟩ => by
      obtain ⟨j, hj, e⟩ := mem_fn.mp h
      exact no j (hj.trans ha) (pair_iff.mp e).2.symm⟩
    rcases (nxt_iff (f := fn (sq (nxt Q A)) a) as).mp (sq_eq _ a) with h | ⟨h, -⟩
    · exact h
    · exact absurd (ex _ ⟨x, fr⟩) h
  have le (a : Ordinal.{u}) (ha : a < typeLT Ω) : (sq (nxt Q A) a).rank ≤ x.rank := by
    have fr : Fr A (fn (sq (nxt Q A)) a) x := ⟨xA, fun ⟨l, h⟩ => by
      obtain ⟨j, hj, e⟩ := mem_fn.mp h
      exact no j (hj.trans ha) (pair_iff.mp e).2.symm⟩
    rcases (st a ha).2 x fr with e | q
    · exact absurd e.symm (no a ha)
    · rcases (Qi (st a ha).1.1 xA).mp q with h | h
      · exact h.le
      · exact h.1.le
  have inj {a b : Ordinal.{u}} (hb : b < typeLT Ω) (l : a < b) : sq (nxt Q A) a ≠ sq (nxt Q A) b := fun e =>
    (st b hb).1.2 ⟨a.toZFSet, mem_fn.mpr ⟨a, l, by rw [e]⟩⟩
  -- too many sets of small rank
  obtain ⟨θ, I, eθ⟩ := fam_inacc U
  have c1 : #(Iio (typeLT Ω)) ≤ #((ZFSet.vonNeumann (Order.succ x.rank) : ZFSet.{u}) : Set ZFSet.{u}) :=
    Cardinal.mk_le_of_injective (f := fun a => ⟨sq (nxt Q A) a.1, ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le a.1 a.2))⟩) fun a b e => by
      have e := congrArg Subtype.val e
      rcases lt_trichotomy a.1 b.1 with l | l | l
      · exact absurd e (inj b.2 l)
      · exact Subtype.ext l
      · exact absurd e.symm (inj a.2 l)
  have c2 : #((ZFSet.vonNeumann (Order.succ x.rank) : ZFSet.{u}) : Set ZFSet.{u}) = Cardinal.lift.{u+1} (preBeth (Order.succ x.rank)) := by
    rw [← ZFSet.card_vonNeumann]; exact ZFSet.cardinalMk_coe_sort (x := ZFSet.vonNeumann (Order.succ x.rank))
  rw [Cardinal.mk_Iio_ordinal, c2, Cardinal.lift_le, ← eθ, Cardinal.card_ord] at c1
  refine absurd c1 (not_le.mpr ?_)
  rw [← I.preBeth_ord, preBeth_lt_preBeth, eθ]
  exact Lκ.succ_lt hr

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
