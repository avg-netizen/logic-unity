-- Origin: logic-lineages, module Proofs.Dec9.IV6HereditaryMarkerTransport; 86 of 109 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6ScaleShortening
import Proofs.Dec9.IV6HereditaryFiniteTraces

/-! # IV6HereditaryMarkerTransport

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`terminal_profile_transport_anywhere`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

universe u

set_option maxHeartbeats 7000000

namespace EpsTerm

variable {ι : Type u}

private def doubleAtom (i : ι) : EpsTerm ι := .node (.eps i) 2 .zero

private theorem doubleAtom_valid (f : ι→Ord) (i : ι) : (doubleAtom i).Valid f :=
  ⟨trivial,trivial,by decide,opow_pos _ omega0_pos,by simp⟩

private theorem doubleAtom_val (f : ι→Ord) {i : ι} (e : (ω : Ord)^f i = f i) :
    (doubleAtom i).val f = f i+f i := by
  change (ω : Ord)^f i*(2 : ℕ)+0 = f i+f i
  rw [e,Nat.cast_ofNat,←one_add_one_eq_two,mul_add,mul_one,add_zero]

private theorem view_head_at_least {f : ι→Ord} {t : EpsTerm ι} (V : View f t)
    {a : Ord} (ae : (ω : Ord)^a = a) (ac : a ≤ t.val f) : a ≤ t.head.val f := by
  by_contra! h
  have L := (epsilon_is_limit ae).isSuccPrelimit.succ_lt h
  have lt := (Ordinal.isNormal_opow one_lt_omega0).strictMono L
  have H := (omega_term_lt_next_head (t.head.val f) t.coeff V.tail_lt).trans (lt.trans_eq ae)
  rw [←V.shape] at H
  exact H.not_ge ac

private theorem markerClosed_of_view {f : ι→Ord} {t : EpsTerm ι}
    (V : View f t)
    (bound : (ω : Ord)^t.head.val f+trailingPower (t.head.val f) ≤ t.val f) (a : Ord) (ap : 0 < a) :
    MarkerClosed a (t.val f) := by
  intro s ax sc
  have sp : 0 < s := by
    by_contra! z
    have e : s = 0 := le_antisymm z zero_le
    rw [e,opow_zero] at ax
    exact ax.not_ge (Order.one_le_iff_pos.mpr ap)
  have hi := omega_term_lt_next_head (t.head.val f) t.coeff V.tail_lt
  rw [←V.shape] at hi
  have hs : s ≤ t.head.val f := Order.lt_succ_iff.mp
    ((Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (sc.trans_lt hi))
  rcases hs.eq_or_lt with e|lt
  · exact e.symm ▸ bound
  · have A := (Ordinal.isNormal_opow one_lt_omega0).strictMono lt
    have B := (trailingPower_le sp).trans_lt ((right_le_opow _ one_lt_omega0).trans_lt A)
    exact ((isPrincipal_add_omega0_opow (t.head.val f)) A B).le.trans V.pow_le

theorem terminal_profile_transport_anywhere [LinearOrder ι] {R : Rows}
    (hR : presents (· ≤ 1) true R) (t : EpsTerm ι) (i : ι)
    {f g : ι→Ord} (fm : StrictMono f) (gm : StrictMono g)
    (fe : ∀ i,(ω : Ord)^f i = f i) (ge : ∀ i,(ω : Ord)^g i = g i)
    (tf : t.Valid f) (tg : t.Valid g)
    (cap : RowOneExactCap R (f i) (t.val f)) :
    g i+g i ≤ t.val g ∧ MarkerClosed (g i) (t.val g) := by
  have ap := epsilon_pos (fe i)
  have gp := epsilon_pos (ge i)
  have two : f i+f i ≤ t.val f := (cap.2 _ le_self_add).mp
    ((rowOne_double_iff hR ap).mpr (fe i))
  have dt : g i+g i ≤ t.val g := by
    have E := (lt_transport fm gm fe ge tf (doubleAtom_valid f i) tg (doubleAtom_valid g i)).not
    rw [doubleAtom_val f (fe i),doubleAtom_val g (ge i),not_lt,not_lt] at E
    exact E.mp two
  have ne : t≠.zero := fun z=>
    ap.not_ge (by simpa only [z,val] using cap.1)
  have F := view fe tf ne
  have G := view ge tg ne
  have fh := view_head_at_least F (fe i) cap.1
  have gh := view_head_at_least G (ge i) (le_self_add.trans dt)
  have fp : 0 < t.head.val f := ap.trans_le fh
  have gl : 0 < t.head.val g := gp.trans_le gh
  have fMark : (ω : Ord)^t.head.val f+trailingPower (t.head.val f) ≤ t.val f := by
    rcases fh.eq_or_lt with eq|lt
    · rw [←eq,fe i]
      have tail : trailingPower (f i) = f i := by
        apply le_antisymm (trailingPower_le ap)
        exact (powOmega_dvd_trailingPower_iff ap (f i)).mp (by rw [fe i])
      rw [tail]
      exact two
    · exact Proofs.Dec9.IV6.exactCap_markerClosed_unrestricted hR (fe i) cap _ ((fe i).symm.trans_lt
        ((Ordinal.isNormal_opow one_lt_omega0).strictMono lt)) F.pow_le
  have gMark : (ω : Ord)^t.head.val g+trailingPower (t.head.val g) ≤ t.val g := by
    by_cases one : t.coeff = 1
    · have fL : trailingPower (t.head.val f) ≤ t.tail.val f := by
        rw [F.shape,one,Nat.cast_one,mul_one] at fMark
        exact (Ordinal.isNormal_add_right _).strictMono.le_iff_le.mp fMark
      obtain ⟨fOK,fEq⟩ := trailingCode_spec fe t.head F.head_ok fp
      obtain ⟨gOK,gEq⟩ := trailingCode_spec ge t.head G.head_ok gl
      have compare := (lt_transport fm gm fe ge F.tail_ok fOK G.tail_ok gOK).not
      rw [not_lt,not_lt,fEq,gEq] at compare
      rw [G.shape,one,Nat.cast_one,mul_one]
      exact (Ordinal.isNormal_add_right _).monotone (compare.mp fL)
    · let Q := (ω : Ord)^t.head.val g
      have n2 : 2 ≤ t.coeff := by have p := G.coeff_pos; omega
      have N : (2 : Ord) ≤ t.coeff := by exact_mod_cast n2
      have L := (scale_double_le (opow_pos (t.head.val g) omega0_pos) N).trans
        (show Q*(t.coeff : Ord) ≤ t.val g by rw [G.shape]; exact le_self_add)
      exact ((Ordinal.isNormal_add_right Q).monotone
        ((trailingPower_le gl).trans (right_le_opow _ one_lt_omega0))).trans L
  exact ⟨dt,markerClosed_of_view G gMark (g i) gp⟩

end EpsTerm

end Proofs.Dec8
