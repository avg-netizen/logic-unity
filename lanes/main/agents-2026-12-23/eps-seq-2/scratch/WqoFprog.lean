import LogicUnity.CrossRepo.RoadCrossRootWqoFzeta
import LogicUnity.CrossRepo.RoadCrossRootToolRun

/-!
# CROSS-ROOT: the index of `ε_x[n]` as a program on names, for `x` below `ζ_0`

* `shiftIx w n`: a name computed from a name `w`; **`shiftIx_ord`**: `ε_x[n] = ε_(shiftIx w n)` if `w` names a limit `x < ζ_0`.
* `topN j`: names of `ε₀, ε_(ε₀), …`; `zetN`: a name of `ζ_0`, so the hypothesis `x < ζ_0` is decided by comparison. `last_parts`: the last part of a name is the last term.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (tower_succ zeta_rank)
variable {P : Pat} {x c e r : O} {n m k i j : ℕ} {u v w p : CNam}

theorem InCone.ordK (h : InCone P) : OrdK P := .path h.choose_spec

/-- The name of `t_j = tower (j+1)`: `ε₀, ε_(ε₀), …` -/
def topN (j : ℕ) : CNam := .ofTape (stem++freeB rootZero j) (free_zero.cone j).ordK
theorem ord_topN (j : ℕ) : (topN j).ord = Compose.tower (j+1) := by
  rw [topN,CNam.ord_ofTape _ (free_zero.rank j).rank,stair_tower,tower_succ]
/-- The name of `ζ_0`. -/
def zetN : CNam := .ofTape (stem++baseOne) baseOne_ok.2.ordK
theorem ord_zetN : zetN.ord = zet 0 := CNam.ord_ofTape _ baseOne_rank.rank

theorem dvd_parts : ∀ {l : List CNam}, (∀ q ∈ l, ∃ d : O, e ≤ d ∧ q.ord = ω^d) → (ω:O)^e ∣ l.sum.ord
  | [], _ => by rw [List.sum_nil,CNam.ord_zero]; exact dvd_zero _
  | q::l, h => by
    obtain ⟨d,le,hd⟩ := h q List.mem_cons_self
    rw [List.sum_cons,CNam.ord_add,hd]
    exact dvd_add (opow_dvd_opow _ le) (dvd_parts fun q m => h q (List.mem_cons_of_mem _ m))

/-- The last part of a name gives the last term of its rank. -/
theorem last_parts (h : w.parts.getLast? = some p) (hp : p.ord = ω^e) : LastTerm w.ord w.parts.dropLast.sum.ord e := by
  have q := List.dropLast_append_getLast? p h
  have is := w.parts_is
  rw [← q] at is
  refine ⟨?_,dvd_parts fun a m => ?_⟩
  · conv_lhs => rw [← w.parts_sum,← q,List.sum_append,List.sum_singleton,CNam.ord_add,hp]
  · obtain ⟨d,hd⟩ := CNam.indec_pow.mp (is.2 a (List.mem_append_left _ m))
    have l := (List.pairwise_append.mp is.1).2.2 a m p (List.mem_singleton.mpr rfl)
    rw [CNam.le_ord,hd,hp] at l
    exact ⟨d,(opow_le_opow_iff_right one_lt_omega0).mp l,hd⟩

theorem below_top (h : w < zetN) : ∃ j, w ≤ (topN j).mulW := by
  rw [CNam.lt_ord,ord_zetN] at h
  have : w.ord < ⨆ n : ℕ, Compose.tower n := by rw [Compose.tower_sup]; exact h
  obtain ⟨j,l⟩ := Ordinal.lt_iSup_iff.mp this
  refine ⟨j,?_⟩
  rw [CNam.le_ord,CNam.ord_mulW,ord_topN]
  exact (l.le.trans (Compose.tower_strict (Nat.lt_succ_self j)).le).trans (Ordinal.le_mul_left _ omega0_pos)

theorem top_strict (h : i < j) : Compose.tower (i+1)*ω < Compose.tower (j+1)*ω := by
  have q : ∀ k, Compose.tower (k+1)*ω = (ω:O)^(Compose.tower (k+1)+1) := fun k => by rw [opow_add_one,tower_succ,eps_pow]
  rw [q,q]
  refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
  have k : Compose.tower (i+1) < Compose.tower (j+1) := Compose.tower_strict (Nat.succ_lt_succ h)
  simpa only [Order.succ_eq_add_one] using Order.succ_lt_succ k

/-- The least `j` with `w ≤ t_j·ω`. -/
def topIx (w : CNam) (h : w < zetN) : ℕ := Nat.find (below_top h)

/-- **The index program**: `ε_x[n] = ε_(shiftIx x n)` for limits `x < ζ_0`. -/
def shiftIx (w : CNam) (n : ℕ) : CNam :=
  if w.parts.getLast? = some CNam.omW then w.parts.dropLast.sum+CNam.powW (2^(n+1)-1)
  else if h : w < zetN then if w = (topN (topIx w h)).mulW then (2^(n+1)+1) • topN (topIx w h) else CNam.fs w n
  else CNam.fs w n

theorem shiftIx_ord (hw : w < zetN) (hl : w.kindC = .limit) (eu : u.ord = ε_ w.ord) (n : ℕ) : (CNam.fs u n).ord = ε_ (shiftIx w n).ord := by
  have lt : w.ord < zet 0 := by rw [← ord_zetN]; exact hw
  have w0 : w ≠ 0 := (CNam.limit_iff.mp hl).1
  have ne : w.parts ≠ [] := fun z => w0 (by rw [← w.parts_sum,z]; rfl)
  obtain ⟨p,hp⟩ : ∃ p, w.parts.getLast? = some p := ⟨_,List.getLast?_eq_some_getLast ne⟩
  obtain ⟨e,pe⟩ := CNam.indec_pow.mp (w.parts_is.2 p (List.mem_of_getLast? hp))
  have t := last_parts hp pe
  have e0 : e ≠ 0 := by
    rintro rfl
    have l : Order.IsSuccLimit w.ord := (w.kindC_spec _).mp hl
    rw [t.1,opow_zero,← Order.succ_eq_add_one] at l
    exact Order.not_isSuccLimit_succ _ l
  rw [shiftIx]
  split_ifs with a b
  · obtain rfl := Option.some.inj (hp.symm.trans a)
    obtain rfl : e = ω := (opow_right_inj one_lt_omega0).mp (pe.symm.trans CNam.ord_omW)
    rw [(fs_eps_drop lt t rfl eu n).1,CNam.ord_add,CNam.ord_powW]
  · have q : w.ord = Compose.tower (topIx w hw+1)*ω := by conv_lhs => rw [b,CNam.ord_mulW,ord_topN]
    rw [(fs_eps_jump _ q (q ▸ eu) n).1,CNam.ord_nsmul,ord_topN]
  · refine fs_eps_rule lt t e0 ?_ (fun j q => b ?_) rfl eu n
    · rintro rfl; exact a (hp.trans (congrArg some (CNam.ord_inj (pe.trans CNam.ord_omW.symm))))
    · have k : w = (topN j).mulW := CNam.ord_inj (by rw [q,CNam.ord_mulW,ord_topN])
      have m : topIx w hw = j := by
        refine le_antisymm (Nat.find_min' _ k.le) ?_
        by_contra l
        rw [not_le] at l
        have s := Nat.find_spec (below_top hw)
        change w ≤ (topN (topIx w hw)).mulW at s
        rw [CNam.le_ord,q,CNam.ord_mulW,ord_topN] at s
        exact absurd s (not_le.mpr (top_strict l))
      rw [m]; exact k

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.last_parts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.shiftIx_ord
