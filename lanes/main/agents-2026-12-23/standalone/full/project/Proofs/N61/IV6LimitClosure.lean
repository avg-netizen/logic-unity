-- Origin: logic-lineages, module Proofs.N61.IV6LimitClosure; 147 of 175 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.EpsilonTriple
import Proofs.N61.IV6PathEquivalence

/-! # IV6LimitClosure

14 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`LimitClosedOrd`, `allEpsLevels`, `unboundedRowOne`, `level_antitone`, `level_succ_cofinal`, `nextEpsLevel`,
`nextEpsLevel_isLeast`, `unbounded_subset_all_levels`, `all_levels_eq_unbounded_of_closed`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

def LimitClosedOrd (S : Set Ord) : Prop :=
  ∀ a : Ord, 0<a → (∀ p<a, ∃ d<a, p<d ∧ d∈S) → a∈S

def allEpsLevels (R : Rows) : Set Ord := {a | ∀ n, a∈level R n}

def unboundedRowOne (R : Rows) : Set Ord := {a | ∀ c≥a, R 1 a c}

theorem level_antitone (R : Rows) : Antitone (level R) :=
  antitone_nat_of_succ_le (fun _ _ h => h.1)

theorem level_succ_cofinal {R : Rows} (hR : presents (· ≤ 1) true R) {n : ℕ} {a : Ord}
    (ha : a∈level R (n+1)) :
    ∀ p<a, ∃ d<a, p<d ∧ d∈level R n := by
  intro p hp
  obtain ⟨b,f,hf,hCert⟩ := level_has_certificate hR (n+1) ha
  obtain ⟨g,hp',hG⟩ := certificate_cofinal hR n hCert p (hf.symm ▸ hp)
  exact ⟨g 0,hf ▸ certificate_start_lt hG,hp',
    certificate_in_level hR n (zero_le.trans_lt hp') hG⟩

noncomputable def nextEpsLevel {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) (n : ℕ) : Ord :=
  let w := iv6_intersection_unbounded hR le_rfl a
  let W : (level R n ∩ Set.Ioi a).Nonempty := ⟨w.choose,w.choose_spec.2 n,w.choose_spec.1⟩
  (wellFounded_lt.has_min (level R n ∩ Set.Ioi a) W).choose

theorem nextEpsLevel_isLeast {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) (n : ℕ) :
    IsLeast (level R n ∩ Set.Ioi a) (nextEpsLevel hR a n) := by
  let w := iv6_intersection_unbounded hR le_rfl a
  let W : (level R n ∩ Set.Ioi a).Nonempty := ⟨w.choose,w.choose_spec.2 n,w.choose_spec.1⟩
  have H := (wellFounded_lt.has_min (level R n ∩ Set.Ioi a) W).choose_spec
  exact ⟨H.1,fun b hb => not_lt.mp (H.2 b hb)⟩

theorem nextEpsLevel_strictMono {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) :
    StrictMono (nextEpsLevel hR a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let b := nextEpsLevel hR a (n+1)
  have hb := (nextEpsLevel_isLeast hR a (n+1)).1
  obtain ⟨d,hd,hAd,hLevel⟩ := level_succ_cofinal hR (a := b) hb.1 a hb.2
  exact ((nextEpsLevel_isLeast hR a n).2 ⟨hLevel,hAd⟩).trans_lt hd

theorem all_levels_limit_closed {R : Rows} (hClosed : ∀ n, LimitClosedOrd (level R n)) :
    LimitClosedOrd (allEpsLevels R) := by
  intro a ha h n
  apply hClosed n a ha
  intro p hp
  obtain ⟨d,hd,hpd,hJ⟩ := h p hp
  exact ⟨d,hd,hpd,hJ n⟩

theorem all_levels_reach_next {R : Rows} (hR : presents (· ≤ 1) true R)
    (hClosed : ∀ n, LimitClosedOrd (level R n)) {a : Ord} (ha : a∈allEpsLevels R) :
    ∃ b, IsLeast (allEpsLevels R ∩ Set.Ioi a) b ∧ R 1 a b := by
  let g := nextEpsLevel hR a
  let b := ⨆ n, g n
  have hg := nextEpsLevel_strictMono hR a
  have hB (n : ℕ) : g n<b :=
    (hg (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup g (n+1))
  have hab : a<b := (nextEpsLevel_isLeast hR a 0).1.2.trans (hB 0)
  have hs (p : Ord) (hp : p<b) : ∃ n, p<g n := Ordinal.lt_iSup_iff.mp hp
  have hJB : b∈allEpsLevels R := by
    intro n
    apply hClosed n b (zero_le.trans_lt hab)
    intro p hp
    obtain ⟨s,hS⟩ := hs p hp
    let j := max s n
    have hGj : g j∈level R j := (nextEpsLevel_isLeast hR a j).1.1
    exact ⟨g j,hB j,hS.trans_le (hg.monotone (le_max_left _ _)),
      level_antitone R (le_max_right _ _) hGj⟩
  have hMin : IsLeast (allEpsLevels R ∩ Set.Ioi a) b := by
    refine ⟨⟨hJB,hab⟩,fun d hd => Ordinal.iSup_le (fun n => ?_)⟩
    exact (nextEpsLevel_isLeast hR a n).2 ⟨hd.1 n,hd.2⟩
  refine ⟨b,hMin,rowOne_right_at_limit hR le_rfl hab ?_ ?_⟩
  · intro p hp
    obtain ⟨n,hn⟩ := hs p hp
    exact ⟨g n,hB n,hn⟩
  · intro d hd hdb
    obtain ⟨n,hn⟩ := hs d hdb
    obtain ⟨_,c,hC,hR'⟩ := ha (n+1)
    have hE := hC.unique (nextEpsLevel_isLeast hR a n)
    have H : R 1 a (g n) := by
      change R 1 a (nextEpsLevel hR a n)
      rw [← hE]
      exact hR'
    exact rowOne_between hR le_rfl hd hn.le H

theorem last_closed_before {S : Set Ord} (hC : LimitClosedOrd S) {a p : Ord}
    (ha : a∈S) (hap : a≤p) :
    ∃ b, IsGreatest (S ∩ Set.Icc a p) b := by
  let X := S ∩ Set.Icc a p
  have hX : X.Nonempty := ⟨a,ha,le_rfl,hap⟩
  have hBound : BddAbove X := ⟨p,fun _ h => h.2.2⟩
  let b := sSup X
  have hB : a≤b := le_csSup hBound hX.some_mem |>.trans' (hX.some_mem.2.1)
  have hBp : b≤p := csSup_le hX (fun _ h => h.2.2)
  have hS : b∈S := by
    by_cases hMem : b∈X
    · exact hMem.1
    have h0 : 0<b := by
      by_contra! hZ
      have E : b=a := le_antisymm (hZ.trans zero_le) hB
      exact hMem (E.symm ▸ (show a∈X from ⟨ha,le_rfl,hap⟩))
    apply hC b h0
    intro q hq
    obtain ⟨d,hd,hQ⟩ := (lt_csSup_iff hBound hX).mp hq
    have hD : d<b := lt_of_le_of_ne (le_csSup hBound hd) (fun H => hMem (H ▸ hd))
    exact ⟨d,hD,hQ,hd.1⟩
  exact ⟨b,⟨hS,hB,hBp⟩,fun _ h => le_csSup hBound h⟩

theorem all_levels_subset_unbounded_of_closed {R : Rows} (hR : presents (· ≤ 1) true R)
    (hClosed : ∀ n, LimitClosedOrd (level R n)) :
    allEpsLevels R⊆unboundedRowOne R := by
  intro a ha c hc
  obtain ⟨b,hcb,hJB⟩ := iv6_intersection_unbounded hR le_rfl c
  have h : ∀ d : Ord, a≤d → d∈allEpsLevels R → R 1 a d := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro had hd
      rcases lt_or_eq_of_le had with hAD|rfl
      · by_contra H
        have hLim := epsilon_is_limit (hd 0)
        obtain ⟨p,hP,hAP,hBad⟩ : ∃ p<d, a≤p ∧ ¬R 1 a p := by
          by_contra! hh
          exact H (rowOne_right_at_limit hR le_rfl hAD
            (fun _ hp => hLim.isSuccPrelimit.lt_iff_exists_lt.mp hp) (fun x hx hXd => hh x hXd hx))
        have hCut (x : Ord) (hX : x∈allEpsLevels R) (hD : x<d) (hAX : a≤x) : x≤p := by
          by_contra! hLt
          exact hBad (rowOne_between hR le_rfl hAP hLt.le (ih x hD hAX hX))
        obtain ⟨e,hE⟩ := last_closed_before (all_levels_limit_closed hClosed) ha hAP
        have he := hE.1
        have hed := he.2.2.trans_lt hP
        have haE := he.2.1
        have hr := ih e hed haE he.1
        obtain ⟨u,hU,hReach⟩ := all_levels_reach_next hR hClosed he.1
        have hUD := hU.2 ⟨hd,hed⟩
        have hEq : u=d := by
          by_contra hu
          have hud := lt_of_le_of_ne hUD hu
          have hAP' : a≤u := haE.trans hU.1.2.le
          have huP := hCut u hU.1.1 hud hAP'
          exact hU.1.2.not_ge (hE.2 ⟨hU.1.1,hAP',huP⟩)
        exact H (rowOne_transitive hR le_rfl hr (hEq ▸ hReach))
      · exact row_reflexive hR Nat.one_pos le_rfl _
  exact rowOne_between hR le_rfl hc hcb.le (h b (hc.trans hcb.le) hJB)

theorem unbounded_subset_all_levels {R : Rows} (hR : presents (· ≤ 1) true R) :
    unboundedRowOne R⊆allEpsLevels R := by
  intro a ha n
  induction n with
  | zero =>
    have hA : 0<a := positive_of_strict_rowOne hR le_rfl (Order.lt_succ _) (ha _ (Order.le_succ _))
    exact (rowOne_double_iff hR hA).mp (ha _ le_self_add)
  | succ n ih =>
    let b := nextEpsLevel hR a n
    have hB := nextEpsLevel_isLeast hR a n
    exact ⟨ih,b,hB,ha _ hB.1.2.le⟩

theorem all_levels_eq_unbounded_of_closed {R : Rows} (hR : presents (· ≤ 1) true R)
    (hClosed : ∀ n, LimitClosedOrd (level R n)) :
    allEpsLevels R=unboundedRowOne R :=
  Set.Subset.antisymm (all_levels_subset_unbounded_of_closed hR hClosed) (unbounded_subset_all_levels hR)

end Proofs.N61
