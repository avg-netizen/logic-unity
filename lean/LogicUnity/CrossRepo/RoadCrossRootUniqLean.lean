import LogicUnity.CrossRepo.RoadCrossRootUniqWay
/-!
# A lean script for pointer words

`Script.process` copies the exponent of an inner loop into both parts of a selection, so the number of
letters of `read i w` can exceed the length of `w`. If a letter of the cut is live in the inner loop, the
exponent in the remaining part is absorbed by the repetition that follows. `leanR` leaves it out: it has the
same value under every interpretation (`leanR_eval`) and at most as many letters as the word (`leanR_wt`).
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
open PointerCover.Stack.Script (eval)
open PointerCover.Stack.Flow

local notation "Scr" => PointerCover.Stack.Script

/-- The number of letters of a script. -/
def wt : Scr → ℕ
  | .nil => 0
  | .say _ => 1
  | .seq s t => wt s+wt t
  | .loop s a => wt s+wt a

/-- The part of the cut `i`, without dead loops. -/
def cutL (i : ℕ) : Scr → Scr
  | .nil => .nil
  | .say p => if p = i then .say p else .nil
  | .seq s t => .seq (cutL i s) (cutL i t)
  | .loop s a => if (Script.select i true s).live then .loop (cutL i s) a else .nil

/-- The remaining part, without the exponents of loops that contain the cut. -/
def restL (i : ℕ) : Scr → Scr
  | .nil => .nil
  | .say p => if p = i then .nil else .say p
  | .seq s t => .seq (restL i s) (restL i t)
  | .loop s a => if (Script.select i true s).live then restL i s else .loop (restL i s) a

theorem split_wt (i : ℕ) : ∀ s : Scr, wt (cutL i s)+wt (restL i s) ≤ wt s
  | .nil => le_rfl
  | .say p => by by_cases h : p = i <;> simp [cutL,restL,h,wt]
  | .seq s t => by
    have := split_wt i s
    have := split_wt i t
    simp only [cutL,restL,wt]; omega
  | .loop s a => by
    have := split_wt i s
    simp only [cutL,restL]
    split_ifs <;> simp only [wt] <;> omega

theorem cutL_size (i : ℕ) : ∀ s : Scr, (cutL i s).size = (Script.select i true s).size
  | .nil => rfl
  | .say p => by by_cases h : p = i <;> simp [cutL,Script.select,h]
  | .seq s t => by simp only [cutL,Script.select,Script.size,cutL_size i s,cutL_size i t]
  | .loop s a => by
    simp only [cutL,Script.select]
    split_ifs with h
    · simp only [Script.size,cutL_size i s]
    · simp only [Script.size]
      rw [(PointerCover.Stack.Script.dead _).mp (Bool.eq_false_iff.mpr h),zero_mul]

section Values
variable {X : Type 1} [PartialOrder X] [PointerCover.Stack.Flow X] {ρ : ℕ → X}

theorem restL_dead (i : ℕ) : ∀ s : Scr, (Script.select i true s).live = false →
    eval ρ (restL i s) = eval ρ (Script.select i false s)
  | .nil, _ => rfl
  | .say p, h => by
    by_cases e : p = i
    · simp [Script.select,e,Script.live] at h
    · simp [restL,Script.select,e]
  | .seq s t, h => by
    simp only [Script.select,Script.live,Bool.or_eq_false_iff] at h
    simp only [restL,Script.select,eval,restL_dead i s h.1,restL_dead i t h.2]
  | .loop s a, h => by
    simp only [Script.select,Script.live] at h
    simp only [restL,h,Script.select,eval,restL_dead i s h,Bool.false_eq_true,if_false]

theorem up_nil (x : X) : up x 0 = x := by rw [up,opow_zero,PointerCover.Stack.rep_one]

theorem up_big (x : X) (a : O) : x ≤ up x a := PointerCover.Stack.single x (opow_pos _ omega0_pos)

theorem restL_le (i : ℕ) : ∀ s : Scr, eval ρ (restL i s) ≤ eval ρ (Script.select i false s)
  | .nil => le_rfl
  | .say p => by by_cases e : p = i <;> simp [restL,Script.select,e]
  | .seq s t => mono (restL_le i s) (restL_le i t)
  | .loop s a => by
    simp only [restL]
    split_ifs with h
    · exact (restL_le i s).trans (up_big _ _)
    · exact PointerCover.Stack.up_le (restL_le i s) le_rfl

theorem up_up (x : X) (a b : O) : up (up x a) b = up x (a+b) := by
  rw [up,up,up,← PointerCover.Stack.rep_mul,opow_add]

theorem addSelf (x : O) : x+x = x*((2:ℕ):O) := by
  rw [show ((2:ℕ):O) = 1+1 by norm_num,mul_add,mul_one]

theorem pair_le (x y : X) {a b m : O} (ha : a ≤ m) (hb : b ≤ m) :
    cat (up x a) (up y b) ≤ up (cat x y) (m+1) := by
  have u : up x a ≤ up (cat x y) m := PointerCover.Stack.up_le (PointerCover.Stack.first _ _) ha
  have v : up y b ≤ up (cat x y) m := PointerCover.Stack.up_le (PointerCover.Stack.last _ _) hb
  refine (mono u v).trans ?_
  rw [up,up,← PointerCover.Stack.rep_add]
  refine PointerCover.Stack.right _ ?_
  rw [addSelf,opow_add_one]
  exact mul_le_mul_right (natCast_lt_omega0 2).le _

theorem double (x : O) : (x+x)*ω = x*ω := by
  rw [addSelf,mul_assoc]
  congr 1
  exact natCast_mul_omega0 (n:=2) (by decide)

/-- The dropped exponents are small against the part of the cut. -/
theorem restL_ge (i : ℕ) : ∀ s : Scr, ∃ d : O, eval ρ (Script.select i false s) ≤ up (eval ρ (restL i s)) d ∧
    d*ω ≤ (Script.select i true s).size*ω
  | .nil => ⟨0,(up_nil _).ge,by simp⟩
  | .say p => ⟨0,by rw [up_nil]; by_cases e : p = i <;> simp [restL,Script.select,e],by simp⟩
  | .seq s t => by
    obtain ⟨d,hd,ld⟩ := restL_ge i s
    obtain ⟨c,hc,lc⟩ := restL_ge i t
    simp only [Script.select,restL,eval,Script.size]
    have b1 : (Script.select i true s).size*ω ≤ ((Script.select i true s).size+(Script.select i true t).size)*ω :=
      mul_le_mul_left le_self_add _
    have b2 : (Script.select i true t).size*ω ≤ ((Script.select i true s).size+(Script.select i true t).size)*ω :=
      mul_le_mul_left le_add_self _
    rcases eq_or_ne (max d c) 0 with z|z
    · obtain rfl : d = 0 := le_antisymm ((le_max_left _ _).trans z.le) (zero_le ..)
      obtain rfl : c = 0 := le_antisymm ((le_max_right _ _).trans z.le) (zero_le ..)
      rw [up_nil] at hd hc
      exact ⟨0,by rw [up_nil]; exact mono hd hc,by simp⟩
    · refine ⟨max d c+1,(mono hd hc).trans (pair_le _ _ (le_max_left _ _) (le_max_right _ _)),?_⟩
      have : (max d c+1)*ω ≤ max d c*ω := by
        refine (mul_le_mul_left (add_le_add_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr z)) _) _).trans ?_
        exact (double _).le
      refine this.trans ?_
      rcases le_total d c with h|h
      · rw [max_eq_right h]; exact lc.trans b2
      · rw [max_eq_left h]; exact ld.trans b1
  | .loop s a => by
    obtain ⟨d,hd,ld⟩ := restL_ge i s
    by_cases h : (Script.select i true s).live = true
    swap
    · have h := Bool.eq_false_iff.mpr h
      refine ⟨0,?_,by simp⟩
      rw [up_nil,restL_dead i (.loop s a) (by simpa only [Script.select,Script.live] using h)]
    simp only [Script.select,restL,h,if_true,eval,Script.size]
    have pb := PointerCover.Stack.Script.pos h
    refine ⟨d+a.size,?_,?_⟩
    · rw [← up_up]; exact PointerCover.Stack.up_le hd le_rfl
    · rcases eq_or_ne a.size 0 with z|z
      · rw [z,add_zero,opow_zero,mul_one]; exact ld
      set b := (Script.select i true s).size
      have w : ω ≤ (ω:O)^a.size := by
        simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr z))
      have h1 : d ≤ b*ω^a.size := (Ordinal.le_mul_left _ omega0_pos).trans (ld.trans (mul_le_mul_right w _))
      have h2 : a.size ≤ b*ω^a.size := (right_le_opow _ one_lt_omega0).trans (Ordinal.le_mul_right _ pb)
      exact (mul_le_mul_left (add_le_add h1 h2) _).trans (double _).le

/-- The dropped exponents are absorbed. -/
theorem restL_up (i : ℕ) (s : Scr) (x : X) {a : O} (h : (Script.select i true s).live = true) (pa : 0 < a) :
    up (cat x (eval ρ (restL i s))) ((Script.select i true s).size*ω^a) =
      up (cat x (eval ρ (Script.select i false s))) ((Script.select i true s).size*ω^a) := by
  obtain ⟨d,hd,ld⟩ := restL_ge (ρ:=ρ) i s
  have pb := PointerCover.Stack.Script.pos h
  refine le_antisymm (PointerCover.Stack.up_le (mono le_rfl (restL_le i s)) le_rfl) ?_
  set b := (Script.select i true s).size
  set f := eval ρ (restL i s)
  have ab : d+b*ω^a = b*ω^a := by
    rcases eq_or_ne d 0 with rfl|z
    · exact zero_add _
    rw [mul_power_of_first (first_power pb) pa]
    have l1 : d < (ω:O)^(Ordinal.log ω b+1) := by
      rw [opow_add_one,← first_power pb]
      exact (lt_mul_of_one_lt_right (pos_iff_ne_zero.mpr z) one_lt_omega0).trans_le ld
    exact add_of_omega0_opow_le l1 (opow_le_opow_right omega0_pos
      (add_le_add_right (Order.one_le_iff_pos.mpr pa) _))
  have one : cat x (eval ρ (Script.select i false s)) ≤ up (cat x f) d := by
    rcases eq_or_ne d 0 with rfl|z
    · rw [up_nil] at hd ⊢; exact mono le_rfl hd
    refine (mono (PointerCover.Stack.first x f) (hd.trans (PointerCover.Stack.up_le (PointerCover.Stack.last x f) le_rfl))).trans ?_
    generalize cat x f = y
    have : cat y (up y d) = up y d := by
      have e := PointerCover.Stack.rep_add y 1 (ω^d)
      rw [PointerCover.Stack.swallow (pos_iff_ne_zero.mpr z),PointerCover.Stack.rep_one] at e
      exact e.symm
    exact this.le
  calc _ ≤ up (up (cat x f) d) (b*ω^a) := PointerCover.Stack.up_le one le_rfl
    _ = _ := by rw [up_up,ab]

/-- `Script.process` with the lean selection. -/
def leanP (i : ℕ) (x : Scr) : Scr → Scr
  | .nil => x
  | .say p => if p = i then .loop x (.say 0) else .seq x (.say p)
  | .seq s t => leanP i (leanP i x s) t
  | .loop s a =>
    if a.live then
      if (Script.select i true s).live then .loop (.seq x (restL i s)) (.loop (cutL i s) a)
      else .seq x (.loop (restL i s) a)
    else leanP i x s

theorem leanP_eval (i : ℕ) : ∀ t x : Scr, eval ρ (leanP i x t) = eval ρ (Script.process i x t)
  | .nil, _ => rfl
  | .say p, x => rfl
  | .seq s t, x => by
    rw [leanP,Script.process,leanP_eval i t,Script.process_eval,Script.process_eval,leanP_eval i s]
  | .loop s a, x => by
    simp only [leanP,Script.process]
    split_ifs with h k
    · have := restL_up (ρ:=ρ) i s (eval ρ x) k (Script.pos h)
      simpa only [eval,Script.size,cutL_size] using this
    · simp only [eval,restL_dead i s (Bool.eq_false_iff.mpr k)]
    · exact leanP_eval i s x
end Values

theorem leanP_wt (i : ℕ) : ∀ t x : Scr, wt (leanP i x t) ≤ wt x+wt t
  | .nil, x => le_rfl
  | .say p, x => by by_cases h : p = i <;> simp [leanP,h,wt]
  | .seq s t, x => by
    have a := leanP_wt i s x
    have b := leanP_wt i t (leanP i x s)
    simp only [leanP,wt]; omega
  | .loop s a, x => by
    have h := split_wt i s
    have b := leanP_wt i s x
    simp only [leanP]
    split_ifs <;> simp only [wt] <;> omega

/-- **The lean script of a pointer word.** -/
def leanR (i : ℕ) : List ℕ → Scr
  | [] => .nil
  | p :: t => leanP i (.say p) (leanR (i+1) t)

theorem leanR_eval : ∀ (w : List ℕ) {X : Type 1} [PartialOrder X] [PointerCover.Stack.Flow X] (ρ : ℕ → X)
    (i : ℕ), eval ρ (leanR i w) = eval ρ (Script.read i w)
  | [], _, _, _, _, _ => rfl
  | p :: t, X, _, _, ρ, i => by
    rw [leanR,Script.read,leanP_eval,Script.process_eval,Script.process_eval,leanR_eval t]

theorem leanR_wt : ∀ (w : List ℕ) (i : ℕ), wt (leanR i w) ≤ w.length
  | [], _ => le_rfl
  | p :: t, i => by
    have a := leanP_wt i (leanR (i+1) t) (.say p)
    have b := leanR_wt t (i+1)
    rw [leanR,List.length_cons]
    simp only [wt] at a; omega

theorem leanR_size (w : List ℕ) (i : ℕ) : (leanR i w).size = (Script.read i w).size := by
  rw [← Script.eval_one,← Script.eval_one,leanR_eval]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
