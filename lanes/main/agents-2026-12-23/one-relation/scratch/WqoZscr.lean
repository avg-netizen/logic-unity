import LogicUnity.CrossRepo.RoadCrossRootUniqMix

/-!
# CROSS-ROOT: the script of a word without waste

`Script.read` keeps dead parts and copies exponents, `leanR` does not. `pr` removes the dead parts of a script. `Cl`: in every live loop the exponent is live and
the body has exactly one live component, so nothing is absorbed.

* `read_lean`: if the lean script of a word is `Cl`, then the script that `Script.read` returns is the same up to dead parts.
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
open PointerCover.Stack (Script)
local notation "Scr" => PointerCover.Stack.Script
variable {s t a x x' : Scr} {b : Bool}

namespace Sc
/-- The number of live components outside exponents. -/
def cnt : Scr → ℕ
  | .nil => 0
  | .say _ => 1
  | .seq s t => cnt s+cnt t
  | .loop s _ => if Script.live s = true then 1 else 0
theorem live_cnt : ∀ s : Scr, Script.live s = true ↔ 0 < cnt s
  | .nil => by simp [Script.live,cnt]
  | .say _ => by simp [Script.live,cnt]
  | .seq s t => by
    simp only [Script.live,cnt,Bool.or_eq_true,live_cnt s,live_cnt t]; omega
  | .loop s _ => by simp only [Script.live,cnt]; split_ifs with h <;> simp [h]
theorem dead_cnt : Script.live s = false ↔ cnt s = 0 := by
  have := live_cnt s
  cases h : Script.live s <;> simp [h] at this ⊢ <;> omega

/-- No waste. -/
def Cl : Scr → Prop
  | .nil => True
  | .say _ => True
  | .seq s t => Cl s ∧ Cl t
  | .loop s a => Script.live s = true → cnt s = 1 ∧ Script.live a = true ∧ Cl s ∧ Cl a
/-- Exponents are live. -/
def AL : Scr → Prop
  | .nil => True
  | .say _ => True
  | .seq s t => AL s ∧ AL t
  | .loop s a => Script.live a = true ∧ AL s ∧ AL a

/-- Without dead parts. -/
def pr : Scr → Scr
  | .nil => .nil
  | .say p => .say p
  | .seq s t => if Script.live s = true then if Script.live t = true then .seq (pr s) (pr t) else pr s else pr t
  | .loop s a => if Script.live s = true then .loop (pr s) (pr a) else .nil
theorem pr_dead : ∀ {s : Scr}, Script.live s = false → pr s = .nil
  | .nil, _ => rfl
  | .say _, h => by cases h
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    simp only [pr,h1,Bool.false_eq_true,if_false]; exact pr_dead h2
  | .loop s a, h => by
    change Script.live s = false at h
    simp [pr,h]
theorem live_pr : ∀ s : Scr, Script.live (pr s) = Script.live s
  | .nil => rfl
  | .say _ => rfl
  | .seq s t => by
    cases h : Script.live s <;> cases k : Script.live t <;> simp [pr,h,k,Script.live,live_pr s,live_pr t]
  | .loop s a => by cases h : Script.live s <;> simp [pr,h,Script.live,live_pr s]
theorem live_of_pr (h : pr s = pr t) : Script.live s = Script.live t := by rw [← live_pr s,← live_pr t,h]
theorem cnt_pr : ∀ s : Scr, cnt (pr s) = cnt s
  | .nil => rfl
  | .say _ => rfl
  | .seq s t => by
    cases h : Script.live s <;> cases k : Script.live t <;> simp only [pr,h,k,if_true,Bool.false_eq_true,if_false,cnt,cnt_pr s,cnt_pr t]
    · have := dead_cnt.mp h; omega
    · have := dead_cnt.mp h; omega
    · have := dead_cnt.mp k; omega
  | .loop s a => by cases h : Script.live s <;> simp [pr,h,cnt,live_pr s]
theorem cl_dead : ∀ {s : Scr}, Script.live s = false → Cl s
  | .nil, _ => trivial
  | .say _, _ => trivial
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    exact ⟨cl_dead h1,cl_dead h2⟩
  | .loop s a, h => fun k => absurd ((show Script.live s = false from h).symm.trans k) (by decide)
theorem cl_pr : ∀ s : Scr, Cl (pr s) ↔ Cl s
  | .nil => Iff.rfl
  | .say _ => Iff.rfl
  | .seq s t => by
    cases h : Script.live s <;> cases k : Script.live t <;> simp only [pr,h,k,if_true,Bool.false_eq_true,if_false,Cl,cl_pr s,cl_pr t]
    · exact ⟨fun u => ⟨cl_dead h,u⟩,fun u => u.2⟩
    · exact ⟨fun u => ⟨cl_dead h,u⟩,fun u => u.2⟩
    · exact ⟨fun u => ⟨u,cl_dead k⟩,fun u => u.1⟩
  | .loop s a => by cases h : Script.live s <;> simp [pr,h,Cl,live_pr s,live_pr a,cnt_pr s,cl_pr s,cl_pr a]
theorem cl_of_pr (h : pr s = pr t) (k : Cl s) : Cl t := (cl_pr t).mp (h ▸ (cl_pr s).mpr k)
theorem pr_seq {s' t' : Scr} (h : pr s = pr s') (k : pr t = pr t') : pr (.seq s t) = pr (.seq s' t') := by
  simp only [pr,h,k,live_of_pr h,live_of_pr k]
theorem pr_loop {s' a' : Scr} (h : pr s = pr s') (k : pr a = pr a') : pr (.loop s a) = pr (.loop s' a') := by
  simp only [pr,h,k,live_of_pr h]
theorem pr_seq_dead (h : Script.live t = false) : pr (.seq x t) = pr x := by
  cases k : Script.live x
  · rw [pr_dead k]; simp [pr,k,pr_dead h]
  · simp [pr,k,h]

/-! ## The two selections -/

theorem live_select (i : ℕ) (b : Bool) : ∀ s : Scr, Script.live (Script.select i b s) = true → Script.live s = true
  | .nil, h => h
  | .say _, _ => rfl
  | .seq s t, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · simp [Script.live,live_select i b s h]
    · simp [Script.live,live_select i b t h]
  | .loop s _, h => live_select i b s h
theorem dead_select {i : ℕ} (h : Script.live s = false) : Script.live (Script.select i b s) = false :=
  Bool.eq_false_iff.mpr fun k => absurd (h.symm.trans (live_select i b s k)) (by decide)
theorem pr_select (i : ℕ) (b : Bool) : ∀ s : Scr, pr (Script.select i b (pr s)) = pr (Script.select i b s)
  | .nil => rfl
  | .say _ => rfl
  | .seq s t => by
    cases h : Script.live s <;> cases k : Script.live t <;> simp only [pr,h,k,if_true,Bool.false_eq_true,if_false]
    · rw [pr_select i b t,Script.select,pr_dead (dead_select k),pr_dead (by simp [Script.live,dead_select h,dead_select k])]
    · rw [pr_select i b t,Script.select]; simp [pr,dead_select h]
    · rw [pr_select i b s,Script.select,pr_seq_dead (dead_select k)]
    · exact pr_seq (pr_select i b s) (pr_select i b t)
  | .loop s a => by
    cases h : Script.live s <;> simp only [pr,h,if_true,Bool.false_eq_true,if_false]
    · exact (pr_dead (s:=.loop (Script.select i b s) a) (dead_select h)).symm
    · refine pr_loop (pr_select i b s) ?_
      exact pr_idem a
where
  pr_idem : ∀ s : Scr, pr (pr s) = pr s
    | .nil => rfl
    | .say _ => rfl
    | .seq s t => by
      cases h : Script.live s <;> cases k : Script.live t <;> simp [pr,h,k,pr_idem s,pr_idem t,live_pr]
    | .loop s a => by cases h : Script.live s <;> simp [pr,h,pr_idem s,pr_idem a,live_pr]
theorem pr_idem (s : Scr) : pr (pr s) = pr s := pr_select.pr_idem s

theorem live_split (i : ℕ) : ∀ s : Scr, Script.live s = (Script.live (Script.select i true s) || Script.live (Script.select i false s))
  | .nil => rfl
  | .say p => by by_cases h : p = i <;> simp [Script.select,h,Script.live]
  | .seq s t => by
    simp only [Script.live,Script.select,live_split i s,live_split i t]
    cases Script.live (Script.select i true s) <;> cases Script.live (Script.select i true t) <;> cases Script.live (Script.select i false s) <;> rfl
  | .loop s _ => live_split i s
theorem live_rest (i : ℕ) : ∀ s : Scr, Script.live (restL i s) = Script.live (Script.select i false s)
  | .nil => rfl
  | .say p => by by_cases h : p = i <;> simp [restL,Script.select,h,Script.live]
  | .seq s t => by simp only [restL,Script.select,Script.live,live_rest i s,live_rest i t]
  | .loop s a => by simp only [restL,Script.select]; split_ifs <;> simp only [Script.live,live_rest i s]
theorem live_cut (i : ℕ) : ∀ s : Scr, Script.live (cutL i s) = Script.live (Script.select i true s)
  | .nil => rfl
  | .say p => by by_cases h : p = i <;> simp [cutL,Script.select,h,Script.live]
  | .seq s t => by simp only [cutL,Script.select,Script.live,live_cut i s,live_cut i t]
  | .loop s a => by simp only [cutL,Script.select]; split_ifs with h <;> simp [Script.live,live_cut i s,h]
theorem pr_rest (i : ℕ) : ∀ s : Scr, Script.live (Script.select i true s) = false → pr (restL i s) = pr (Script.select i false s)
  | .nil, _ => rfl
  | .say p, h => by
    by_cases e : p = i
    · simp [Script.select,e,Script.live] at h
    · simp [restL,Script.select,e]
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    exact pr_seq (pr_rest i s h1) (pr_rest i t h2)
  | .loop s a, h => by
    change Script.live (Script.select i true s) = false at h
    simp only [restL,h,Bool.false_eq_true,if_false,Script.select]
    exact pr_loop (pr_rest i s h) rfl
theorem pr_cut (i : ℕ) : ∀ s : Scr, pr (cutL i s) = pr (Script.select i true s)
  | .nil => rfl
  | .say p => by by_cases h : p = i <;> simp [cutL,Script.select,h]
  | .seq s t => pr_seq (pr_cut i s) (pr_cut i t)
  | .loop s a => by
    simp only [cutL,Script.select]
    split_ifs with h
    · exact pr_loop (pr_cut i s) rfl
    · exact (pr_dead (s:=.loop (Script.select i true s) a) (Bool.eq_false_iff.mpr h)).symm
theorem dead_both {i : ℕ} (h : Script.live (Script.select i true s) = false) (k : Script.live (restL i s) = false) : Script.live s = false := by
  rw [live_split i s,h,← live_rest,k]; rfl
/-- If only the cut is live, its lean part has everything. -/
theorem cut_full (i : ℕ) : ∀ s : Scr, Script.live (restL i s) = false → cnt (cutL i s) = cnt s ∧ (Cl (cutL i s) → Cl s)
  | .nil, _ => ⟨rfl,id⟩
  | .say p, h => by
    by_cases e : p = i
    · simp [cutL,e]
    · simp [restL,e,Script.live] at h
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    obtain ⟨a1,b1⟩ := cut_full i s h1
    obtain ⟨a2,b2⟩ := cut_full i t h2
    exact ⟨by simp only [cutL,cnt,a1,a2],fun u => ⟨b1 u.1,b2 u.2⟩⟩
  | .loop s a, h => by
    simp only [restL] at h
    split_ifs at h with c
    · obtain ⟨a1,b1⟩ := cut_full i s h
      have ls := live_select i true s c
      have lc : Script.live (cutL i s) = true := (live_cut i s).trans c
      simp only [cutL,c,if_true]
      refine ⟨by simp [cnt,ls,lc],fun u _ => ?_⟩
      obtain ⟨n,la,cs,ca⟩ := u lc
      exact ⟨a1 ▸ n,la,b1 cs,ca⟩
    · have d := dead_both (Bool.eq_false_iff.mpr c) h
      exact ⟨by simp [cutL,c,cnt,d],fun _ => cl_dead (s:=.loop s a) d⟩
/-- If the cut is dead, the lean rest has everything. -/
theorem rest_full (i : ℕ) : ∀ s : Scr, Script.live (Script.select i true s) = false → cnt (restL i s) = cnt s ∧ (Cl (restL i s) → Cl s)
  | .nil, _ => ⟨rfl,id⟩
  | .say p, h => by
    by_cases e : p = i
    · simp [Script.select,e,Script.live] at h
    · simp [restL,e]
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    obtain ⟨a1,b1⟩ := rest_full i s h1
    obtain ⟨a2,b2⟩ := rest_full i t h2
    exact ⟨by simp only [restL,cnt,a1,a2],fun u => ⟨b1 u.1,b2 u.2⟩⟩
  | .loop s a, h => by
    change Script.live (Script.select i true s) = false at h
    obtain ⟨a1,b1⟩ := rest_full i s h
    have l : Script.live (restL i s) = Script.live s := by rw [live_rest,live_split i s,h]; rfl
    simp only [restL,h,Bool.false_eq_true,if_false]
    refine ⟨by simp only [cnt,l],fun u k => ?_⟩
    obtain ⟨n,la,cs,ca⟩ := u (l.trans k)
    exact ⟨a1 ▸ n,la,b1 cs,ca⟩
theorem al_cut (i : ℕ) : ∀ s : Scr, AL s → AL (cutL i s)
  | .nil, _ => trivial
  | .say p, _ => by by_cases h : p = i <;> simp [cutL,h,AL]
  | .seq s t, h => ⟨al_cut i s h.1,al_cut i t h.2⟩
  | .loop s a, h => by
    simp only [cutL]; split_ifs
    · exact ⟨h.1,al_cut i s h.2.1,h.2.2⟩
    · trivial
theorem al_rest (i : ℕ) : ∀ s : Scr, AL s → AL (restL i s)
  | .nil, _ => trivial
  | .say p, _ => by by_cases h : p = i <;> simp [restL,h,AL]
  | .seq s t, h => ⟨al_rest i s h.1,al_rest i t h.2⟩
  | .loop s a, h => by
    simp only [restL]; split_ifs
    · exact al_rest i s h.2.1
    · exact ⟨h.1,al_rest i s h.2.1,h.2.2⟩

/-! ## The two processes -/

theorem live_process (i : ℕ) : ∀ (t : Scr) {x : Scr}, Script.live x = true → Script.live (Script.process i x t) = true
  | .nil, _, h => h
  | .say p, _, h => by by_cases e : p = i <;> simp [Script.process,e,Script.live,h]
  | .seq s t, _, h => live_process i t (live_process i s h)
  | .loop s a, _, h => by
    simp only [Script.process]; split_ifs
    · simp [Script.live,h]
    · simp [Script.live,h]
    · exact live_process i s h
theorem live_leanP (i : ℕ) : ∀ (t : Scr) {x : Scr}, Script.live x = true → Script.live (leanP i x t) = true
  | .nil, _, h => h
  | .say p, _, h => by by_cases e : p = i <;> simp [leanP,e,Script.live,h]
  | .seq s t, _, h => live_leanP i t (live_leanP i s h)
  | .loop s a, _, h => by
    simp only [leanP]; split_ifs
    · simp [Script.live,h]
    · simp [Script.live,h]
    · exact live_leanP i s h
theorem process_x (i : ℕ) : ∀ (t : Scr) {x x' : Scr}, pr x = pr x' → pr (Script.process i x t) = pr (Script.process i x' t)
  | .nil, _, _, h => h
  | .say p, _, _, h => by
    by_cases e : p = i
    · simp only [Script.process,e,if_true]; exact pr_loop h rfl
    · simp only [Script.process,e,if_false]; exact pr_seq h rfl
  | .seq s t, _, _, h => process_x i t (process_x i s h)
  | .loop s a, _, _, h => by
    simp only [Script.process]; split_ifs
    · exact pr_loop (pr_seq h rfl) rfl
    · exact pr_seq h rfl
    · exact process_x i s h
theorem process_dead (i : ℕ) : ∀ (t : Scr) {x : Scr}, Script.live t = false → pr (Script.process i x t) = pr x
  | .nil, _, _ => rfl
  | .say _, _, h => by cases h
  | .seq s t, _, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    exact (process_dead i t h2).trans (process_dead i s h1)
  | .loop s a, _, h => by
    change Script.live s = false at h
    simp only [Script.process,dead_select h,Bool.false_eq_true,if_false]; split_ifs
    · exact pr_seq_dead (dead_select h)
    · exact process_dead i s h
theorem process_pr (i : ℕ) : ∀ (t x : Scr), pr (Script.process i x t) = pr (Script.process i x (pr t))
  | .nil, _ => rfl
  | .say _, _ => rfl
  | .seq s t, x => by
    cases h : Script.live s
    · simp only [Script.process,pr,h,Bool.false_eq_true,if_false]
      exact (process_x i t (process_dead i s h)).trans (process_pr i t x)
    · cases k : Script.live t
      · simp only [Script.process,pr,h,k,if_true,Bool.false_eq_true,if_false]
        exact (process_dead i t k).trans (process_pr i s x)
      · simp only [Script.process,pr,h,k,if_true]
        exact (process_x i t (process_pr i s x)).trans (process_pr i t _)
  | .loop s a, x => by
    cases h : Script.live s
    · rw [process_dead i (.loop s a) h,pr_dead (s:=.loop s a) h]; rfl
    · have e := live_of_pr (pr_select i true s)
      simp only [pr,h,if_true,Script.process,live_pr a,e]
      split_ifs
      · exact pr_loop (pr_seq rfl (pr_select i false s).symm) (pr_loop (pr_select i true s).symm (pr_idem a).symm)
      · exact pr_seq rfl (pr_loop (pr_select i false s).symm (pr_idem a).symm)
      · exact process_pr i s x
theorem process_congr (i : ℕ) {t' : Scr} (h : pr t = pr t') : pr (Script.process i x t) = pr (Script.process i x t') := by
  rw [process_pr,h,← process_pr]

theorem al_leanP (i : ℕ) : ∀ (t : Scr) {x : Scr}, AL x → AL t → AL (leanP i x t)
  | .nil, _, h, _ => h
  | .say p, _, h, _ => by by_cases e : p = i <;> simp [leanP,e,AL,h,Script.live]
  | .seq s t, _, h, k => al_leanP i t (al_leanP i s h k.1) k.2
  | .loop s a, _, h, k => by
    simp only [leanP]; split_ifs with e f
    · exact ⟨by simpa only [Script.live,live_cut] using f,⟨h,al_rest i s k.2.1⟩,e,al_cut i s k.2.1,k.2.2⟩
    · exact ⟨h,e,al_rest i s k.2.1,k.2.2⟩
    · exact al_leanP i s h k.2.1
theorem al_leanR : ∀ (w : List ℕ) (i : ℕ), AL (leanR i w)
  | [], _ => trivial
  | _::t, i => al_leanP i _ trivial (al_leanR t (i+1))

/-- What a result without waste says about its parts. -/
theorem cl_leanP (i : ℕ) : ∀ (t : Scr) {x : Scr}, Script.live x = true → AL t → Cl (leanP i x t) → Cl x ∧ Cl t
  | .nil, _, _, _, h => ⟨h,trivial⟩
  | .say p, _, l, _, h => by
    by_cases e : p = i
    · simp only [leanP,e,if_true] at h; exact ⟨(h l).2.2.1,trivial⟩
    · simp only [leanP,e,if_false] at h; exact ⟨h.1,trivial⟩
  | .seq s t, _, l, k, h => by
    obtain ⟨h1,h2⟩ := cl_leanP i t (live_leanP i s l) k.2 h
    obtain ⟨h3,h4⟩ := cl_leanP i s l k.1 h1
    exact ⟨h3,h4,h2⟩
  | .loop s a, x, l, k, h => by
    simp only [leanP,k.1,if_true] at h
    split_ifs at h with f
    · obtain ⟨n,_,⟨cx,_⟩,c⟩ := h (by simp [Script.live,l])
      have lx := (live_cnt x).mp l
      have r : Script.live (restL i s) = false := dead_cnt.mpr (by change cnt x+_ = 1 at n; omega)
      obtain ⟨a1,b1⟩ := cut_full i s r
      obtain ⟨n1,la,cs,ca⟩ := c ((live_cut i s).trans f)
      exact ⟨cx,fun _ => ⟨a1 ▸ n1,la,b1 cs,ca⟩⟩
    · have f := Bool.eq_false_iff.mpr f
      obtain ⟨a1,b1⟩ := rest_full i s f
      refine ⟨h.1,fun u => ?_⟩
      obtain ⟨n1,la,cs,ca⟩ := h.2 (by rw [live_rest,← u,live_split i s,f]; rfl)
      exact ⟨a1 ▸ n1,la,b1 cs,ca⟩
theorem process_lean (i : ℕ) : ∀ (t : Scr) {x : Scr}, Script.live x = true → AL t → Cl (leanP i x t) → pr (Script.process i x t) = pr (leanP i x t)
  | .nil, _, _, _, _ => rfl
  | .say _, _, _, _, _ => rfl
  | .seq s t, _, l, k, h => by
    have c := (cl_leanP i t (live_leanP i s l) k.2 h).1
    exact (process_x i t (process_lean i s l k.1 c)).trans (process_lean i t (live_leanP i s l) k.2 h)
  | .loop s a, x, l, k, h => by
    simp only [leanP,Script.process,k.1,if_true] at h ⊢
    split_ifs at h ⊢ with f
    · obtain ⟨n,_⟩ := h (by simp [Script.live,l])
      have lx := (live_cnt x).mp l
      have r : Script.live (restL i s) = false := dead_cnt.mpr (by change cnt x+_ = 1 at n; omega)
      refine pr_loop ?_ (pr_loop (pr_cut i s).symm rfl)
      rw [pr_seq_dead r,pr_seq_dead ((live_rest i s).symm.trans r)]
    · exact pr_seq rfl (pr_loop (pr_rest i s (Bool.eq_false_iff.mpr f)).symm rfl)
/-- **Without waste both scripts of a word agree up to dead parts.** -/
theorem read_lean : ∀ (w : List ℕ) (i : ℕ), Cl (leanR i w) → pr (Script.read i w) = pr (leanR i w)
  | [], _, _ => rfl
  | p::t, i, h => by
    have a := al_leanR t (i+1)
    have c := (cl_leanP i _ rfl a h).2
    exact (process_congr i (read_lean t (i+1) c)).trans (process_lean i _ rfl a h)
end Sc
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.read_lean
