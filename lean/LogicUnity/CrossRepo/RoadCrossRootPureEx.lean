import LogicUnity.CrossRepo.RoadCrossRootPureNot

/-!
# CROSS-ROOT: `ptr` is redundant, and an amount does not give fineness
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

mutual
/-- No `nst` and no `hi` in the tree, at any depth; `ptr` may occur. -/
def Tr.Soft : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => U.Soft
  | .row _ U s w => U.Soft ∧ s.Soft ∧ w.Soft ∧ w.SoftIn
  | .big _ U X s w => U.Soft ∧ X.Soft ∧ s.Soft ∧ w.Soft ∧ w.SoftIn
def Sp.Soft : Sp → Prop
  | .eps => True
  | .ins _ p q => p.Soft ∧ q.Soft
/-- The parts and letters of the word are such trees. -/
def Wd.SoftIn : Wd → Prop
  | .one s => s.Soft
  | .put s X => s.Soft ∧ X.Soft
  | .sm s _ _ => s.Soft
  | .cat a b => a.SoftIn ∧ b.SoftIn
  | .cap s a => s.Soft ∧ a.SoftIn
  | .inn s a => s.Soft ∧ a.SoftIn
  | .ptr s a b => s.Soft ∧ a.SoftIn ∧ b.SoftIn
  | .ovr s a _ _ => s.Soft ∧ a.SoftIn
  | .nst s a b c => s.Soft ∧ a.SoftIn ∧ b.SoftIn ∧ c.SoftIn
  | .hi s w _ => s.Soft ∧ w.SoftIn
  | .mk s w _ _ => s.Soft ∧ w.SoftIn
end

mutual
theorem Tr.fit_of_soft : ∀ t : Tr, t.Soft → t.Fit
  | .leaf _ _, _ => by rw [Tr.Fit]; trivial
  | .src _, _ => by rw [Tr.Fit]; trivial
  | .stub U, h => by rw [Tr.Soft] at h; rw [Tr.Fit]; exact U.fit_of_soft h
  | .row _ U s w, h => by
    rw [Tr.Soft] at h; rw [Tr.Fit]
    exact ⟨⟨U.fit_of_soft h.1,s.fit_of_soft h.2.1,w.fit_of_soft h.2.2.2⟩,fun _ => .inr (.inl h.2.2.1)⟩
  | .big _ U X s w, h => by
    rw [Tr.Soft] at h; rw [Tr.Fit]
    exact ⟨U.fit_of_soft h.1,X.fit_of_soft h.2.1,s.fit_of_soft h.2.2.1,w.fit_of_soft h.2.2.2.2⟩
theorem Sp.fit_of_soft : ∀ s : Sp, s.Soft → s.Fit
  | .eps, _ => by rw [Sp.Fit]; trivial
  | .ins _ p q, h => by rw [Sp.Soft] at h; rw [Sp.Fit]; exact ⟨p.fit_of_soft h.1,q.fit_of_soft h.2⟩
theorem Wd.fit_of_soft : ∀ e : Wd, e.SoftIn → e.Fit
  | .one s, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact s.fit_of_soft h
  | .put s X, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,X.fit_of_soft h.2⟩
  | .sm s _ _, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact s.fit_of_soft h
  | .cat a b, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨a.fit_of_soft h.1,b.fit_of_soft h.2⟩
  | .cap s a, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,a.fit_of_soft h.2⟩
  | .inn s a, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,a.fit_of_soft h.2⟩
  | .ptr s a b, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,a.fit_of_soft h.2.1,b.fit_of_soft h.2.2⟩
  | .ovr s a _ _, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,a.fit_of_soft h.2⟩
  | .nst s a b c, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,a.fit_of_soft h.2.1,b.fit_of_soft h.2.2.1,c.fit_of_soft h.2.2.2⟩
  | .hi s w _, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,w.fit_of_soft h.2⟩
  | .mk s w _ _, h => by rw [Wd.SoftIn] at h; rw [Wd.Fit]; exact ⟨s.fit_of_soft h.1,w.fit_of_soft h.2⟩
end

/-- **`ptr` is redundant without any condition.** -/
theorem redundant_ptr (t : Tr) (h : t.desc.isSome = true) (f : t.Soft) :
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc = t.desc ∧ t'.Pure := redundant_fit t h (t.fit_of_soft f)

/-! ## An amount does not give fineness -/

/-- A closed row of stage 0. -/
def pos0 : Tr := .row .cls sd ins0 (.one ins0)
/-- A stage-1 step at that position. -/
def coarse : Sp := .ins 1 pos0 sd
def ins2 : Sp := .ins 2 sd sd
def coarseW : Wd := .cat (.one coarse) (.one ins2)
def coarseT : Tr := .row .cls pos0 ins2 coarseW

theorem coarseT_desc : coarseT.desc.isSome = true := by decide +kernel
theorem coarse_key : (coarse.key.map fun k => match k with | none => true | some k => fineB k.1 k.2.1) = some false := by
  decide +kernel

theorem coarse_not_fine : ¬ coarseW.FineW := fun h => by
  obtain ⟨k,hk,_,f⟩ := h.1
  have q := coarse_key
  rw [hk,Option.map_some] at q
  cases k with
  | none => cases q
  | some k => exact absurd (f.1.symm.trans (Option.some.inj q)) (by decide)

/-- **An amount does not give `FineW`.** -/
theorem amount_not_fine : ∃ (U : Tr) (s : Sp) (w : Wd) (D : Desc) (k : SKey) (c : Cnf), U.desc = some D ∧
    s.key = some k ∧ w.inc D k = some c ∧ (Tr.row .cls U s w).desc.isSome = true ∧ ¬ w.FineW := by
  obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp coarseT_desc
  rw [coarseT,Tr.desc] at h
  obtain ⟨D,hU,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_,_,_,D,k,c,hU,hk,hc,coarseT_desc,coarse_not_fine⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
