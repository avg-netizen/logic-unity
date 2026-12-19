import LogicUnity.CrossRepo.RealizeBranches

/-!
# The word and position streams on all literal E-children of a limit

We use the diagonal program reading position i and word i at stage i.
It already agrees wherever a shorter child has defined one of them.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}

structure AtLimit (C : ComposeLaws E) (j : E.A) (P : Pat) (T : Deck) : Prop where
  ok : Realized C j P T
  lim : Raw.case P = .limit
  base : Aligned C j T

def named (C : ComposeLaws E) (j : E.A) (P : Pat) (T : Deck) (i : ℕ) :=
  pin C j (pointCode P T i)

theorem source_limit (C : ComposeLaws E) (j : E.A) (v : Valid P) (lim : Raw.case P = .limit) :
    AtLimit C j P (source P) :=
  ⟨initial C j v,lim,fun i _ => congrFun (source_eq C j P) i⟩

theorem reached (C : ComposeLaws E) (j : E.A) (v : Valid P) {ms : List ℕ}
    (e : walk rawStep P ms = some Q) (lim : Raw.case Q = .limit) :
    AtLimit C j Q (trace P (source P) ms) := by
  have l : Aligned C j (source P) := fun i _ => congrFun (source_eq C j P) i
  obtain ⟨h,a,_⟩ := (initial C j v).walk l e
  exact ⟨h,lim,fun i hi => (a i (by omega)).trans (l i hi)⟩

theorem pattern_prefix {n m : ℕ} (v : Valid P) (lim : Raw.case P = .limit) (b : n ≤ m) :
    child P n <+: child P m := by
  induction m,b using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (extends_pattern v lim m)

theorem prefix_get {β : Type*} {xs ys : List β} (h : xs <+: ys) {i : ℕ} (e : i < xs.length)
    (z : β) : xs.getD i z = ys.getD i z := by
  rw [List.getD_eq_getElem _ _ e,List.getD_eq_getElem _ _ (e.trans_le h.length_le)]
  exact h.getElem e

theorem row_eq (v : Valid P) (lim : Raw.case P = .limit) (n i : ℕ) (e : i < width P n) :
    row P i = (child P n)[i]'e := by
  rw [row,←List.getD_eq_getElem _ ([],0) e]
  rcases le_total i n with b|b
  · exact prefix_get (pattern_prefix v lim b) (long v lim i) _
  exact (prefix_get (pattern_prefix v lim b) e _).symm

theorem well (v : Valid P) (lim : Raw.case P = .limit) (i : ℕ) :
    RowAt (i+1) (row P i) := by
  rw [row_eq v lim i i (long v lim i)]
  exact (valid v lim i).rows _ _

namespace AtLimit
variable (h : AtLimit C j P T)
include h

theorem finite (n : ℕ) : Realized C j (child P n) (branch P T n) :=
  (h.ok.branch h.lim (run h.ok.valid h.lim n) h.base).1

theorem one (n : ℕ) :
    (branch P T n).2 <+: (branch P T (n+1)).2 ∧
    ∀ i ≤ width P n + 1, (branch P T (n+1)).1 i = (branch P T n).1 i := by
  obtain ⟨a,_,_,_,r⟩ := next h.ok.valid h.lim n
  obtain ⟨J,l⟩ := h.ok.last
  rw [r T J l]
  exact prefix_round (h.finite n).length _ _

theorem keep {n m : ℕ} (b : n ≤ m) :
    (branch P T n).2 <+: (branch P T m).2 ∧
    ∀ i ≤ width P n + 1, (branch P T m).1 i = (branch P T n).1 i := by
  induction m,b using Nat.le_induction with
  | base => exact ⟨List.prefix_refl _,fun _ _ => rfl⟩
  | succ m e ih =>
    have c := h.one m
    have l := (grows h.ok.valid h.lim).monotone e
    exact ⟨ih.1.trans c.1,fun i hi => (c.2 i (by omega)).trans (ih.2 i hi)⟩

theorem point (n i : ℕ) (e : i ≤ width P n + 1) :
    pointCode P T i = (branch P T n).1 i := by
  rcases le_total i n with b|b
  · exact ((h.keep b).2 i (by have := long h.ok.valid h.lim i;omega)).symm
  exact (h.keep b).2 i e

theorem action (n i : ℕ) (e : i < width P n) :
    actionCode P T i = rowCode (branch P T n) i := by
  rcases le_total i n with b|b
  · exact prefix_get (h.keep b).1 (by rw [(h.finite i).length];exact long h.ok.valid h.lim i) _
  exact (prefix_get (h.keep b).1 (by rw [(h.finite n).length];exact e) Code.gen).symm

theorem agree (n i : ℕ) (e : i ≤ width P n + 1) :
    named C j P T i = (interpret C j (branch P T n)).1 i :=
  congrArg (pin C j) (h.point n i e)

theorem mono : StrictMono (named C j P T) := by
  intro i k a
  have l := long h.ok.valid h.lim k
  rw [h.agree k i (by omega),h.agree k k (by omega)]
  exact (h.finite k).mono a

theorem map_eq (n i : ℕ) (e : i < width P n) :
    (row P i).1.map (named C j P T) =
      (child P n)[i].1.map (interpret C j (branch P T n)).1 := by
  rw [row_eq h.ok.valid h.lim n i e]
  refine List.map_congr_left fun x hx => h.agree n x ?_
  have l := ((h.finite n).valid.rows i e).entry_le hx
  omega

theorem acts (i : ℕ) :
    RowActs E (eval C j (actionCode P T i)) ((row P i).1.map (named C j P T)) (row P i).2 := by
  have a := h.finite i
  have e := long h.ok.valid h.lim i
  have l : i < (branch P T i).2.length := by rw [a.length];exact e
  have g : i < (interpret C j (branch P T i)).2.length := by simp [interpret,l]
  have r := a.rows.get e g
  change RowActs E (((branch P T i).2.map (eval C j))[i]'g) _ _ at r
  rw [List.getElem_map] at r
  rw [h.map_eq i i e,row_eq h.ok.valid h.lim i i e,actionCode,rowCode,List.getD_eq_getElem _ _ l]
  exact r

theorem roof (n : ℕ) {J : Code} (last : T.2.getLast? = some J) :
    named C j P T (width P n+1) = E.act (eval C j J) (kappa E j (n+2)) ∧
    (interpret C j T).1 (P.length+1) = E.act (eval C j J) ((interpret C j T).1 2) := by
  obtain ⟨_,_,K,l,u,z⟩ := h.ok.branch h.lim (run h.ok.valid h.lim n) h.base
  have e := Option.some.inj (l.symm.trans last)
  subst K
  exact ⟨(h.agree n _ le_rfl).trans u,z⟩

end AtLimit

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.reached
#print axioms LogicUnity.CrossRepo.RealizeBranches.row_eq
#print axioms LogicUnity.CrossRepo.RealizeBranches.well
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.keep
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.point
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.action
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.mono
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.acts
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.roof
