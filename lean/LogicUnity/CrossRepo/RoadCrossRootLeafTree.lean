import LogicUnity.CrossRepo.RoadCrossRootTreeFast
import LogicUnity.CrossRepo.RoadCrossRootLeafPath

/-!
# CROSS-ROOT: the leaf budget computed from the tape, and membership decided

`budget U = rowsFuel U.length`. `Tr.re B`: the tree with every leaf number replaced by `B`, and with
the marks of rows and closings (which the rows do not show) replaced by steps of their words. It has
the same rows, and if the first tree has a description and at most `L` rows, the tree
`re (rowsFuel L)` has the same description. So:

* **`treeD_budget`**: `treeD (budget U) U` is what `treeD n U` is for any `n` at which it answers.
* **`treeBase_iff`**: `TreeBase U ↔ (treeD (budget U) U).isSome = true`.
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
variable {U X : Pat} {D : Desc} {c : Cnf} {k : SKey} {n B L : ℕ} {o : Op} {u : Expr}

open Classical in
/-- A step of the word with the given key, if there is one. -/
noncomputable def Wd.pick (e : Wd) (k : Option SKey) : Sp :=
  if h : ∃ y ∈ e.atoms, y.key = k then h.choose else .eps

theorem Wd.pick_key {e : Wd} {k : Option SKey} (h : ∃ y ∈ e.atoms, y.key = k) :
    (e.pick k).key = k := by rw [Wd.pick,dif_pos h]; exact h.choose_spec.2

theorem Wd.pick_at {e : Wd} (a : e.At n) (k : Option SKey) : (e.pick k).At n := by
  unfold Wd.pick
  split
  next h => exact e.at_atoms a h.choose_spec.1
  next => rw [Sp.At]; trivial

mutual
noncomputable def Tr.re (B : ℕ) : Tr → Tr
  | .leaf U _ => .leaf U B
  | .src p => .src p
  | .stub U => .stub (U.re B)
  | .row o U s w => .row o (U.re B) ((w.re B).pick s.key) (w.re B)
  | .big o U X s w => .big o (U.re B) (X.re B) ((w.re B).pick s.key) (w.re B)
noncomputable def Sp.re (B : ℕ) : Sp → Sp
  | .eps => .eps
  | .ins i p q => .ins i (p.re B) (q.re B)
noncomputable def Wd.re (B : ℕ) : Wd → Wd
  | .one s => .one (s.re B)
  | .put s X => .put (s.re B) (X.re B)
  | .sm s X _ => .sm (s.re B) X B
  | .cat a b => .cat (a.re B) (b.re B)
  | .cap s a => .cap ((a.re B).pick s.key) (a.re B)
  | .inn s a => .inn ((a.re B).pick s.key) (a.re B)
  | .ptr s a b => .ptr ((Wd.cat (a.re B) (b.re B)).pick s.key) (a.re B) (b.re B)
  | .ovr s a X _ => .ovr ((a.re B).pick s.key) (a.re B) X B
  | .nst s a b c => .nst ((Wd.cat (.cat (a.re B) (b.re B)) (c.re B)).pick s.key) (a.re B) (b.re B) (c.re B)
  | .hi s w N => .hi ((w.re B).pick s.key) (w.re B) N
  | .mk s w p v => .mk ((w.re B).pick s.key) (w.re B) p v
end

mutual
theorem Tr.re_at (B : ℕ) : ∀ s : Tr, (s.re B).At B
  | .leaf U _ => by rw [Tr.re,Tr.At]
  | .src p => by rw [Tr.re,Tr.At]; trivial
  | .stub U => by rw [Tr.re,Tr.At]; exact U.re_at B
  | .row o U s w => by rw [Tr.re,Tr.At]; exact ⟨U.re_at B,Wd.pick_at (w.re_at B) _,w.re_at B⟩
  | .big o U X s w => by rw [Tr.re,Tr.At]; exact ⟨U.re_at B,X.re_at B,Wd.pick_at (w.re_at B) _,w.re_at B⟩
theorem Sp.re_at (B : ℕ) : ∀ s : Sp, (s.re B).At B
  | .eps => by rw [Sp.re,Sp.At]; trivial
  | .ins i p q => by rw [Sp.re,Sp.At]; exact ⟨p.re_at B,q.re_at B⟩
theorem Wd.re_at (B : ℕ) : ∀ e : Wd, (e.re B).At B
  | .one s => by rw [Wd.re,Wd.At]; exact s.re_at B
  | .put s X => by rw [Wd.re,Wd.At]; exact ⟨s.re_at B,X.re_at B⟩
  | .sm s X _ => by rw [Wd.re,Wd.At]; exact ⟨s.re_at B,le_rfl⟩
  | .cat a b => by rw [Wd.re,Wd.At]; exact ⟨a.re_at B,b.re_at B⟩
  | .cap s a => by rw [Wd.re,Wd.At]; exact ⟨Wd.pick_at (a.re_at B) _,a.re_at B⟩
  | .inn s a => by rw [Wd.re,Wd.At]; exact ⟨Wd.pick_at (a.re_at B) _,a.re_at B⟩
  | .ptr s a b => by
    rw [Wd.re,Wd.At]
    exact ⟨Wd.pick_at (by rw [Wd.At]; exact ⟨a.re_at B,b.re_at B⟩) _,a.re_at B,b.re_at B⟩
  | .ovr s a X _ => by rw [Wd.re,Wd.At]; exact ⟨Wd.pick_at (a.re_at B) _,a.re_at B,le_rfl⟩
  | .nst s a b c => by
    rw [Wd.re,Wd.At]
    exact ⟨Wd.pick_at (by rw [Wd.At,Wd.At]; exact ⟨⟨a.re_at B,b.re_at B⟩,c.re_at B⟩) _,
      a.re_at B,b.re_at B,c.re_at B⟩
  | .hi s w N => by rw [Wd.re,Wd.At]; exact ⟨Wd.pick_at (w.re_at B) _,w.re_at B⟩
  | .mk s w p v => by rw [Wd.re,Wd.At]; exact ⟨Wd.pick_at (w.re_at B) _,w.re_at B⟩
end

/-! ## The shape is the same -/

theorem Wd.dep_re (B : ℕ) : ∀ (e : Wd) (p : List Dir) (o : Bool), (e.re B).dep p o = e.dep p o
  | .cat a b, p, o => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.dep]
    · exact a.dep_re B p o
    · exact b.dep_re B p false
  | .cap _ a, p, o => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.dep]
    rw [a.dep_re B p true]
  | .one _, _, _ => by simp only [Wd.re,Wd.dep]
  | .put _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .sm _ _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .inn _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .ptr _ _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .ovr _ _ _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .nst _ _ _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .hi _ _ _, _, _ => by simp only [Wd.re,Wd.dep]
  | .mk _ _ _ _, _, _ => by simp only [Wd.re,Wd.dep]

theorem Wd.dS_re (B : ℕ) : ∀ (e : Wd) (p : List Dir), (e.re B).dS p = e.dS p
  | .cat a b, p => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.dS]
    exact a.dS_re B p
  | .cap _ a, p => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.dS]
    rw [a.dep_re B p true,a.dS_re B p]
  | .mk _ w q v, p => by
    rcases p with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> simp only [Wd.re,Wd.dS]
    rw [w.dS_re B q]
  | .one _, _ => by simp only [Wd.re,Wd.dS]
  | .put _ _, _ => by simp only [Wd.re,Wd.dS]
  | .sm _ _ _, _ => by simp only [Wd.re,Wd.dS]
  | .inn _ _, _ => by simp only [Wd.re,Wd.dS]
  | .ptr _ _ _, _ => by simp only [Wd.re,Wd.dS]
  | .ovr _ _ _ _, _ => by simp only [Wd.re,Wd.dS]
  | .nst _ _ _ _, _ => by simp only [Wd.re,Wd.dS]
  | .hi _ _ _, _ => by simp only [Wd.re,Wd.dS]

theorem Wd.wide_re (B : ℕ) : ∀ e : Wd, (e.re B).wide = e.wide
  | .cat a b => by simp only [Wd.re,Wd.wide]; rw [b.wide_re B]
  | .cap _ _ | .one _ | .put _ _ | .sm _ _ _ | .inn _ _ | .ptr _ _ _ | .ovr _ _ _ _
  | .nst _ _ _ _ | .hi _ _ _ | .mk _ _ _ _ => by simp only [Wd.re,Wd.wide]

mutual
theorem Tr.rows_re (B : ℕ) : ∀ s : Tr, (s.re B).rows = s.rows
  | .leaf U _ => by simp only [Tr.re,Tr.rows]
  | .src p => by simp only [Tr.re]
  | .stub U => by simp only [Tr.re,Tr.rows]; rw [U.rows_re B]
  | .row o U s w => by simp only [Tr.re,Tr.rows]; rw [U.rows_re B,w.den_re B]
  | .big o U X s w => by simp only [Tr.re,Tr.rows]; rw [U.rows_re B,w.den_re B]
theorem Sp.step_re (B : ℕ) : ∀ s : Sp, (s.re B).step = s.step
  | .eps => by simp only [Sp.re]
  | .ins i p q => by simp only [Sp.re,Sp.step]; rw [p.rows_re B,q.rows_re B]
theorem Wd.den_re (B : ℕ) : ∀ e : Wd, (e.re B).den = e.den
  | .one s => by simp only [Wd.re,Wd.den]; rw [s.step_re B]
  | .put s X => by simp only [Wd.re,Wd.den]; rw [s.step_re B,X.rows_re B]
  | .sm s X _ => by simp only [Wd.re,Wd.den]; rw [s.step_re B]
  | .cat a b => by simp only [Wd.re,Wd.den]; rw [a.den_re B,b.den_re B]
  | .cap s a => by simp only [Wd.re,Wd.den]; rw [a.den_re B]
  | .inn s a => by simp only [Wd.re,Wd.den]; rw [a.den_re B]
  | .ptr s a b => by simp only [Wd.re,Wd.den]; rw [a.den_re B,b.den_re B]
  | .ovr s a X _ => by simp only [Wd.re,Wd.den]; rw [a.den_re B]
  | .nst s a b c => by simp only [Wd.re,Wd.den]; rw [a.den_re B,b.den_re B,c.den_re B]
  | .hi s w N => by
    have e : (w.re B).parts = w.parts := funext (w.parts_re B)
    simp only [Wd.re,Wd.den]; rw [w.den_re B,w.wide_re B,e,w.tl_re B]
  | .mk s w p v => by
    simp only [Wd.re,Wd.den]; rw [w.dS_re B,w.den_re B]
    simp only [w.mkpos_re B]
theorem Wd.mkpos_re (B : ℕ) : ∀ (e : Wd) (p : List Dir) (j : ℕ), (e.re B).mkpos p j = e.mkpos p j
  | .cat a b, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.mkpos]
    · rw [a.den_re B]
    · exact a.mkpos_re B p j
    · rw [a.den_re B]; exact b.mkpos_re B p _
  | .cap _ a, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.mkpos]
    exact a.mkpos_re B p j
  | .mk _ w q _, p, j => by
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Wd.re,Wd.mkpos]
    exact w.mkpos_re B q j
  | .one _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .put _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .sm _ _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .inn _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .ptr _ _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .ovr _ _ _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .nst _ _ _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
  | .hi _ _ _, _, _ => by simp only [Wd.re,Wd.mkpos]
theorem Wd.parts_re (B : ℕ) : ∀ (e : Wd) (j : ℕ), (e.re B).parts j = e.parts j
  | .cat a b, 0 => by simp only [Wd.re,Wd.parts]; rw [a.den_re B]
  | .cat a b, j+1 => by simp only [Wd.re,Wd.parts]; exact b.parts_re B j
  | .cap _ _, _ => by simp only [Wd.re,Wd.parts]
  | .one _, _ => by simp only [Wd.re,Wd.parts]
  | .put _ _, _ => by simp only [Wd.re,Wd.parts]
  | .sm _ _ _, _ => by simp only [Wd.re,Wd.parts]
  | .inn _ _, _ => by simp only [Wd.re,Wd.parts]
  | .ptr _ _ _, _ => by simp only [Wd.re,Wd.parts]
  | .ovr _ _ _ _, _ => by simp only [Wd.re,Wd.parts]
  | .nst _ _ _ _, _ => by simp only [Wd.re,Wd.parts]
  | .hi _ _ _, _ => by simp only [Wd.re,Wd.parts]
  | .mk _ _ _ _, _ => by simp only [Wd.re,Wd.parts]
theorem Wd.tl_re (B : ℕ) : ∀ (e : Wd) (j : ℕ), (e.re B).tl j = e.tl j
  | .cat a b, 0 => by simp only [Wd.re,Wd.tl]; rw [b.den_re B]
  | .cat a b, j+1 => by simp only [Wd.re,Wd.tl]; exact b.tl_re B j
  | .cap _ _, _ => by simp only [Wd.re,Wd.tl]
  | .one _, _ => by simp only [Wd.re,Wd.tl]
  | .put _ _, _ => by simp only [Wd.re,Wd.tl]
  | .sm _ _ _, _ => by simp only [Wd.re,Wd.tl]
  | .inn _ _, _ => by simp only [Wd.re,Wd.tl]
  | .ptr _ _ _, _ => by simp only [Wd.re,Wd.tl]
  | .ovr _ _ _ _, _ => by simp only [Wd.re,Wd.tl]
  | .nst _ _ _ _, _ => by simp only [Wd.re,Wd.tl]
  | .hi _ _ _, _ => by simp only [Wd.re,Wd.tl]
  | .mk _ _ _ _, _ => by simp only [Wd.re,Wd.tl]
end

theorem Sp.has_re (B : ℕ) (X : Pat) : ∀ s : Sp, (s.re B).has X = s.has X
  | .eps => by simp only [Sp.re]
  | .ins i p q => by simp only [Sp.re,Sp.has,p.rows_re B,q.rows_re B]

theorem Wd.has_re (B : ℕ) (X : Pat) : ∀ e : Wd, (e.re B).has X = e.has X
  | .one s => by simp only [Wd.re,Wd.has,s.has_re B X]
  | .put s Y => by simp only [Wd.re,Wd.has,s.has_re B X,Y.rows_re B]
  | .sm s _ _ => by simp only [Wd.re,Wd.has,s.has_re B X]
  | .cat a b => by simp only [Wd.re,Wd.has,a.has_re B X,b.has_re B X]
  | .cap _ a => by simp only [Wd.re,Wd.has,a.has_re B X]
  | .inn _ a => by simp only [Wd.re,Wd.has,a.has_re B X]
  | .ptr _ a b => by simp only [Wd.re,Wd.has,a.has_re B X,b.has_re B X]
  | .ovr _ a _ _ => by simp only [Wd.re,Wd.has,a.has_re B X]
  | .nst _ a b c => by simp only [Wd.re,Wd.has,a.has_re B X,b.has_re B X,c.has_re B X]
  | .hi _ w _ => by simp only [Wd.re,Wd.has,w.has_re B X]
  | .mk _ w _ _ => by simp only [Wd.re,Wd.has,w.has_re B X]

theorem Wd.shut_re (B : ℕ) (e : Wd) : (e.re B).shut = e.shut := by
  cases e <;> simp only [Wd.re,Wd.shut]

/-! ## Rows of the parts -/

theorem Wd.has_short {e : Wd} (h : e.has X = true) (j : ℕ) : X.length < (e.den j).length := by
  obtain ⟨s,m,h⟩ := e.has_rows h
  rcases h with h|h
  · obtain ⟨A,R,q⟩ := e.occ_rows m j
    have l := Sp.has_len h (j+A.length)
    have len := congrArg List.length q
    simp only [List.length_append] at len
    omega
  · obtain ⟨A,R,q⟩ := h j
    have ps := s.pos (j+A.length)
    have len := congrArg List.length q
    simp only [List.length_append,Product.placed,relabel_len] at len
    omega

theorem placed_length (T : ℕ → Pat) (X : Pat) (j : ℕ) :
    (Product.placed T X j).length = (T j).length+X.length := by
  rw [Product.placed,List.length_append,relabel_len]

/-! ## The description is the same -/

mutual
/-- **With the budget of the number of rows, the tree keeps its description.** -/
theorem Tr.desc_re : ∀ (s : Tr) {D : Desc}, s.desc = some D → s.rows.length ≤ L →
    (s.re (rowsFuel L)).desc = some D
  | .leaf U n, D, h, l => by
    rw [Tr.desc] at h; rw [Tr.rows] at l; rw [Tr.re,Tr.desc]
    exact leafG_enough l h
  | .src p, D, h, _ => by rw [Tr.re]; exact h
  | .stub U, D, h, l => by
    rw [Tr.desc] at h; rw [Tr.rows] at l; rw [Tr.re,Tr.desc]
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [U.desc_re hE (by simp [innRows,closeAt] at l; omega)]; rfl
  | .row o U s w, D, h, l => by
    rw [Tr.desc] at h; rw [Tr.rows] at l; rw [Tr.re,Tr.desc]
    have lo := opRows_long o U.rows (w.den (slot U.rows))
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ic,fc⟩ := w.inc_re hc (slot U.rows) (by omega)
    have ne : c.isEmpty ≠ true := by
      intro q
      split at h
      · cases h
      · unfold finS at h; rw [if_pos q] at h; cases h
    rw [U.desc_re hE (by omega),Option.bind_some,
      Wd.pick_key (hk ▸ Wd.occ _ (s.jumps hk).1 ic ne),hk,Option.bind_some,ic,Option.bind_some,fc]
    exact h
  | .big o U X s w, D, h, l => by
    rw [Tr.desc] at h; rw [Tr.rows] at l; rw [Tr.re,Tr.desc]
    have lo := opRows_long o U.rows (w.den (slot U.rows))
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hX,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ic,fc⟩ := w.inc_re hc (slot U.rows) (by omega)
    split at h
    swap
    · cases h
    next t =>
    have ne : c.isEmpty ≠ true := by
      intro q; unfold finS at h; rw [if_pos q] at h; cases h
    have sh := Wd.has_short t.2.1 (slot U.rows)
    rw [U.desc_re hE (by omega),Option.bind_some,X.desc_re hX (by omega),Option.bind_some,hx,
      Option.bind_some,Wd.pick_key (hk ▸ Wd.occ _ (s.jumps hk).1 ic ne),hk,Option.bind_some,ic,
      Option.bind_some,fc,Wd.shut_re,X.rows_re,Wd.has_re,if_pos t]
    exact h
theorem Sp.key_re : ∀ (s : Sp) {k : SKey}, s.key = some k → ∀ j, (s.step j).length ≤ L →
    (s.re (rowsFuel L)).key = some k
  | .eps, k, h, _, _ => by rw [Sp.re]; exact h
  | .ins i p q, k, h, j, l => by
    rw [Sp.key] at h; rw [Sp.step] at l; rw [Sp.re,Sp.key]
    have ⟨a,b⟩ := stp_parts i p.rows q.rows j
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    rw [p.desc_re hp (by omega),q.desc_re hq (by omega),Option.bind_some,hu,Option.bind_some,
      Option.bind_some,hv]
    rfl
theorem Wd.inc_re : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → ∀ j,
    (e.den j).length ≤ L → (e.re (rowsFuel L)).inc D k = some c ∧
      ∀ k, (e.re (rowsFuel L)).fin k = e.fin k
  | .one s, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    have q := s.key_re hk j l
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,Option.bind_some]
    exact ⟨h,fun _ => by trivial⟩
  | .put s X, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,placed_length] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hX,hw⟩ := Option.bind_eq_some_iff.mp hw
    have q := s.key_re hk j (by omega)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,X.desc_re hX (by omega),Option.bind_some,hw]
    exact ⟨h,fun _ => by trivial⟩
  | .sm s X n, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,placed_length] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    have q := s.key_re hk j (by omega)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,smallG_enough (L:=L) (by omega) hf,Option.bind_some]
    exact ⟨h,fun _ => by trivial⟩
  | .cat a b, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,Calc.two,List.length_append] at l
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    obtain ⟨ib,fb⟩ := b.inc_re hy (j+(a.den j).length) (by omega)
    simp only [Wd.re,Wd.inc,Wd.fin,ia,ib,Option.bind_some,Option.map_some,h]
    exact ⟨trivial,fb⟩
  | .cap s a, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,capStep,List.length_append] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    split at h
    · cases h
    next ne =>
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ia ne)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,Option.bind_some,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .inn s a, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,innStep,capStep,List.length_append,List.length_append] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    split at h
    · cases h
    next ne =>
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ia ne)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,Option.bind_some,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .ptr s a b, D, k, c, h, j, l => by
    rw [Wd.inc] at h
    rw [Wd.den,ptrStep,capStep,List.length_append,List.length_append,Calc.two,List.length_append] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    obtain ⟨ib,_⟩ := b.inc_re hy (j+(a.den j).length) (by omega)
    split at h
    · cases h
    next ne =>
    have ic : (Wd.cat (a.re (rowsFuel L)) (b.re (rowsFuel L))).inc D k' = some (cnfAdd x y) := by
      rw [Wd.inc,ia,Option.bind_some,ib]; rfl
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ic ne)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,ib,Option.bind_some,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .ovr s a X n, D, k, c, h, j, l => by
    rw [Wd.inc] at h; rw [Wd.den,placed_length] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    split at h
    · cases h
    next ne =>
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ia fun z => ne (.inl z))
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,smallG_enough (L:=L) (by omega) hf,Option.bind_some,
      if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .nst s a b d, D, k, c, h, j, l => by
    rw [Wd.inc] at h
    rw [Wd.den,nestS] at l
    simp only [List.length_append] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := a.inc_re hx j (by omega)
    obtain ⟨ib,_⟩ := b.inc_re hy (j+(a.den j).length) (by omega)
    obtain ⟨id,_⟩ := d.inc_re hz (j+(a.den j).length+(b.den (j+(a.den j).length)).length) (by omega)
    split at h
    · cases h
    next ne =>
    have ic : (Wd.cat (.cat (a.re (rowsFuel L)) (b.re (rowsFuel L))) (d.re (rowsFuel L))).inc D k' =
        some (cnfAdd (cnfAdd x y) z) := by
      rw [Wd.inc,Wd.inc,ia,Option.bind_some,ib,Option.map_some,Option.bind_some,id]; rfl
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ic ne)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,ib,id,Option.bind_some,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .hi s w N, D, k, c, h, j, l => by
    obtain ⟨Z,z⟩ := Wd.hi_ext s w N j
    rw [Wd.inc] at h; rw [z,List.length_append] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := w.inc_re hx j (by omega)
    split at h
    · cases h
    next ne =>
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ia fun z => ne (.inl z))
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,Option.bind_some,w.wide_re,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
  | .mk s w p v, D, k, c, h, j, l => by
    obtain ⟨Z,z⟩ := Wd.mk_ext s w p v j
    rw [Wd.inc] at h; rw [z,List.length_append] at l
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ia,_⟩ := w.inc_re hx j (by omega)
    split at h
    · cases h
    next ne =>
    have q := Wd.pick_key (Wd.occ _ (s.jumps hk).1 ia ne)
    simp only [Wd.re,Wd.inc,Wd.fin,q,hk,ia,Option.bind_some,w.dS_re,hm,if_neg ne]
    exact ⟨h,fun _ => by trivial⟩
end

/-! ## The budget -/

/-- **The leaf budget of a tape**, a function of its number of rows. -/
def budget (U : Pat) : ℕ := rowsFuel U.length

/-- **The computed budget is enough**: a larger budget reads nothing more. -/
theorem treeD_enough {n : ℕ} (h : treeD n U = some D) (l : U.length ≤ L) :
    treeD (rowsFuel L) U = some D := by
  obtain ⟨s,_,rfl,e⟩ := (treeD_iff n U D).mp h
  exact (treeD_iff _ _ _).mpr ⟨s.re _,s.re_at _,s.rows_re _,s.desc_re e l⟩

/-- **The exact reader at the computed budget returns exactly the descriptions of the class.** -/
theorem treeD_budget (U : Pat) (D : Desc) : treeD (budget U) U = some D ↔
    ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  constructor
  · intro h
    obtain ⟨s,_,e,h⟩ := (treeD_iff _ _ _).mp h
    exact ⟨s,e,h⟩
  · rintro ⟨s,rfl,h⟩
    exact (treeD_iff _ _ _).mpr ⟨s.re _,s.re_at _,s.rows_re _,s.desc_re h le_rfl⟩

/-- **Membership is decided by one run.** -/
theorem treeBase_iff (U : Pat) : TreeBase U ↔ (treeD (budget U) U).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,e,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨D,(treeD_budget U D).mpr ⟨s,e,h⟩⟩
  · rintro ⟨D,h⟩
    obtain ⟨s,e,h⟩ := (treeD_budget U D).mp h
    exact ⟨s,e,by rw [h]; rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeD_budget
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeBase_iff
