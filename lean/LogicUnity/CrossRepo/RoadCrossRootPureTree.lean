import LogicUnity.CrossRepo.RoadCrossRootPureWord

/-!
# CROSS-ROOT: trees without `ptr`, `nst`, `hi` at any depth

`Tr.Pure`: no word of the tree, at any depth, has one of the three constructors. `pure_tree`: a described tree that is
`Fit` has a pure tree with the same rows and the same description. `Fit` only restricts open rows (`.opn`) over a word
that is not one closed row: such a word is free of `nst` and `hi`, or its parts and letters are at most its base.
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
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {o : Op} {s : Sp}

mutual
/-- None of the three constructors in any word of the tree, at any depth. -/
def Tr.Pure : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => U.Pure
  | .row _ U s w => U.Pure ∧ s.Pure ∧ w.Pure
  | .big _ U X s w => U.Pure ∧ X.Pure ∧ s.Pure ∧ w.Pure
def Sp.Pure : Sp → Prop
  | .eps => True
  | .ins _ p q => p.Pure ∧ q.Pure
def Wd.Pure : Wd → Prop
  | .one s => s.Pure
  | .put s X => s.Pure ∧ X.Pure
  | .sm s _ _ => s.Pure
  | .cat a b => a.Pure ∧ b.Pure
  | .cap s a => s.Pure ∧ a.Pure
  | .inn s a => s.Pure ∧ a.Pure
  | .ptr _ _ _ => False
  | .ovr s a _ _ => s.Pure ∧ a.Pure
  | .nst _ _ _ _ => False
  | .hi _ _ _ => False
  | .mk s w _ _ => s.Pure ∧ w.Pure
end

mutual
/-- The condition on open rows, at every depth. -/
def Tr.Fit : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => U.Fit
  | .row o U s w => (U.Fit ∧ s.Fit ∧ w.Fit) ∧ (o = .opn → w.shut = true ∨ w.Soft ∨
      ∀ D, U.desc = some D → Bounds D w.trees)
  | .big _ U X s w => U.Fit ∧ X.Fit ∧ s.Fit ∧ w.Fit
def Sp.Fit : Sp → Prop
  | .eps => True
  | .ins _ p q => p.Fit ∧ q.Fit
def Wd.Fit : Wd → Prop
  | .one s => s.Fit
  | .put s X => s.Fit ∧ X.Fit
  | .sm s _ _ => s.Fit
  | .cat a b => a.Fit ∧ b.Fit
  | .cap s a => s.Fit ∧ a.Fit
  | .inn s a => s.Fit ∧ a.Fit
  | .ptr s a b => s.Fit ∧ a.Fit ∧ b.Fit
  | .ovr s a _ _ => s.Fit ∧ a.Fit
  | .nst s a b c => s.Fit ∧ a.Fit ∧ b.Fit ∧ c.Fit
  | .hi s w _ => s.Fit ∧ w.Fit
  | .mk s w _ _ => s.Fit ∧ w.Fit
end

theorem Wd.pure_of : ∀ e : Wd, e.Plain → e.Over Sp.Pure Tr.Pure → e.Pure
  | .one _, _, h => by rw [Wd.Pure]; exact h
  | .put _ _, _, h => by rw [Wd.Pure]; exact h
  | .sm _ _ _, _, h => by rw [Wd.Pure]; exact h
  | .cat a b, p, h => by rw [Wd.Pure]; exact ⟨a.pure_of p.1 h.1,b.pure_of p.2 h.2⟩
  | .cap _ a, p, h => by rw [Wd.Pure]; exact ⟨h.1,a.pure_of p h.2⟩
  | .inn _ a, p, h => by rw [Wd.Pure]; exact ⟨h.1,a.pure_of p h.2⟩
  | .ovr _ a _ _, p, h => by rw [Wd.Pure]; exact ⟨h.1,a.pure_of p h.2⟩
  | .mk _ w _ _, p, h => by rw [Wd.Pure]; exact ⟨h.1,w.pure_of p h.2⟩
  | .ptr _ _ _, p, _ => absurd p id
  | .nst _ _ _ _, p, _ => absurd p id
  | .hi _ _ _, p, _ => absurd p id

theorem Sp.pure_trees {X : Tr} (h : s.Pure) (m : X ∈ s.trees) : X.Pure := by
  cases s with
  | eps => exact absurd m List.not_mem_nil
  | ins i p q =>
    rw [Sp.Pure] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    · obtain rfl := List.mem_singleton.mp m; exact h.2

theorem Wd.pure_trees {X : Tr} : ∀ e : Wd, e.Over Sp.Pure Tr.Pure → X ∈ e.trees → X.Pure
  | .one _, h, m => Sp.pure_trees h m
  | .put _ _, h, m => (List.mem_cons.mp m).elim (fun e => e ▸ h.2) (Sp.pure_trees h.1)
  | .sm _ _ _, h, m => Sp.pure_trees h m
  | .cat a b, h, m => (List.mem_append.mp m).elim (a.pure_trees h.1) (b.pure_trees h.2)
  | .cap _ a, h, m => a.pure_trees h.2 m
  | .inn _ a, h, m => a.pure_trees h.2 m
  | .ovr _ a _ _, h, m => a.pure_trees h.2 m
  | .mk _ w _ _, h, m => w.pure_trees h.2 m
  | .hi _ w _, h, m => w.pure_trees h.2 m
  | .ptr _ a b, h, m => (List.mem_append.mp m).elim (a.pure_trees h.2.1) (b.pure_trees h.2.2)
  | .nst _ a b c, h, m => (List.mem_append.mp m).elim (fun m => (List.mem_append.mp m).elim (a.pure_trees h.2.1)
      (b.pure_trees h.2.2.1)) (c.pure_trees h.2.2.2)

/-! ## Changing the parts and letters of a word -/

def Wd.map (f : Sp → Sp) (g : Tr → Tr) : Wd → Wd
  | .one s => .one (f s)
  | .put s X => .put (f s) (g X)
  | .sm s X n => .sm (f s) X n
  | .cat a b => .cat (a.map f g) (b.map f g)
  | .cap s a => .cap (f s) (a.map f g)
  | .inn s a => .inn (f s) (a.map f g)
  | .ptr s a b => .ptr (f s) (a.map f g) (b.map f g)
  | .ovr s a X n => .ovr (f s) (a.map f g) X n
  | .nst s a b c => .nst (f s) (a.map f g) (b.map f g) (c.map f g)
  | .hi s w N => .hi (f s) (w.map f g) N
  | .mk s w p v => .mk (f s) (w.map f g) p v

/-- The changes keep the rows and the descriptions. -/
structure SameAll (f : Sp → Sp) (g : Tr → Tr) : Prop where
  step : ∀ s, (f s).step = s.step
  key : ∀ s, (f s).key = s.key
  has : ∀ s X, (f s).has X = s.has X
  low : ∀ s D, Bounds D s.trees → Bounds D (f s).trees
  rows : ∀ X, (g X).rows = X.rows
  desc : ∀ X, (g X).desc = X.desc

section
variable {f : Sp → Sp} {g : Tr → Tr}

theorem map_dep : ∀ (e : Wd) (p : List Dir) (o : Bool), (e.map f g).dep p o = e.dep p o
  | .cat _ _, [], _ => by rw [Wd.map,Wd.dep,Wd.dep]
  | .cat a _, .l::p, o => by rw [Wd.map,Wd.dep,Wd.dep,map_dep a]
  | .cat _ b, .r::p, _ => by rw [Wd.map,Wd.dep,Wd.dep,map_dep b]
  | .cap _ a, .c::p, o => by rw [Wd.map,Wd.dep,Wd.dep,map_dep a]
  | .cat _ _, .c::_, _ => by simp [Wd.map,Wd.dep]
  | .cat _ _, .s::_, _ => by simp [Wd.map,Wd.dep]
  | .cap _ _, [], _ => by simp [Wd.map,Wd.dep]
  | .cap _ _, .l::_, _ => by simp [Wd.map,Wd.dep]
  | .cap _ _, .r::_, _ => by simp [Wd.map,Wd.dep]
  | .cap _ _, .s::_, _ => by simp [Wd.map,Wd.dep]
  | .one _, _, _ => by simp [Wd.map,Wd.dep]
  | .put _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .sm _ _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .inn _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .ptr _ _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .ovr _ _ _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .nst _ _ _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .hi _ _ _, _, _ => by simp [Wd.map,Wd.dep]
  | .mk _ _ _ _, _, _ => by simp [Wd.map,Wd.dep]

theorem map_dS : ∀ (e : Wd) (p : List Dir), (e.map f g).dS p = e.dS p
  | .cat a _, .l::p => by rw [Wd.map,Wd.dS,Wd.dS,map_dS a]
  | .cap _ a, .c::p => by rw [Wd.map,Wd.dS,Wd.dS,map_dS a,map_dep a]
  | .mk _ w p v, [.s] => by rw [Wd.map,Wd.dS,Wd.dS,map_dS w]
  | .cat _ _, [] => by simp [Wd.map,Wd.dS]
  | .cat _ _, .r::_ => by simp [Wd.map,Wd.dS]
  | .cat _ _, .c::_ => by simp [Wd.map,Wd.dS]
  | .cat _ _, .s::_ => by simp [Wd.map,Wd.dS]
  | .cap _ _, [] => by simp [Wd.map,Wd.dS]
  | .cap _ _, .l::_ => by simp [Wd.map,Wd.dS]
  | .cap _ _, .r::_ => by simp [Wd.map,Wd.dS]
  | .cap _ _, .s::_ => by simp [Wd.map,Wd.dS]
  | .mk _ _ _ _, [] => by simp [Wd.map,Wd.dS]
  | .mk _ _ _ _, .l::_ => by simp [Wd.map,Wd.dS]
  | .mk _ _ _ _, .r::_ => by simp [Wd.map,Wd.dS]
  | .mk _ _ _ _, .c::_ => by simp [Wd.map,Wd.dS]
  | .mk _ _ _ _, .s::_::_ => by simp [Wd.map,Wd.dS]
  | .one _, _ => by simp [Wd.map,Wd.dS]
  | .put _ _, _ => by simp [Wd.map,Wd.dS]
  | .sm _ _ _, _ => by simp [Wd.map,Wd.dS]
  | .inn _ _, _ => by simp [Wd.map,Wd.dS]
  | .ptr _ _ _, _ => by simp [Wd.map,Wd.dS]
  | .ovr _ _ _ _, _ => by simp [Wd.map,Wd.dS]
  | .nst _ _ _ _, _ => by simp [Wd.map,Wd.dS]
  | .hi _ _ _, _ => by simp [Wd.map,Wd.dS]

theorem map_wide : ∀ e : Wd, (e.map f g).wide = e.wide
  | .cat a b => by rw [Wd.map,Wd.wide,Wd.wide,map_wide b]
  | .one _ => rfl
  | .put _ _ => rfl
  | .sm _ _ _ => rfl
  | .cap _ _ => rfl
  | .inn _ _ => rfl
  | .ptr _ _ _ => rfl
  | .ovr _ _ _ _ => rfl
  | .nst _ _ _ _ => rfl
  | .hi _ _ _ => rfl
  | .mk _ _ _ _ => rfl

theorem map_shut (e : Wd) : (e.map f g).shut = e.shut := by cases e <;> rfl

theorem map_soft : ∀ e : Wd, e.Soft → (e.map f g).Soft
  | .cat a b, h => ⟨map_soft a h.1,map_soft b h.2⟩
  | .cap _ a, h => map_soft a h
  | .inn _ a, h => map_soft a h
  | .ptr _ a b, h => ⟨map_soft a h.1,map_soft b h.2⟩
  | .ovr _ a _ _, h => map_soft a h
  | .mk _ w _ _, h => map_soft w h
  | .nst _ _ _ _, h => absurd h id
  | .hi _ _ _, h => absurd h id
  | .one _, _ => trivial
  | .put _ _, _ => trivial
  | .sm _ _ _, _ => trivial

variable (h : SameAll f g)
include h

theorem map_den : ∀ e : Wd, (e.map f g).den = e.den ∧ (∀ p j, (e.map f g).mkpos p j = e.mkpos p j) ∧
    (∀ m, (e.map f g).parts m = e.parts m) ∧ ∀ m, (e.map f g).tl m = e.tl m
  | .one s => ⟨by rw [Wd.map,Wd.den,Wd.den,h.step],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .put s X => ⟨by rw [Wd.map,Wd.den,Wd.den,h.step,h.rows],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .sm s X n => ⟨by rw [Wd.map,Wd.den,Wd.den,h.step],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .cat a b => by
    obtain ⟨a1,a2,a3,a4⟩ := map_den a
    obtain ⟨b1,b2,b3,b4⟩ := map_den b
    refine ⟨by rw [Wd.map,Wd.den,Wd.den,a1,b1],fun p j => ?_,fun m => ?_,fun m => ?_⟩
    · rcases p with _|⟨_|_|_|_,p⟩
      · rw [Wd.map,Wd.mkpos,Wd.mkpos,a1]
      · rw [Wd.map,Wd.mkpos,Wd.mkpos,a2]
      · rw [Wd.map,Wd.mkpos,Wd.mkpos,a1,b2]
      · simp [Wd.map,Wd.mkpos]
      · simp [Wd.map,Wd.mkpos]
    · cases m with
      | zero => rw [Wd.map,Wd.parts,Wd.parts,a1]
      | succ m => rw [Wd.map,Wd.parts,Wd.parts,b3]
    · cases m with
      | zero => rw [Wd.map,Wd.tl,Wd.tl,b1]
      | succ m => rw [Wd.map,Wd.tl,Wd.tl,b4]
  | .cap s a => by
    obtain ⟨a1,a2,_,_⟩ := map_den a
    refine ⟨by rw [Wd.map,Wd.den,Wd.den,a1],fun p j => ?_,fun _ => by simp [Wd.map,Wd.parts],
      fun _ => by simp [Wd.map,Wd.tl]⟩
    rcases p with _|⟨_|_|_|_,p⟩
    · simp [Wd.map,Wd.mkpos]
    · simp [Wd.map,Wd.mkpos]
    · simp [Wd.map,Wd.mkpos]
    · rw [Wd.map,Wd.mkpos,Wd.mkpos,a2]
    · simp [Wd.map,Wd.mkpos]
  | .inn s a => ⟨by rw [Wd.map,Wd.den,Wd.den,(map_den a).1],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .ptr s a b => ⟨by rw [Wd.map,Wd.den,Wd.den,(map_den a).1,(map_den b).1],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .ovr s a X n => ⟨by rw [Wd.map,Wd.den,Wd.den,(map_den a).1],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .nst s a b c => ⟨by rw [Wd.map,Wd.den,Wd.den,(map_den a).1,(map_den b).1,(map_den c).1],
      fun _ _ => by simp [Wd.map,Wd.mkpos],fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .hi s w N => by
    obtain ⟨a1,_,a3,a4⟩ := map_den w
    exact ⟨by rw [Wd.map,Wd.den,Wd.den,map_wide,a1,a4,funext a3],fun _ _ => by simp [Wd.map,Wd.mkpos],
      fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
  | .mk s w p v => by
    obtain ⟨a1,a2,_,_⟩ := map_den w
    refine ⟨?_,fun q j => ?_,fun _ => by simp [Wd.map,Wd.parts],fun _ => by simp [Wd.map,Wd.tl]⟩
    · rw [Wd.map,Wd.den,Wd.den,map_dS,a1]
      simp only [a2]
    · rcases q with _|⟨_|_|_|_,q⟩
      · simp [Wd.map,Wd.mkpos]
      · simp [Wd.map,Wd.mkpos]
      · simp [Wd.map,Wd.mkpos]
      · simp [Wd.map,Wd.mkpos]
      · rw [Wd.map,Wd.mkpos,Wd.mkpos,a2]

theorem map_inc (D : Desc) : ∀ (e : Wd) (k : SKey), (e.map f g).inc D k = e.inc D k
  | .one s, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]
  | .put s X, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key,h.desc]
  | .sm s X n, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]
  | .cat a b, k => by rw [Wd.map,Wd.inc,Wd.inc,map_inc D a,map_inc D b]
  | .cap s a, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]; simp only [map_inc D a]
  | .inn s a, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]; simp only [map_inc D a]
  | .ptr s a b, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]; simp only [map_inc D a,map_inc D b]
  | .ovr s a X n, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key]; simp only [map_inc D a]
  | .nst s a b c, k => by
    rw [Wd.map,Wd.inc,Wd.inc,h.key]; simp only [map_inc D a,map_inc D b,map_inc D c]
  | .hi s w N, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key,map_wide]; simp only [map_inc D w]
  | .mk s w p v, k => by rw [Wd.map,Wd.inc,Wd.inc,h.key,map_dS]; simp only [map_inc D w]

theorem map_fin (k : SKey) : ∀ e : Wd, (e.map f g).fin k = e.fin k
  | .cat a b => by rw [Wd.map,Wd.fin,Wd.fin,map_fin k b]
  | .one _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .put _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .sm _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .cap _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .inn _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .ptr _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .ovr _ _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .nst _ _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .hi _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]
  | .mk _ _ _ _ => by rw [Wd.map,Wd.fin,Wd.fin,h.key]

theorem map_has (X : Pat) : ∀ e : Wd, (e.map f g).has X = e.has X
  | .cat a b => by simp only [Wd.map,Wd.has,map_has X a,map_has X b]
  | .one _ => by simp only [Wd.map,Wd.has,h.has]
  | .put _ _ => by simp only [Wd.map,Wd.has,h.has,h.rows]
  | .sm _ _ _ => by simp only [Wd.map,Wd.has,h.has]
  | .cap _ a => by simp only [Wd.map,Wd.has,map_has X a]
  | .inn _ a => by simp only [Wd.map,Wd.has,map_has X a]
  | .ptr _ a b => by simp only [Wd.map,Wd.has,map_has X a,map_has X b]
  | .ovr _ a _ _ => by simp only [Wd.map,Wd.has,map_has X a]
  | .nst _ a b c => by simp only [Wd.map,Wd.has,map_has X a,map_has X b,map_has X c]
  | .hi _ w _ => by simp only [Wd.map,Wd.has,map_has X w]
  | .mk _ w _ _ => by simp only [Wd.map,Wd.has,map_has X w]

theorem map_low : ∀ e : Wd, Bounds D e.trees → Bounds D (e.map f g).trees
  | .one s, b => h.low s D b
  | .put s X, b => fun Y m w hw => by
    rcases List.mem_cons.mp m with rfl|m
    · rw [h.desc] at hw; exact b X List.mem_cons_self w hw
    · exact h.low s D (fun Z m => b Z (List.mem_cons_of_mem _ m)) Y m w hw
  | .sm s _ _, b => h.low s D b
  | .cat x y, b => fun Y m => (List.mem_append.mp m).elim
      (map_low x (fun Z m => b Z (List.mem_append_left _ m)) Y)
      (map_low y (fun Z m => b Z (List.mem_append_right _ m)) Y)
  | .cap _ a, b => map_low a b
  | .inn _ a, b => map_low a b
  | .ptr _ x y, b => fun Y m => (List.mem_append.mp m).elim
      (map_low x (fun Z m => b Z (List.mem_append_left _ m)) Y)
      (map_low y (fun Z m => b Z (List.mem_append_right _ m)) Y)
  | .ovr _ a _ _, b => map_low a b
  | .nst _ x y z, b => fun Y m => (List.mem_append.mp m).elim (fun m => (List.mem_append.mp m).elim
      (map_low x (fun Z m => b Z (List.mem_append_left _ (List.mem_append_left _ m))) Y)
      (map_low y (fun Z m => b Z (List.mem_append_left _ (List.mem_append_right _ m))) Y))
      (map_low z (fun Z m => b Z (List.mem_append_right _ m)) Y)
  | .hi _ w _, b => map_low w b
  | .mk _ w _ _, b => map_low w b
end

/-! ## Choosing pure parts and letters -/

def PureTr (X t : Tr) : Prop := t.Pure ∧ t.rows = X.rows ∧ t.desc = X.desc
def PureSp (s s' : Sp) : Prop := s'.Pure ∧ s'.step = s.step ∧ s'.key = s.key ∧ (∀ X, s'.has X = s.has X) ∧
  ∀ D, Bounds D s.trees → Bounds D s'.trees

open Classical in
noncomputable def pureT (X : Tr) : Tr := if h : ∃ t, PureTr X t then h.choose else X
open Classical in
noncomputable def pureS (s : Sp) : Sp := if h : ∃ t, PureSp s t then h.choose else s

theorem pureT_spec {X : Tr} (h : ∃ t, PureTr X t) : PureTr X (pureT X) := by
  rw [pureT,dif_pos h]; exact h.choose_spec
theorem pureS_spec {s : Sp} (h : ∃ t, PureSp s t) : PureSp s (pureS s) := by
  rw [pureS,dif_pos h]; exact h.choose_spec

theorem pure_same : SameAll pureS pureT := by
  have S : ∀ s, (pureS s).step = s.step ∧ (pureS s).key = s.key ∧ (∀ X, (pureS s).has X = s.has X) ∧
      ∀ D, Bounds D s.trees → Bounds D (pureS s).trees := fun s => by
    by_cases h : ∃ t, PureSp s t
    · exact (pureS_spec h).2
    · rw [pureS,dif_neg h]; exact ⟨rfl,rfl,fun _ => rfl,fun _ => id⟩
  have T : ∀ X, (pureT X).rows = X.rows ∧ (pureT X).desc = X.desc := fun X => by
    by_cases h : ∃ t, PureTr X t
    · exact (pureT_spec h).2
    · rw [pureT,dif_neg h]; exact ⟨rfl,rfl⟩
  exact ⟨fun s => (S s).1,fun s => (S s).2.1,fun s => (S s).2.2.1,fun s => (S s).2.2.2,fun X => (T X).1,
    fun X => (T X).2⟩

/-! ## One row -/

theorem finS_some (h : (finS o k D c).isSome = true) : (finS o k N c).isSome = true := by
  unfold finS at h ⊢
  split at h
  · cases h
  next ne =>
  rw [if_neg ne]
  cases k with
  | none => rw [Option.isSome_map] at h ⊢; exact h
  | some k =>
    change (finish o k.1 k.2.1 k.2.2 D c).isSome = true at h
    change (finish o k.1 k.2.1 k.2.2 N c).isSome = true
    unfold finish at h ⊢
    obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next t => rw [hd,Option.bind_some,if_pos t]; rfl
    next => cases h

theorem at_rows {X : Tr} (h : X.desc = some D) : AtT D.rank (slot X.rows) :=
  ⟨_,_,(X.reads h).block,(X.reads h).len,slot_gt (X.reads h).len,le_rfl,D.rank_eps,le_rfl⟩

/-- The row over a base with the amount computed over `M`: the base itself or a part or letter of the word. -/
theorem row_pure {U : Tr} {w : Wd} {M : Desc} (hU : U.desc = some D) (pU : U.Pure) (ps : s.Pure)
    (pw : w.Over Sp.Pure Tr.Pure) (hk : s.key = some k) (okM : M.Ok) (le : D.rank ≤ M.rank)
    (hM : M = D ∨ ∃ (X : Tr) (x : Expr), X.Pure ∧ X.desc.bind asExpr = some x ∧ M = pureD x ∧ w.has X.rows = true)
    (hc : w.inc M k = some c) (hf : (finS o k M c).isSome = true) (ho : o ≠ .opn ∨ w.shut = true ∧ w.fin k = true) :
    ∃ t : Tr, t.Pure ∧ t.rows = opRows o U.rows (w.den (slot U.rows)) ∧ t.desc.isSome = true := by
  have rU := U.reads hU
  obtain ⟨g,jl⟩ := s.jumps hk
  obtain ⟨N,okN,le',b,q⟩ := max_exists okM w.trees
  have hN := inc_mono okM okN le' w hc
  have q' : N = D ∨ ∃ (X : Tr) (x : Expr), X.Pure ∧ X.desc.bind asExpr = some x ∧ N = pureD x ∧ w.has X.rows = true := by
    rcases q with rfl|⟨X,m,x,hx,rfl⟩
    · exact hM
    · exact .inr ⟨X,x,Wd.pure_trees w pw m,hx,rfl,w.trees_has m⟩
  have fN : (finS o k N c).isSome = true := finS_some hf
  rcases q' with rfl|⟨X,x,pX,hx,rfl,hs⟩
  · obtain ⟨e,t⟩ := amount_plain okN (at_rows hU) g jl w (inc_low w hN b) hN
    refine ⟨.row o U s e,by rw [Tr.Pure]; exact ⟨pU,ps,e.pure_of t.plain (t.keep _ _ pw)⟩,by
      rw [Tr.rows,t.den],?_⟩
    rw [Tr.desc,hU,Option.bind_some,hk,Option.bind_some,t.inc,Option.bind_some,
      if_neg (fun q => ho.elim (fun h => h q.1) fun h => by
        rw [t.fin h.2] at q; exact Bool.noConfusion q.2)]
    exact fN
  · obtain ⟨Dx,hX,hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain rfl := asExpr_some hx'
    obtain ⟨e,t⟩ := amount_plain okN (at_rows hX) g jl w (inc_low w hN b) hN
    refine ⟨.big o U X s e,by rw [Tr.Pure]; exact ⟨pU,pX,ps,e.pure_of t.plain (t.keep _ _ pw)⟩,by
      rw [Tr.rows,t.den],?_⟩
    have ld : (cmpG D (pureD x) != .gt) = true := by
      have q := cmpG_spec rU.ok okN
      cases e : cmpG D (pureD x) with
      | lt => rfl
      | eq => rfl
      | gt => rw [e] at q; exact absurd (show (pureD x).rank < D.rank from q) (not_lt.mpr (le.trans le'))
    rw [Tr.desc,hU,Option.bind_some,hx,Option.bind_some,hk,Option.bind_some,t.inc,Option.bind_some,
      if_pos ⟨ho.imp id fun h => ⟨t.shut.trans h.1,t.fin h.2⟩,by rw [t.has]; exact hs,ld⟩]
    exact fN

/-- With equal rows the descriptions are equal. -/
theorem same_desc_of {t t' : Tr} (h : t.desc = some D) (r : t'.rows = t.rows) (q : t'.desc.isSome = true) :
    t'.desc = some D := by
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp q
  rw [hE,(t'.reads hE).unique (r ▸ t.reads h)]

mutual
/-- **Every described tree that is `Fit` has a tree without `ptr`, `nst`, `hi` at any depth**, with the same rows and the
same description. -/
theorem pure_tree : ∀ (t : Tr) {D : Desc}, t.desc = some D → t.Fit → ∃ t', PureTr t t'
  | .leaf U n, D, h, _ => ⟨_,by rw [Tr.Pure]; trivial,rfl,rfl⟩
  | .src p, D, h, _ => ⟨_,by rw [Tr.Pure]; trivial,rfl,rfl⟩
  | .stub U, D, h, f => by
    rw [Tr.Fit] at f
    rw [Tr.desc] at h
    obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨U',p,r,d⟩ := pure_tree U hE f
    exact ⟨.stub U',by rw [Tr.Pure]; exact p,by rw [Tr.rows,Tr.rows,r],by rw [Tr.desc,Tr.desc,d]⟩
  | .row o U s w, D, h, f => by
    rw [Tr.Fit] at f
    have h0 := h
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next no =>
    obtain ⟨U',pU,rU,dU⟩ := pure_tree U hE f.1.1
    obtain ⟨ps,es,ks,_,_⟩ := pureS_spec (pure_step s hk f.1.2.1)
    have pw := pure_word w hc f.1.2.2
    have m := pure_same
    have den := (map_den m w).1
    have hc' := hc
    rw [← map_inc m E w k] at hc'
    have no' : ¬ (o = .opn ∧ (w.map pureS pureT).fin k = false) := by rw [map_fin m]; exact no
    -- the word may keep its base
    have keep : (∃ e, Swap E k c (w.map pureS pureT) e) → ∃ t', PureTr (.row o U s w) t' := by
      rintro ⟨e,t⟩
      refine ⟨.row o U' (pureS s) e,by rw [Tr.Pure]; exact ⟨pU,ps,e.pure_of t.plain (t.keep _ _ pw)⟩,by
        rw [Tr.rows,Tr.rows,t.den,den,rU],?_⟩
      rw [h0,Tr.desc,dU,hE,Option.bind_some,ks,hk,Option.bind_some,t.inc,Option.bind_some,if_neg]
      · exact h
      · rintro ⟨q,z⟩
        refine no' ⟨q,?_⟩
        cases y : (w.map pureS pureT).fin k with
        | false => rfl
        | true => rw [t.fin y] at z; cases z
    have move : (o ≠ .opn ∨ w.shut = true ∧ w.fin k = true) → ∃ t', PureTr (.row o U s w) t' := fun ho => by
      obtain ⟨t,p,r,q⟩ := row_pure (o:=o) (dU.trans hE) pU ps pw (ks.trans hk) (U.reads hE).ok le_rfl (.inl rfl) hc'
        (by rw [h]; rfl) (by rw [map_shut,map_fin m]; exact ho)
      have r' : t.rows = (Tr.row o U s w).rows := by rw [r,den,rU,Tr.rows]
      exact ⟨t,p,r',(same_desc_of h0 r' q).trans h0.symm⟩
    by_cases ho : o = .opn
    · rcases f.2 ho with q|q|q
      · refine move (.inr ⟨q,?_⟩)
        cases y : w.fin k with
        | true => rfl
        | false => exact absurd ⟨ho,y⟩ no
      · exact keep ⟨_,soft_swap (map_soft w q) hc'⟩
      · obtain ⟨g,jl⟩ := s.jumps hk
        exact keep (amount_plain (U.reads hE).ok (at_rows hE) g jl _ (inc_low _ hc' (map_low m w (q E hE))) hc')
    · exact move (.inl ho)
  | .big o U X s w, D, h, f => by
    rw [Tr.Fit] at f
    have h0 := h
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨ho,hs,le⟩ := t
    obtain ⟨Dx,hX,hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨U',pU,rU,dU⟩ := pure_tree U hE f.1
    obtain ⟨X',pX,rX,dX⟩ := pure_tree X hX f.2.1
    obtain ⟨ps,es,ks,_,_⟩ := pureS_spec (pure_step s hk f.2.2.1)
    have pw := pure_word w hc f.2.2.2
    have m := pure_same
    have den := (map_den m w).1
    rw [← map_inc m _ w k] at hc
    have okx := pureD_ok ((X.reads hX).ok.expr hx').1
    have ld : E.rank ≤ (pureD x).rank := by
      have q := cmpG_spec (U.reads hE).ok okx
      cases e : cmpG E (pureD x) with
      | lt => rw [e] at q; exact (show E.rank < (pureD x).rank from q).le
      | eq => rw [e] at q; exact (show E.rank = (pureD x).rank from q).le
      | gt => rw [e] at le; cases le
    obtain ⟨t,p,r,q⟩ := row_pure (o:=o) (dU.trans hE) pU ps pw (ks.trans hk) okx ld
      (.inr ⟨X',x,pX,by rw [dX]; exact hx,rfl,by rw [map_has m,rX]; exact hs⟩) hc (by rw [h]; rfl)
        (by rw [map_shut,map_fin m]; exact ho)
    have r' : t.rows = (Tr.big o U X s w).rows := by rw [r,den,rU,Tr.rows]
    exact ⟨t,p,r',(same_desc_of h0 r' q).trans h0.symm⟩
theorem pure_step : ∀ (s : Sp) {k : SKey}, s.key = some k → s.Fit → ∃ s', PureSp s s'
  | .eps, _, _, _ => ⟨.eps,by rw [Sp.Pure]; trivial,rfl,rfl,fun _ => rfl,fun _ => id⟩
  | .ins i p q, k, h, f => by
    rw [Sp.Fit] at f
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,hp,_⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨_,hq,_⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨p',pp,rp,dp⟩ := pure_tree p hp f.1
    obtain ⟨q',pq,rq,dq⟩ := pure_tree q hq f.2
    refine ⟨.ins i p' q',by rw [Sp.Pure]; exact ⟨pp,pq⟩,by rw [Sp.step,Sp.step,rp,rq],by
      rw [Sp.key,Sp.key,dp,dq],fun X => by rw [Sp.has,Sp.has,rp,rq],fun D b Y m w hw => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · rw [dp] at hw; exact b p List.mem_cons_self w hw
    · obtain rfl := List.mem_singleton.mp m
      rw [dq] at hw; exact b q (List.mem_cons_of_mem _ (List.mem_singleton_self _)) w hw
theorem pure_word : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → e.Fit →
    (e.map pureS pureT).Over Sp.Pure Tr.Pure
  | .one s, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact (pureS_spec (pure_step s hk f)).1
  | .put s X, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hX,_⟩ := Option.bind_eq_some_iff.mp hw
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,(pureT_spec (pure_tree X hX f.2)).1⟩
  | .sm s X n, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact (pureS_spec (pure_step s hk f)).1
  | .cat x y, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨pure_word x hx f.1,pure_word y hy f.2⟩
  | .cap s a, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word a hc f.2⟩
  | .inn s a, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word a hc f.2⟩
  | .ptr s x y, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word x hx f.2.1,pure_word y hy f.2.2⟩
  | .ovr s a X n, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word a hc f.2⟩
  | .nst s x y z, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word x hx f.2.1,pure_word y hy f.2.2.1,pure_word z hz f.2.2.2⟩
  | .hi s w n, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word w hc f.2⟩
  | .mk s w p v, D, k, c, h, f => by
    rw [Wd.Fit] at f
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(pureS_spec (pure_step s hk f.1)).1,pure_word w hc f.2⟩
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
