import LogicUnity.CrossRepo.RealizeReplicaDouble

/-! # Finite comparisons give comparisons of the literal E limits -/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

def periodic (m n a : ℕ) (f : ℕ → ℕ) :=
  repeatMap a (m+1-a) (n+1-f a) f

structure Link (P Q : Pat) (f : ℕ → ℕ) (T S : Deck) : Prop where
  left : Valid P
  lim : Raw.case P = .limit
  right : Valid Q
  lim' : Raw.case Q = .limit
  all : ∀ n, Carries (width P n) (width Q n) f (branch P T n) (branch Q S n)

theorem attach_call (v : Valid P) (p : 3 ≤ a) (b : a ≤ P.length) (n : ℕ) :
    Eiter a (n+1) P = some (child (attach P a) n) := by
  have e : Raw.E (attach P a) (n+1) = Eiter a (n+1) P := by
    simp only [Raw.E,attach,List.getLast?_concat,List.dropLast_concat,nodeRow,
      if_neg (by omega : a ≠ 0)]
    rfl
  obtain ⟨u,l⟩ := attach_valid v p b
  exact e.symm.trans (run u l n)

theorem Carries.periods (h : Carries m n f T S) (b : a ≤ m) :
    Band a (m+1-a) (n+1-f a) (periodic m n a f) ∧
    ∀ x ≤ m+1, periodic m n a f x = f x := by
  have p : 0 < m+1-a := by omega
  have u := (h.mono (show a < m+1 by omega)).trans_eq h.top
  have e : f (a+(m+1-a)) = f a+(n+1-f a) := by
    rw [Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega),h.top]
  exact ⟨repeat_band p h.mono e,fun x l => repeat_initial p e x (by omega)⟩

theorem Carries.link (h : Carries P.length Q.length f T S) (v : Valid P) (u : Valid Q)
    (p : 3 ≤ a) (b : a ≤ P.length) (J : Code) :
    Link (attach P a) (attach Q (f a)) (periodic P.length Q.length a f)
      (snocWord T J) (snocWord S J) := by
  let g := periodic P.length Q.length a f
  obtain ⟨d,l⟩ := h.periods b
  have keep : g a = f a := l a (by omega)
  have q : 3 ≤ f a := p.trans h.mono.le_apply
  have c := (h.cut (by omega : 0 < a) b).2
  obtain ⟨v1,lim⟩ := attach_valid v p b
  obtain ⟨v2,lim'⟩ := attach_valid u q c
  refine ⟨v1,lim,v2,lim',fun n => ?_⟩
  have k := h.congr d.mono l
  have w : Band a (P.length+1-a) (Q.length+1-g a) g := by rw [keep];exact d
  have y : Eiter (g a) (n+1) Q = some (child (attach Q (f a)) n) := by
    rw [keep];exact attach_call u q c n
  have e := k.expand_all (by omega : 0 < a) b w v u (attach_call v p b n) y J 0
  rw [branch_snoc (by omega : 0 < a),branch_snoc (by omega : 0 < f a)]
  rw [l a (by omega)] at e
  exact e

namespace Link
variable (h : Link P Q f T S)
include h

theorem change : Change (width P) (width Q) f :=
  ⟨grows h.left h.lim,grows h.right h.lim',(h.all 0).mono,fun n => (h.all n).top⟩

theorem trans (k : Link Q R g S V) : Link P R (g ∘ f) T V :=
  ⟨h.left,h.lim,k.right,k.lim',fun n => (h.all n).trans (k.all n)⟩

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A}

theorem points (y : AtLimit C j Q S) (k : ℕ) :
    pointCode Q S (f k) = pointCode P T k := by
  have l := long h.left h.lim k
  have e := h.all k
  have b : k ≤ width P k + 1 := by omega
  rw [y.point k _ ((e.mono.monotone b).trans_eq e.top)]
  exact e.point _ b

theorem actions (y : AtLimit C j Q S) {k z : ℕ}
    (l : f (k+1) ≤ z+1) (r : z+1 < f (k+2)) :
    actionCode Q S z = actionCode P T k := by
  have b := long h.left h.lim k
  have e := h.all k
  have p := (e.mono.monotone (show k+2 ≤ width P k+1 by omega)).trans_eq e.top
  rw [y.action k z (by omega)]
  exact e.words (k+1) (by omega) b (z+1) l r

theorem names (y : AtLimit C j Q S) :
    named C j Q S ∘ f = named C j P T :=
  funext fun k => congrArg (pin C j) (h.points y k)

end Link


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.attach_call
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.periods
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.link
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.change
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.trans
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.points
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.actions
#print axioms LogicUnity.CrossRepo.RealizeReplica.Link.names
