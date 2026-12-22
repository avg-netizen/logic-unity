import LogicUnity.CrossRepo.RealizeCompletionTest
import LogicUnity.CrossRepo.RealizeTapePointwiseDescent

/-!
# Rigidity below the first image fails

Let f take c to b and b to p. For c < x < b set q = f(x).
Choose h critical at q taking q to p. Then h and h·h fix c, x
and b, and agree at p, while only h moves q. Applying them to f
gives the same first two critical images but different replies.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {c b x q p : α} {f h : E.A}

theorem jump (H : Leveled) {x y : ℕ} (l : x < y) :
    ∃ w : LTerm, let a := term (initial H) (root H) w
      (initial H).crit a = x ∧ (initial H).act a x = y := by
  let w := RealizeTapePointwise.pairWord x y
  obtain ⟨d,e⟩ := RealizeTapePointwise.pair_actions l (Nat.lt_succ_self _)
  have m := RealizeFiniteObservers.atom (initial H) (root H) (y+1) w
  have a := m.critical
  have u := m.image x (by omega)
  unfold w at a u
  simp only [initial_gamma,d,e] at a u
  refine ⟨w,?_,?_⟩
  · exact (min_eq_iff.mp a).elim (fun g => g.1) (fun g => by omega)
  · exact (min_eq_iff.mp u).elim (fun g => g.1) (fun g => by omega)

theorem square_critical (a : E.crit h = q) (d : E.act h q = p) :
    E.crit (E.app h h) = p := by rw [E.crit_app,a,d]

theorem square_agrees (d : E.act h q = p) :
    E.act (E.app h h) p = E.act h p := by
  have u := E.act_app h h q
  rwa [d] at u

theorem app_fixed {z : α} (a : z < E.crit h) (f : E.A) :
    E.act (E.app h f) z = E.act h (E.act f z) := by
  have e := E.act_app h f z
  rwa [E.crit_fix h z a] at e

theorem split_orbit (a : E.crit f = c) (d : E.act f c = b)
    (e : E.act f b = p) (l : c < x) (r : x < b)
    (v : E.crit h = E.act f x) (u : E.act h (E.act f x) = p) :
    let g := E.app h f
    let g' := E.app (E.app h h) f
    E.crit g = c ∧ E.crit g' = c ∧ E.act g c = b ∧ E.act g' c = b ∧
      E.act g b = E.act h p ∧ E.act g' b = E.act h p ∧
      E.act g x = p ∧ E.act g' x = E.act f x ∧ E.act f x < p ∧ p < E.act h p := by
  have lo : b < E.act f x := d.symm.trans_lt (E.act_strictMono _ l)
  have hi : E.act f x < p := (E.act_strictMono _ r).trans_eq e
  have h₀ := lo.trans_eq v.symm
  have h₁ := (lo.trans hi).trans_eq (square_critical v u).symm
  have step := (E.act_strictMono h hi)
  rw [u] at step
  dsimp only
  simp only [E.crit_app,a,u,E.crit_fix h c ((l.trans r).trans h₀),
    E.crit_fix (E.app h h) c ((l.trans r).trans h₁),
    app_fixed ((l.trans r).trans h₀),app_fixed ((l.trans r).trans h₁),
    app_fixed h₀,app_fixed h₁,app_fixed (r.trans h₀),app_fixed (r.trans h₁),
    d,e,E.crit_fix h b h₀,
    square_agrees u,E.crit_fix (E.app h h) _ (hi.trans_eq (square_critical v u).symm),
    hi,step,and_self]

def RigidBelow (E : EmbeddingAlgebra α) : Prop :=
  ∀ g g' : E.A, E.crit g = E.crit g' →
    ∀ b, E.act g (E.crit g) = b → E.act g' (E.crit g') = b → E.act g b = E.act g' b →
      ∀ x, E.crit g < x → x < b → E.act g x = E.act g' x

theorem not_rigid (H : Leveled) : ¬ RigidBelow (initial H) := by
  obtain ⟨w,c,d⟩ := jump H (by decide : 0 < 2)
  let f := term (initial H) (root H) w
  have l := (initial H).act_strictMono f (by decide : 1 < 2)
  obtain ⟨v,a,b⟩ := jump H l
  obtain ⟨e,g,i,j,k,m,n,o,p,_⟩ :=
    split_orbit c d rfl (by decide : 0 < 1) (by decide : 1 < 2) a b
  intro z
  have t := z _ _ (e.trans g.symm) 2 (by rw [e,i]) (by rw [g,j])
    (k.trans m.symm) 1 (by rw [e];decide) (by decide)
  exact p.ne (o.symm.trans (t.symm.trans n))

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.jump
#print axioms LogicUnity.CrossRepo.RealizeCompletion.split_orbit
#print axioms LogicUnity.CrossRepo.RealizeCompletion.not_rigid
