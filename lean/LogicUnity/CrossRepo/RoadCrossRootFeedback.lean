import LogicUnity.CrossRepo.RoadCrossRootLoop

/-!
# Totality up to the next fixed point
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

theorem walk_ceiling (v : IsNormal F) (e : EpsilonRange F) (α : O) :
    let z := ⨆ n, walkIndex F α n
    F α < z ∧ F z=z := by
  have l : F α ≤ walkIndex F α 1 := le_add_self
  refine ⟨(l.trans_lt (e.strict α (by decide : 1<2))).trans_le (Ordinal.le_iSup _ 2),
    le_antisymm ?_ v.strictMono.le_apply⟩
  rw [v.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun n=>le_trans ?_ (Ordinal.le_iSup _ (n+1))
  rw [walk_next]
  exact le_add_self

theorem spend_total (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Spare E (upgrade T) U (F α)) (d : Amount E xs x)
    (l : ∀ t, F α < t → F t=t → x<t) :
    ∃ Y, Hits (spend T U xs) Y ∧ Spare E T Y (F (α+x)) := by
  obtain ⟨a,b⟩ := walk_ceiling s.normal e α
  obtain ⟨n,r⟩ := Ordinal.lt_iSup_iff.mp (l _ a b)
  exact spend_bound h s e (u.repeats s.toSegment.feed (s.feed_rank u.block u.len)) d
    (n:=n) (r.trans_le s.normal.strictMono.le_apply)

theorem section_advances (g : Jumps T F) (v : Block V a) (w : Block W b) :
    Advances (writeAtPair T V W) (sectionAfter F a b) := by
  refine ⟨(linked_level v w g).toSegment,section_normal g.normal g.eps a b,?_⟩
  intro U x h l
  unfold sectionAfter at h ⊢
  rw [←add_assoc]
  exact (linked_level v w g).advances.step h l

theorem section_eps (g : Jumps T F) (a b : O) : EpsilonRange (sectionAfter F a b) :=
  fun _=>g.eps.atLevel g.normal _ _ _

theorem pre_eps (e : (ω:O)^z=z) (d : EpsilonRange H) : EpsilonRange (pre z H) := by
  intro x
  unfold pre
  split
  · exact e
  exact d _

theorem pre_fixed (d : EpsilonRange H) (l : z<x) (h : pre z H x=x) : H x=x := by
  have ne := (zero_le.trans_lt l).ne'
  have q : ω ≤ x := epsilon_ge (show (ω:O)^x=x from by
    rw [pre,if_neg ne] at h
    exact (congrArg (fun y:O=>(ω:O)^y) h).symm.trans ((d _).trans h))
  rwa [←Ordinal.one_add_of_omega0_le q,pre_add,Ordinal.one_add_of_omega0_le q] at h

theorem spend_fixed (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Spare E (upgrade T) U z) (d : Amount E xs x) (f : F z=z)
    (b : z≤x) (l : ∀ t, z<t → F t=t → x<t) :
    ∃ Y, Hits ((debit U xs).thenDo fun c=>spend T U (c.getD [])) Y ∧ Spare E T Y (F x) := by
  have t : Spare E (upgrade T) U (F z) := f.symm ▸ u
  obtain ⟨ys,y,c,r,hx⟩ := d.debit_step h (u.here s.toSegment.feed.cap) b
  obtain ⟨Y,w,p⟩ := spend_total h s e t r
    (fun j k v=>(le_add_self.trans_eq hx).trans_lt (l _ (f ▸ k) v))
  rw [hx] at p
  exact ⟨Y,c.next w,p⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.walk_ceiling
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.spend_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.section_advances
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.section_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pre_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pre_fixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.spend_fixed
