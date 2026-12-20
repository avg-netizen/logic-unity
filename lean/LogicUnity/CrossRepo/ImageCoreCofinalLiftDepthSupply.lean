import LogicUnity.CrossRepo.ImageCoreCofinalLiftDenseWitness

/-!
# Simultaneous unbounded depth in cofinal components without contact

Select the first tested head with all finite depths and an outgoing
all-width pair. Terminal contact at its root would force the same
property at an earlier tested head.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem no_contact_depths (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r x y, b < r ∧ Stopped r ∧ ¬ Contact r ∧ Tests F D r ∧
      r < x ∧ Wide reg x y ∧ AllDepths reg x ∧ Reach r (crest reg y) ∧ crest reg y < D := by
  obtain ⟨p,u,l,v,z,j⟩ := stopped_successor reg bd
  let A := {x | p ≤ x ∧ Tests F D x ∧ AllDepths reg x ∧ ∃ y, Wide reg x y}
  have small (a) (m : a ∈ F) := (low _ m).trans_lt l
  obtain ⟨a,c,m,_,t⟩ := dense_roof_below reg (fun _ i => (small _ i).trans u) u
  have w := t.depths reg
  have ia : a ∈ A := ⟨m.1.le,m.2.2,w.2,c,w.1⟩
  let x := wellFounded_lt.min A ⟨a,ia⟩
  have ix : x ∈ A := wellFounded_lt.min_mem A _
  obtain ⟨y,o⟩ := ix.2.2.2
  have xd : x < D := (wellFounded_lt.min_le ia).trans_lt m.2.1
  let r := reachRoot reg x
  have s : Stopped r := stopped_reachRoot reg _
  have reach : Reach r x := reach_reachRoot reg _
  have pr : p ≤ r := stopped_root_after reg v ix.1
  have test : Tests F D r := (reach_tests reg v pr small reach).mpr ix.2.1
  have rx := reach.1.lt_of_ne (fun e => o.not_sparse (e ▸ sparse_of_stopped s))
  refine ⟨r,x,y,l.trans_le pr,s,?_,test,rx,o,ix.2.2.1,reach.trans o.reach,
    (reach_le_reachMax reg xd o.reach).trans_lt (reachMax_lt_D reg xd)⟩
  intro k
  have lt := pr.lt_of_ne (fun e => k.no_prev _ (e ▸ j))
  obtain ⟨a',b',h,y',g,i⟩ := k.wide reg (F:=insert p F) (fun _ o =>
    (Finset.mem_insert.mp o).elim (fun e => e.trans_lt lt)
      (fun m => (small _ m).trans lt))
  have ar := (triple_shape h).1.trans (triple_shape h).2
  have ad := ar.trans (rx.trans xd)
  have e : Beyond reg a' b' r := ⟨ad,h,lt_of_not_ge (fun l =>
    s _ ar ((reach_reachMax reg ad).trim ar.le l))⟩
  have active : Active r := ⟨x,rx,reach⟩
  have fa : Tests F D a' := fun xs k h =>
    i.subset (Finset.subset_insert _ _) _ _ (test xs k h)
  exact wellFounded_lt.not_lt_min A (show a' ∈ A from
    ⟨(g _ (Finset.mem_insert_self _ _)).le,fa,e.depths active,b',y'⟩) (ar.trans rx)

variable {reg : Reg Ω}

theorem WideDepth.chain (v : WideDepth reg (n+1) a) (h : p < a) :
    ∃ t, p < t ∧ WideChain reg n t a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨t,_,j,u,_⟩ := v {p} (by simpa)
    exact ⟨t,j _ (Finset.mem_singleton_self _),u⟩
  | succ n ih =>
    obtain ⟨t,_,j,u,w⟩ := v {p} (by simpa)
    obtain ⟨x,l,m⟩ := ih w (j _ (Finset.mem_singleton_self _))
    exact ⟨x,l,t,m,u⟩

theorem Window.depth (w : Window d p e q f g) (u : TraceLe d e) (v : TraceLe e d)
    (dx : d < x) (k : WideDepth reg n x) (m : crest reg x ≤ p) :
    WideDepth reg n (f x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    intro F l
    have xp := (lt_crest reg x).le.trans m
    have fx := w.out _ dx.le xp
    have ex := w.start.symm.trans_lt (w.strict _ _ le_rfl dx xp)
    let A := insert e F
    have ne : A.Nonempty := ⟨e,Finset.mem_insert_self _ _⟩
    let t := A.max' ne
    have et : e ≤ t := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have tx : t < f x :=
      (Finset.mem_insert.mp (A.max'_mem ne)).elim (fun e => e.trans_lt ex) (l _)
    have lt := w.below dx.le xp et tx
    obtain ⟨r,rx,j,a,c⟩ := k {g t} (by simpa using lt.2)
    have tr := j _ (Finset.mem_singleton_self _)
    have dr := lt.1.trans_lt tr
    have fr := w.strict _ _ dr.le rx xp
    have b := (w.wide u v dr.le a m).1
    refine ⟨f r,fr,?_,b,ih dr c (a.le.trans xp)⟩
    intro z i
    have zt : z ≤ t := Finset.le_max' _ _ (Finset.mem_insert_of_mem i)
    exact zt.trans_lt ((w.fg _ et (tx.le.trans fx.2)).symm.trans_lt
      (w.strict _ _ lt.1 tr (rx.le.trans xp)))

theorem Window.depths (w : Window d p e q f g) (u : TraceLe d e) (v : TraceLe e d)
    (dx : d < x) (k : AllDepths reg x) (m : crest reg x ≤ p) : AllDepths reg (f x) :=
  fun n => w.depth u v dx (k n) m


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_contact_depths
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WideDepth.chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Window.depths

