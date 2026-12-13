import LogicUnity.Lanes.AstraA9.Occurrence
import LogicUnity.Lanes.AstraA8.SupplierCut

/-! Compare the other lanes' domain restrictions, and localize a
potential failure to an old node where uniform transport breaks. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)
open AstraA8 (Six Nice)
open AstraA8.Transform (Light three_jump_light)

theorem node_light (p : Book P) (l : Live P (.level 3 y z)) (d : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k) (c : Raw.case (P++[w6 3 y z j k])=.M)
    (s : Six (P++[w6 3 y z j k])) (r : Ranked P) (t : Light j P) :
    Ranked (P++(span P y z).map (mapRow (single 3 y j k))) :=
  (ranked_iff_child s.1 c (M_w6 p l d v e c).1).mp
    (three_jump_light (c:=y) (d:=z) (n:=k) rfl s r t)

theorem root_not_six (p : Book P) (l : Live P (.level x y z))
    (e : P.length+1=k) (c : Raw.case (P++[w5 x y z k])=.M) :
    ¬ Six (P++[w5 x y z k]) := by
  intro s
  have := p.size
  have nice := s.2.1 (w5 x y z k) (by simp) (show 3≤k by omega)
  simp [Nice,w5,suitable] at nice
  obtain ⟨rfl,rfl,rfl⟩ := l.low p (by omega)
  exact (AstraA8.root_case p.starts).1 c

theorem many_not_six (n k : ℕ) (U : Pat) :
    ¬ Six (many (Floor.bare (n+1)) (5+2*n) U k) := by
  intro s
  have m : w4 2 (3+2*n) (3+2*n+1) ∈ Floor.bare (n+1) := by
    rw [Floor.bare,AstraA.Named.pairs]
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [AstraA.Named.pair,w4]))
  have bad := s.2.1 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ m))) (show 3≤3+2*n+1 by omega)
  simp [Nice,w4,AstraA8.hd] at bad

theorem many_acts (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P)
    (a : Under P (U++[rt (U.length+1)])) (act : Two.ActsOn U) (k : ℕ) :
    Ranked (many P h U k) := by
  have g := under_floor _ (under_trans u (many_under hh u a k))
  have good := (act h (h+1) (h+2)).iterate (pointer h (h+1)) rfl hh (by omega) k
  have s := (strong_root hh).child good hh rfl
  have eq : many P h U k=P++([rt h]++([pt h (h+1)]++
      copies (h+2) (Two.body h (h+1) (h+2) U) k)) := by
    rw [many,frame,List.append_assoc,List.append_assoc];rfl
  rw [eq] at g ⊢
  exact s.apply (block_info u).2.1 g.valid g.stable r

/-- A concrete low terminal over an acting prefix on the old finite
route. Loss of ActsOn does not assert failure of rank existence. -/
def BreakAtNode (U : Pat) : Prop :=
  ∃ Y p, Book Y ∧ Live Y (.aim p) ∧
    Two.Route U (Y++[pt p (Y.length+1)]) ∧ Ranked (Y++[pt p (Y.length+1)]) ∧
    Two.ActsOn Y ∧ ¬ Two.ActsOn (Y++[pt p (Y.length+1)])

theorem break_of_nonacting (u : Under Floor.F U) (r : Ranked U) (fail : ¬ Two.ActsOn U) :
    BreakAtNode U := by
  have g := under_floor _ u
  by_contra no
  apply fail (Two.lift g.valid g.stable r ?_)
  intro Y t path v _ _ rk lo ne act
  obtain ⟨y,kind⟩ := (under_floor _ (under_trans u path.under)).low v lo
  obtain ⟨p,_,_,live,rfl⟩ := kind.resolve_left ne
  exact of_not_not fun bad => no ⟨Y,p,y,live,path,rk,act,bad⟩

def Residual : Prop :=
  ∀ n, let P := Floor.bare (n+1)
       let h := 5+2*n
       Ranked P → ∀ U, Book U → Under P (U++[rt (U.length+1)]) →
         Ranked U → ¬ Two.ActsOn U → BreakAtNode U →
         ∀ k, Ranked (many P h U (k+1)) → Ranked (many P h U (k+2))

theorem bo_iff_residual : Ranked Named.bo ↔ Residual := by
  rw [bo_iff_repetition]
  refine ⟨fun t n r U _ a _ _ _ => t n r U a,?_⟩
  intro t n r U a k rk
  have u := bare_under_block n
  have hh : 3<5+2*n := by omega
  by_cases act : Two.ActsOn U
  · exact many_acts hh u r a act _
  have b := (actual_root hh u a).1
  have sub : Under (Floor.bare (n+1)) U := .pre a (List.prefix_append ..) b.starts
  obtain ⟨old,v,s⟩ := Two.bare_under (n+1)
  have rank := (under_ranked v s r U sub).2.2
  exact t n r U b a rank act (break_of_nonacting (under_trans old sub) rank act) k rk

#print axioms node_light
#print axioms root_not_six
#print axioms many_not_six
#print axioms many_acts
#print axioms break_of_nonacting
#print axioms bo_iff_residual
end LogicUnity.Lanes.AstraA9
