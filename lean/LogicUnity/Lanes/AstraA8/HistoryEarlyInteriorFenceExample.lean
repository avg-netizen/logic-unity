import LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFence
import LogicUnity.Lanes.AstraA8.HistoryReflectPaddedWorldsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₄)
set_option maxHeartbeats 2200000

def passiveTwoRows (p x : ℕ) : Pat := [nodeRow 0 p,([x,p,p+1,p+1+1],1)]

/-- This block's only high call reads its *own* newly
placed canonical root, even under an arbitrary sparse
context relocation. A passive older head is harmless. -/
theorem passive_two_rows_block {p x : ℕ} {Γ : List ℕ} (small : 3≤x) (old : x<p)
    (cl : Clear Γ p (passiveTwoRows p x)) :
    Worlds.Block Unbounded.Tape Γ p (passiveTwoRows p x) := by
  refine ⟨cl,?_⟩
  intro B pre f mv K e u synt
  have bound := pre.length_le
  have len : (passiveTwoRows p x).length=2 := rfl
  rw [len] at bound
  rcases show B.length=0 ∨ B.length=1 ∨ B.length=2 by omega with z|one|two
  · have eq : B=[] := List.length_eq_zero_iff.mp z
    subst B
    simpa using (Worlds.Real.base u).2
  · have en : B=[nodeRow 0 p] := by
      have t := (List.prefix_iff_eq_take.mp pre)
      rw [one] at t
      exact t
    subst B
    have clear₁ := cl.pre (B:=[nodeRow 0 p]) (D:=passiveTwoRows p x) (by
      exact (show [nodeRow 0 p] <+: [nodeRow 0 p]++[([x,p,p+1,p+1+1],1)] from List.prefix_append ..))
    exact (Unbounded.simple_row (Or.inl (by change 0<3;decide)) clear₁).2 _ (List.prefix_refl _) _ mv _ e u synt
  have full : B=passiveTwoRows p x := pre.eq_of_length_le (by rw [len,two])
  subst B
  let a := K.length+1
  let z := f x
  have xy : Names Γ p (passiveTwoRows p x) x :=
    .inr (.inr (.inr ⟨([x,p,p+1,p+1+1],1),by simp [passiveTwoRows],by simp⟩))
  have high : 3≤z := mv.ren.big xy small
  have za : z<a := by
    unfold a z
    rw [e]
    exact mv.lt xy (.inr (.inr (.inl le_rfl))) old
  have e0 : f p=a := e.symm
  have e1 : f (p+1)=a+1 := (mv.tail 1).trans (congrArg (·+1) e0)
  have e2 : f (p+1+1)=a+1+1 := by rw [Nat.add_assoc,mv.tail,e0,Nat.add_assoc]
  let Z := K++[nodeRow 0 a]
  let q : R := ([z,a,a+1,a+1+1],1)
  have eq : K++(passiveTwoRows p x).map (mapRow f)=Z++[q] := by
    unfold passiveTwoRows Z q z
    simp [mapRow,nodeRow,mv.fix _ (by decide : (0:ℕ)≤2),mv.fix _ (by decide : (1:ℕ)≤2),
      mv.fix _ (by decide : (2:ℕ)≤2),e0,e1,e2,List.append_assoc]
  have v : Unbounded.Tape (Z++[q]) := eq ▸ synt
  have Klen := (Worlds.Real.base u).1
  have kGood : Unbounded.Tape K := Unbounded.closed.pre synt (List.prefix_append ..)
    (List.prefix_of_prefix_length_le synt.1.starts (List.prefix_append ..) Klen)
  have aLo : 3≤a := by unfold a;omega
  have zlen : Z.length=a := by unfold Z a;simp
  have zGood : Unbounded.Tape Z := Unbounded.closed.pre v (List.prefix_append ..)
    (List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) (by change 2≤Z.length;omega))
  have qRow := rowAt_last v.1
  have cutA : cutLo q=a := rfl
  have hiA : cutHi q=a+1 := rfl
  have span : spanRows Z q=[nodeRow 0 a] := by
    unfold spanRows
    rw [cutA,hiA,show a+1-a=1 by omega]
    unfold Z a
    rw [Nat.add_sub_cancel,List.drop_left]
    rfl
  have highQ : 3≤hd q := high
  have actF := act_ren qRow highQ
  have fit : Fits q (spanRows Z q) := by
    rw [span]
    intro t mt b mb
    obtain rfl := List.mem_singleton.mp mt
    change b∈[0,1,2,a,a+1] at mb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mb
    by_cases low : b<a
    · have z : b≤2 := by omega
      exact actF.small _ z low
    have top : b≤a+1 := by omega
    exact ⟨_,entry_affine qRow.increasing qRow.step_fits (by change a≤b;omega) top⟩
  have copied := m_run v.1 zGood.2 highQ fit
  have shape : mapRow (act q) (nodeRow 0 a)=nodeRow 0 (a+1) := by
    have actA : act q a=a+1 := by
      unfold act
      rw [cutA,if_neg (by omega),qRow.own,←zlen]
      omega
    have actB : act q (a+1)=a+1+1 := by
      unfold act
      rw [cutA,if_neg (by omega),qRow.own,←zlen]
      omega
    simp [mapRow,nodeRow,actF.fix _ (by decide : (0:ℕ)≤2),actF.fix _ (by decide : (1:ℕ)≤2),
      actF.fix _ (by decide : (2:ℕ)≤2),actA,actB]
  rw [span,List.map_singleton,shape] at copied
  have result : A (Z++[nodeRow 0 (a+1)]) := by
    have e2 := (Worlds.append_rootSlots kGood u 2).2
    have eEq : K++Worlds.rootBuffer K.length 2=Z++[nodeRow 0 (a+1)] := by
      unfold Z a
      simp [Worlds.rootBuffer,List.append_assoc]
    exact eEq ▸ (Worlds.Real.base e2).2
  rw [eq]
  refine .intro _ ?_
  rintro Q ⟨i,b⟩
  rw [step_M (high_case v.1 highQ fit) copied b]
  exact result

def earlyPrep : Pat := [nodeRow 0 5,nodeRow 0 6]
def earlySuffix := passiveTwoRows 7 5
def earlyActual : Pat := P₄++[nodeRow 0 5,nodeRow 0 6,nodeRow 0 7,nodeRow 0 8,
  nodeRow 0 9,([7,9,10,11],1)]

/-- Early paid roots do not fence the passive name 5;
it moves to 7 and remains above the two new saves.
Inserting the same roots immediately before target 7
would make that name fail Clear. -/
theorem early_fence_preserves_real_passive_call :
    Worlds.Real Unbounded.Tape [9,6,5,4,3] earlyActual ∧
    ¬ Clear (Worlds.rootSlots 6 2++[4,3]) 9 (earlySuffix.map (mapRow (Raw.sh 7 2))) := by
  have u : Unbounded.Real [4,3] P₄ :=
    (Worlds.pushed.mp Unbounded.PaymentExample.dense_middle).2.2.2.1
  have h : Unbounded.Tape P₄ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Unbounded.Tape (P₄++earlyPrep++earlySuffix) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have first : Worlds.Block Unbounded.Tape [4,3] 5 [nodeRow 0 5] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have second : Worlds.Block Unbounded.Tape [5,4,3] 6 [nodeRow 0 6] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have prep : Worlds.Block Unbounded.Tape [4,3] 5 earlyPrep :=
    Worlds.Block.join Unbounded.policy (Worlds.persistent Unbounded.policy _) first (by decide) second (by decide)
  have cert : Worlds.Block Unbounded.Tape [4,3] 7 earlySuffix :=
    passive_two_rows_block (by decide) (by decide) (by unfold Clear;decide)
  have safe : Worlds.OldFenceSafe [4,3] 5 earlySuffix :=
    Worlds.already_fenced_old_names cert.1 (by decide) (by decide) (by decide)
  have out := Worlds.Real.pay_early_root_fence (s:=5) (p:=7) (k:=2) u h v (by decide) (by decide)
    prep (by unfold Tight OnRows;decide) cert safe (by decide) (by decide)
  exact ⟨out.2,by unfold Clear;decide⟩

#print axioms early_fence_preserves_real_passive_call
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
