import LogicUnity.Lanes.AstraA7.RepeatLayer
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem acted_pre (hh : 3<h) (hb : h<b) (z : Enclosed h b D) (eq : Z.length+1=i) :
    ask Z j <+: Z++tr (action h b i j) D := by
  obtain ⟨T,rfl,_⟩ := z
  have m : tr (action h b i j) [pt h b]=[pt j i] := by
    simp [tr,pt,mapRow,action,hb,show 0<h by omega,show 1<h by omega,show 2<h by omega,
      show ¬b<h by omega,show ¬b+1<h by omega]
  rw [tr_add,m,←List.append_assoc,ask,eq]
  exact List.prefix_append ..

/-- Even for a long receiver, the first row produced by W6 and its
entire limit family are ranked. The address remains a live aim. -/
theorem ReadyAt.pointer (a : ReadyAt P h U p) (hh : 3<h) (ad : P.length+1=h)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (e : Z=host P h++D++body h (h+1) c U) (l : c+(p-2)=j) (sz : Z.length+1=i)
    (u : Under Floor.F (Z++[pointRow h (h+1) c j i])) :
    Under (Z++tr (action h (h+1) i j) D) (ask Z j) ∧
    Ranked (ask Z j) ∧ AstraA9.Live Z (.aim j) ∧
    ∀ k,Under (ask Z j) (spreadAt Z j k) ∧ Ranked (spreadAt Z j k) := by
  have br := six_branch (S:=body h (h+1) c U) hh ad eq z rd (e ▸ u)
  rw [←e] at br
  have ux := sub u (under_call (br.call 0))
  have q := (AstraA9.under_floor _ ux).valid
  have pre := acted_pre (j:=j) hh (by omega) z sz
  have und := Under.pre (.self (P:=Z++tr (action h (h+1) i j) D)) pre
    (List.prefix_of_prefix_length_le q.starts pre (by change 2≤_;simp [ask,e,host];omega))
  have t := sub ux und
  have g := AstraA9.under_floor _ t
  obtain ⟨_,v,_,lo,hi,_,all⟩ := a
  have bc : h+1<c := by obtain ⟨T,rfl,_⟩ := z;simp at eq;omega
  have hj : 3≤j := by omega
  have reps (k) : Under (ask Z j) (spreadAt Z j k) ∧ Ranked (spreadAt Z j k) := by
    have y := spread_under hj g.valid k
    refine ⟨y,?_⟩
    have actual := sub t y
    have m := (assignment (by omega : h<h+1) bc).spread (U:=U) (V:=host P h++D)
      (by simp [host];omega) (by omega : 2≤p) (by omega) k
    rw [show rename h (h+1) c p=j by simp [rename,show p≠0 by omega,show p≠1 by omega,l]] at m
    rw [e] at actual ⊢
    change spreadAt (host P h++D++body h (h+1) c U) j k=_ at m
    rw [m] at actual ⊢
    exact all k D c eq z rd actual
  refine ⟨und,(ask_all hj g.valid g.stable).mpr (fun k=>(reps k).2),?_,reps⟩
  rw [ask,show pt j (Z.length+1)=nodeRow j (Z.length+1) by
    simp [nodeRow,pt,show j≠0 by omega]] at g
  exact (g.node hj).2

/-- Insertions only outside the closure of the ranked pointer. -/
def Insertions (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    let X := Z++tr (action h (h+1) i j) D
    let H := Z.take (j-1)
    let B := Z.drop (j-1)
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
    ¬ Split h c j S → AstraA9.Live Z (.aim j) → Under X (ask Z j) → Ranked (ask Z j) →
    ∀ G : Pat,Sequence j B G → (∀ n,G≠copies j B n) → Ranked (H++G) →
      let Y := H++G++tr (sh j G.length) B
      Under X Y → ¬ Under (ask Z j) Y → Ranked Y

theorem floor_insertions : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n) := by
  rw [floor_remaining]
  constructor
  · intro t n r U p a D c eq big z rd S i j Z X H B rz u ns _ _ _ G g bad rg Y y _
    exact t n r U p a D c eq big z rd rz u ns G g bad rg y
  intro t n r U p a D c eq big z rd S i j Z rz u ns G g bad rg y
  have ad := (bare_call n).1
  have sz : Z.length+1=i := by simp only [Z,i,host,List.length_append,List.length_singleton];omega
  obtain ⟨pre,rp,l,_⟩ := a.pointer (by omega) ad eq z rd (Z:=Z) rfl rfl sz u
  by_cases d : Under (ask Z j) (Z.take (j-1)++G++tr (sh j G.length) (Z.drop (j-1)))
  · have br := six_branch (S:=S) (by omega) ad eq z rd u
    have w := AstraA9.under_floor _ (sub u (sub (under_call (br.call 0)) pre))
    exact (under_rank w.valid w.stable rp d).2.2
  exact t n r U p a D c eq big z rd rz u ns l pre rp G g bad rg y d

#print axioms acted_pre
#print axioms ReadyAt.pointer
#print axioms floor_insertions
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
