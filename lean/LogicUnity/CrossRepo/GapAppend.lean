import LogicUnity.CrossRepo.MovingPrefix
import LogicUnity.CrossRepo.GapLimit

/-! Close a gap at the next fixed point and prescribe any isolated
fixed point above the previous image as its target. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem MovingPrefix.append_isolated {p x r a : O} {H : O → O}
    (D : MovingPrefix p x r H) (sa : H r<a) (iso : IsolatedZeta a) :
    ∃ G, MovingPrefix p x (nextZeta r) G ∧ G (nextZeta r)=a ∧ ∀ i, i≤r → G i=H i := by
  let t := nextZeta r
  have rt : r<t := (nextZeta_least r).1.1
  have te : (ω:O)^t=t := by
    simpa only [t,(nextZeta_least r).1.2] using omega0_opow_epsilon (nextZeta r)
  have af : ε_ a=a := by
    obtain ⟨b,rfl⟩ := iso
    exact (nextZeta_least b).1.2
  have ae : (ω:O)^a=a := by simpa only [af] using omega0_opow_epsilon a
  have na := (nextZeta_least (H r)).2 ⟨sa,af⟩
  let F := gapLimit H r
  obtain ⟨old,mono,data⟩ := gapLimit_spec (H:=H) D.mono D.eps D.re
  let G := fun i : O => if i<t then F i else if i=t then a else ε_ (a+i)
  have pre {i : O} (it : i<t) : G i=F i := if_pos it
  have keep (i : O) (ir : i≤r) : G i=H i := (pre (ir.trans_lt rt)).trans (old i ir)
  have top : G t=a := by simp [G]
  have high {i : O} (ti : t < i) : G i=ε_ (a+i) := by simp [G,ti.not_gt,ti.ne']
  have below {i : O} (ie : (ω:O)^i=i) (it : i<t) : G i<a := by
    rw [pre it]
    rcases le_or_gt i r with ir|ri
    · exact ((mono.monotoneOn ⟨ie,it⟩ ⟨D.re,rt⟩ ir).trans_eq (old r le_rfl)).trans_lt sa
    exact (data i ie ri it).1.trans_le na
  refine ⟨G,⟨D.le.trans rt.le,te,fun i ip => (keep i (ip.le.trans D.le)).trans (D.low i ip),
    (keep p D.le).trans D.atp,?_,?_,?_⟩,top,keep⟩
  · intro i j ij
    change G i.val < G j.val
    change i.val < j.val at ij
    rcases lt_trichotomy j.val t with jt|jt|tj
    · rw [pre (ij.trans jt),pre jt]
      exact mono ⟨i.property,ij.trans jt⟩ ⟨j.property,jt⟩ ij
    · rw [jt,top]
      exact below i.property (ij.trans_eq jt)
    rw [high tj]
    rcases le_or_gt i.val t with it|ti
    · have le : G i.val ≤ a := it.eq_or_lt.elim
        (fun eq => by rw [eq,top]) (fun lt => (below i.property lt).le)
      exact le.trans_lt ((lt_add_of_pos_right _ (epsilon_pos j.property)).trans_le
        (right_le_veblen 1 _))
    rw [high ti]
    exact (isNormal_veblen 1).strictMono (add_lt_add_right ij _)
  · intro i
    change (ω:O)^G i.val=G i.val
    rcases le_or_gt i.val r with ir|ri
    · rw [keep _ ir]; exact D.eps i
    rcases lt_trichotomy i.val t with it|it|ti
    · rw [pre it]; exact (data _ i.property ri it).2.1
    · rwa [it,top]
    rw [high ti]
    exact omega0_opow_epsilon _
  intro i ie pi it
  rcases it.eq_or_lt with eq|lt
  · rw [eq,top]
    exact Or.inr ⟨⟨r,rfl⟩,iso⟩
  have stable {l : O} (li : l < i) {K : O → O}
      (fix : ∀ j, j < i → G j=K j) : liftEps (atomMap G) l=liftEps (atomMap K) l := by
    apply EpsTerm.val_congr_support
    intro j hj
    have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
    rw [EpsTerm.val_code] at le
    exact fix _ (le.trans_lt li)
  rcases le_or_gt i r with ir|ri
  · rw [keep i ir]
    rcases D.pairs _ ie pi ir with ⟨l,li,src,dst⟩|both
    · exact Or.inl ⟨l,li,src,by rw [stable li (K:=H) (fun j ji => keep _ (ji.le.trans ir))]; exact dst⟩
    exact Or.inr both
  obtain ⟨l,li,src,dst⟩ := (data _ ie ri lt).2.2
  exact Or.inl ⟨l,li,src,by rw [pre lt,stable li (K:=F) (fun _ ji => pre (ji.trans lt))]; exact dst⟩

end LogicUnity.CrossRepo
