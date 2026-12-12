import LogicUnity.CrossRepo.MovingPrefix
import LogicUnity.CrossRepo.MovingStep

/-! Extend a prefix by one prescribed image. Every intervening tail
uses only atoms in the original prefix, so its image is unchanged. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem MovingPrefix.append {p x r a l : O} {H : O → O}
    (D : MovingPrefix p x r H) (xe : ε_ x=x) (rx : r < x) (sa : H r < a)
    (al : ShortAtom (liftEps (atomMap H) l) a)
    (ls : ∀ i∈(EpsTerm.code l).support, i.val ≤ r) :
    ∃ t G, MovingPrefix p x t G ∧ t < x ∧ r < t ∧ G t=a ∧ ∀ i, i≤r → G i=H i := by
  have below {i : O} (ie : (ω:O)^i=i) (ri : r < i) : l < i := by
    have h := EpsTerm.val_lt_epsilon_of_support ie _ (EpsTerm.code_valid l)
      (fun j hj => (ls j hj).trans_lt ri)
    rwa [EpsTerm.val_code] at h
  have ex : (ω:O)^x=x := by simpa only [xe] using omega0_opow_epsilon x
  obtain ⟨t,F,rt,tx,te,ft,fmono,data⟩ :=
    moving_step D.mono D.eps xe rx D.re (D.eps ⟨r,D.re⟩) sa (below ex rx) al
  let G := fun i : O => if i ≤ r then H i else if i ≤ t then F i else ε_ (a+i)
  have old {i : O} (ir : i≤r) : G i = H i := if_pos ir
  have mid {i : O} (ri : r < i) (it : i≤t) : G i = F i := by
    simp only [G,if_neg ri.not_ge,if_pos it]
  have high {i : O} (ti : t < i) : G i = ε_ (a+i) := by
    simp only [G,if_neg (rt.trans ti).not_ge,if_neg ti.not_ge]
  have gt : G t=a := (mid rt le_rfl).trans ft
  have mono : StrictMonoOn G {i | (ω:O)^i=i ∧ i≤t} := by
    intro i hi j hj ij
    rcases le_or_gt j r with jr|rj
    · rw [old (ij.le.trans jr),old jr]
      exact D.mono (a:=⟨i,hi.1⟩) (b:=⟨j,hj.1⟩) ij
    rw [mid rj hj.2]
    rcases le_or_gt i r with ir|ri
    · rw [old ir]
      have le : H i ≤ H r := D.mono.monotone (a:=⟨i,hi.1⟩) (b:=⟨r,D.re⟩) ir
      exact le.trans_lt (data j hj.1 rj hj.2).1
    rw [mid ri hi.2]
    exact fmono ⟨hi.1,ri,hi.2⟩ ⟨hj.1,rj,hj.2⟩ ij
  have stable {k : O} (small : ∀ j : EpsilonAtom, r < j.val → k < j.val) :
      liftEps (atomMap G) k = liftEps (atomMap H) k := by
    apply EpsTerm.val_congr_support
    intro j hj
    have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid k) hj
    rw [EpsTerm.val_code] at le
    exact old (le_of_not_gt (fun rj => (small j rj).not_ge le))
  refine ⟨t,G,⟨D.le.trans rt.le,te,?_,(old D.le).trans D.atp,?_,?_,?_⟩,
    tx,rt,gt,fun _ ir => old ir⟩
  · exact fun i ip => (old (ip.le.trans D.le)).trans (D.low i ip)
  · intro i j ij
    change i.val < j.val at ij
    change G i.val < G j.val
    rcases le_or_gt j.val t with jt|tj
    · exact mono ⟨i.property,ij.le.trans jt⟩ ⟨j.property,jt⟩ ij
    rw [high tj]
    rcases le_or_gt i.val t with it|ti
    · have le := mono.monotoneOn ⟨i.property,it⟩ ⟨te,le_rfl⟩ it
      exact (le.trans_eq gt).trans_lt ((lt_add_of_pos_right a (epsilon_pos j.property)).trans_le
        (right_le_veblen 1 _))
    rw [high ti]
    exact (isNormal_veblen 1).strictMono (add_lt_add_right ij a)
  · intro i
    change (ω:O)^(G i.val)=G i.val
    rcases le_or_gt i.val r with ir|ri
    · rw [old ir]
      exact D.eps i
    rcases le_or_gt i.val t with it|ti
    · rw [mid ri it]
      exact (data _ i.property ri it).2.1
    rw [high ti]
    exact omega0_opow_epsilon _
  · intro i ie pi it
    rcases le_or_gt i r with ir|ri
    · rcases D.pairs i ie pi ir with ⟨k,ki,hk,kh⟩|iso
      · left
        refine ⟨k,ki,hk,?_⟩
        rwa [old ir,stable (fun _ rj => (ki.trans_le ir).trans rj)]
      exact Or.inr (by rwa [old ir])
    left
    obtain ⟨k,kl,hk,kf⟩ := (data i ie ri it).2.2
    refine ⟨k,kl.trans_lt (below ie ri),hk,?_⟩
    rwa [mid ri it,stable (fun j rj => kl.trans_lt (below j.property rj))]

end LogicUnity.CrossRepo
