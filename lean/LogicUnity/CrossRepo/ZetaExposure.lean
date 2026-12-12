import LogicUnity.CrossRepo.GapAppend
import LogicUnity.CrossRepo.MovingAppend
import LogicUnity.CrossRepo.TowerPrefix
import LogicUnity.CrossRepo.TowerRange

/-! The obstruction to a prefix with recursively transported short caps.
Follow any atom of the last summand of an exact cap. The only terminal
obstructions are nonisolated fixed points of the epsilon enumeration above x. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {p x r a : O} {H : O → O}

/-- A finite descending chain from an atom to a nonisolated fixed point. -/
inductive ExposesZetaLimit (x : O) : O → Prop where
  | fixed {a : O} (xa : x<a) (fa : ε_ a=a) (limit : ¬IsolatedZeta a) : ExposesZetaLimit x a
  | tail {a l : O} (src : ShortAtom l a) (la : l<a)
      (i : EpsilonAtom) (hi : i ∈ (EpsTerm.code l).support)
      (sub : ExposesZetaLimit x i.val) : ExposesZetaLimit x a

theorem ExposesZetaLimit.bound (h : ExposesZetaLimit x a) : zetaLimit x ≤ a := by
  induction h with
  | fixed xa fa limit => exact (zetaLimit_least x).2 ⟨xa,fa,limit⟩
  | tail _ la _ hi _ ih =>
    have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hi
    rw [EpsTerm.val_code] at le
    exact ih.trans (le.trans la.le)

def PrefixCovers (r : O) (H : O → O) (S : Finset EpsilonAtom) : Prop :=
  ∀ i ∈ S, ∃ j : EpsilonAtom, j.val ≤ r ∧ H j.val=i.val

/-- Preimages of a term whose atoms are covered need no new atoms. -/
theorem MovingPrefix.invert (D : MovingPrefix p x r H) {u : O}
    (cover : PrefixCovers r H (EpsTerm.code u).support) :
    ∃ l, liftEps (atomMap H) l=u ∧ ∀ i ∈ (EpsTerm.code l).support, i.val ≤ r := by
  obtain ⟨l,eq⟩ := liftEps_cover D.mono D.eps (u:=u) (fun i hi => by
    obtain ⟨j,_,hj⟩ := cover i hi
    exact ⟨j,hj⟩)
  refine ⟨l,eq,?_⟩
  intro i hi
  by_contra! ri
  have lt : u < atomMap H i := by
    rw [←EpsTerm.val_code u]
    apply EpsTerm.val_lt_epsilon_of_support (D.eps i) _ (EpsTerm.code_valid u)
    intro a ha
    obtain ⟨j,jr,Hj⟩ := cover a ha
    exact Hj.symm.trans_lt (D.mono (a:=j) (b:=i) (jr.trans_lt ri))
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hi
  rw [EpsTerm.val_code] at le
  exact lt.not_ge ((liftEps_atom _ i).symm.trans_le
    (((liftEps_mono D.mono D.eps).monotone le).trans_eq eq))

/-- Include every earlier dependency before appending the largest
requested atom. This induction allows the number of atoms to grow. -/
theorem prefix_cover_of_no_exposure (X : x ∈ allEpsLevels (canon (· ≤ 1) true))
    (S : Finset EpsilonAtom) (ok : ∀ i ∈ S, ¬ExposesZetaLimit x i.val) :
    ∃ z<x, ∀ p, ε_ p=p → z<p → p<x → ∃ r H, MovingPrefix p x r H ∧ r<x ∧
      H r ≤ max x (S.sup Subtype.val) ∧ PrefixCovers r H S := by
  have hQ := presents_canon (· ≤ 1) true
  have xe := level_one_fixed_index hQ (X 1)
  generalize h : S.sup Subtype.val = b
  induction b using WellFoundedLT.induction generalizing S with
  | ind b ih =>
    rcases le_or_gt b x with bx|xb
    · obtain ⟨z,zx,cover⟩ := towerShift_cover xe 0 S (fun i hi =>
        (Finset.le_sup (f:=Subtype.val) hi).trans (h.trans_le bx))
      refine ⟨z,zx,fun p pe zp px => ?_⟩
      have D := towerMap_prefix pe xe px 0
      refine ⟨p,towerMap p x 0,D,px,D.atp.trans_le (le_max_left _ _),?_⟩
      intro i hi
      obtain ⟨j,jp,eq⟩ := cover p pe zp px i hi
      exact ⟨j,jp,(congrFun (towerMap_atoms p x 0) j).trans eq⟩
    have pos := zero_le.trans_lt xb
    have ne : S.Nonempty := by
      by_contra e
      rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sup_empty] at h
      exact pos.ne h
    obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup S ne Subtype.val
    have ab : a.val=b := eq.symm.trans h
    have xa := xb.trans_eq ab.symm
    obtain ⟨i,ia⟩ := epsilon_in_range a.property
    have xi := (isNormal_veblen 1).strictMono.lt_iff_lt.mp
      (xe.trans_lt (xa.trans_eq ia.symm))
    have ip := zero_le.trans_lt xi
    have dep : ∃ l<a.val, (ShortAtom l a.val ∨ IsolatedZeta a.val) ∧
        ∀ j ∈ (EpsTerm.code l).support, ¬ExposesZetaLimit x j.val := by
      rcases ((right_le_veblen 1 i).trans_eq ia).eq_or_lt with fixed|lt
      · have af : ε_ a.val=a.val := by rw [←fixed]; exact ia.trans fixed.symm
        have iso : IsolatedZeta a.val := by_contra (fun no => ok a ha (.fixed xa af no))
        refine ⟨0,zero_le.trans_lt xa,Or.inr iso,?_⟩
        intro j hj
        have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
        rw [EpsTerm.val_code] at le
        exact ((epsilon_pos j.property).not_ge le).elim
      have la := (trailingPower_le ip).trans_lt lt
      have src : ShortAtom (trailingPower i) a.val := ⟨i,ip,ia,rfl⟩
      exact ⟨_,la,Or.inl src,fun j hj e => ok a ha (.tail src la j hj e)⟩
    obtain ⟨l,la,kind,deps⟩ := dep
    let T := S.erase a ∪ (EpsTerm.code l).support
    have tb : T.sup Subtype.val < b := by
      apply (Finset.sup_lt_iff pos).mpr
      intro j hj
      rcases Finset.mem_union.mp hj with old|new
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp old
        exact lt_of_le_of_ne ((Finset.le_sup (f:=Subtype.val) mem).trans_eq h)
          (fun e => ne (Subtype.ext (e.trans ab.symm)))
      have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) new
      rw [EpsTerm.val_code] at le
      exact le.trans_lt (la.trans_eq ab)
    have good (j : EpsilonAtom) (hj : j ∈ T) : ¬ExposesZetaLimit x j.val := by
      rcases Finset.mem_union.mp hj with old|new
      · exact ok j (Finset.mem_of_mem_erase old)
      exact deps j new
    obtain ⟨z,zx,prev⟩ := ih _ tb T good rfl
    refine ⟨z,zx,fun p pe zp px => ?_⟩
    obtain ⟨r,H,D,rx,top,cover⟩ := prev p pe zp px
    have sa := (top.trans_lt (max_lt xb tb)).trans_eq ab.symm
    have step : ∃ t G, MovingPrefix p x t G ∧ t<x ∧ r<t ∧ G t=a.val ∧
        ∀ i, i≤r → G i=H i := by
      rcases kind with src|iso
      · obtain ⟨k,kl,ks⟩ := D.invert (u:=l) (fun j hj => cover j (Finset.mem_union_right _ hj))
        exact D.append xe rx sa (l:=k) (by rw [kl]; exact src) ks
      obtain ⟨G,M,gt,fix⟩ := D.append_isolated sa iso
      exact ⟨nextZeta r,G,M,nextZeta_lt_of_levels hQ X rx,(nextZeta_least r).1.1,gt,fix⟩
    obtain ⟨t,G,E,tx,rt,gt,fix⟩ := step
    refine ⟨t,G,E,tx,(gt.trans ab).trans_le (le_max_right _ _),?_⟩
    intro j hj
    by_cases e : j=a
    · exact ⟨⟨t,E.re⟩,le_rfl,gt.trans (congrArg Subtype.val e.symm)⟩
    obtain ⟨k,kr,hk⟩ := cover j (Finset.mem_union_left _
      (Finset.mem_erase.mpr ⟨e,hj⟩))
    exact ⟨k,kr.trans rt.le,(fix _ kr).trans hk⟩

end LogicUnity.CrossRepo
