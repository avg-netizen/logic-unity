import LogicUnity.CrossRepo.DotWilkenBridgePromotedTail
import LogicUnity.CrossRepo.DotWilkenBridgeTailSeededSection

namespace LogicUnity.CrossRepo.DotWilkenBridgePromotedRank
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnTernaryVeblen (sec sec_normal sec_pos sec_succ_eq tveb deriv_split)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_diagonal)
open DotWilkenBridgeGenericSeededRank
open DotWilkenBridgeSeedFamilyExtension
open DotWilkenBridgePromotedTail
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeTailIntrinsicRank (tail_has_all_fans_at_same_target)
open RnDepthTwo (Ex.reflect)
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates)
open FiniteArityVeblen (Sec)
open private finite_diagonal_fixes_later_section finite_section_fixes_later_section from
  LogicUnity.CrossRepo.DotWilkenBridgeTailSeededSection

noncomputable section
set_option maxHeartbeats 2300000

theorem section_fixes_ordinary (n : Nat) (i : O) : sec n (G i)=G i := by
  have D := G_diagonal n i
  have F := veblenWith_veblenWith_of_lt (sec_normal n)
    (Wilken2021.one_lt_of_eps (G_eps i)).pos (0:O)
  rw [D] at F
  simpa only [veblenWith_zero] using F

/-- The next ordinary entry is the supremum of the next finite
section points, with the previous ordinary entry as parameter. -/
theorem ordinary_successor_sup_sections (i : O) :
    G (i+1)=(⨆ n : Nat,sec (n+1) (G i+1)) := by
  let s := G i+1
  let b := ⨆ n : Nat,sec (n+1) s
  have TB : G i<b := ((section_fixes_ordinary 1 i).symm.trans_lt
    ((sec_normal 1).strictMono (lt_add_one (G i)))).trans_le
      (Ordinal.le_iSup (fun n : Nat=>sec (n+1) s) 0)
  have fixed (k : Nat) : tveb k b 0=b := by
    let h (x : O) := tveb k x 0
    have N : IsNormal h := isNormal_veblenWith_zero (sec_normal k) (sec_pos k)
    refine le_antisymm ?_ N.strictMono.le_apply
    change h (⨆ n : Nat,sec (n+1) s)≤b
    rw [N.map_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun m=>?_ 
    let j := max m k + 1
    have Mj : m+1<j+1 := Nat.succ_lt_succ ((le_max_left m k).trans_lt (Nat.lt_succ_self _))
    have Kj : k<j+1 := (le_max_right m k).trans_lt (Nat.lt_succ_of_le (Nat.le_succ _))
    have W := (sec_normal (m+1)).monotone ((sec_normal (j+1)).strictMono.le_apply (x:=s))
    have W' : sec (m+1) s≤sec (j+1) s :=
      W.trans_eq (finite_section_fixes_later_section Mj s)
    exact ((N.monotone W').trans_eq (finite_diagonal_fixes_later_section Kj s)).trans
      (Ordinal.le_iSup (fun n : Nat=>sec (n+1) s) j)
  have BM : b∈Set.range G := by
    unfold G Sec
    rw [mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos omega0_ne_zero]
    intro x X
    obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.1 X
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,Sec,FiniteArityVeblen.V,
      leadingCoordinates,LogicUnity.Lanes.AstraA6.finiteVeblen] using fixed k
  obtain ⟨j,J⟩ := BM
  have j1 : i+1≤j := Order.add_one_le_of_lt
    (G_normal.strictMono.lt_iff_lt.1 (TB.trans_eq J.symm))
  refine ((G_normal.monotone j1).trans_eq J).antisymm ?_
  refine Ordinal.iSup_le fun n=>?_
  have P : G i<G (i+1) := G_normal.strictMono (lt_add_one i)
  have L : s≤G (i+1) := Order.add_one_le_of_lt P
  exact ((sec_normal (n+1)).monotone L).trans_eq (section_fixes_ordinary (n+1) (i+1))


def leafAt (L : LeafSystem) (k : L.Key) : Leaf where
  level := L.level k
  positive := L.positive k
  head := fun R=>L.head R k
  ex := fun R=>L.existsHead R k
  lt := L.headLt
  mono := L.headMono

theorem cofinal_leaf_terms_of_outer_tail {R : Rows}
    (hR : presents (·≤2) false R) [L : LeafSystem] {k : L.Key}
    {x y z e p : O} (T : DotWilkenBridgeLeastPureTail.Tail4 R x y z e)
    (P : L.head R k x p) (PE : p<e) :
    ∀ u<x,∃ d<x,Cov R (.atom k .nil) u d := by
  intro u U
  have XE : R 1 x e := (laws hR).trans (rows2_rows1 hR T.2.2.2.1) T.2.2.2.2.2
  have H : Cov R (.atom k .nil) u p := ⟨p,L.headMono U.le P,le_rfl⟩
  exact (Cov.ex (.atom k .nil)).reflect hR XE U ⟨p,PE,H⟩

/-- The preceding leaf acts as a positive ordinal parameter for
diagonal iteration, rather than restarting the rank induction at zero. -/
theorem cofinal_terms_to_next_section {R : Rows} (hR : presents (·≤2) false R)
    [L : LeafSystem] {k : L.Key} {i c d : O} (K : L.level k=G i)
    {n : Nat} (F : Q R (n+1) c d)
    (C0 : ∀ u<c, ∃ z<c, Cov R (.atom k .nil) u z) :
    ∀ β<sec (n+1) (G i+1), ∃ s : Term L.Key, β≤val s ∧
      (∀ u<c,∃ z<c,Cov R s u z) ∧ val s<G (i+1) := by
  let a := G i
  let f := fun α : O=>tveb n α 0
  have N := isNormal_veblenWith_zero (sec_normal n) (sec_pos n)
  have Eq := sec_succ_eq n
  have Afix : deriv f a=a := by
    have S := section_fixes_ordinary (n+1) i
    rwa [Eq] at S
  have M : Monotone f := N.monotone
  let s0 : Term L.Key := appTm (.atom k .nil) (.zeroNode .nil .nil)
  have S0 : val s0=a+1 := by simp [s0,val_appTm,val,K,a]
  have C1 : ∀ u<c, ∃ z<c, Cov R s0 u z :=
    cov_add_one_cofinal hR (RnTernaryVeblen.isSuccLimit_of_rowTwo_left hR F.lt F.rowTwo) C0
  intro β B
  have B0 : β<deriv f (a+1) := B.trans_eq (congrFun Eq _)
  have witness : ∃ m, β < f^[m] (a+1) := by
    rcases deriv_split N (a+1) β B0 with ⟨m,I⟩|⟨ν,V,m,I⟩
    · exact ⟨m,I.trans_le ((M.iterate m) zero_le)⟩
    · have Gν : deriv f ν≤a := by
        have J : deriv f ν≤deriv f a :=
          (isNormal_deriv f).monotone (Order.lt_add_one_iff.1 V)
        exact J.trans_eq Afix
      exact ⟨m,I.trans_le ((M.iterate m) (add_le_add_left Gν 1))⟩
  obtain ⟨m,J⟩ := witness
  have θ := iter_tveb_le_val_iterDiag n s0 m
  have JJ : β≤val (iterDiag n m s0) := J.le.trans (S0 ▸ θ)
  have S' : val s0<G (i+1) := by
    rw [S0]
    exact (NativeMuFirstLevel.eps_limit (G_eps _) (Wilken2021.one_lt_of_eps (G_eps _)).pos).add_one_lt
      (G_normal.strictMono (lt_add_one i))
  exact ⟨iterDiag n m s0,JJ,iterDiag_cofinal hR F C1 m,
    val_iterDiag_lt (G_eps (i+1)) (G_diagonal n (i+1)) S' m⟩

/-- Promoting a physical leaf over G(i) provides strict approximants
for G(i+1), all in the *previous* finite syntax. -/
theorem promoted_head_dominates_old_language {R : Rows} (hR : presents (·≤2) false R)
    [L : LeafSystem] {k : L.Key} {i : O} (K : L.level k=G i)
    {u e : O} (H : PromoteHead (leafAt L k) R u e) {β : O} (B : β<G (i+1)) :
    ∃ s : Term L.Key,∃ d,β≤val s ∧ val s<G (i+1) ∧ d<e ∧ Cov R s u d := by
  obtain ⟨x,X,⟨y,z,T⟩,p,P,PE⟩ := H
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 ((ordinary_successor_sup_sections i) ▸ B)
  have F := tail_has_all_fans_at_same_target hR T (n+1)
  have J := cofinal_leaf_terms_of_outer_tail hR (k:=k) T P PE
  obtain ⟨s,S,C,Val⟩ := cofinal_terms_to_next_section hR K F J β N
  obtain ⟨d,D,W⟩ := C u X
  exact ⟨s,d,S,Val,D.trans (T.1.trans (T.2.1.trans T.2.2.1)),W⟩

theorem promotion_preserves_dominance {R : Rows} (hR : presents (·≤2) false R)
    [L : LeafSystem] {k : L.Key} {i : O} (K : L.level k=G i) (D : LeafDom R) :
    @LeafDom (adjoin L (promotedLeaf (leafAt L k) (G (i+1))
      (Wilken2021.one_lt_of_eps (G_eps (i+1))).pos)) R := by
  exact adjoin_preserves_dominance D
    (fun _ _ H _ B=>promoted_head_dominates_old_language hR K H B)

#print axioms ordinary_successor_sup_sections
#print axioms cofinal_terms_to_next_section
#print axioms promoted_head_dominates_old_language
#print axioms promotion_preserves_dominance
end
end LogicUnity.CrossRepo.DotWilkenBridgePromotedRank
