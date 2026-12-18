import LogicUnity.CrossRepo.DotLinkSixRelativeWall
import LogicUnity.CrossRepo.RelativeRowTwoSkeleton

namespace LogicUnity.CrossRepo.DotLinkSixRelativeTerminal
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel2_le_rel1 rel1_refl)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton
open RelativeRowTwoLaws
open DotLinkSixRelativeWall

/-- A first relative chain cannot end inside a small interval: that
entire diagram translates down into the initial interval. -/
theorem least_chain_top_divisible {ρ k t : O} {d : ℕ}
    (first : IsLeast {z : O | RelativeChainTop ρ d z} t)
    (k0 : 0<k) (kt : k≤t) (T : RelSmallIntervals ρ k) : k∣t := by
  by_contra no
  obtain ⟨f,S,E,last⟩ := first.1
  let q := t/k
  let v := k*q
  have vt : v<t := (Ordinal.mul_div_le _ _).lt_of_ne (fun h=>no ⟨q,h.symm⟩)
  have cell : t<v+k := by
    have ht : v+t%k=t := Ordinal.div_add_mod t k
    exact ht ▸ (add_lt_add_iff_left v).2 (Ordinal.mod_lt _ k0.ne')
  have kv : k≤v := by
    have q1 : (1:O)≤q := by
      by_contra! h
      have q0 := Order.lt_one_iff.1 h
      exact kt.not_gt (cell.trans_eq (by rw [show v=k*q from rfl,q0,mul_zero,zero_add]))
    simpa only [mul_one] using mul_le_mul_right q1 k
  have vf : v<f (nativeChainFirst (n:=d)) := by
    by_contra! h
    exact T.noAcross v ⟨q,rfl⟩ _ h t vt cell
      (last ▸ E _ _ (nativeChainFirst_le _))
  let g (i : Fin (d+2)) := f i-v
  have eq (i) : v+g i=f i :=
    Ordinal.add_sub_cancel_of_le (vf.le.trans (S.monotone (nativeChainFirst_le i)))
  have gp (i) : 0<g i := by
    refine pos_iff_ne_zero.2 fun h=> ?_
    exact (vf.trans_le (S.monotone (nativeChainFirst_le i))).ne
      (by simpa only [h,add_zero] using eq i)
  have gm : StrictMono g := fun i j h=>(add_lt_add_iff_left v).1
    ((eq i).trans_lt ((S h).trans_eq (eq j).symm))
  have upper (i) : g i<k := (add_lt_add_iff_left v).1
    ((eq i).trans_le ((S.monotone (nativeChain_le_last i)).trans_eq last) |>.trans_lt cell)
  have gE : ∀ i j, i≤j → rel2 ρ (g i) (g j) := by
    intro i j ij
    have H := (T.shift v ⟨q,rfl⟩ (g i) (g j) (gp i) (gm.monotone ij) (upper j).le).2
    rw [eq,eq] at H
    exact H.1 (E i j ij)
  exact (upper nativeChainLast).not_ge (kt.trans (first.2 ⟨g,gm,gE,rfl⟩))

/-- At its first top the relative chain starts at the actual terminal
ν, lies on the κ-grid, and fills that block's row-two reach. -/
theorem least_chain_terminal_data {ρ k t : O} {d : ℕ}
    (p : 0<ρ) (first : IsLeast {z : O | RelativeChainTop ρ d z} t)
    (B : RelBlockLaws ρ k t) (T : RelSmallIntervals ρ k)
    {f : Fin (d+2)→O} (S : StrictMono f)
    (E : ∀ i j, i≤j → rel2 ρ (f i) (f j)) (last : f nativeChainLast=t) :
    let v := relNuVal ρ k t (relMuVal ρ k t)
    f (nativeChainFirst (n:=d))=v ∧ relLh2 ρ v=t ∧ ∀ i, k∣f i := by
  intro v
  have kt := DotAnswerCoreWall.rel1_le B.lh.1
  have dt := least_chain_top_divisible first B.pos kt T
  have bnd := nuVal_le_lh2_le_L p B (show relMuVal ρ k t≤relMuVal ρ k t from le_rfl)
  have tail : t<relLh2 ρ v+k := L_lt_lh2_muVal_add_kappa p B
  have tk : t≤relLh2 ρ v := by
    obtain ⟨q,Q⟩ := bnd.2.2
    rw [Q] at tail ⊢
    exact le_mul_of_dvd_lt_add dt tail
  have rv : rel2 ρ v t := (rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
    ⟨⟨bnd.1.trans bnd.2.1,tk⟩,dt⟩
  have vW : rel1 ρ v t := rel2_le_rel1 rv
  have V := nuVal_mem_nuSet p B (show relMuVal ρ k t≤relMuVal ρ k t from le_rfl)
  have first_ge : v≤f (nativeChainFirst (n:=d)) := by
    by_contra! h
    exact no_rel2_into_reach_of_min2 p V.2.2 h vW (last ▸ E _ _ (nativeChainFirst_le _))
  have start := (least_relative_chain_starts_at_second_root p first S E last rv).antisymm first_ge
  have endp := (nuVal_le_lh2_le_L p B le_rfl).2.1.antisymm
    ((rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).1 rv).1.2
  refine ⟨start,endp,fun i=>B.dvd2 ?_ (E _ _ (nativeChainFirst_le i))⟩
  exact start.symm ▸ V.2.1

#print axioms least_chain_top_divisible
#print axioms least_chain_terminal_data
end LogicUnity.CrossRepo.DotLinkSixRelativeTerminal
