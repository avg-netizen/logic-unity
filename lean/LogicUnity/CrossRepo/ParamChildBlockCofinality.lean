import LogicUnity.CrossRepo.ParamChildBlock
import LogicUnity.CrossRepo.DepthOmega

/-!
Exact cofinality of the whole-body copies at a relocated leaf. The rank of
the exposed pointer is the supremum of the ranks of all finite copy tapes,
and each such tape has strictly smaller rank. Consequently closure under
a normal operator is equivalent to eventual domination on those literal
tapes. No depth kick is assumed to have been implemented by the copy rule.
-/
namespace LogicUnity.CrossRepo.ParamChildBlockCofinality

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawStableFrontier
open RawTransientClosure RawFrozenSuffixCopy RawIsolatedProduct RawNumericLeaves
open BOGainLimit BOGainMultiplication ParamChildBlock DepthHierarchy
open scoped Ordinal

private abbrev O := Ordinal.{0}

def tape (i : Roots) (n : ℕ) : Pat := stem4 ++ copies 5 (body i) n
noncomputable def copyRank (i : Roots) (n : ℕ) : O := value (tape i n)

theorem tape_one (i : Roots) : tape i 1 = read i := by
  rw [tape,copies_one,←body_eq]

theorem tape_state (i : Roots) (v : Valid (read i)) (n : ℕ) :
    Valid (tape i n) ∧ Stable (tape i n) := by
  have st := read_stable i v
  rw [body_eq] at v st
  exact RawReactivationGrowth.repeated_state (List.prefix_append base _) v st n

theorem tape_prefix (i : Roots) {n m : ℕ} (h : n≤m) : tape i n <+: tape i m :=
  RawReactivationGrowth.repeated_prefix stem4 (body i) h

theorem pointer_limit (i : Roots) : Raw.case (BOReactivatedBridge.p5 (body i))=.limit := by
  change Raw.case ((base ++ ([rt 3,pt 3 4]++body i)) ++ [nodeRow 5 _]) = _
  rw [case_node,if_neg (by decide : (5:ℕ)≠0)]

theorem copy_ranked (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) (n : ℕ) :
    HasRankRaw (tape i n) (copyRank i n) ∧ copyRank i n ≤ σ := by
  have large := Nat.lt_two_pow_self (n:=n+1)
  have pre := tape_prefix i (by omega : n≤2^(n+1))
  obtain ⟨vn,sn⟩ := tape_state i v n
  obtain ⟨a,le,ra⟩ := Below.comp (below_prefix sn vn.base_len pre)
    (below_E n (pointer_limit i) (leaf_expansion i v (n+1))) rank
  have eq : copyRank i n=a := value_eq ra
  exact ⟨eq.symm ▸ ra,eq.trans_le le⟩

theorem copyRank_mono (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) : Monotone (copyRank i) := by
  intro n m h
  obtain ⟨vn,sn⟩ := tape_state i v n
  obtain ⟨a,le,r⟩ := below_prefix sn vn.base_len (tape_prefix i h) (copy_ranked i v rank m).1
  exact (hasRankRaw_unique (copy_ranked i v rank n).1 r).trans_le le

/-- The dyadic E indices are cofinal among all finite copy counts. -/
theorem pointer_rank_eq_iSup (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) :
    σ = ⨆ n,copyRank i n := by
  have dyadic : HasRankRaw (BOReactivatedBridge.p5 (body i))
      (⨆ m,copyRank i (2^(m+1))) :=
    .lim (fun m=>copyRank i (2^(m+1))) (fun m=>tape i (2^(m+1)))
      (pointer_limit i) (fun m=>leaf_expansion i v (m+1))
      (fun m=>(copy_ranked i v rank _).1)
  apply le_antisymm
  · rw [hasRankRaw_unique rank dyadic]
    exact Ordinal.iSup_le fun m=>Ordinal.le_iSup _ (2^(m+1))
  · exact Ordinal.iSup_le fun n=>(copy_ranked i v rank n).2

private theorem tape_isolated (i : Roots) (n : ℕ) : Isolated (copies 5 (body i) n) := by
  induction n with
  | zero => intro r h; contradiction
  | succ n ih =>
    rw [RawTransientClosure.copies]
    apply isolated_append ih
    intro r h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact BOReactivatedPointer.shell_shift (body_iso i x hx) (by decide)

private theorem next_bridge (i : Roots) (n : ℕ) :
    tape i n ++ [stub ((tape i n).length+1)] <+: tape i (n+1) := by
  have len : (tape i n).length+1=5+(body i).length*n := by
    simp [tape,copies_len,show stem4.length=4 from rfl]
    omega
  have map : mapRow (sh 5 ((body i).length*n)) (stub 5)=
      stub (5+(body i).length*n) := by simp [mapRow,stub,sh];omega
  have step : tape i (n+1)=tape i n ++ (body i).map (mapRow (sh 5 ((body i).length*n))) := by
    simp only [tape,RawTransientClosure.copies,List.append_assoc]
  have head : (body i).map (mapRow (sh 5 ((body i).length*n))) =
      [stub (5+(body i).length*n)] ++
        (pairs 6 1 ++ relabel (suffix i)).map (mapRow (sh 5 ((body i).length*n))) := by
    conv_lhs => arg 2; rw [body]
    simp only [List.map_append,List.map_singleton,map]
  rw [step,head,←List.append_assoc,len]
  exact List.prefix_append ..

/-- The leading bridge in the next whole copy already gives strict growth.
This uses only that bridge; the later retained rows can increase the rank further. -/
theorem copy_growth (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) (n : ℕ) :
    copyRank i n * ω^ω ≤ copyRank i (n+1) := by
  let T := copies 5 (body i) n
  let P := stem4++T
  let C := [pt 3 4]++T
  let A := base++[rt 3]
  have e : A++C=P := rfl
  obtain ⟨vn,sn⟩ := tape_state i v n
  change Valid P at vn
  change Stable P at sn
  have rP : HasRankRaw P (copyRank i n) := (copy_ranked i v rank n).1
  have iso := tape_isolated i n
  have st : Stable (P++[stub (P.length+1)]) :=
    stable_append_unsuitable sn (by simp [stub,suitable])
  obtain ⟨a,le,ra⟩ := below_prefix st
    (by have len : 2≤P.length := vn.base_len;simp only [List.length_append,List.length_singleton];omega)
    (next_bridge i n) (copy_ranked i v rank (n+1)).1
  obtain ⟨Q,kind,move,pre⟩ := bridge_move_at vn sn
  obtain ⟨u,hu,ru⟩ := below_M kind move ra
  have st' : Stable (P++[nodeRow 4 (P.length+1)]) :=
    stable_append_unsuitable sn (by simp [nodeRow,suitable])
  obtain ⟨b,hb,rb⟩ := below_prefix st'
    (by have len : 2≤P.length := vn.base_len;simp only [List.length_append,List.length_singleton];omega) pre ru
  have iC : Isolated C := isolated_append
    (fun r h=>by obtain rfl := List.mem_singleton.mp h
                 exact .node (z:=[3,4,5]) rfl (by simp [High])) iso
  have eq : BOReactivatedPointer.p4 C=P++[nodeRow 4 (P.length+1)] := by
    change (A++C)++[nodeRow 4 ((A++C).length+1)]=_
    rw [e]
  have lower := BOReactivatedPointer.reactivated_pointer_bound (B:=C) (D:=T) rfl
    (e.symm ▸ vn) (e.symm ▸ sn) iC
    (e.symm ▸ rP) (eq.symm ▸ rb)
  exact lower.trans (hb.trans (hu.trans le))

private theorem copy_positive (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) : 0 < copyRank i 1 := by
  have pre : compact 1 <+: read i := List.prefix_append ..
  obtain ⟨a,le,ra⟩ := below_prefix (compact_stable 1) (compact_valid 1).base_len pre
    (tape_one i ▸ (copy_ranked i v rank 1).1)
  have eq := hasRankRaw_unique (compact_rank 0) ra
  have pos : 0 < BOCutSeries.gain 1 := by
    rw [BOCutSeries.gain_one,←depth_omega_zero]
    exact ((good_depth ω).cal (calibrates 0)).positive
  exact pos.trans_le (eq.trans_le le)

theorem copyRank_lt_pointer (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) (n : ℕ) :
    copyRank i n < σ := by
  have mon := copyRank_mono i v rank
  have pos : 0 < copyRank i (n+1) := (copy_positive i v rank).trans_le (mon (by omega))
  have inc : copyRank i (n+1) < copyRank i (n+1)*ω^ω := by
    simpa only [mul_one] using (isNormal_mul_right pos).strictMono
      (one_lt_opow.mpr ⟨one_lt_omega0,omega0_pos.ne'⟩ : (1:O)<ω^ω)
  exact (mon (by omega : n≤n+1)).trans_lt
    (inc.trans_le ((copy_growth i v rank (n+1)).trans (copy_ranked i v rank (n+2)).2))

/-- Closure is exactly eventual domination on the complete finite copy tapes.
The destination copy count may depend on both the operator and the source count. -/
theorem fixed_iff_eventual (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) {F : O → O}
    (nf : Order.IsNormal F) :
    F σ=σ ↔ ∀ n,∃ k,F (copyRank i n) ≤ copyRank i k := by
  constructor
  · intro fixed n
    have lt := nf.strictMono (copyRank_lt_pointer i v rank n)
    rw [fixed,pointer_rank_eq_iSup i v rank] at lt
    obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp lt
    exact ⟨k,hk.le⟩
  · intro next
    apply le_antisymm _ nf.strictMono.le_apply
    rw [pointer_rank_eq_iSup i v rank,nf.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    obtain ⟨k,hk⟩ := next n
    exact hk.trans (Ordinal.le_iSup _ k)

open LogicUnity.Lanes.OpusA4

/-- Epsilon closure is the first test of nonlinear growth; it already
requires an exponential kick beyond the known fixed multipliers. -/
theorem epsilon_iff_eventual (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) :
    ω^σ=σ ↔ ∀ n,∃ k,ω^(copyRank i n) ≤ copyRank i k :=
  fixed_iff_eventual i v rank (isNormal_opow one_lt_omega0)

/-- A precise literal test for the proposed depth-omega closure. -/
theorem depth_omega_range_iff (i : Roots) (v : Valid (read i)) {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) :
    σ ∈ Set.range (D ω (scale 0)) ↔
      ∀ d : ℕ,∀ n,∃ k,Sd d (scale 0) (copyRank i n) ≤ copyRank i k := by
  rw [range_limit isSuccLimit_omega0 (calibrates 0)]
  constructor
  · intro fixed d
    apply (fixed_iff_eventual i v rank ((good_all d).cal (calibrates 0)).normal).mp
    simpa only [D_nat] using fixed d (natCast_lt_omega0 d)
  · intro next a ha
    obtain ⟨d,rfl⟩ := lt_omega0.mp ha
    rw [D_nat]
    exact (fixed_iff_eventual i v rank ((good_all d).cal (calibrates 0)).normal).mpr (next d)

/-- A sufficient remaining literal operator obligation, not an assumed theorem. -/
def FiniteDepthKicks : Prop :=
  ∀ (i : Roots) {σ : O}, Valid (read i) → HasRankRaw (BOReactivatedBridge.p5 (body i)) σ →
    ∀ d : ℕ,∀ n,∃ k,Sd d (scale 0) (copyRank i n) ≤ copyRank i k

theorem leafStep_of_finiteDepthKicks (kicks : FiniteDepthKicks) :
    LeafStep (D ω (scale 0)) := by
  intro i ρ σ v hr lower hs
  have nf := ((good_depth ω).cal (calibrates 0)).normal
  obtain ⟨b,hb⟩ := (depth_omega_range_iff i v hs).mpr (kicks i v hs)
  have pos : 0<ρ := ((good_depth ω).cal (calibrates 0)).positive.trans_le
    ((nf.monotone zero_le).trans lower)
  have grow : ρ<ρ*factor := by
    simpa only [mul_one] using (isNormal_mul_right pos).strictMono factor_gt
  have lt : ρ<σ := grow.trans_le (leaf_factor i v hr hs)
  have ab : i.eval.val < b := nf.strictMono.lt_iff_lt.mp (lower.trans_lt (lt.trans_eq hb.symm))
  exact (nf.monotone (Order.succ_le_of_lt ab)).trans_eq hb

theorem gain_two_depth_omega_of_kicks (kicks : FiniteDepthKicks) :
    D ω (scale 0) smallVeblenOrdinal ≤ BOCutSeries.gain 2 :=
  gain_two_normal ((good_depth ω).cal (calibrates 0)).normal
    (by rw [depth_omega_zero,BOCutSeries.gain_one]) (leafStep_of_finiteDepthKicks kicks)

#print axioms pointer_rank_eq_iSup
#print axioms copyRank_lt_pointer
#print axioms fixed_iff_eventual
#print axioms epsilon_iff_eventual
#print axioms depth_omega_range_iff
#print axioms gain_two_depth_omega_of_kicks
end LogicUnity.CrossRepo.ParamChildBlockCofinality
