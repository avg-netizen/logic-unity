import LogicUnity.Lanes.AstraA8.HistoryPaidMovingReturn
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃ P₄ P₅ P₆ P₇ P₈ P₉ tag)
variable {Γ : List ℕ} {p a : ℕ}

private theorem block_node (high : a=0 ∨ 3≤a ∧ a∈Γ)
    (clear : Clear Γ p [nodeRow a p]) : Block Complete Γ p [nodeRow a p] := by
  refine ⟨clear,?_⟩
  intro B pre f move K pin ctx good
  by_cases empty : B=[]
  · simpa [empty] using ctx.base.2
  have one := pre.eq_of_length_le (List.length_pos_of_ne_nil empty)
  subst B
  rw [List.map_singleton] at good ⊢
  have base (x : ℕ) (le : x≤2) := move.fix x le
  have next : f (p+1)=f p+1 := move.tail 1
  have size : 2≤K.length := ctx.base.1
  rcases high with rfl|⟨lo,old⟩
  · have eq : mapRow f (nodeRow 0 p)=nodeRow 0 (K.length+1) := by
      simp [mapRow,nodeRow,base,←pin,next]
    rw [eq] at good ⊢
    have cs : Raw.case (K++[nodeRow 0 (K.length+1)])=.successor := by
      have root : Raw.base<+:K := List.prefix_of_prefix_length_le good.1.starts (List.prefix_append ..) size
      obtain ⟨D,k⟩ := root
      rw [←k,case_node]
      rfl
    refine Acc.intro _ ?_
    rintro X ⟨j,e⟩
    have out := step_succ cs e
    rw [List.dropLast_concat] at out
    exact out.symm ▸ ctx.base.2
  have y : 3≤f a := by
    have h := move.lt (show Names Γ p [nodeRow a p] 2 from .inl le_rfl)
      (show Names Γ p [nodeRow a p] a from .inr (.inl old)) (by omega)
    rw [base 2 le_rfl] at h
    omega
  have ea : nodeRow a p=([0,1,2,a,p,p+1],3) := by
    simp [nodeRow,show a≠0 by omega]
  have eq : mapRow f (nodeRow a p)=([0,1,2,f a,K.length+1,K.length+2],3) := by
    simp only [ea,mapRow,List.map_cons,List.map_nil,base 0 (by decide),base 1 (by decide),
      base 2 le_rfl,next,←pin,Nat.add_assoc]
  rw [eq] at good ⊢
  exact (ranked_iff_acc good.1).mp (ctx.paid_limit (List.mem_map_of_mem old) good.1 good.2)

private theorem node_complete {K : Pat} {r : R}
    (v : Valid (K++[r])) (old : Complete K) (quiet : suitable r.1=true → Triv (K++[r]) r) :
    Complete (K++[r]) := by
  refine ⟨v,RawStableSweep.to_stable v ?_⟩
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable (K++[r])[j].1=true → Triv (K++[r]) (K++[r])[j]
  intro awake
  by_cases l : j<K.length
  · have p := v.rows j h
    rw [List.getElem_append_left l] at p awake ⊢
    have b := gap_bounds p awake
    have st : Triv K K[j] := by simpa only [List.append_nil] using old.2 [] _ (List.getElem_mem l) awake
    have k := RawCompletionPrefix.inserted_prefix (l:=gapLo K[j])
      old.1
      (List.prefix_append K [r]) (show gapHi K[j]≤K.length by omega)
    change inserted (K++[r]) (gapLo K[j]) (gapHi K[j])=[]
    rw [←k]
    exact st
  have h' : j < K.length+1 := by simpa only [List.length_append,List.length_singleton] using h
  have e : j=K.length := by omega
  subst j
  have e : (K++[r])[K.length]=r := by simp [List.getElem_append_right le_rfl]
  rw [e] at awake ⊢
  exact quiet awake


local macro "put_complete_node" u:term "," v:term : tactic =>
  `(tactic| exact Worlds.Real.cons complete_policy $u (by decide)
    (block_node (by decide) (by unfold Clear;decide)) (by decide)
    (node_complete (valid_iff_syntax.mpr (by decide)) $v (by unfold Triv;decide)))

/-- A genuinely moving width-eight M uses the actual saved native cut
5. Its old saves 4,3 are sent to a different genuine family 9,8.
This computes the raw result and checks preservation of the new world. -/
theorem moving_paid_old_return_fixture :
    ¬Affine (P₉++[tag]) ∧ Ranked (P₉++[tag]) ∧
    M (P₉++[tag])=some (P₉++[nodeRow 8 10,nodeRow 9 11]) ∧
    Real Complete [9,8] (P₉++[nodeRow 8 10,nodeRow 9 11]) := by
  have complete₀ : Complete base := by
    refine ⟨valid_iff_syntax.mpr (by decide),RawStableSweep.to_stable (valid_iff_syntax.mpr (by decide)) ?_⟩
    intro j _ h
    change j<2 at h
    unfold RawCompletionNormal.ReadyAt Triv
    interval_cases j <;> decide
  have past₀ : Real Complete [] base :=
    ⟨by decide,(ranked_iff_acc complete₀.1).mp ⟨_,.zero (by decide)⟩⟩
  have com₃ : Complete P₃ := node_complete (valid_iff_syntax.mpr (by decide)) complete₀ (by unfold Triv;decide)
  have com₄ : Complete P₄ := node_complete (valid_iff_syntax.mpr (by decide)) com₃ (by unfold Triv;decide)
  have com₅ : Complete P₅ := node_complete (valid_iff_syntax.mpr (by decide)) com₄ (by unfold Triv;decide)
  have com₆ : Complete P₆ := node_complete (valid_iff_syntax.mpr (by decide)) com₅ (by unfold Triv;decide)
  have com₇ : Complete P₇ := node_complete (valid_iff_syntax.mpr (by decide)) com₆ (by unfold Triv;decide)
  have com₈ : Complete P₈ := node_complete (valid_iff_syntax.mpr (by decide)) com₇ (by unfold Triv;decide)
  have com₉ : Complete P₉ := node_complete (valid_iff_syntax.mpr (by decide)) com₈ (by unfold Triv;decide)
  have u₃ : Real Complete [3] P₃ := by put_complete_node past₀, complete₀
  have u₄ : Real Complete [4,3] P₄ := by put_complete_node u₃, com₃
  have u₅ : Real Complete [5,4,3] P₅ := by put_complete_node u₄, com₄
  have u₆ : Real Complete [6,5,4,3] P₆ := by put_complete_node u₅, com₅
  have u₇ : Real Complete [7,6,5,4,3] P₇ := by put_complete_node u₆, com₆
  have u₈ : Real Complete [8,7,6,5,4,3] P₈ := by put_complete_node u₇, com₇
  have u₉ : Real Complete [9,8,7,6,5,4,3] P₉ := by put_complete_node u₈, com₈
  have empty₇ : Real Complete [] P₇ := u₇.base
  have r₈ : Real Complete [8] P₈ := by put_complete_node empty₇, com₇
  have r₉ : Real Complete [9,8] P₉ := by put_complete_node r₈, com₈
  have native : Real Complete (cutLo tag::[4,3]) P₉ := u₉.tail.tail.tail.tail
  have recv : Real Complete ([4,3].map (act tag)) P₉ := r₉
  have v : Valid (P₉++[tag]) := valid_iff_syntax.mpr (by decide)
  have fits : Fits tag (spanRows P₉ tag) := fits_of_copy v (by decide) (by decide)
  have noGap : QuietRead P₉ tag := by unfold QuietRead;decide
  have names : ∀ x∈([4,3]:List ℕ),Dom tag x := by
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · intro _;exact ⟨9,by decide⟩
    intro _;exact ⟨8,by decide⟩
  obtain ⟨run,_,pays,_⟩ := native.paid_moving_quiet recv v com₉.2 (by decide) fits names noGap
  have nonaff : ¬Affine (P₉++[tag]) := by
    intro af
    have b := (affine_snoc v).mp af
    have no := b.2 (nodeRow 3 5) (by decide) 3 (by decide)
    exact (by decide : ¬(3<hd tag ∨ cutLo tag≤3)) no
  exact ⟨nonaff,native.rank_paid_moving_quiet recv v com₉.2 (by decide) (by decide) names noGap,run,pays⟩

#print axioms moving_paid_old_return_fixture

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
