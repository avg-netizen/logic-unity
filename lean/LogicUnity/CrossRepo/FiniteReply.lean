import LogicUnity.CrossRepo.FiniteMove
import LogicUnity.CrossRepo.FiniteLevelExtension

/-! Localize signed extensions uniformly in the IV-6 level and the arity.
Only the new coordinates consume levels. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {x y B : O}

theorem closedBelow_intersection (hR : presents (· ≤ 1) true R)
    (X : x ∈ allEpsLevels R) : ClosedBelow R x := by
  intro z zx hit
  rw [← iv6_all_levels_eq_unbounded hR]
  exact fun n => (reach_level_raises hR n zx (X n) hit).1

theorem closedBelow_level (hR : presents (· ≤ 1) true R)
    (X : x ∈ allEpsLevels R) (k : ℕ) : ClosedBelow R (nextEpsLevel hR x k) := by
  intro z zy hit
  have Y := nextEpsLevel_isLeast hR x k
  rcases lt_trichotomy z x with zx|eq|xz
  · exact closedBelow_intersection hR X z zx (rowOne_between hR le_rfl zx.le Y.1.2.le hit)
  · exact eq.symm ▸ (iv6_all_levels_eq_unbounded hR ▸ X : x ∈ unboundedRowOne R)
  · exact (zy.not_ge (Y.2 ⟨(reach_level_raises hR k zy Y.1.1 hit).1,xz⟩)).elim

/-- Preserve all the old parameters and the entire signed type, including
the negative reach tests, while lowering the added coordinates. -/
theorem finite_reply (hR : presents (· ≤ 1) true R) {k : ℕ}
    (Y : ClosedBelow R y) (yp : 0<y) (yB : y≤B) (b : B∈level R k)
    {n l : ℕ} {v : ℕ→O} (hv : ∀ i<n,v i<y) (u : Fin l→O) (lk : l≤k) :
    ∃ g : Fin l→O, (∀ j,g j<B) ∧ g≤u ∧
      AgreeMatrices R 1 true (l+n) (push l u v) (push l g v) := by
  by_cases kz : k=0
  · have empty (j : Fin l) : False := by have := j.isLt; omega
    exact ⟨u,fun j=>(empty j).elim,le_rfl,fun _ _=>Iff.rfl⟩
  let F := (Finset.range n).image v ∪ Finset.univ.image u
  have inside (j : Fin l) : u j∈F :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have size : (F.filter (y≤·)).card≤k := by
    refine (Finset.card_le_card (t:=Finset.univ.image u) ?_).trans
      (Finset.card_image_le.trans (by simpa using lk))
    intro a ha
    obtain ⟨ha,ya⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ((hv i (Finset.mem_range.mp hi)).not_ge ya).elim
    · exact h
  obtain ⟨E,g,gm,ge,below,down,fixed,supp,signed⟩ :=
    finite_epsilon_move_sharp hR Y yp yB b (Nat.pos_of_ne_zero kz) F size
  let L (a d : O) := d<B ∧ d≤a ∧ (a<y → d=a)
  obtain ⟨h,fix,_,agree,D,t,_,_,K,S,rfl⟩ := agreeMatrices_of_sample_move F L hR
    ⟨E,g,gm,ge,fun i=>⟨below i,down i,fixed i⟩,supp,signed⟩
  refine ⟨moveByEpsilon D t ∘ u,?_,fun j=>moveByEpsilon_le_self_of_down
    (fun i=>(K i).2.1) (S _ (inside j)),?_⟩
  · intro j
    simp only [Function.comp_apply,moveByEpsilon_apply (S _ (inside j))]
    exact EpsTerm.val_below_epsilon_of_atoms _ (level_epsilon _ b) t (fun i _=>(K i).1)
  have mem (i : ℕ) (hi : i<l+n) : push l u v i ∈ F := by
    by_cases il : i<l
    · simpa only [push,dif_pos il] using inside ⟨i,il⟩
    simp only [push,dif_neg il]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_range.mpr (by omega)))
  intro r hr
  refine (agree _ _ mem r hr).trans (matrix_eval_agrees _ _ _ r hr ?_)
  intro i hi
  by_cases il : i<l
  · simp [push,il]
  have M := mem i hi
  simp only [Function.comp_apply,push,dif_neg il] at M ⊢
  apply fix _ M
  intro j hj d hd
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
  rw [EpsTerm.val_code] at le
  exact hd.2.2 (le.trans_lt (hv _ (by omega)))

/-- At level k, at most k new coordinates can always be folded back
into the very same open interval. Longer blocks cost only their arity. -/
theorem level_reply (hR : presents (· ≤ 1) true R)
    (X : x∈allEpsLevels R) (k : ℕ) {n l : ℕ} {v : ℕ→O}
    (hv : ∀ i<n,v i<nextEpsLevel hR x k) (u : Fin l→O) :
    ∃ g : Fin l→O, (∀ j,g j<nextEpsLevel hR x (max k l)) ∧ g≤u ∧
      AgreeMatrices R 1 true (l+n) (push l u v) (push l g v) :=
  finite_reply hR (closedBelow_level hR X k) (zero_le.trans_lt (nextEpsLevel_isLeast hR x k).1.2)
    ((nextEpsLevel_strictMono hR x).monotone (le_max_left _ _))
    (nextEpsLevel_isLeast hR x _).1.1 hv u (le_max_right _ _)

end LogicUnity.CrossRepo
