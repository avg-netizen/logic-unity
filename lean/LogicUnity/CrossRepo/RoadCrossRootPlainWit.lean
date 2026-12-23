import LogicUnity.CrossRepo.RoadCrossRootWqoWnew
import LogicUnity.CrossRepo.RoadCrossRootWqoXleast
import LogicUnity.CrossRepo.RoadCrossRootOpsEx
/-!
# CROSS-ROOT: the hypotheses of the statements on new ranks and on arithmetic of ranks can hold

`C` is `coreBound`, the rank of the seed. For every `f < ε₀` with `f > 0` the description with the sum `C + ω^f` is well-formed and attained, and its
rank `y = ε_(C+ω^f)` lies strictly between `C` and `ε_y`.

* **`above_seed`**: these facts together. So the hypotheses of `letter_new` hold for infinitely many ranks; `letter_new_ex` is an instance.
* **`large_power_ex`**: `C^y = y` is a rank of `OrdZ` with a base from `powerLimit` on and `y ≠ 0, 1`: the third case of `power_rank` (`pow_rank_big`)
  occurs.
* **`large_product_ex`**: `C·y = y` is a rank of `OrdZ` with both factors from `powerLimit` on: the second case of `product_rank` (`mul_rank_iff`)
  occurs. That it can fail is `square_leaves`.
* `point_ex`, `first_ex`: the hypotheses of the clauses `point` and `first` of `CloW` hold together for `p = q = C`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {x y : O} {f : NONote}
open Wide

theorem ofNat_one_repr : (NONote.ofNat 1).repr = 1 := by rw [nat_repr]; exact Nat.cast_one

/-- The sum `C + ω^f`. -/
def seedSum (f : NONote) : Cnf := [(some .seed,0),(none,f)]

theorem seedSum_val (f : NONote) : cnfVal εF (seedSum f) = coreBound + (ω:O)^f.repr := by
  rw [seedSum,cnfVal_cons,cnfVal_cons]
  change (ω:O)^(coreBound + (0:NONote).repr) + ((ω:O)^f.repr + 0) = _
  rw [show (0:NONote).repr = 0 from rfl,add_zero,add_zero,core_power]

theorem seedSum_ok (p : 0 < f.repr) : (Desc.idx (seedSum f)).Ok ∧ Att (.idx (seedSum f)) := by
  refine ⟨⟨⟨⟨⟨trivial,trivial⟩,?_,trivial⟩,⟨trivial,trivial⟩,?_⟩,?_,⟨.seed,0,_,rfl⟩⟩,⟨trivial,trivial⟩⟩
  · change f.repr ≤ coreBound + (0:NONote).repr
    rw [show (0:NONote).repr = 0 from rfl,add_zero]
    exact (nonote_repr_lt_coreBound f).le
  · intro o e m w h
    subst h
    rcases List.mem_cons.mp m with h|h
    · cases h; trivial
    · cases List.mem_singleton.mp h
  · intro e m
    rcases List.mem_cons.mp m with h|h
    · cases h
    · cases List.mem_singleton.mp h; exact p

/-- **Attained ranks above the seed that are no fixed points**, one for every `f > 0` below `ε₀`. -/
theorem above_seed (p : 0 < f.repr) : ∃ D : Desc, D = .idx (seedSum f) ∧ D.Ok ∧ Att D ∧ D.rank = ε_ (coreBound + (ω:O)^f.repr) ∧
    coreBound < D.rank ∧ ε_ D.rank ≠ D.rank := by
  obtain ⟨ok,h⟩ := seedSum_ok p
  have m := epsilon_jump.normal.strictMono
  have e : (Desc.idx (seedSum f)).rank = ε_ (coreBound + (ω:O)^f.repr) := by rw [Desc.rank,seedSum_val]
  have l : coreBound < coreBound + (ω:O)^f.repr := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have l0 : coreBound < ε_ (coreBound + (ω:O)^f.repr) := l.trans_le m.le_apply
  refine ⟨_,rfl,ok,h,e,by rw [e]; exact l0,?_⟩
  rw [e]
  intro q
  have q := m.injective q
  have pr := isPrincipal_add_omega0_opow (ε_ (coreBound + (ω:O)^f.repr))
  rw [omega0_opow_epsilon] at pr
  have w : (ω:O)^f.repr < ε_ (coreBound + (ω:O)^f.repr) := by
    refine lt_of_lt_of_le ?_ l0.le
    rw [← core_power]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (nonote_repr_lt_coreBound f)
  exact (pr l0 w).ne q.symm

/-- An instance of `letter_new`, at the rank `ρ = ε_(C+ω)`. -/
theorem letter_new_ex : ∃ (ρ : O) (B : Bl), ρ = ε_ (coreBound + ω) ∧ HasRankRaw (stem ++ B.rows) (ε_ ((ω:O)^(ρ+1))) ∧
    (¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^(ρ+1)))) ∧ ¬ RankP (ε_ ((ω:O)^(ρ+1))) := by
  obtain ⟨_,rfl,ok,h,e,_,n⟩ := above_seed (f:=NONote.ofNat 1) (by rw [ofNat_one_repr]; exact one_pos)
  obtain ⟨_,B,_,_,r,a,b⟩ := letter_new ok h n
  refine ⟨_,B,?_,r,a,b⟩
  rw [e,ofNat_one_repr,opow_one]

theorem core_large : powerLimit ≤ coreBound := power_lt_core.le

theorem core_in : RankIn coreBound := by
  have ok : (pureD .seed).Ok := pureD_ok ⟨trivial,trivial,trivial⟩
  have h := rankIn_dig ((dig_rank ok).mpr ((heldBS_iff _).mp rfl))
  rwa [Desc.rank_eps,pureD_rank] at h

/-- The products and powers of the seed rank with these ranks. -/
theorem seed_absorbed (p : 0 < f.repr) : ∃ y, y = ε_ (coreBound + (ω:O)^f.repr) ∧ coreBound < y ∧ RankIn y ∧ coreBound*y = y ∧ coreBound^y = y := by
  obtain ⟨D,_,ok,h,e,l,_⟩ := above_seed p
  have r := rankIn_dig ((dig_rank ok).mpr h)
  rw [D.rank_eps] at r
  have m : coreBound * D.rank = D.rank := eps_mul ((epsilon_pos _).trans_le core_large) l
  refine ⟨_,e,l,r,m,?_⟩
  conv_lhs => rw [← core_power,← opow_mul,m,D.rank_eps]

/-- **The third case of the rule for powers occurs.** -/
theorem large_power_ex : ∃ x y : O, powerLimit ≤ x ∧ RankIn x ∧ 1 < y ∧ RankIn (x^y) := by
  obtain ⟨y,_,l,r,_,q⟩ := seed_absorbed (f:=NONote.ofNat 1) (by rw [ofNat_one_repr]; exact one_pos)
  exact ⟨_,y,core_large,core_in,(one_lt_omega0.trans ((omega0_lt_epsilon _).trans_le core_large)).trans l,by rwa [q]⟩

/-- **The second case of the rule for products occurs**, also with a large second factor. -/
theorem large_product_ex : ∃ (P Q : Pat) (x y : O), OrdZ P ∧ OrdZ Q ∧ HasRankRaw P x ∧ HasRankRaw Q y ∧ powerLimit ≤ x ∧ powerLimit ≤ y ∧
    RankIn (x*y) := by
  obtain ⟨y,_,l,r,q,_⟩ := seed_absorbed (f:=NONote.ofNat 1) (by rw [ofNat_one_repr]; exact one_pos)
  obtain ⟨P,p,hp⟩ := core_in
  obtain ⟨Q,k,hk⟩ := r
  exact ⟨P,Q,_,y,p,k,hp,hk,core_large,core_large.trans l.le,by rw [q]; exact ⟨Q,k,hk⟩⟩

theorem core_section (i : ℕ) (c : O) : coreBound < sectionAfter (stage εF i) coreBound coreBound c :=
  ((section_tail (support epsilon_jump i).normal (support epsilon_jump i).eps _ _ _).mp ⟨c,rfl⟩).1

/-- **The clause `point` of `CloW` applies**: with `p = q = C` and `c = ω`, at every stage. -/
theorem point_ex (i : ℕ) : (ω:O)^coreBound = coreBound ∧ Sums RankW ω ∧ coreBound < sectionAfter (stage εF i) coreBound coreBound ω ∧
    ω < sectionAfter (stage εF i) coreBound coreBound ω := by
  refine ⟨core_power,?_,core_section i ω,((omega0_lt_epsilon _).trans_le core_large).trans (core_section i ω)⟩
  have h := Sums.add (S:=RankW) (e:=1) (rankW_small (one_lt_omega0.trans (omega0_lt_epsilon _))) (.inl (one_lt_omega0.trans (omega0_lt_epsilon _))) .zero
  rwa [opow_one,add_zero] at h

/-- **The clause `first` of `CloW` applies**: with `p = q = C`, at every stage. -/
theorem first_ex (i : ℕ) : Pri i coreBound ∧ coreBound < sectionAfter (stage εF i) coreBound coreBound 0 := ⟨.seed i,core_section i 0⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
