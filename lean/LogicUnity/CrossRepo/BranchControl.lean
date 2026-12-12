import LogicUnity.CrossRepo.BranchRank
import LogicUnity.CrossRepo.SeedLimit

/-!
# How large must a decreasing label on raw limits be?

Only cofinal limits with strictly smaller children count. At each such
site the descent test can ignore any finite prefix of the positive E
branches and every descendant below the terminal cutoff B.
-/
namespace LogicUnity.CrossRepo
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw Seed.Literal
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {p t u : Pat} {B K a α : O}

theorem BranchReach.append (h : BranchReach p t) (g : BranchReach t u) : BranchReach p u := by
  induction h with
  | refl => exact g
  | del hc _ ih => exact .del hc (ih g)
  | succ hc _ ih => exact .succ hc (ih g)
  | trans hc hm _ ih => exact .trans hc hm (ih g)
  | lim hc he _ ih => exact .lim hc he (ih g)

/-- A cofinal limit at the site itself, with no equal-rank child. -/
def FanSite (t : Pat) (a : O) : Prop :=
  HasRankRaw t a ∧ Raw.case t = .limit ∧ ∃ (q : ℕ → Pat) (f : ℕ → O),
    (∀ m, E t (m + 1) = some (q m)) ∧ (∀ m, HasRankRaw (q m) (f m) ∧ f m < a) ∧
    ∀ b < a, ∀ N : ℕ, ∃ m ≥ N, b < f m

/-- Only compare a site to sites reached through a late positive E branch.
There are no label conditions along the intervening path. -/
def FanDrop {X : Type*} [LT X] (B : O) (p : Pat) (c : Pat → X) : Prop :=
  ∀ t a, BranchReach p t → FanSite t a → B ≤ a →
    ∃ N : ℕ, ∀ m ≥ N, ∀ q, E t (m+1) = some q →
      ∀ u b, BranchReach q u → FanSite u b → B ≤ b → c u < c t

theorem FanDrop.bound {c : Pat → O} (d : FanDrop B p c)
    (path : BranchReach p t) (site : FanSite t a) (base : B ≤ a) :
    a ≤ B + ω * (c t + 1) := by
  suffices h : ∀ z : O, ∀ v b, BranchReach p v → FanSite v b → B ≤ b → c v = z →
      b ≤ B + ω * (z + 1) from h _ t a path site base rfl
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro v b pv hv bv eq
    obtain ⟨N,drop⟩ := d v b pv hv bv
    obtain ⟨_,hc,q,f,he,hr,cof⟩ := hv
    apply le_of_not_gt
    intro large
    obtain ⟨m,hm,lt⟩ := cof _ large N
    have lim : Order.IsSuccLimit (B + ω * (z+1)) := by
      rw [mul_add_one, ← add_assoc]
      exact isSuccLimit_add _ isSuccLimit_omega0
    obtain ⟨w,s,g,reach,rank,hw,es,rs,cs⟩ := branchFrontier_of_rank (hr m).1 lim lt.le
    have sw : FanSite w (B + ω * (z+1)) := ⟨rank,hw,s,g,es,rs,cs⟩
    have wz : c w < z := (drop m hm _ (he m) _ _ reach sw le_self_add).trans_eq eq
    have bad := ih _ wz w _ (pv.append (.lim hc (he m) reach)) sw le_self_add rfl
    exact (mul_lt_mul_of_pos_left (Order.add_one_le_of_lt wz |>.trans_lt (lt_add_one z))
      omega0_pos).not_ge ((add_le_add_iff_left B).mp bad)

/-- At a fixed point of the block scale this weak, site-dependent descent
test has an exact threshold. The converse uses semantic ranks as labels. -/
theorem fanDrop_iff (hr : HasRankRaw p α) (lim : Order.IsSuccLimit K)
    (fix : B + ω * K = K) :
    (∃ c : Pat → O, (∀ t, c t < K) ∧ FanDrop B p c) ↔ α < K := by
  constructor
  · rintro ⟨c,small,d⟩
    apply lt_of_not_ge
    intro ge
    obtain ⟨v,q,f,path,rank,hc,he,hf,cof⟩ := branchFrontier_of_rank hr lim ge
    have h := d.bound path (a := K) ⟨rank,hc,q,f,he,hf,cof⟩ (le_self_add.trans_eq fix)
    exact ((add_lt_add_iff_left B).mpr
      (mul_lt_mul_of_pos_left (lim.add_one_lt (small v)) omega0_pos)).not_ge
        (fix.le.trans h)
  · intro lt
    have all (v : Pat) : ∃ z : O, z < K ∧ ∀ b, BranchReach p v → HasRankRaw v b → z = b := by
      by_cases h : ∃ b, BranchReach p v ∧ HasRankRaw v b
      · obtain ⟨b,path,rank⟩ := h
        exact ⟨b,(path.rank_le hr rank).trans_lt lt,fun _ _ h' => hasRankRaw_unique rank h'⟩
      exact ⟨0,lt_of_le_of_lt zero_le lt,fun b path rank => (h ⟨b,path,rank⟩).elim⟩
    choose c small eq using all
    refine ⟨c,small,?_⟩
    intro v b path site _
    obtain ⟨rank,hc,q,f,he,hf,_⟩ := site
    refine ⟨0,?_⟩
    intro m _ w hw u a reach su _
    rw [eq v b path rank, eq u a (path.append (.lim hc hw reach)) su.1]
    have e := Option.some.inj (hw.symm.trans (he m))
    subst w
    exact (reach.rank_le (hf m).1 su.1).trans_lt (hf m).2

/-- The coherent critical indices, including overflow, embed in ω+1. -/
theorem criticalIndex_labels :
    ∃ g : IndexLimit → O, (∀ x, g x ≤ ω) ∧ StrictMono g := by
  have h (x : IndexLimit) : ∃ z : O, z ≤ ω ∧ (∀ i, x = .finite i → z = i) ∧
      (x = .top → z = ω) := by
    rcases x.classify with ⟨i,rfl⟩ | rfl
    · refine ⟨i,(natCast_lt_omega0 i).le,?_,fun e => (IndexLimit.finite_ne_top i e).elim⟩
      intro j e
      exact congrArg Nat.cast (le_antisymm (IndexLimit.finite_le_finite.mp e.le)
        (IndexLimit.finite_le_finite.mp e.ge))
    exact ⟨ω,le_rfl,fun i e => (IndexLimit.finite_ne_top i e.symm).elim,fun _ => rfl⟩
  choose g small fin top using h
  refine ⟨g,small,?_⟩
  intro x y hxy
  rcases x.classify with ⟨i,rfl⟩ | rfl
  · rw [fin _ i rfl]
    rcases y.classify with ⟨j,rfl⟩ | rfl
    · rw [fin _ j rfl]
      exact Nat.cast_lt.mpr (IndexLimit.finite_lt_finite.mp hxy)
    rw [top _ rfl]
    exact natCast_lt_omega0 _
  exact (hxy.not_ge y.le_top).elim

theorem no_criticalIndex_drop (hr : HasRankRaw p α) (lim : Order.IsSuccLimit K)
    (fix : B + ω * K = K) (big : ω < K) (ge : K ≤ α) (c : Pat → IndexLimit) :
    ¬ FanDrop B p c := by
  intro d
  obtain ⟨g,small,mono⟩ := criticalIndex_labels
  apply ge.not_gt
  refine (fanDrop_iff hr lim fix).mp ⟨g ∘ c,fun _ => (small _).trans_lt big,?_⟩
  intro v a path site base
  obtain ⟨N,drop⟩ := d v a path site base
  exact ⟨N,fun m hm q he u b r s l => mono (drop m hm q he u b r s l)⟩

end LogicUnity.CrossRepo
