import LogicUnity.CrossRepo.DeepTermMixedStemCompare

/-! # Constructor and call laws for mixed chain-marker forests

Changing a count preserves admission. Lowering a positive final stem preserves it.
Every positive repetition of a last marker stays admitted. These give the actual
markLeaf calls over arbitrary mixed prefixes, and copy moves with an InV owner.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStem

open Ordinal Order
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC)
open LogicUnity.CrossRepo.DeepTermCompare7 (nfV nfV_spec isNil KOK)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (plus power less less_spec eq_spec)
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

theorem mst_first {b : Body} {g0 v : TC} {n : ℕ}
    (hb : (nfV b).ch = some (g0,n,v)) (h0 : stemC g0 n ≠ .zero) :
    mst (Term.mark .nil b) = some ([],stemC g0 n,power v) := by
  simp [mst,hb,h0,isNil]

/-- A marker may keep or lower the last positive stem. -/
theorem mst_mark_of_le {l : Forest} {b : Body} {g0 v δ β : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hb : (nfV b).ch = some (g0,n,v))
    (h0 : stemC g0 n ≠ .zero) (hl : mst l = some (K0,δ,β))
    (hle : tev (stemC g0 n) ≤ tev δ) :
    ∃ L A, mst (Term.mark l b) = some (L,stemC g0 n,A) := by
  have gg := (stemC_spec ((nfV_spec b).2.1 _ _ _ hb).1 n).1
  have dg := (mst_spec l hl).1
  rcases hle.lt_or_eq with lt | eq
  · have ne : stemC g0 n ≠ δ := fun h => lt.ne (congrArg _ h)
    have hb' : less (stemC g0 n) δ = true := (less_spec gg dg).2 lt
    refine ⟨K0 ++ [(δ,β)],power v,?_⟩
    simp [mst,hb,h0,mst_not_nil hl,hl,ne,hb']
  · have eq' := (eq_spec gg dg).1 eq
    refine ⟨K0,plus β (power v),?_⟩
    simp only [mst,hb,if_neg h0,mst_not_nil hl,Bool.false_eq_true,if_false,hl,if_pos eq']

/-- A positive marker can be added to an accepted prefix when every old position dominates it. -/
theorem mst_mark_of_prefix {l : Forest} {b : Body} {g0 v : TC} {n : ℕ}
    {K : List (TC × TC)} (hb : (nfV b).ch = some (g0,n,v))
    (h0 : stemC g0 n ≠ .zero) (hp : forestPrefix l = some K)
    (hle : ∀ e ∈ K, tev (stemC g0 n) ≤ tev e.1) :
    ∃ L A, mst (Term.mark l b) = some (L,stemC g0 n,A) := by
  unfold forestPrefix at hp
  split_ifs at hp with hn
  · cases l with
    | nil => exact ⟨[],power v,mst_first hb h0⟩
    | _ => simp [isNil] at hn
  · simp only [Option.map_eq_some_iff] at hp
    obtain ⟨⟨L,δ,β⟩,hs,rfl⟩ := hp
    exact mst_mark_of_le hb h0 hs (hle (δ,β) (by simp))

/-- Any change to the final count and any decrease of its positive stem preserves admission. -/
theorem mst_lower_body {l : Forest} {b b' : Body} {g0 g1 v w γ α : TC} {n m : ℕ}
    {K0 : List (TC × TC)}
    (hb : (nfV b).ch = some (g0,n,v)) (hb' : (nfV b').ch = some (g1,m,w))
    (h0 : stemC g1 m ≠ .zero) (hle : tev (stemC g1 m) ≤ tev (stemC g0 n))
    (hm : mst (Term.mark l b) = some (K0,γ,α)) :
    ∃ L A, mst (Term.mark l b') = some (L,stemC g1 m,A) := by
  obtain ⟨K,hp,le⟩ := mst_mark_prefix hb hm
  exact mst_mark_of_prefix hb' h0 hp (fun e he => hle.trans (le e he))

theorem mst_change_count {l : Forest} {b b' : Body} {g0 v w γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)}
    (hb : (nfV b).ch = some (g0,n,v)) (hb' : (nfV b').ch = some (g0,n,w))
    (hm : mst (Term.mark l b) = some (K0,γ,α)) :
    ∃ L A, mst (Term.mark l b') = some (L,stemC g0 n,A) := by
  have h0 : stemC g0 n ≠ .zero := by
    rw [← mst_mark_stem hb hm]
    exact (mst_spec _ hm).2.2.2.1
  exact mst_lower_body hb hb' h0 le_rfl hm

/-- Every positive finite repetition of an admitted last marker retains a mixed state. -/
theorem mst_repeat {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hb : (nfV b).ch = some (g0,n,v))
    (hm : mst (Term.mark l b) = some (K0,γ,α)) :
    ∀ N, 0 < N → ∃ L A,
      mst (Term.rep (fun j => Term.mark j b) N l) = some (L,stemC g0 n,A) := by
  have h0 : stemC g0 n ≠ .zero := by
    rw [← mst_mark_stem hb hm]
    exact (mst_spec _ hm).2.2.2.1
  intro N hN
  induction N with
  | zero => exact (Nat.not_lt_zero _ hN).elim
  | succ N ih =>
    rw [Term.rep_succ]
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · refine ⟨K0,α,?_⟩
      rw [Term.rep_zero,hm,mst_mark_stem hb hm]
    · obtain ⟨L,A,hA⟩ := ih pos
      exact mst_mark_of_le hb h0 hA le_rfl

end LogicUnity.CrossRepo.DeepTermMixedStem

namespace LogicUnity.CrossRepo.DeepTermMixedStemCompare

open Ordinal Order
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root TermCall lim_call move_call)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC)
open LogicUnity.CrossRepo.DeepTermCompare7 (nfV nfV_spec InV copy_nil_ch)
open LogicUnity.CrossRepo.DeepTermMixedStem
open LogicUnity.CrossRepo.TransfiniteVeblenCode (plus power)
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-- Every leaf-limit expansion of the final marker stays inside, over an arbitrary mixed prefix. -/
theorem markLeaf_inM {i : Items} {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hi : InM i = true)
    (hb : (nfV b).ch = some (g0,n,v))
    (hm : mst (Term.mark l (.node b .nil)) = some (K0,γ,α)) (m : ℕ) :
    InM (Term.unit i (Term.rep (fun j => Term.mark j b) (2^m) l)) = true := by
  have hn : (nfV (Term.node b (.nil : Items))).ch =
      some (g0,n,plus v (power .zero)) := by simp [nfV,hb]
  obtain ⟨L,A,hA⟩ := mst_change_count hn hb hm
  obtain ⟨L',A',hA'⟩ := mst_repeat hb hA (2^m) (Nat.two_pow_pos m)
  exact mixed_unit_inM hi hA'

/-- The preceding closure concerns the actual literal-pattern calls, at every index. -/
theorem markLeaf_call_inM {i : Items} {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hi : InM i = true)
    (hb : (nfV b).ch = some (g0,n,v))
    (hm : mst (Term.mark l (.node b .nil)) = some (K0,γ,α)) (m : ℕ) :
    TermCall (root (.unit i (.mark l (.node b .nil))))
      (root (.unit i (Term.rep (fun j => Term.mark j b) (2^(m+1)) l))) ∧
    InM (root (.unit i (Term.rep (fun j => Term.mark j b) (2^(m+1)) l))) = true :=
  ⟨lim_call (.node (.node (.unit (.markLeaf l b)))) m,
    root_inM (markLeaf_inM hi hb hm (m+1))⟩

/-- A bare final copy head may move over an InV owner when the inner stem stays positive. -/
theorem copy_move_inM {i : Items} {l : Forest} {b : Body} {g0 γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0,n,.zero)) (h0 : stemC g0 n ≠ .zero)
    (hm : mst (Term.mark l (.copy b .nil)) = some (K0,γ,α)) :
    InM (Term.unit i (.mark l (.node b i))) = true := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hi
  have ha' : (nfV (z := LogicUnity.Lanes.AstraA3.Zone.body.under) i).val = some a := ha
  have hn : (nfV (Term.node b i)).ch = some (g0,n,plus .zero (power a)) := by
    simp [nfV,hb,ha']
  have gg := ((nfV_spec b).2.1 _ _ _ hb).1
  have le : tev (stemC g0 n) ≤ tev (stemC g0 (n+1)) := by
    rw [(stemC_spec gg n).2,(stemC_spec gg (n+1)).2,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (lt_add_one _).le
  obtain ⟨L,A,hA⟩ := mst_lower_body (copy_nil_ch hb) hn h0 le hm
  have hi' : InM i = true := inS_inM (DeepTermSuccessorStemCompare.inW_inS
    (DeepTermCompare7.inV_inW i hi))
  exact mixed_unit_inM hi' hA

end LogicUnity.CrossRepo.DeepTermMixedStemCompare
