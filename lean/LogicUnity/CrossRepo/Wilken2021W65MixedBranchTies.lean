import LogicUnity.CrossRepo.Wilken2021W64UnitPrefixStability
import LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

namespace LogicUnity.CrossRepo.Wilken2021W65MixedBranchTies
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W64UnitPrefixStability

noncomputable section

private theorem row_middle (p : Grid) (s : List O) (t : Grid) :
    rowAt (p++s::t) (p.length+1)=s := by
  simp [rowAt]

private theorem row_endpoint (p : Grid) (s : List O) (t : Grid) (j : ℕ) :
    endpoint (p++s::t) (p.length+1) (j+1)=tEnd (s[j]?.getD 0) := by
  simp [endpoint,nth,entryAt]

private theorem next_head (p : Grid) (s : List O) (z : O) (zs : List O) (t : Grid) :
    nth (p++s::(z::zs)::t) (p.length+1+1) 1=z := by
  simp [nth,entryAt]

private theorem dropLast_right {A : Type*} (p q : List A) (h : q≠[]) :
    (p++q).dropLast=p++q.dropLast := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      cases p with
      | nil => rfl
      | cons c p =>
        simp only [List.cons_append,List.dropLast_cons_cons]
        exact congrArg (List.cons a) ih

private theorem getLast_DB {s : List O} (h : s≠[]) :
    s.getLastD 0=s.getLast h := by
  cases s with
  | nil => contradiction
  | cons => rfl

private theorem eps_common_end (s : List O) (hs : s≠[]) (y : O) (ys : List O)
    (h : (s++y::ys).IsChain NuEdge) : IsEps (tEnd (s.getLastD 0)) := by
  have q : s.dropLast ++ [s.getLast hs]=s := List.dropLast_append_getLast hs
  have e : (s.dropLast ++ s.getLast hs :: y :: ys).IsChain NuEdge := by
    change (s.dropLast ++ ([s.getLast hs] ++ y::ys)).IsChain NuEdge
    rwa [← List.append_assoc,q]
  have z := (List.isChain_append_cons_cons.1 e).2.1.1
  rw [getLast_DB hs]
  exact z

private theorem multi_base_less (p : Grid) (s : List O) (tail : Grid)
    (h : 1< s.length) (P : s.Pairwise (fun u v => tEnd u< tEnd v)) :
    (maxBase (p++s::tail) (p.length+1)).value < lastEnd (p++s::tail) (p.length+1) := by
  have sp : s≠[] := fun e => by simp [e] at h
  have dl : s.dropLast.length=s.length-1 := List.length_dropLast
  have jp : s.length-2 < s.dropLast.length := by omega
  have js : s.length-2< s.length := by omega
  have jl : s.length-1< s.length := by omega
  have he : s[s.length-2] ∈ s.dropLast := by
    have e : s.dropLast[s.length-2] = s[s.length-2] := by simp
    exact e ▸ List.getElem_mem jp
  have cmp := P.rel_dropLast_getLast he
  rw [maxBase]
  change (baseAt (p++s::tail) (p.length+1) (rowAt (p++s::tail) (p.length+1)).length).value < _
  rw [row_middle,base_previous_column _ _ _ h,lastEnd,row_middle]
  change endpoint (p++s::tail) (p.length+1) (s.length-1) < tEnd (s.getLastD 0)
  have ee : s.length-1=(s.length-2)+1 := by omega
  rw [ee,row_endpoint,List.getElem?_eq_getElem js,Option.getD_some]
  rw [getLast_DB sp]
  exact cmp

/-- Mixed divergence: one continuation extends the shared row by ν,
the other starts its next κ row. The first κ index cannot equal the
implicit κ-key (last associated endpoint) of the ν continuation. -/
theorem mixed_branch_keys_ne (p : Grid) {s : List O} (hs : s≠[]) (y z : O)
    (ys zs : List O) (u t : Grid)
    (nu : NuRegularRows (p++(s++y::ys)::u))
    (kLong : KappaRegularRows (p++(s++y::ys)::u))
    (kShort : KappaRegularRows (p++s::(z::zs)::t)) :
    z≠tEnd (s.getLastD 0) := by
  let i := p.length+1
  have m : s++y::ys ∈ p++(s++y::ys)::u := by simp
  obtain ⟨pair,c⟩ := nu _ m
  have ep := eps_common_end s hs y ys c
  have stop : lastEnd (p++s::(z::zs)::t) i=tEnd (s.getLastD 0) := by
    rw [lastEnd,row_middle]
  have eqZ : nth (p++s::(z::zs)::t) (i+1) 1=z := next_head p s z zs t
  have ik : i < (p++s::(z::zs)::t).length := by simp [i]
  have le : 1≤ i := by simp [i]
  have ⟨_,exception⟩ := kShort.2 i le ik
  rw [stop,eqZ] at exception
  apply exception _ ep
  rcases s with _ | ⟨a,as⟩
  · contradiction
  · cases as with
    | nil =>
      have w : 1 < (rowAt (p++([a]++y::ys)::u) i).length := by rw [row_middle]; simp
      have b := kLong.1 i le (by simp [i]) w
      have U := unit_head_stable p (a := [a]) (b := [a]++y::ys) rfl ((z::zs)::t) u
      rw [endpoint] at b
      have V : endpoint (p++([a]++y::ys)::u) i 1=tEnd a := row_endpoint _ _ _ 0
      change (unit (p++([a]++y::ys)::u) i).value < endpoint (p++([a]++y::ys)::u) i 1 at b
      rw [V] at b
      change (baseAt (p++[a]::(z::zs)::t) i (rowAt (p++[a]::(z::zs)::t) i).length).value < tEnd a
      rw [row_middle]
      change (unit (p++[a]::(z::zs)::t) i).value < tEnd a
      rw [U]
      exact b
    | cons b bs =>
      have Q : (a::b::bs).Pairwise (fun u v => tEnd u< tEnd v) := by
        rw [dropLast_right _ _ (by simp)] at pair
        exact (List.pairwise_append.1 pair).1
      have ee := multi_base_less p (a::b::bs) ((z::zs)::t) (by simp) Q
      rwa [stop] at ee

theorem mixed_branch_strict_total (p : Grid) {s : List O} (hs : s≠[]) (y z : O)
    (ys zs : List O) (u t : Grid)
    (nu : NuRegularRows (p++(s++y::ys)::u))
    (kLong : KappaRegularRows (p++(s++y::ys)::u))
    (kShort : KappaRegularRows (p++s::(z::zs)::t)) :
    z< tEnd (s.getLastD 0) ∨ tEnd (s.getLastD 0)< z :=
  lt_or_gt_of_ne (mixed_branch_keys_ne p hs y z ys zs u t nu kLong kShort)

end
end LogicUnity.CrossRepo.Wilken2021W65MixedBranchTies

open LogicUnity.CrossRepo.Wilken2021W65MixedBranchTies
#print axioms mixed_branch_keys_ne
#print axioms mixed_branch_strict_total
