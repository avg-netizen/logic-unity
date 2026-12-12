import LogicUnity.Lanes.AstraA6.ShiftedSuccessorBoundary
import LogicUnity.Lanes.AstraA6.BlockAmplification

/-! Uniform normal forms for the positive fundamental children of each
literal BO first limit. Only the owner chain is climbed; neither the
rank nor its existence is asserted. -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def repeatedOwnerRow (a j : ℕ) : Row × ℕ := ([a,a+1,a+2,a+3,j,j+1],3)

def ownerRepeats (a : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => ownerRepeats a k ++ [repeatedOwnerRow a (a+4+k)]

private theorem ownerRepeats_unsuitable (a k : ℕ) {r : Row × ℕ}
    (hr : r ∈ ownerRepeats a k) : suitable r.1 = false := by
  induction k with
  | zero => simp [ownerRepeats] at hr
  | succ k ih =>
    rcases List.mem_append.mp hr with hr | hr
    · exact ih hr
    · obtain rfl := List.mem_singleton.mp hr
      simp [repeatedOwnerRow,suitable]

private theorem ownerRepeats_initial (a k : ℕ) (hk : 0 < k) :
    ∃ D, ownerRepeats a k = [repeatedOwnerRow a (a+4)] ++ D := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨[], by simp [ownerRepeats]⟩
    | succ k =>
      obtain ⟨D,hD⟩ := ih (by omega)
      exact ⟨D ++ [repeatedOwnerRow a (a+4+(k+1))], by rw [ownerRepeats, hD, List.append_assoc]⟩

private theorem stable_append_ownerRepeats {Q : Pat} (hs : Stable Q) (a k : ℕ) :
    Stable (Q ++ ownerRepeats a k) := by
  intro tail r hr hsu
  rcases List.mem_append.mp hr with hq | ht
  · simpa only [List.append_assoc] using hs (ownerRepeats a k ++ tail) r hq hsu
  · rw [ownerRepeats_unsuitable a k ht] at hsu
    contradiction

private theorem stable_before_owner_tail {P : Pat} {a : ℕ}
    (hp : Anchored (P ++ tailPair a)) : Stable P := by
  intro tail r hr hsu
  obtain ⟨u,v,w,j,rfl,hvw,hw,hlen,hget⟩ := hp r (List.mem_append_left _ hr) hsu
  have hwp : w ≤ P.length := by
    by_contra! bad
    have ew : w=P.length+1 := by
      simp [List.length_append,tailPair] at hlen
      omega
    rw [List.getD_append_right P (tailPair a) ([],0) (w-1) (by omega),
      show w-1-P.length=0 by omega] at hget
    have badSteps := congrArg (fun z : Row × ℕ => z.2) hget
    simp [tailPair] at badSteps
  apply triv_T (P ++ tail) hvw
  rw [List.getD_append P tail ([],0) (w-1) (by omega)]
  rw [List.getD_append P (tailPair a) ([],0) (w-1) (by omega)] at hget
  exact hget

/-- Fundamental children repeat the last owner row, with only its two
terminal addresses advanced. -/
theorem E_owner_repeats {P : Pat} (a m : ℕ) (hlen : P.length = a+3) :
    E (P ++ tailPair a) m = some (P ++ ownerRepeats a (2^m)) := by
  let B : Pat := [repeatedOwnerRow a (a+4)]
  have pos : 0 < B.length := by simp [B]
  have bd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ (a+4)+B.length := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp [B,repeatedOwnerRow] at hx ⊢
    omega
  have hshape : ∀ k, (suffixLayout (a+4) B pos bd).blocks (a+4) k = ownerRepeats a k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Layout.blocks, ih, ownerRepeats]
      simp (disch := omega) [suffixLayout,B,mapRow,sh,repeatedOwnerRow,Nat.add_assoc]
      omega
  have e := E_suffix (U:=P) (B:=B) (h:=a+4) (by omega) (by omega) pos bd (a+5) m
  rw [hshape] at e
  simpa [B,repeatedOwnerRow,nodeRow,tailPair,List.append_assoc] using e

/-- Every positive fundamental child of the first limit climbs exactly
the known owner chain without rewriting its prefix. -/
theorem first_limit_child_normal_form (n m : ℕ) :
    let a := (n+1)*(n+1+4)
    let k := 2^(m+1)-1
    let j := a+4+k
    ∃ P : Pat, (L (n+1)).dropLast <+: P ∧ P.length+1 = j ∧
      E (L (n+1)) (m+1) = some (P ++ [repeatedOwnerRow a j]) ∧
      moves (n+1) (P ++ [repeatedOwnerRow a j]) =
        some (P ++ [([0,1,2,a+3,j,j+1],3)]) ∧
      Raw.case (P ++ [([0,1,2,a+3,j,j+1],3)]) = .limit := by
  dsimp only
  let a := (n+1)*(n+1+4)
  let k := 2^(m+1)-1
  obtain ⟨xs,hL⟩ := L_base_tail n
  rw [lastTwo_eq_tailPair] at hL
  let Q := base ++ xs
  have decomp : L (n+1) = Q ++ tailPair a := by simpa [Q,a,List.append_assoc] using hL
  have lenQ : Q.length = a+3 := by
    have H := L_length n
    rw [decomp, List.length_append] at H
    simp [tailPair,a] at H ⊢
    omega
  have pos : 0 < k := by
    have tw : 2^(m+1) = 2^m*2 := by rw [pow_succ]
    have tp : (0 : ℕ) < 2^m := by positivity
    dsimp [k]
    omega
  have power : (2:ℕ)^(m+1)=k+1 := by
    have hp : (0:ℕ)<2^(m+1) := by positivity
    dsimp [k]
    omega
  let P := Q ++ ownerRepeats a k
  obtain ⟨T,hT⟩ := ownerRepeats_initial a k pos
  have init : (L (n+1)).dropLast = Q ++ [repeatedOwnerRow a (a+4)] := by
    rw [decomp]
    simp [tailPair,repeatedOwnerRow]
  have P_eq : P = (L (n+1)).dropLast ++ T := by
    rw [init]
    simp [P,hT,List.append_assoc]
  have lenRep : ∀ b, (ownerRepeats a b).length = b := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih => simp [ownerRepeats,ih]
  have anch : Anchored (Q ++ tailPair a) := decomp ▸ L_anchored n
  have stableP : Stable P := stable_append_ownerRepeats (stable_before_owner_tail anch) a k
  have chain : TerminalOwnerChain P a (n+1) :=
    P_eq ▸ (L_prefix_owner_chain n).append T
  refine ⟨P, ⟨T,P_eq.symm⟩, ?_, ?_, ?_, ?_⟩
  · change P.length+1 = a+4+k
    simp [P,lenRep,lenQ]
    omega
  · have he := E_owner_repeats a (m+1) lenQ
    rw [power,ownerRepeats] at he
    rw [decomp]
    simpa only [P,List.append_assoc] using he
  · exact chain.normalize stableP
  · change Raw.case (P ++ [([0,1,2,a+3,a+4+k,a+4+k+1],3)]) = .limit
    let rest : Pat := ([0,1,2,3],1) :: (xs ++ ownerRepeats a k)
    have eq : P = [([0,1,2],1)] ++ rest := by simp [P,Q,base,rest]
    rw [eq]
    exact shifted_successor_output_case (c:=a+1) (j:=a+4+k) (xs:=rest) (by simp [rest])

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.first_limit_child_normal_form
