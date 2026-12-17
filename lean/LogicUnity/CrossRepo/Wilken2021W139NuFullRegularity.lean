import LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity

namespace LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability (rowAt_append)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
noncomputable section

theorem choose_nu_data {w : ℕ} {a b y : O} (H : choose w a b=some (.nu y)) :
    a < b ∧ IsEps b ∧ b ∉ range upsilon ∧ y=segmentMu b := by
  by_cases root : a < b ∧ b∈range upsilon
  · simp [choose,root] at H
  unfold choose at H
  rw [if_neg root] at H
  have data (eps : a < b ∧ IsEps b) (X : some (Next.nu (segmentMu b))=some (Next.nu y)) :
      a < b ∧ IsEps b ∧ b ∉ range upsilon ∧ y=segmentMu b :=
    ⟨eps.1,eps.2,fun r=>root ⟨eps.1,r⟩,(Next.nu.inj (Option.some.inj X)).symm⟩
  by_cases one : w=1
  · rw [if_pos one] at H
    by_cases z : a=b
    · simp [z] at H
    · rw [if_neg z] at H
      by_cases E : a < b ∧ IsEps b
      · rw [if_pos E] at H; exact data E H
      · simp [E] at H
  · rw [if_neg one] at H
    by_cases b1 : b=1
    · simp [b1] at H
    · rw [if_neg b1] at H
      by_cases E : a < b ∧ IsEps b
      · rw [if_pos E] at H
        by_cases st : b=segmentMu a ∧ b < segmentLambda a
        · rw [if_pos st] at H; cases H
        · rw [if_neg st] at H; exact data E H
      · rw [if_neg E] at H
        split at H <;> cases H

theorem interior_mu_pos {a : O} (R : a ∉ range upsilon) : 0 < segmentMu a := by
  have N : ¬∃ i, a=upsilon (i+1) := fun ⟨i,e⟩ => R ⟨i+1,e.symm⟩
  rw [segmentMu,dif_neg N]
  unfold muBase muOp
  exact opow_pos _ omega0_pos

theorem nu_wide_old_prefix (p : Grid) (pre : List O) (u : O)
    (G : Good (p++[pre++[u]])) {x : O} (M : x∈pre) :
    tEnd x ≤ (maxBase (p++[pre++[u]]) (p.length+1)).value := by
  let g := p++[pre++[u]]
  let i := p.length+1
  let j := pre.length
  have P : 0 < j := List.length_pos_iff.2 (List.ne_nil_of_mem M)
  have W : rowAt g i=pre++[u] := by simp [g,i,rowAt]
  have L : 1 < (rowAt g i).length := by rw [W]; simp; omega
  have E : (maxBase g i).value=endpoint g i j := by
    change (baseAt g i (rowAt g i).length).value=_
    rw [base_previous_column _ _ _ L,W]
    simp [j]
  have R : pre.Pairwise (fun a b => tEnd a<tEnd b) := by
    simpa [List.dropLast_append_cons] using (G.nu (pre++[u]) (by simp)).1
  let lt : List O := pre.map tEnd
  have RL : lt.Pairwise (· ≤ ·) := List.pairwise_map.2 (R.imp (fun h => LT.lt.le h))
  have mem : tEnd x ∈ lt := List.mem_map_of_mem M
  have B := RL.rel_getLast mem
  have ltne : lt≠[] := List.ne_nil_of_mem mem
  have e : nth g i j=pre[j-1]'(by change j-1 < j; omega) := by
    unfold nth entryAt
    have lookup : g[i-1]?=some (pre++[u]) := by simp [g,i]
    rw [lookup]
    change ((pre++[u])[j-1]?).getD 0=_
    rw [List.getElem?_append_left (by change j-1 < j; omega),List.getElem?_eq_getElem (by change j-1 < j; omega)]
    rfl
  have LL : lt.getLast ltne=(maxBase g i).value := by
    rw [E,endpoint,e,List.getLast_eq_getElem]
    unfold lt
    simp [j]
  exact LL ▸ B

theorem nu_regular_shape (p : Grid) (pre : List O) (u y : O)
    (G : Good (p++[pre++[u]])) (E : IsEps (tEnd u))
    (U : (maxBase (p++[pre++[u]]) (p.length+1)).value < tEnd u)
    (Y : y ≤ segmentMu (tEnd u)) :
    NuRegularRows (p++[pre++[u,y]]) := by
  intro r hr
  rcases List.mem_append.1 hr with m | m
  · exact G.nu _ (List.mem_append_left _ m)
  · rw [List.mem_singleton.1 m]
    obtain ⟨P,N⟩ := G.nu (pre++[u]) (by simp)
    constructor
    · rw [show (pre++[u,y]).dropLast=pre++[u] by simp]
      apply List.pairwise_append.2
      refine ⟨by simpa [List.dropLast_append_cons] using P,by simp,?_⟩
      intro a ha b hb
      rw [List.mem_singleton.1 hb]
      exact (nu_wide_old_prefix p pre u G ha).trans_lt U
    · rw [show pre++[u,y]=(pre++[u])++[y] by simp]
      refine List.isChain_append.2 ⟨N,by simp,?_⟩
      intro a ha b hb
      have A : u=a := by simpa [List.getLast?_append] using ha
      have B : y=b := by simpa using hb
      simpa [← A,← B,NuEdge,E] using Y

theorem nu_md_shape (c c' : IndexChain) (p : Grid) (pre : List O) (u y : O)
    (R : c.rows=p++[pre++[u]]) (S : c'.rows=p++[pre++[u,y]])
    (M : MuDefinedOnRows c.rows) (no : ¬ IsLimitUpsilonRoot (tEnd u)) :
    MuDefinedOnRows c'.rows := by
  intro i j P I J H
  have l : i ≤ p.length+1 := by simpa [S] using I
  by_cases U : i ≤ p.length
  · have B : rowAt c'.rows i=rowAt c.rows i := by rw [R,S,rowAt_append _ P U,rowAt_append _ P U]
    have E : endpoint c'.rows i j=endpoint c.rows i j := by rw [R,S]; exact early_endpoint p _ _ P U j
    rw [E]
    exact M i j P (by simp [R]; omega) J (B ▸ H)
  · have v : i=p.length+1 := by omega
    have old : rowAt c.rows (p.length+1)=pre++[u] := by simp [R,rowAt]
    have new : rowAt c'.rows (p.length+1)=pre++[u,y] := by simp [S,rowAt]
    have JH : j ≤ pre.length+1 := by rw [v,new] at H; simp at H; omega
    rcases JH.eq_or_lt with eq | lt
    · rw [v,eq,endpoint,nth,entryAt,S]
      simpa using no
    · have E : endpoint c'.rows i j=endpoint c.rows i j := by
        rw [v,endpoint,endpoint,nth,entryAt,nth,entryAt,R,S]
        simp only [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,
          List.getElem?_cons_zero,Option.bind_some]
        rw [show pre++[u,y]=(pre++[u])++[y] by simp,List.getElem?_append_left (by simp; omega)]
      rw [E]
      exact M i j P (by simp [R]; omega) J (by rw [v,old]; simp; omega)

theorem guarded_nu_extension (c c' : IndexChain) (G : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) {y : O} (step : indexOf c=some (.nu y))
    (shape : c'.rows=append c.rows (.nu y)) :
    GuardedRegular c' := by
  obtain ⟨K,md,ct⟩ := G
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have R₀ : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have O : r∈c.rows := List.getLast_mem c.nonempty
  have ne := c.nonemptyRow r O
  let pre := r.dropLast
  let u := r.getLast ne
  have R : c.rows=p++[pre++[u]] := R₀.trans (congrArg (fun s => p++[s]) (List.dropLast_append_getLast ne).symm)
  have S : c'.rows=p++[pre++[u,y]] := by
    rw [shape,R,append_nu_form]
    simp
  have W : rowAt c.rows (p.length+1)=pre++[u] := by simp [R,rowAt]
  have I : c.rows.length=p.length+1 := by simp [R]
  have last : lastEnd c.rows (p.length+1)=tEnd u := by
    rw [lastEnd,W,List.getLastD_eq_getLast?,List.getLast?_append]
    rfl
  obtain ⟨lt,E,nroot,Y⟩ := choose_nu_data step
  rw [I,last] at lt E nroot Y
  have yn : y ≠ 0 := by rw [Y]; exact (interior_mu_pos nroot).ne'
  have G₀ : Good (p++[pre++[u]]) := R ▸ good_regular c K nz
  have N' : NuRegularRows c'.rows := by
    rw [S]
    exact nu_regular_shape p pre u y G₀ E (R ▸ lt) Y.le
  have entry (eq : (pre++[u]).length=1) :
      (unit c.rows (p.length+1)).value < endpoint c.rows (p.length+1) 1 := by
    have eq' : pre=[] := by simpa using eq
    have C : maxBase c.rows (p.length+1)=unit c.rows (p.length+1) := by
      change baseAt _ _ (rowAt c.rows (p.length+1)).length=_
      rw [W,eq]; rfl
    rw [C] at lt
    rw [endpoint,nth_head,W,eq']
    exact lt
  have ini : firstVal c.rows≠upsilon (initialSegment c.rows).1 := by
    intro h
    rw [positive_initial_root_stop c K nz h] at step
    cases step
  refine ⟨nu_regular_extension c c' p (pre++[u]) y R (by simpa using S) K N' nz yn ini entry,
    nu_md_shape c c' p pre u y R S md (fun ⟨i,_,e⟩ => nroot ⟨i,e.symm⟩),?_⟩
  have uc : u < ω₁ := ct (pre++[u]) (by rw [R]; simp) u (by simp)
  have yc : y < ω₁ := Y.trans_lt ((interior_mu_lambda_lt E nroot).1.trans
    (infOp_lt_omega1 (.inr E) ((tEnd_le (G₀.pos (pre++[u]) (by simp) u (by simp))).trans_lt uc)))
  intro row h a A
  rw [S] at h
  rcases List.mem_append.1 h with m | m
  · exact ct row (by rw [R]; exact List.mem_append_left _ m) a A
  · have E : row=(pre++[u])++[y] := by simpa using List.mem_singleton.1 m
    rw [E] at A
    rcases List.mem_append.1 A with b | b
    · exact ct _ (by simp [R]) a b
    · exact (List.mem_singleton.1 b).symm ▸ yc
end
end LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
#print axioms choose_nu_data
#print axioms nu_md_shape
#print axioms guarded_nu_extension
