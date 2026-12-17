import LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation

namespace LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O floorBase floorBase_le floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (kappaPrincipal kappa_fixes_upsilon localKappaPrincipal kappaCut kappa_closed_upper)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation (root_prefix_separation)
noncomputable section

def paperGlobalPrincipal (b : O) : O :=
  if b ∈ range upsilon then b
  else let s := upsilonSeg b
       if s.2=0 then kappaPrincipal b else localKappaPrincipal s.1 s.2 [] b

def blockOf (x : O) (b : x < ω₁) : Block where
  limit := (upsilonSeg x).1
  width := (upsilonSeg x).2
  valid := (upsilonSeg_spec x).1
  small := by
    change floorBase x < ω₁
    by_cases z : x=0
    · subst x
      have I := infOp_lt_omega1 (.inl (rfl : (1:O)=1)) (stdΩ_one ▸ stdLadder.one_lt 0)
      have seg := upsilonSeg_eq_zero_iff.2
        ((zero_lt_one.trans (lt_infOp (.inl rfl))).trans_eq upsilon_one.symm)
      simpa [floorBase,seg,upsilon_zero] using (lt_infOp (.inl rfl)).trans I
    · exact (floorBase_le (pos_iff_ne_zero.2 z)).trans_lt b

private theorem root_floor {x : O} (z : x≠0) (h : x ∈ range upsilon) (b : x < ω₁) :
    (blockOf x b).floor=x := by
  obtain ⟨i,rfl⟩ := h
  let p := upsilonSeg (upsilon i)
  have hle := upsilon_strictMono.le_iff_le.1 (upsilonSeg_spec (upsilon i)).2.1
  have hlt := upsilon_strictMono.lt_iff_lt.1 (upsilonSeg_spec (upsilon i)).2.2
  have eq : p.1+(p.2:O)=i := le_antisymm hle (Order.lt_add_one_iff.1 hlt)
  have nz : i≠0 := fun h => z (by simp [h,upsilon_zero])
  change max (upsilon (p.1+(p.2:O))) 1=upsilon i
  rw [eq,max_eq_left (one_lt_of_eps (upsilon_eps i nz)).le]

def rootState (x : O) (b : x < ω₁) : State (blockOf x b) :=
  ⟨.unit,x,trivial,(floorBase_cover x).le,floorBase_cover x⟩

/-- A genuine transfinite recursive evaluator, not an independent oracle
for each block. Only its strictly earlier depth values can be queried. -/
def countableGlobal (x : O) (b : x < ω₁) : Pair :=
  if h : x=0 then (0,0)
  else
    let s := rootState x b
    let before : (y : O) → y < (blockOf x b).floor → O := fun y hy =>
      have hlt : y < x := hy.trans_le (floorBase_le (pos_iff_ne_zero.2 h))
      (countableGlobal y (hlt.trans b)).2
    kappaDepth before s
termination_by x
decreasing_by exact hlt

theorem global_unfold {x : O} {b : x < ω₁} (nz : x≠0) :
    countableGlobal x b =
      kappaDepth (fun y hy => (countableGlobal y ((hy.trans_le (floorBase_le (pos_iff_ne_zero.2 nz))).trans b)).2)
        (rootState x b) := by
  rw [countableGlobal.eq_def,dif_neg nz]

private theorem root_mnf {a : O} (e : IsEps a) : mnfFactors a=[a] := by
  apply mnf_unique (mnf_normal a)
  · exact ⟨by simp,by simp [epsMult₁₉ e,epsP₁₉ e]⟩
  · simp [mnf_prod (epsP₁₉ e)]

private theorem principalκ_root_exact (C : Block) (s : State C)
    (hs : s.stack=.unit) (e : s.x=C.floor) (p : IsEps s.x) :
    principalκ s=s.x := by
  have aa : s.x=upsilon (C.limit+(C.width:O)) := by
    have low := one_lt_of_eps p
    have ub : 1 < upsilon (C.limit+(C.width:O)) := by
      rw [e,Block.floor] at low
      exact (lt_max_iff.1 low).resolve_right (lt_irrefl _)
    rw [e,Block.floor,max_eq_left ub.le]
  cases m : C.width with
  | zero =>
    have rx : s.x ∈ range upsilon := ⟨C.limit+(C.width:O),aa.symm⟩
    simp [principalκ,hs,Stack.fullRefs,Stack.refs,m,segPrefix,kappaPrincipal,rx]
  | succ n =>
    have seg : upsilonSeg s.x=(C.limit,n+1) := by
      apply upsilonSeg_unique C.valid
      · rw [aa,m]
      · rw [aa,m]; exact upsilon_strictMono (lt_add_one _)
    have cand : 1+upsilon (C.limit+(C.width:O))=s.x := by
      rw [← aa]
      have h : (1:O) < ω^s.x := p.symm ▸ one_lt_of_eps p
      exact p ▸ add_omega0_opow h
    have cap : kappaCut C.limit C.width [] s.x=segPrefix C.limit n := by
      unfold kappaCut
      simp only [ne_eq,not_true_eq_false,and_false,if_false]
      rw [cand,if_neg (lt_irrefl _),seg]
      simp [aa,m]
    have eq : s.x=upsilon (C.limit+(n:O)+1) := by simpa [m,Nat.cast_succ,add_assoc] using aa
    have v := kappa_closed_upper C.valid n
    rw [kappa_fixes_upsilon,← eq] at v
    rw [m] at cap
    simpa [principalκ,hs,Stack.fullRefs,Stack.refs,m,segPrefix,localKappaPrincipal,cap,root_mnf p] using v

private theorem first_principal {C : Block} (below : (t : O) → t < C.floor → O)
    (s : State C) (p : IsAddPrincipal s.x) : (kappaDepth below s).1=principalκ s := by
  by_cases simple : s.x=1 ∨ s.x=s.stack.base
  · rw [kappaDepth_simple below s p simple]
  by_cases l : s.x < s.stack.base
  · have one : (1:O)<s.x := (one_le_iff_pos.2 (pos_iff_ne_zero.2 p.2)).lt_of_ne
      (fun e => simple (.inl e.symm))
    by_cases k : C.floor ≤ s.x
    · rw [kappaDepth_lower below s p one l k]
    · rw [kappaDepth_external below s p one l (lt_of_not_ge k)]
  · have G : s.stack.base < s.x := (le_of_not_gt l).lt_of_ne (fun e => simple (.inr e.symm))
    by_cases ep : IsEps s.x
    · rw [kappaDepth_epsilon below s ep G]
    · rw [kappaDepth_log below s p G ep]

theorem global_root {x : O} (b : x < ω₁) (h : x ∈ range upsilon) : countableGlobal x b=(x,0) := by
  by_cases z : x=0
  · rw [countableGlobal.eq_def,dif_pos z,z]
  have eq := root_floor z h b
  have p : IsEps x := by
    obtain ⟨i,rfl⟩ := h
    exact upsilon_eps i (fun j => z (by simp [j,upsilon_zero]))
  rw [global_unfold z,kappaDepth_simple _ _ (epsP₁₉ p) (.inr eq.symm)]
  rw [principalκ_root_exact _ (rootState x b) rfl eq.symm p]
  rfl

theorem global_principal {x : O} (b : x < ω₁) (p : IsAddPrincipal x) :
    (countableGlobal x b).1=paperGlobalPrincipal x := by
  by_cases h : x ∈ range upsilon
  · rw [global_root b h,paperGlobalPrincipal,if_pos h]
  have pp : IsAddPrincipal (rootState x b).x := p
  rw [global_unfold p.2,first_principal _ _ pp,paperGlobalPrincipal,if_neg h]
  change (if segPrefix (upsilonSeg x).1 (upsilonSeg x).2 ++ []=[] then kappaPrincipal x
    else localKappaPrincipal (upsilonSeg x).1 (upsilonSeg x).2 [] x) = _
  simp only [List.append_nil]
  have eq : (segPrefix (upsilonSeg x).1 (upsilonSeg x).2=[]) ↔ (upsilonSeg x).2=0 := by
    constructor
    · intro eq
      have z := congrArg List.length eq
      simpa only [segPrefix_length,List.length_nil] using z
    · intro z; rw [z,segPrefix]
  by_cases z : (upsilonSeg x).2=0
  · rw [if_pos (eq.2 z),if_pos z]
  · rw [if_neg (fun h => z (eq.1 h)),if_neg z]

theorem paperGlobalPrincipal_interior {x : O}
    (h : x ∉ range upsilon) :
    paperGlobalPrincipal x=localKappaPrincipal (upsilonSeg x).1 (upsilonSeg x).2 [] x := by
  rw [paperGlobalPrincipal,if_neg h]
  by_cases m : (upsilonSeg x).2=0
  · rw [if_pos m]
    have q : kappaCut (upsilonSeg x).1 (upsilonSeg x).2 [] x=[] := by
      unfold kappaCut
      simp [m,segPrefix]
    unfold localKappaPrincipal
    rw [q]
    simp [kappaPrincipal,h,m,segPrefix]
  · rw [if_neg m]

def countableLocal {C : Block} (s : State C) : Pair :=
  kappaDepth (fun y hy => (countableGlobal y (hy.trans C.small)).2) s

theorem countableGlobal_eq_local {x : O} (b : x < ω₁) (nz : x≠0) :
    countableGlobal x b=countableLocal (rootState x b) := global_unfold nz

theorem repaired_successor_band {l : O} (L : l=0 ∨ IsSuccLimit l) (n : ℕ) :
    let a := upsilon (l+(n:O)+1)
    let b := a*ω
    paperGlobalPrincipal b=b ∧ b < kappaPrincipal b := by
  let a := upsilon (l+(n:O)+1)
  let b := a*ω
  have ae : IsEps a := upsilon_succ_eps _
  have ap := epsP₁₉ ae
  have ab : a < b := (mul_one a).symm.trans_lt ((mul_lt_mul_iff_of_pos_left ap.2.bot_lt).2 one_lt_omega0)
  have ai := lt_infOp (.inr ae)
  have u : b < infOp a := (epsMult₁₉ (opow_infOp (.inr ae))).1 ai ((omega0_le_of_opow_self ae).trans_lt ai)
  have aEq : upsilon (l+((n+1:ℕ):O))=a := by simp [a,Nat.cast_succ,add_assoc]
  have h : upsilon (l+((n+1:ℕ):O)+1)=infOp a := by
    rw [upsilon_add_one,aEq,max_eq_left (one_lt_of_eps ae).le]
  have G : upsilonSeg b=(l,n+1) := upsilonSeg_unique L (aEq.symm ▸ ab.le) (u.trans_eq h.symm)
  have N : b ∉ range upsilon := by
    rintro ⟨j,e⟩
    have A := upsilon_strictMono.lt_iff_lt.1 (aEq.symm ▸ ab.trans_eq e.symm)
    have B := upsilon_strictMono.lt_iff_lt.1 (e.trans_lt (u.trans_eq h.symm))
    exact A.not_ge (Order.lt_add_one_iff.1 B)
  obtain ⟨U,_,V⟩ := root_prefix_separation L n
  refine ⟨?_,V⟩
  rw [paperGlobalPrincipal,if_neg N,G]
  simpa using U

end
end LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
#print axioms global_unfold
#print axioms global_root
#print axioms global_principal
#print axioms paperGlobalPrincipal_interior
#print axioms repaired_successor_band
#print axioms countableGlobal_eq_local
