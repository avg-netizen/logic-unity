import LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton

namespace LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton
noncomputable section

theorem depth_at_scope_base {r : List O} (S : Scope r) :
    (trackingPair r S.stack.base).2=0 := by
  by_cases z : r=[]
  · have u : S.stack=.unit := all_roots_unit S.legal (by simp [S.refs,z])
    have ct := S.stack.countable_base S.legal
    have e : trackingPair r S.stack.base=globalFix S.stack.base ct := by
      rw [trackingPair,if_pos z,dif_pos ct]
    rw [e]
    by_cases eq : S.stack.base=1
    · have c1 : ((1:ℕ):O)<ω₁ := (natCast_lt_omega0 1).trans omega0_lt_omega_one
      have M : globalFix S.stack.base ct=globalFix ((1:ℕ):O) c1 := by congr; simpa using eq
      rw [M]
      simpa using congrArg Prod.snd (global_nat 1 c1)
    · have R : S.stack.base∈range upsilon := by
        have b : S.stack.base=S.block.floor := by rw [u]; rfl
        rw [b] at eq ⊢
        unfold Block.floor at eq ⊢
        have H : 1 < upsilon (S.block.limit+(S.block.width:O)) :=
          lt_of_not_ge (fun le => eq (max_eq_right le))
        rw [max_eq_left H.le]
        exact ⟨_,rfl⟩
      rw [globalFix_root ct R]
  · let N : Nonempty (Scope r) := ⟨S⟩
    have E : Classical.choice N=S := scope_unique z _ _
    have p := S.stack.baseE S.legal
    have P : IsAddPrincipal S.stack.base := p.elim
      (fun h => h.symm ▸ ⟨isPrincipal_add_one,one_ne_zero⟩) epsP₁₉
    rw [trackingPair,if_neg z,dif_pos N,E,scopeFix,
      dif_pos ⟨stack_base_cap S.legal,lt_infOp p⟩,localCountableFix,localFix_unfold,repairedBody,body]
    simp [selectPlan,P.2,P]

theorem depth_at_closed_scope {r : List O} (S : Scope r) (U : S.stack=.unit) :
    (trackingPair r (infOp S.stack.base)).2=0 := by
  have ct := infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal)
  have R : infOp S.stack.base∈range upsilon := ⟨_,
    (upsilon_add_one (S.block.limit+(S.block.width:O))).trans (S.stack.shared_inf S.legal).symm⟩
  by_cases z : r=[]
  · rw [trackingPair,if_pos z,dif_pos ct,globalFix_root ct R]
  · let N : Nonempty (Scope r) := ⟨S⟩
    have E : Classical.choice N=S := scope_unique z _ _
    rw [trackingPair,if_neg z,dif_pos N,E,scopeFix,dif_neg (fun h => lt_irrefl _ h.2),if_pos ⟨rfl,U⟩]

theorem terminal_positive_singleton_depth (c : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    (w : (rowAt c.rows c.rows.length).length=1) (stop : nextRows c.rows=none) :
    fixedDepth c.rows=some 0 := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have L : c.rows.length=p.length+1 := by rw [E]; simp
  have R : rowAt c.rows c.rows.length=r := by rw [E]; simp [rowAt]
  have rn : r≠[] := c.nonemptyRow r (List.getLast_mem c.nonempty)
  obtain ⟨u,t,e⟩ := List.exists_cons_of_ne_nil rn
  have tail : t=[] := by rw [R,e] at w; simpa using w
  have Sh : c.rows=p++[[u]] := by rw [E,e,tail]
  let i := c.rows.length
  let a := (unit c.rows i).value
  let x := tEnd u
  let P := rs c.rows i 0
  have b : a ≤ x := by
    have G' : Good (p++[[u]]) := Sh ▸ good_regular c G.1 nz
    change (unit c.rows c.rows.length).value≤tEnd u
    rw [L,Sh]
    exact unit_le_initial_singleton p u G'
  have X : endpoint c.rows i 1=x := by simp [i,x,Sh,endpoint,nth,entryAt]
  have u0 : u≠0 := (good_regular c G.1 nz).pos [u] (by rw [Sh]; simp) u (by simp)
  have ct : x < ω₁ := (tEnd_le u0).trans_lt (G.2.2 [u] (by rw [Sh]; simp) u (by simp))
  obtain ⟨⟨l,L',A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i
    (List.length_pos_iff.2 c.nonempty) le_rfl).1
  obtain ⟨S,B,C⟩ := Scope.ofAnchor L' A (b.trans_lt ct)
  have ycap : x ≤ S.stack.cap := X.symm ▸ cap.trans_eq C.symm
  have lt : x ≤ infOp a := (ycap.trans (stack_cap_le_inf S.legal)).trans_eq (congrArg infOp B)
  have last : lastEnd c.rows i=x := by
    change tEnd ((rowAt c.rows c.rows.length).getLastD 0)=tEnd u
    rw [R,e,tail]
    rfl
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [show (rowAt c.rows i).length=1 from w]
    rfl
  have choose_stop : choose 1 a x=none := by
    unfold nextRows at stop
    dsimp only at stop
    change (choose (rowAt c.rows i).length (maxBase c.rows i).value (lastEnd c.rows i)).map _=none at stop
    rw [show (rowAt c.rows i).length=1 from w,mb,last] at stop
    simpa using stop
  have Z : (trackingPair P x).2=0 := by
    rcases (choose_none_iff ..).1 choose_stop with ⟨up,⟨j,e⟩⟩ | ⟨_,q⟩ | ⟨h,_⟩
    · have F := infinity_below_root (S.stack.baseE S.legal) (B.trans_lt (e.symm ▸ up))
      rw [e] at F
      have eq : x=infOp S.stack.base := le_antisymm (lt.trans_eq (congrArg infOp B.symm)) F
      have U : S.stack=.unit := by
        by_contra N
        exact ((ycap.trans_lt (S.stack.cap_lt S.legal N)).ne eq)
      change (trackingPair (rs c.rows i 0) x).2=0
      rw [eq]
      exact depth_at_closed_scope S U
    · change (trackingPair (rs c.rows i 0) x).2=0
      change S.stack.base=a at B
      rw [← q,← B]
      exact depth_at_scope_base S
    · exact (h rfl).elim
  unfold fixedDepth chainDepth
  dsimp only
  rw [w,if_pos le_rfl]
  change some ((trackingPair P (lastEnd c.rows i)).2)=some 0
  rw [last,Z]

theorem terminal_singleton_depth (c : IndexChain) (G : GuardedRegular c)
    (w : (rowAt c.rows c.rows.length).length=1) (stop : stopZero c.rows=none) :
    fixedDepth c.rows=some 0 := by
  by_cases z : c.rows=[[0]]
  · have zp : tEnd (0:O)=0 := by
      have no : ¬∃ a b, IsLastSplit a b (0:O) := by
        rintro ⟨a,b,H⟩
        have h : b≤a+b := le_add_self
        rw [← H.1] at h
        exact H.2.2.1 (le_antisymm h zero_le)
      simp [tEnd,lastSplit,no]
    have s0 : upsilonSeg (0:O)=(0,0) := upsilonSeg_eq_zero_iff.2
      (zero_lt_one.trans (by rw [upsilon_one]; exact lt_infOp (.inl rfl)))
    have e : rs ([[0]] : Grid) 1 0=[] := by
      apply Eq.trans (rs_core_first ([[0]] : Grid) (by change (upsilonSeg 0).1=0; rw [s0]) 0)
      rfl
    have ct : (0:O) < ω₁ := (natCast_lt_omega0 0).trans omega0_lt_omega_one
    unfold fixedDepth chainDepth
    rw [z]
    change some ((trackingPair (rs [[0]] 1 0) (tEnd 0)).2)=_
    rw [e,zp,trackingPair,if_pos rfl,dif_pos ct,globalFix.eq_def,dif_pos rfl]
  · exact terminal_positive_singleton_depth c G z w ((stopZero_agrees z) ▸ stop)

theorem nontrivial_maxplus_depth_zero (c : IndexChain) (G : GuardedRegular c)
    (steps : 0 < (maxplus c G).1) :
    fixedDepth (maxplus c G).2=some 0 := by
  obtain ⟨d,D,H⟩ := maxplus_regular c G
  have W := nontrivial_maxplus_singleton c G steps
  have S := (maxplus_spec c G).2
  rw [← D] at W S ⊢
  exact terminal_singleton_depth d H W S

#print axioms terminal_singleton_depth
#print axioms nontrivial_maxplus_depth_zero
end
end LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
