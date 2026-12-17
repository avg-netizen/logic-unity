import LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
namespace LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
noncomputable section

theorem initialize_aligned (p : Grid) (pre : List O) (u v : O) {C : Block} (s : Stack C)
    (L : s.Legal) (base : s.base=tEnd u) (ne : s.fullRefs ≠ [])
    (md : ¬ IsLimitUpsilonRoot (tEnd u)) (G : Good (p++[pre++[u,v]]))
    (align : s.fullRefs=rs (p++[pre++[u,v]]) (p.length+1) (pre.length+1))
    {a : Event} (av : a.2=tEnd u) (cl : CleanAfter (p++[pre++[u,v]]) a)
    (sub : tEnd v < segmentMu (tEnd u)) (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    ∃ f : Frame, nextRows (p++[pre++[u,v]])=some f.grid ∧ CriticalFrame a f := by
  let b := tEnd v
  let c := tEnd u
  let g := p++[pre++[u,v]]
  have V : v ≠ 0 := G.pos (pre++[u,v]) (by simp) _ (by simp)
  have bp : IsAddPrincipal b := tEnd_spec V
  have e : IsEps c := by
    have h := (G.nu (pre++[u,v]) (by simp)).2
    rw [show pre++[u,v]=(pre++[u])++[v] by simp] at h
    exact ((List.isChain_append.1 h).2.2 u (by simp [List.getLast?_append]) v (by simp)).1
  have K : s.cap=segmentLambda c := by
    change IsEps (tEnd u) at e
    change s.cap=segmentLambda (tEnd u)
    rw [← base] at e md ⊢
    exact stack_lambda L e md
  have M : segmentMu c ≤ infOp c := by change segmentMu (tEnd u) ≤ infOp (tEnd u); rw [← base]; exact stack_mu_upper L ne
  have I : b < infOp c := sub.trans_le M
  have mark {z : O} (lb : c≤z) (f : chiExt (baseΩ c) z=1) : Dominant a.2 s z := by
    rw [av,← base]
    change s.base=c at base
    rw [← base] at lb f
    exact ⟨base.symm ▸ e,s.base_mem,lb,f,fun d dm bad => (bad.not_ge (s.bases_le L d dm)).elim⟩
  have ch : nextRows g=(choose 2 c b).map (append g) := by
    rw [choose_wide p pre u v]
    change (choose (pre.length+2) c b).map (append g)=(choose 2 c b).map (append g)
    rw [choose_wide_eq_two (by omega : 1 < pre.length+2)]
  by_cases E : c < b ∧ IsEps b
  · have root : ¬(c < b ∧ b∈range upsilon) := by
      rintro ⟨h,k,q⟩
      rw [← q] at h I
      exact I.not_ge (infinity_below_root (.inr e) h)
    have cap : b ≤ s.cap := by
      rw [K,← show globalLambda c=segmentLambda c from dif_neg md]
      exact epsilon_below_globalLambda e E.2 E.1 sub.le md
    let t : State C := ⟨s,b,L,cap,by simpa only [base] using I⟩
    have up : t.stack.base < t.x := by change s.base < b; rw [base]; exact E.1
    obtain ⟨N',R⟩ := nu_entry_general p (pre++[u]) v t rfl E.2 up
      (by simpa [List.append_assoc] using G.nu) (by simpa [t,List.append_assoc] using align)
    have G₀ : Good (p++[(pre++[u])++[v]]) := by simpa [List.append_assoc] using G
    let f : Frame := .maximalMu C p (pre++[u]) v t rfl E.2 up
      (good_nu p (pre++[u]) v t.enter.μ G₀ N' (mu_principal_pos t E.2 up).1.2) R
    refine ⟨f,?_,?_,mark E.1.le χ⟩
    · have choice : choose 2 c b=some (.nu (segmentMu b)) := by
        unfold choose
        rw [if_neg root,if_neg (by decide),if_neg (fun q => (one_lt_of_eps e).not_ge (E.1.le.trans q.le)),
          if_pos E,if_neg (fun h => sub.ne h.1)]
      rw [ch,choice]
      have mu : segmentMu b=t.enter.μ := (mu_data t E.2 up).1
      simp [mu,append_nu_form,Frame.grid,f,g,List.append_assoc]
    · have hs : a.2 < tEnd ((pre++[u,v])[(pre++[u,v]).length-1]?.getD 0) := by
        simpa [av,b,c] using E.1
      simpa [f,Frame.grid,List.append_assoc] using
        clean_after_nu cl t.enter.μ (r := pre++[u,v]) (by simp) hs
  · let y := rhoExt (baseΩ c) b
    obtain ⟨S,lb,fl⟩ := critical_rho_entry (by decide : 1 < (2:ℕ)) e bp I χ sub E
    have yd := (critical_rho_transport e bp I χ).2.1
    have bc : c ≤ b := base_le_of_chi ((chiExt_of_ne I.ne).symm.trans χ)
    have y0 : y ≠ 0 := (rho_positive e bp ((one_lt_of_eps e).trans_le bc) I).ne'
    have rhoLe : y ≤ s.cap := by
      rw [K]
      have H := tailCritical_global (z := b) e md
      rw [show globalLambda c=segmentLambda c from dif_neg md,tailCritical,if_pos sub] at H
      apply Order.lt_add_one_iff.1
      apply lt_of_lt_of_le _ H
      split
      · exact lt_add_of_pos_right _ (epsP₁₉ e).2.bot_lt
      · exact lt_add_one _
    let t : State C := ⟨s,c,L,by change tEnd u ≤ s.cap; rw [← base]; exact stack_base_cap L,lt_infOp (.inr e) |>.trans_eq (congrArg infOp base).symm⟩
    have B : tEnd y ≤ t.stack.cap := (tEnd_le y0).trans rhoLe
    have D : tEnd y < infOp t.stack.base := by simpa only [t,base] using yd
    have F := mark lb.le fl
    obtain ⟨w,W⟩ := clean_last_survives cl F.2.2.1
    obtain ⟨J,z,Z,bz,A,A'⟩ := wide_exact_filter p (pre++[u,v]) y (pre.length+1)
      (by simp [Nat.add_assoc]) (by omega) G.nu t align y0 B D w W
    have A₀ : z.stack.fullRefs=rs (g++[[y]]) (g.length+1) 0 := by simpa [g] using A
    have bu : (unit (g++[[y]]) (g.length+1)).value=z.stack.base := by
      obtain ⟨hd,tl,Q⟩ := List.ne_nil_iff_exists_cons.1 (List.ne_nil_of_mem (clean_retained cl F.2.2.1))
      have q : ∃ b, query (tEnd y) (historyAt 0 g)=some b := by
        rw [← query_compress,query_is_head,Q]
        exact ⟨_,rfl⟩
      obtain ⟨_,Q⟩ := q
      have h := named_singleton_last y Q
      rw [← A₀] at h
      have n : z.stack.fullRefs ≠ [] := by intro e; simp [e] at h
      exact Option.some.inj (h.symm.trans (stack_last_full z.stack n))
    have G' := good_kappa G y y0 (wide_tail_vacuous p pre u v (tEnd y))
    let f : Frame := .singleton J g y z Z.symm y0 G' bu bz A₀
    refine ⟨f,?_,clean_after_kappa cl y,?_⟩
    · rw [ch,S]
      rfl
    · exact dominant_filter t z (Z.symm ▸ F) (Z.symm ▸ D) bz (Z.symm ▸ A')

theorem initialize_last_critical_shape (c : IndexChain) (H : GuardedRegular c) (nz : c.rows ≠ [[0]])
    (p : Grid) (pre : List O) (u v : O) (shape : c.rows=p++[pre++[u,v]])
    (P : CriticalAt c.rows (p.length,pre.length)) :
    ∃ f : Frame, nextRows c.rows=some f.grid ∧
      CriticalFrame ((p.length,pre.length),endpoint c.rows (p.length+1) (pre.length+1)) f := by
  let i := p.length+1
  let j := pre.length+1
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [i,shape]
  have jl : 1 ≤ j := by simp [j]
  have jh : j < (rowAt c.rows i).length := by simp [i,j,shape,rowAt]
  have E : endpoint c.rows i j=tEnd u := by simp [endpoint,nth,entryAt,i,j,shape]
  have F : endpoint c.rows i (j+1)=tEnd v := by simp [endpoint,nth,entryAt,i,j,shape,Nat.add_assoc]
  have U : entryAt c.rows p.length pre.length=some u := by simp [entryAt,shape]
  have V : entryAt c.rows p.length (pre.length+1)=some v := by simp [entryAt,shape]
  have sub : v < segmentMu (tEnd u) := by
    obtain ⟨x,y,X,Y,S⟩ := P.1.1
    rw [U] at X
    rw [V] at Y
    exact ((Option.some.inj Y).symm ▸ (Option.some.inj X).symm ▸ S)
  have vu : v ≠ 0 := (shape ▸ good_regular c H.1 nz).pos (pre++[u,v]) (by simp) v (by simp)
  have lu : u < ω₁ := H.2.2 (pre++[u,v]) (by simp [shape]) u (by simp)
  have uu : u ≠ 0 := (shape ▸ good_regular c H.1 nz).pos (pre++[u,v]) (by simp) u (by simp)
  have ct : tEnd u < ω₁ := (tEnd_le uu).trans_lt lu
  have A := (refs_admissibility c H.1 H.2.1 i il ih).2 j jl jh
  rw [E] at A
  obtain ⟨l,L,W⟩ := A
  obtain ⟨C,r,R,B,K,_⟩ := realize_anchor L W ct
  have ne : r.fullRefs ≠ [] := by
    rw [B,rs_append il jl jh.le]
    simp
  have guard : ¬ IsLimitUpsilonRoot (tEnd u) := E ▸ H.2.1 i j il ih jl jh
  have cl := clean_initial_critical P (by simp [shape]) (by simp [rowAt,shape])
  have χ := P.2.1
  change chiExt (baseΩ (endpoint c.rows i j)) (endpoint c.rows i (j+1))=1 at χ
  rw [E,F] at χ
  obtain ⟨f,S,Y⟩ := initialize_aligned p pre u v r R K ne guard (shape ▸ good_regular c H.1 nz)
    (shape ▸ B) (a := ((p.length,pre.length),endpoint c.rows i j)) E (by rwa [← shape]) ((tEnd_le vu).trans_lt sub) χ
  exact ⟨f,shape.symm ▸ S,Y⟩

theorem initialize_last_critical (c : IndexChain) (H : GuardedRegular c) (nz : c.rows ≠ [[0]])
    {a : Pos} (P : CriticalAt c.rows a)
    (row : a.1+1=c.rows.length) (col : a.2+2=(rowAt c.rows c.rows.length).length) :
    ∃ f : Frame, nextRows c.rows=some f.grid ∧
      CriticalFrame (a,endpoint c.rows (a.1+1) (a.2+1)) f := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have sh : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have i : a.1=p.length := by have e := congrArg List.length sh; simp at e; omega
  have r_eq : rowAt c.rows c.rows.length=r := by
    rw [sh]
    simp [rowAt]
  have l : r.length=a.2+2 := r_eq.symm ▸ col.symm
  obtain ⟨u,v,U,V,_⟩ := P.1.1
  unfold entryAt at U V
  rw [sh,i,show p.length=a.1 by omega] at U V
  have R : c.rows[a.1]?=some r := by rw [sh,i]; simp
  have R' : (p++[r])[a.1]?=some r := sh ▸ R
  rw [R',Option.bind_some] at U V
  let q := r.take a.2
  have J : q.length=a.2 := by simp [q,List.length_take,l]
  have split : r=q++[u,v] := by
    apply List.ext_getElem?
    intro k
    by_cases lo : k<a.2
    · rw [List.getElem?_append_left (by rwa [J]),List.getElem?_take,if_pos lo]
    · rw [List.getElem?_append_right (by omega : q.length ≤ k),J]
      rcases eq_or_lt_of_le (le_of_not_gt lo) with h | h
      · rw [← h,Nat.sub_self,U]
        rfl
      · by_cases eq : k=a.2+1
        · rw [eq,show a.2+1-a.2=1 by omega,V]
          rfl
        · have endk : r.length ≤ k := by omega
          rw [List.getElem?_eq_none endk,List.getElem?_eq_none]
          simp; omega
  have S : c.rows=p++[q++[u,v]] := sh.trans (congrArg (fun r => p++[r]) split)
  have AP : a=(p.length,q.length) := Prod.ext i J.symm
  rw [AP] at P ⊢
  exact initialize_last_critical_shape c H nz p q u v S P

#print axioms initialize_aligned
#print axioms initialize_last_critical
end
end LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
