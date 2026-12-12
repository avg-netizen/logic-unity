import LogicUnity.Lanes.AstraA7.Guard

namespace LogicUnity.Lanes.AstraA7.Erase
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier RawTransientClosure RawCallOrder Band

private theorem names {Z : Pat} {t : R} (s : Safe (Z++[t]))
    (tag : RowAt (Z.length+1) t) (pos : 0<cutLo t)
    (r : R) (hr : r∈spanRows Z t) (x : ℕ) (hx : x∈r.1) :
    ∃ u∈spanRows Z t, x∈(shrink u).1 := by
  by_cases m : mark r
  · obtain ⟨k,hk,e⟩ := List.getElem_of_mem hr
    obtain ⟨h,eq⟩ := span_get k hk
    let i := cutLo t-1+k
    have fit : i<Z.length := h
    have atI : read Z i=r := (List.getD_eq_getElem _ _ h).trans (eq.symm.trans e)
    rw [←atI] at m
    obtain ⟨⟨hi,a,b,left,_,last⟩,_⟩ := s.left i fit m
    have skip := s.last fit m _ (end_mem (by omega) tag.step_fits)
    change Away i (cutLo t) at skip
    unfold Away i at skip
    have k2 : 2≤k := by unfold i at *;omega
    have h' : k-2<(spanRows Z t).length := by omega
    obtain ⟨h₀,e₀⟩ := span_get (k-2) h'
    have u : read Z (i-2)∈spanRows Z t := by
      rw [read,show i-2=cutLo t-1+(k-2) by unfold i;omega,List.getD_eq_getElem _ _ h₀,←e₀]
      exact List.getElem_mem _
    rw [←atI,last] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    by_cases ab : x=a ∨ x=b
    · refine ⟨_,u,?_⟩
      rw [left]; simp [shrink,mark]
      tauto
    · refine ⟨r,hr,?_⟩
      rw [←atI,last]; simp [shrink,mark]
      tauto
  · exact ⟨r,hr,by rw [unchanged m];exact hx⟩

private theorem reflect_copy {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (s : Safe (Z++[t]))
    (cp : copied (project Z++[t])=some Q) : copied (Z++[t])≠none := by
  have nz : Z.length≠1 := by
    intro z
    rw [copied,if_pos (by simp [project,z])] at cp
    contradiction
  have tag := rowAt_last v
  obtain ⟨cd,hi⟩ := cuts tag
  have len : (project Z).length=Z.length := by simp [project]
  obtain ⟨a,l⟩ := t
  let t : R := (a,l)
  rw [copied_concat (by omega)] at cp
  rw [copied_concat nz]
  change (if a.length<l+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (project Z++[t]) t)).map ((project Z++[t]).dropLast++·))=some Q at cp
  change (if a.length<l+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (Z++[t]) t)).map ((Z++[t]).dropLast++·))≠none
  split at cp
  · contradiction
  rename_i ok
  have pos : 0<cutLo t := by omega
  rw [if_neg ok,span_snoc pos cd hi]
  rw [span_snoc pos cd (by rw [len]; exact hi)] at cp
  obtain ⟨B,hB,rfl⟩ := Option.map_eq_some_iff.mp cp
  have eq : spanRows (project Z) t=project (spanRows Z t) := by
    simp [spanRows,project,List.map_take,List.map_drop]
  rw [eq] at hB
  have rel := optMap_rel _ hB
  have good (r : R) (hr : r∈spanRows Z t) : ∃ y, remap t r=some y := by
    have all (x : ℕ) (hx : x∈r.1) : ∃ y,apEntry a l x=some y := by
      obtain ⟨u,hu,hxu⟩ := names s tag pos r hr x hx
      have mem : shrink u∈project (spanRows Z t) := List.mem_map_of_mem hu
      obtain ⟨k,hk,eu⟩ := List.getElem_of_mem mem
      have f := rel.get hk (by rw [←rel.length_eq];exact hk)
      change remap t (project (spanRows Z t))[k]=some _ at f
      rw [eu] at f
      obtain ⟨w,hap,_⟩ := Option.map_eq_some_iff.mp f
      obtain ⟨i,ix,ex⟩ := List.getElem_of_mem hxu
      have it := (ap_rel hap).get ix (by rw [←ap_length hap];exact ix)
      change apEntry a l (shrink u).1[i]=some _ at it
      rw [ex] at it
      exact ⟨_,it⟩
    obtain ⟨w,e⟩ := optMap_total (apEntry a l) all
    have stop : ¬(a.length<l+2 ∨ fromEnd a (l+2)=0) := by change ¬(a.length<l+2 ∨ cutLo t=0);omega
    exact ⟨(w,r.2),by simp only [remap,t,ap,if_neg stop,e,Option.map_some]⟩
  obtain ⟨w,e⟩ := optMap_total (remap t) good
  rw [e]; simp

theorem same_case {Z : Pat} {t : R} (v : Valid (Z++[t])) (s : Safe (Z++[t]))
    (nt : ¬mark t) : case (project Z++[t])=case (Z++[t]) := by
  have copy : copied (project Z++[t])=none ↔ copied (Z++[t])=none := by
    constructor
    · intro h
      cases e : copied (Z++[t]) with
      | none => rfl
      | some Q => rw [ordinary nt e] at h;contradiction
    · intro h
      cases e : copied (project Z++[t]) with
      | none => rfl
      | some Q => exact (reflect_copy v s e h).elim
  have len : (project Z++[t]).length=(Z++[t]).length := by simp [project]
  simp only [case,kind,len,copy,List.getLast?_concat]

theorem strip {Z : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable (Z++[t]))
    (s : Safe (Z++[t])) (m : mark t) :
    case (Z++[t])=.M ∧ M (Z++[t])=some (Z++[shrink t]) ∧ ¬mark (shrink t) := by
  let i := Z.length
  have tr := (s i (by simp [i]) (by simpa [i,read] using m)).1
  obtain ⟨h,a,b,e,f,g⟩ := tr
  have tag := (read_at v (show i-2<(Z++[t]).length by simp [i])).increasing
  rw [e] at tag
  simp [Increasing,List.pairwise_cons] at tag
  have hl : (Z.take (i-2)).length=i-2 := by simp [i]
  have eq : Z=Z.take (i-2) ++ [([a,b,i-1,i],1),([a,b,i-1,i,i+1],2)] := by
    rw [read_left _ (by unfold i;omega)] at e f
    have sub : Z.drop (i-2)=[([a,b,i-1,i],1),([a,b,i-1,i,i+1],2)] := by
      apply List.ext_getElem (by rw [List.length_drop];change Z.length-(i-2)=2;unfold i at *;omega)
      intro j hj h'
      have j2 : j<2 := h'
      rw [List.getElem_drop]
      interval_cases j
      · exact (List.getD_eq_getElem _ _ (by unfold i at *;omega : i-2<Z.length)).symm.trans e
      · rw [←List.getD_eq_getElem _ ([],0) (by unfold i at *;omega : i-2+1<Z.length),show i-2+1=i-1 by omega]
        exact f
    rw [←sub,List.take_append_drop]
  have stH := stable_prefix v st ((List.take_prefix (i-2) Z).trans (List.prefix_append ..))
  have ct := contract (a:=a) (b:=b) (c:=i-1) (by tauto) (by tauto) (by omega) stH
  have te : t=([a,b,i-1,i,i+1,i+2],2) := by simpa [read,i] using g
  dsimp only [special] at ct
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega,show i-1+3=i+2 by omega,←eq,←te] at ct
  exact ⟨ct.1,ct.2,by rw [shrink,if_pos m];simp [mark]⟩
#print axioms same_case
#print axioms strip

structure Ok (P : Pat) : Prop where
  v : Valid P
  st : Stable P
  s : Safe P

private theorem decomp {P : Pat} (h : Ok P) : ∃ Z t, P=Z++[t] := by
  have := h.v.base_len
  exact (nil_or_last P).resolve_left (by intro e; simp [e] at this)

private theorem ok_drop {P : Pat} (h : Ok P) (c : case P≠.zero) : Ok P.dropLast := by
  have hl : 2<P.length := by
    have := h.v.base_len
    by_contra bad
    exact c (by rw [case,if_pos (by omega)])
  refine ⟨h.v.dropLast hl,stable_prefix h.v h.st (List.dropLast_prefix _),?_⟩
  obtain ⟨Z,t,rfl⟩ := decomp h
  rw [List.dropLast_concat]; exact h.s.left

private theorem ok_M {P Q : Pat} (h : Ok P) (m : M P=some Q) : Ok Q := by
  obtain ⟨Z,t,rfl⟩ := decomp h
  exact ⟨M_valid h.v m,RawStableSweep.M_stabilizes h.v m,safe_M h.v h.st h.s m⟩

private theorem ok_E {P Q : Pat} (h : Ok P) (c : case P=.limit) {i : ℕ}
    (e : E P (i+1)=some Q) : Ok Q := by
  have r : rawStep P i=some Q := by simpa [rawStep,c] using e
  exact ⟨raw_call_valid h.v r,raw_stable h.v h.st ⟨i,r⟩,safe_E h.v h.st h.s c e⟩

private theorem proj_snoc (Z : Pat) (t : R) :
    project (Z++[t])=project Z++[shrink t] := by simp [project]

private theorem align {P : Pat} (h : Ok P) :
    ∃ Z t, Ok (Z++[t]) ∧ ¬mark t ∧ project P=project Z++[t] ∧
      case (project P)=case (Z++[t]) ∧
      ∀ α, HasRankRaw (Z++[t]) α → HasRankRaw P α := by
  obtain ⟨Z,t,rfl⟩ := decomp h
  rw [proj_snoc]
  by_cases m : mark t
  · obtain ⟨c,e,u⟩ := strip h.v h.st h.s m
    have h' := ok_M h e
    exact ⟨Z,shrink t,h',u,rfl,same_case h'.v h'.s u,fun _ r=>.trans c e r⟩
  rw [unchanged m]
  exact ⟨Z,t,h,m,rfl,same_case h.v h.s m,fun _ r=>r⟩

private theorem back {X : Pat} {α : Ordinal.{0}} (r : HasRankRaw X α) :
    ∀ P, Ok P → project P=X → HasRankRaw P α := by
  induction r with
  | zero c =>
    rintro P h rfl
    obtain ⟨Z,t,_,_,_,e,go⟩ := align h
    exact go _ (.zero (e.symm.trans c))
  | del c _ ih =>
    rintro P h rfl
    obtain ⟨Z,t,u,_,e,ca,go⟩ := align h
    have d := ca.symm.trans c
    exact go _ (.del d (ih _ (ok_drop u (by rw [d];decide))
      (by rw [e,List.dropLast_concat,List.dropLast_concat])))
  | succ c _ ih =>
    rintro P h rfl
    obtain ⟨Z,t,u,_,e,ca,go⟩ := align h
    have d := ca.symm.trans c
    exact go _ (.succ d (ih _ (ok_drop u (by rw [d];decide))
      (by rw [e,List.dropLast_concat,List.dropLast_concat])))
  | lim f q c eq _ ih =>
    rintro P h rfl
    obtain ⟨Z,t,u,_,e,ca,go⟩ := align h
    have d := ca.symm.trans c
    choose Y Yeq _ using fun m=>limit_E_total u.v d (m+1)
    apply go _ (.lim f Y d Yeq _)
    intro m
    apply ih m _ (ok_E u d (Yeq m))
    have a := eq m
    rw [e,project_E (Yeq m)] at a
    exact Option.some.inj a
  | trans c m _ ih =>
    rintro P h rfl
    obtain ⟨Z,t,u,nt,e,ca,go⟩ := align h
    have d := ca.symm.trans c
    obtain ⟨Y,raw,_⟩ := required_valid_call u.v (i:=0) (by simp [CheckedRawCallOrder.needs,d])
    have run : M (Z++[t])=some Y := by simpa [rawStep,d] using raw
    rw [e,project_M u.v nt run] at m
    exact go _ (.trans d run (ih _ (ok_M u run) (Option.some.inj m)))

private theorem sync_case {P : Pat} (h : Ok P) (noM : case P≠.M) :
    case (project P)=case P := by
  obtain ⟨Z,t,rfl⟩ := decomp h
  have nt : ¬mark t := fun m=>noM (strip h.v h.st h.s m).1
  rw [proj_snoc,unchanged nt,same_case h.v h.s nt]

private theorem push {P : Pat} {α : Ordinal.{0}} (r : HasRankRaw P α) :
    Ok P → HasRankRaw (project P) α := by
  induction r with
  | zero c =>
    intro h
    exact .zero ((sync_case h (by rw [c];decide)).trans c)
  | del c _ ih =>
    intro h
    apply HasRankRaw.del ((sync_case h (by rw [c];decide)).trans c)
    simpa only [project,List.map_dropLast] using ih (ok_drop h (by rw [c];decide))
  | succ c _ ih =>
    intro h
    apply HasRankRaw.succ ((sync_case h (by rw [c];decide)).trans c)
    simpa only [project,List.map_dropLast] using ih (ok_drop h (by rw [c];decide))
  | lim f q c e _ ih =>
    intro h
    refine .lim f (fun m=>project (q m)) ((sync_case h (by rw [c];decide)).trans c) ?_
      (fun m=>ih m (ok_E h c (e m)))
    obtain ⟨Z,t,eq⟩ := decomp h
    subst_vars
    have nt : ¬mark t := by
      intro m
      rw [(strip h.v h.st h.s m).1] at c; contradiction
    rw [proj_snoc,unchanged nt]
    exact fun m=>project_E (e m)
  | trans c run _ ih =>
    intro h
    have r := ih (ok_M h run)
    obtain ⟨Z,t,eq⟩ := decomp h
    subst_vars
    rw [proj_snoc]
    by_cases m : mark t
    · obtain ⟨_,e,nt⟩ := strip h.v h.st h.s m
      rw [Option.some.inj (run.symm.trans e),proj_snoc,unchanged nt] at r
      exact r
    rw [unchanged m]
    exact .trans ((same_case h.v h.s m).trans c) (project_M h.v m run) r

theorem transfer {P : Pat} (h : Ok P) (α : Ordinal.{0}) :
    HasRankRaw P α ↔ HasRankRaw (project P) α :=
  ⟨fun r=>push r h,fun r=>back r P h rfl⟩
#print axioms transfer
end LogicUnity.Lanes.AstraA7.Erase
