import LogicUnity.Lanes.AstraA8.HistoryProfileFaces
import LogicUnity.Lanes.AstraA8.HistoryProfileInputGuard
open LogicUnity.CrossRepo.RawTransientClosure

/-! Every row of a completed literal suffix is an ordinary copied row,
or belongs to the completion packet of one such row. Later shifts fix
the entire old tape. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open LogicUnity.Lanes.AstraA8.Wide
variable {C B D : Pat} {t : R} {i n : ℕ}

def Realizes (n : ℕ) (t z : R) :=
  ∃ f : ℕ→ℕ, StrictMono f ∧ (∀ x, x≤n → f x=x) ∧ t=mapRow f z

theorem Realizes.identity : Realizes n t t := by
  exact ⟨id,strictMono_id,fun _ _=>rfl,by simp [mapRow]⟩

theorem Realizes.shift {z : R} {k d : ℕ} (a : Realizes n t z) (h : n<k) :
    Realizes n (mapRow (sh k d) t) z := by
  obtain ⟨f,mono,keep,rfl⟩ := a
  refine ⟨sh k d ∘ f,(RawStableCopy.shift_mono _ _).comp mono,?_,?_⟩
  · intro x hx
    simp only [Function.comp_apply,keep _ hx]
    exact if_pos (hx.trans_lt h)
  simp only [mapRow,List.map_map]

/-- The journal for a single completed row: the original ordinary
row, its original writer address and, if it opens, its packet member. -/
def RowOrigin (C B : Pat) (n i : ℕ) (t : R) :=
  ∃ (j : ℕ) (hj : j<B.length), Realizes n t B[j] ∨
    (suitable B[j].1=true ∧ names C B[j]≠[] ∧
      ∃ z∈compBlock B[j] (i+j) (names C B[j]),Realizes n t z)

theorem sweep_trace (start : n < i)
    (loc : ∀ j (hj : j<B.length), RowAt (i+j) B[j])
    (m : t∈sweep C i B D) :
    RowOrigin C B n i t ∨ ∃ z∈D, Realizes n t z := by
  induction B generalizing i t with
  | nil => exact .inr ⟨_,m,Realizes.identity⟩
  | cons r B ih =>
    have rrow : RowAt i r := by
      have got := loc 0 (by simp)
      change RowAt (i+0) r at got
      exact got
    have later (j : ℕ) (hj : j<B.length) : RowAt (i+1+j) B[j] := by
      have got := loc (j+1) (by simp;omega)
      change RowAt (i+(j+1)) B[j] at got
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using got
    have lift {u : R} (b : RowOrigin C B n (i+1) u ∨ ∃ z∈D, Realizes n u z)
        {d : ℕ} (which : t=mapRow (sh (i+1) d) u ∨ t=u) :
        RowOrigin C (r::B) n i t ∨ ∃ z∈D, Realizes n t z := by
      have push {z : R} (e : Realizes n u z) : Realizes n t z := by
        rcases which with rfl|rfl
        · exact e.shift (by omega)
        exact e
      rcases b with ⟨j,jb,here|⟨su,ne,z,mz,e⟩⟩|⟨z,mz,e⟩
      · exact .inl ⟨j+1,by simp;omega,.inl (push here)⟩
      · left
        refine ⟨j+1,by simp;omega,.inr ⟨su,ne,z,?_,push e⟩⟩
        simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using mz
      exact .inr ⟨z,mz,push e⟩
    rw [sweep,place] at m
    by_cases live : suitable r.1=true
    · rw [if_pos live,put] at m
      rcases List.mem_append.mp m with first|after
      · left
        refine ⟨0,by simp,?_⟩
        by_cases empty : names C r=[]
        · rw [empty,no_names rrow] at first
          obtain rfl := List.mem_singleton.mp first
          exact .inl Realizes.identity
        exact .inr ⟨live,empty,t,by simpa using first,Realizes.identity⟩
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp after
      exact lift (ih (by omega) later mu) (.inl rfl)
    rw [if_neg live] at m
    rcases List.mem_cons.mp m with rfl|after
    · exact .inl ⟨0,by simp,.inl Realizes.identity⟩
    exact lift (ih (by omega) later after) (.inr rfl : t=mapRow (sh (i+1) 0) t ∨ t=t)

theorem Realizes.cuts {z : R} (a : Realizes n t z) (lo : cutLo z≤n) (hi : cutHi z≤n) :
    cutLo t=cutLo z ∧ cutHi t=cutHi z := by
  obtain ⟨f,_,fix,rfl⟩ := a
  have base := fix 0 (by omega)
  change fromEnd (z.1.map f) (z.2+2)=cutLo z ∧ fromEnd (z.1.map f) (z.2+1)=cutHi z
  constructor
  · unfold fromEnd cutLo
    rw [List.length_map,←base,List.getD_map]
    exact fix _ lo
  unfold fromEnd cutHi
  rw [List.length_map,←base,List.getD_map]
  exact fix _ hi

theorem Realizes.size_step {z : R} (a : Realizes n t z) :
    t.1.length=z.1.length ∧ t.2=z.2 := by
  obtain ⟨f,_,_,rfl⟩ := a
  simp only [mapRow,List.length_map,and_self]

theorem Realizes.third {z : R} (a : Realizes n t z) (hi : fromEnd z.1 3≤n) :
    fromEnd t.1 3=fromEnd z.1 3 := by
  obtain ⟨f,_,fix,rfl⟩ := a
  have base := fix 0 (by omega)
  change fromEnd (z.1.map f) 3=fromEnd z.1 3
  unfold fromEnd
  rw [List.length_map,←base,List.getD_map]
  simpa only [base,fromEnd] using fix _ hi

/-- A generated packet row can be a canonical limit only at the
first even face of a step-two original. Its parent is the original
upper gap endpoint, not any of the new owner rows. -/
theorem packet_limit_parent (row : RowAt i r) (suit : suitable r.1=true)
    {z : R} (mem : z∈compBlock r i (names C r)) (width : z.1.length=6) (step : z.2=3) :
    fromEnd z.1 3=gapHi r := by
  have shape := suitable_size row suit
  rw [comp_faces] at mem
  rcases List.mem_append.mp mem with regular|last
  · obtain ⟨j,m,rfl⟩ := List.mem_map.mp regular
    have live := List.mem_range.mp m
    change r.2+j+1=3 at step
    have two : r.2=2 := by omega
    have zero : j=0 := by omega
    subst j
    have before : (r.1.take r.2++(names C r).take 1).length=3 := by
      simp only [List.length_append,List.length_take]
      rw [Nat.min_eq_left (by omega : r.2≤r.1.length),
        Nat.min_eq_left (by omega : 1≤(names C r).length),two]
    have tail : 0 < ((r.1.drop r.2).dropLast++List.range' (i+1) 1).length := by simp
    change fromEnd (evenFace r i (names C r) 0).1 3=_
    have e : fromEnd (evenFace r i (names C r) 0).1 3=
        (evenFace r i (names C r) 0).1.getD 3 0 := by
      unfold fromEnd
      rw [width]
    rw [e,evenFace]
    change (r.1.take r.2++(names C r).take 1++(r.1.drop r.2).dropLast++List.range' (i+1) 1).getD 3 0=_
    rw [List.append_assoc (r.1.take r.2++(names C r).take 1),
      List.getD_append_right _ _ _ _ (by rw [before]),before,Nat.sub_self]
    have rPos : 0<(r.1.drop r.2).dropLast.length := by
      simp only [List.length_dropLast,List.length_drop]
      omega
    rw [List.getD_append _ _ _ _ rPos,List.getD_eq_getElem _ _ rPos]
    have e' := (List.dropLast_prefix (r.1.drop r.2)).getElem rPos
    rw [e',List.getElem_drop]
    simp only [Nat.add_zero,gapHi,List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
  obtain rfl := List.mem_singleton.mp last
  simp only [lastFace,completedCore,List.length_append,List.length_take,List.length_drop,
    List.length_dropLast,List.length_range'] at width
  rw [Nat.min_eq_left (by omega : r.2≤r.1.length)] at width
  omega

theorem first_bad_append {W T : Pat} (start : A W) (bad : ¬A (W++T)) :
    ∃ D z E, T=D++[z]++E ∧ A (W++D) ∧ ¬A (W++D++[z]) := by
  induction T using List.reverseRecOn with
  | nil => exact (bad (by simpa using start)).elim
  | append_singleton U z ih =>
    by_cases now : A (W++U)
    · exact ⟨U,z,[],by simp,now,by simpa only [List.append_assoc] using bad⟩
    obtain ⟨D,u,E,rfl,yes,no⟩ := ih now
    exact ⟨D,u,E++[z],by rw [List.append_assoc],yes,no⟩

/-- The first unranked prefix of an actual M write is either an
ordinary transported donor row or a generated face with cuts in
the ranked old tape. -/
theorem literal_write_failure {W : Pat} {q : R}
    (v : Valid (W++[q])) (st : Stable W) (rank : Ranked W) (hi : 3≤hd q)
    (fit : Fits q (spanRows W q)) (cs : Raw.case (W++[q])=.M) (bad : ¬Ranked (W++[q])) :
    ∃ D t E, M (W++[q])=some (W++D++[t]++E) ∧ A (W++D) ∧ ¬A (W++D++[t]) ∧
      ((∃ r∈spanRows W q, Realizes W.length t (mapRow (act q) r)) ∨
        (cutLo t≤W.length ∧ cutHi t≤W.length ∧
        (Raw.case (W++D++[t])=.limit → src t≤W.length))) := by
  let B := (spanRows W q).map (mapRow (act q))
  let C := W++B
  have cp := copied_of_fits v hi fit
  have cv : Valid C := copied_valid v cp
  have e := finish_block cv st
  have run := (finish_copy v cp).1.trans (congrArg some e)
  have fail : ¬A (W++sweep C (W.length+1) B []) := by
    intro yes
    apply bad
    apply (ranked_iff_acc v).mpr
    refine Acc.intro _ ?_
    rintro X ⟨k,hk⟩
    rw [step_M cs run hk]
    exact yes
  have vp : Valid W := by
    have row := rowAt_last v
    have h := cuts row
    have lo : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
    have this := v.dropLast (by rw [List.length_append,List.length_singleton];omega)
    rwa [List.dropLast_concat] at this
  obtain ⟨D,t,E,form,prior,no⟩ := first_bad_append ((ranked_iff_acc vp).mp rank) fail
  have mt : t∈sweep C (W.length+1) B [] := by rw [form];simp
  have loc (j : ℕ) (hj : j<B.length) : RowAt (W.length+1+j) B[j] := by
    have pos : W.length+j<C.length := by unfold C;rw [List.length_append];omega
    have x := cv.rows _ pos
    change RowAt (W.length+j+1) (W++B)[W.length+j] at x
    rw [List.getElem_append_right (by omega)] at x
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using x
  have trace := sweep_trace (n:=W.length) (by omega) loc mt
  rw [form,←List.append_assoc,←List.append_assoc] at run
  refine ⟨D,t,E,run,prior,no,?_⟩
  rcases trace with ⟨j,jb,orig|⟨suit,opened,z,mz,lift⟩⟩|⟨r,m,_⟩
  · obtain ⟨r,m,eq⟩ := List.mem_map.mp (List.getElem_mem jb)
    exact .inl ⟨r,m,eq ▸ orig⟩
  · have actual := loc j jb
    obtain ⟨r,m,eq⟩ := List.mem_map.mp (List.getElem_mem jb)
    have sr : suitable r.1=true := by simpa only [←eq,mapRow,suitable,List.length_map] using suit
    have nonempty : names C (mapRow (act q) r)≠[] := eq ▸ opened
    have x : gapHi r∈inputs q := by
      by_contra no
      exact nonempty ((literal_profile v st hi fit m sr).trans (if_neg no))
    have row := rowAt_last v
    have oldx := (inputs_between row x).2
    have zmem : gapHi r∈r.1 := by
      have shape := suitable_size actual suit
      rw [←eq] at shape
      simp only [mapRow,List.length_map] at shape
      have h : r.2<r.1.length := by omega
      unfold gapHi
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem _
    have ren := act_ren row hi
    have bound : gapHi B[j]≤W.length := by
      rw [←eq]
      have a : gapHi (mapRow (act q) r)=act q (gapHi r) := by simp only [gapHi,mapRow,ren.get]
      rw [a]
      exact ren.low (fit.dom _ m _ zmem) (by omega)
    have on : ∀ y∈names C B[j],y≤W.length := by
      intro y my
      exact ((inserted_desc cv (lo:=gapLo B[j]) (bound.trans (List.prefix_append W B).length_le)).2 _
        (List.mem_reverse.mp my)).2.le.trans bound
    obtain ⟨lo,hi⟩ := packet_cuts_bound actual suit (List.length_pos_of_ne_nil opened) bound on mz
    obtain ⟨l,h⟩ := lift.cuts lo hi
    refine .inr ⟨l.symm ▸ lo,h.symm ▸ hi,?_⟩
    intro lim
    have n : 2≤(W++D).length := by rw [List.length_append];have := vp.base_len;omega
    obtain ⟨p,a,b,form⟩ := limit_shape n lim
    have w : t.1.length=6 := by rw [form];rfl
    have step : t.2=3 := by rw [form]
    obtain ⟨wz,sz⟩ := lift.size_step
    have parent := packet_limit_parent actual suit mz (wz.symm.trans w) (sz.symm.trans step)
    have same := lift.third (parent.symm ▸ bound)
    have e : src t=fromEnd t.1 3 := by rw [form];rfl
    rw [e,same,parent]
    exact bound
  simp at m

theorem first_literal_failed_return {W : Pat} {q : R}
    (v : Valid (W++[q])) (st : Stable W) (rank : Ranked W) (hi : 3≤hd q)
    (fit : Fits q (spanRows W q)) (cs : Raw.case (W++[q])=.M) (bad : ¬Ranked (W++[q])) :
    ∃ D t E Y, M (W++[q])=some (W++D++[t]++E) ∧ A (W++D) ∧
      StepR rawStep Y (W++D++[t]) ∧ ¬A Y ∧
      ((∃ r∈spanRows W q, Realizes W.length t (mapRow (act q) r)) ∨
       (Raw.case (W++D++[t])=.M ∧ cutHi t≤W.length) ∨
       (Raw.case (W++D++[t])=.limit ∧ src t≤W.length)) := by
  obtain ⟨D,t,E,run,pre,fail,trace⟩ := literal_write_failure v st rank hi fit cs bad
  have no : ¬∀ Y,StepR rawStep Y (W++D++[t]) → A Y :=
    fun yes=>fail (.intro _ yes)
  push Not at no
  obtain ⟨Y,edge,no⟩ := no
  refine ⟨D,t,E,Y,run,pre,edge,no,?_⟩
  rcases trace with ordinary|⟨lo,hi,limit⟩
  · exact .inl ordinary
  right
  obtain ⟨k,step⟩ := edge
  cases c : Raw.case (W++D++[t]) with
  | zero => exact (step_zero c step).elim
  | del =>
    have e : Y=W++D := by simpa only [List.dropLast_concat] using step_del c step
    exact (no (e.symm ▸ pre)).elim
  | successor =>
    have e : Y=W++D := by simpa only [List.dropLast_concat] using step_succ c step
    exact (no (e.symm ▸ pre)).elim
  | M => exact .inl ⟨rfl,hi⟩
  | limit => exact .inr ⟨rfl,limit c⟩

#print axioms sweep_trace
#print axioms packet_limit_parent
#print axioms first_bad_append
#print axioms literal_write_failure
#print axioms first_literal_failed_return
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
