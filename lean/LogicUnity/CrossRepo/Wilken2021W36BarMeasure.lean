import LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure

namespace LogicUnity.CrossRepo.Wilken2021W36BarMeasure
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open LogicUnity.CrossRepo.Wilken2021W34LogMeasure (baseAtom baseAtom_value baseAtom_valid baseAtom_length)
open LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure (Deep deep_valid)

noncomputable section

private theorem raw_at {τ : O} (ht : IsE1 τ) {x : O} (T : TLim (baseΩ τ) 0 x) :
    ∃ c : Code, AtBase τ c ∧ Deep c ∧ val c=x := by
  induction T with
  | @lowΩ x hx => exact ⟨.hole x,hx,trivial,rfl⟩
  | @add x y _ _ ix iy =>
    obtain ⟨c,ac,vc,ec⟩ := ix
    obtain ⟨d,ad,vd,ed⟩ := iy
    exact ⟨.sum c d,⟨ac,ad⟩,⟨vc,vd⟩,by simp [val,ec,ed]⟩
  | @high k x hk h1 hx ih =>
    obtain ⟨c,ac,vc,ec⟩ := ih
    have h := TLim_dom (baseLadder ht) hx hk h1
    exact ⟨.theta τ k c,⟨rfl,ac⟩,⟨ht,ec.symm ▸ h,vc⟩,by simp [val,ec]⟩

private theorem subst_closed {f : O → Code} (h : ∀ p, peak (f p)=0) (c : Code) :
    peak (subst f c)=0 := by
  induction c with
  | hole p => exact h p
  | sum a b ia ib => simp [subst,peak,ia,ib]
  | theta t k c ih => exact ih

/-- A genuine large principal subterm of a homogeneous expression survives
as a witness no larger than the supplied filled expression. -/
theorem filled_subterm_le {τ x : O} (ht : IsE1 τ) (xb : τ≤x)
    (f : O → Code) (fe : ∀ p, val (f p)=p) (fv : ∀ p, Valid (f p))
    (fz : ∀ p, peak (f p)=0) {c : Code} (At : AtBase τ c) (v : Deep c)
    (s : Sub (baseΩ τ) 0 x (val c)) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=x ∧ termLength d≤termLength (subst f c) := by
  have L := baseLadder ht
  have here : ∀ (c : Code), Deep c → x=val c →
      ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=x ∧ termLength d≤termLength (subst f c) := by
    intro c w e
    obtain ⟨q,p⟩ := subst_preserves fe fv c
    exact ⟨subst f c,p (deep_valid w),subst_closed fz c,q.trans e.symm,le_rfl⟩
  induction c with
  | hole p =>
    exact ((s.le_of_lt_Omega L At).trans_lt At).not_ge xb |>.elim
  | sum a b ia ib =>
    change Sub (baseΩ τ) 0 x (val a+val b) at s
    rcases s.add_cases L with e | ha | hb
    · exact here _ v e
    · obtain ⟨d,vd,zd,ed,ld⟩ := ia At.1 v.1 ha
      exact ⟨d,vd,zd,ed,ld.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨d,vd,zd,ed,ld⟩ := ib At.2 v.2 hb
      exact ⟨d,vd,zd,ed,ld.trans (Nat.le_add_left _ _)⟩
  | theta t k c ih =>
    obtain ⟨rfl,At⟩ := At
    change Sub (baseΩ t) 0 x (thetaLim (baseΩ t) k (val c)) at s
    rcases s.app_cases L v.2.1 with e | ⟨_,hc⟩
    · exact here _ v e
    · obtain ⟨d,vd,zd,ed,ld⟩ := ih At v.2.2 hc
      have vv := (subst_preserves fe fv c).1
      by_cases z : val c=0
      · have nz : x≠0 := ((L.pos 0).trans_le xb).ne'
        have lt : val c<baseΩ t 0 := by rw [z]; exact L.pos 0
        have zz : x≤0 := (hc.le_of_lt_Omega L lt).trans_eq z
        exact (nz (le_antisymm zz zero_le)).elim
      · have z' : val (subst f c)≠0 := fun e => z (vv.symm.trans e)
        exact ⟨d,vd,zd,ed,ld.trans (by simp [subst,termLength,z'])⟩

/-- Second bar branch: the preceding genuine localization point lies inside
the argument (or is the base), so it strictly shortens the given resolved source. -/
theorem bar_localization_decrease {τ β : O} (ht : IsE1 τ) (T : IsTheta0 (baseΩ τ) β)
    (lb : τ<β) (nfirst : ¬ BarFirst (baseΩ τ) β) (f : O → Code)
    (fe : ∀ p, val (f p)=p) (fv : ∀ p, Valid (f p)) (fz : ∀ p, peak (f p)=0)
    {c : Code} (At : AtBase τ c) (v : Deep c) (ec : val c=arg0 (baseΩ τ) β) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=bar (baseΩ τ) β ∧
      termLength d<termLength (.theta τ 0 (subst f c)) := by
  let Ω := baseΩ τ
  let L := baseLadder ht
  obtain ⟨hd,_,eq⟩ := T.spec L
  have b0 : val c≠0 := by
    intro z
    rw [←ec,z,thetaLim_zero L,baseΩ_zero] at eq
    exact lb.ne eq
  have b0' : val (subst f c)≠0 := fun z => b0 ((subst_preserves fe fv c).1.symm.trans z)
  have size : termLength (.theta τ 0 (subst f c))=termLength (subst f c)+4 := by simp [termLength,b0']
  let j : ℕ := locLen Ω β-1
  have μ : 1≤locLen Ω β := one_le_locLen L T lb
  have jlt : j<locLen Ω β := by dsimp [j]; omega
  have jbar : bar Ω β=loc Ω β j := bar_of_not_first nfirst
  rcases Nat.eq_zero_or_pos j with z | jp
  · have w : bar Ω β=τ := by rw [jbar,z,loc_zero]; rfl
    exact ⟨baseAtom τ,baseAtom_valid ht,rfl,(baseAtom_value ht).trans w.symm,
      by rw [baseAtom_length,size]; omega⟩
  · have q := loc_mem_PSet L T jp
    have jl := loc_lt_of_lt_locLen L T jlt
    have S : Sub Ω 0 (loc Ω β j) (thetaLim Ω 0 (val c)) := by
      rw [ec,eq]; exact q.1
    have si := (S.app_cases L (ec.symm ▸ hd)).resolve_left (fun h => jl.ne (h.trans (by rw [ec,eq])))
    obtain ⟨d,vd,zd,ed,ld⟩ := filled_subterm_le ht q.2.2.1 f fe fv fz At v si.2
    exact ⟨d,vd,zd,ed.trans jbar.symm,ld.trans_lt (by rw [size]; omega)⟩

/-- The homogeneous actual argument needed in the localization branch is
available from the very TLim witness for its collapse domain. -/
theorem bar_localization_witness {τ β : O} (ht : IsE1 τ) (T : IsTheta0 (baseΩ τ) β)
    (lb : τ<β) (nfirst : ¬ BarFirst (baseΩ τ) β) :
    ∃ c d : Code, Valid c ∧ Valid d ∧ peak c=0 ∧ peak d=0 ∧
      val c=β ∧ val d=bar (baseΩ τ) β ∧ termLength d<termLength c := by
  obtain ⟨hd,hT,eq⟩ := T.spec (baseLadder ht)
  obtain ⟨arg,At,v,e⟩ := raw_at ht hT
  let f : O → Code := fun p => Classical.choose (LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_closed_ordinal p)
  have F (p : O) : Deep (f p) ∧ peak (f p)=0 ∧ val (f p)=p :=
    Classical.choose_spec (LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_closed_ordinal p)
  have fe (p : O) := (F p).2.2
  have fv (p : O) := deep_valid (F p).1
  have fz (p : O) := (F p).2.1
  obtain ⟨d,vd,zd,ed,ld⟩ := bar_localization_decrease ht T lb nfirst f fe fv fz At v e
  obtain ⟨ev,w⟩ := subst_preserves fe fv arg
  refine ⟨.theta τ 0 (subst f arg),d,⟨ht,?_,w (deep_valid v)⟩,vd,subst_closed fz arg,zd,?_,ed,ld⟩
  · rw [ev,e]; exact ((lt_thetaLimSup_iff_TLim (k := 0) (baseLadder ht)).1 hd).2
  · simp only [val,ev,e,eq]

private theorem encode_app_val (l r : List Atom) : val (encode (l++r))=val (encode l)+val (encode r) := by
  induction l with
  | nil => simp [encode,val]
  | cons a l ih => simp [encode,val,ih,add_assoc]

private theorem encode_app_len (l r : List Atom) :
    termLength (encode (l++r))=termLength (encode l)+termLength (encode r) := by
  induction l with
  | nil => simp [encode,termLength]
  | cons a l ih => simp [encode,termLength,ih,add_assoc]

private theorem dvd_prefix {p : Atom} (vp : Valid p.code) (l : List Atom)
    (H : ∀ a∈l, Valid a.code ∧ p.value≤a.value) : p.value ∣ val (encode l) := by
  induction l with
  | nil => exact dvd_zero _
  | cons a l ih =>
    have q := H a (by simp)
    obtain ⟨u,eu⟩ := principal_dvd_of_le (Atom.principal vp) (Atom.pos vp).ne'
      (Atom.principal q.1) (Atom.pos q.1).ne' q.2
    obtain ⟨v,ev⟩ := ih fun a ha => H a (List.mem_cons_of_mem _ ha)
    exact ⟨u+v,by change a.value+val (encode l)=_; rw [mul_add,←eu,←ev]⟩

private theorem encode_valid_closed {l : List Atom} (g : Good l) :
    Valid (encode l) ∧ peak (encode l)=0 := by
  induction l with
  | nil => exact ⟨trivial,rfl⟩
  | cons a l ih =>
    have m := g a (by simp)
    obtain ⟨v,z⟩ := ih (fun x hx => g x (List.mem_cons_of_mem _ hx))
    exact ⟨⟨m.1,v⟩,by simp [encode,peak,m.2.1,z]⟩

/-- First bar branch: remove exactly one surviving normal summand from η.
The checked prefix has the actual semantic value preE. -/
theorem bar_first_decrease {τ β : O} (ht : IsE1 τ) (T : IsTheta0 (baseΩ τ) β)
    (first : BarFirst (baseΩ τ) β) {D : Code} (vD : Valid D) (zD : peak D=0)
    (eD : val D=argD (baseΩ τ) β) (η : List Atom) (g : Good η) (h : Desc η)
    (eη : val (encode η)=argE (baseΩ τ) β) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=bar (baseΩ τ) β ∧
      termLength d<termLength (.theta τ 0 (.sum D (encode η))) := by
  let Ω := baseΩ τ
  let L := baseLadder ht
  obtain ⟨_,_,_,_,_,_,hd' ,_⟩ := first_data L T first
  cases η using List.reverseRecOn with
  | nil =>
    exact (first.1 eη.symm).elim
  | append_singleton l p =>
    have gp := g p (by simp)
    have pl := Atom.pos gp.1
    have ev : argE Ω β=val (encode l)+p.value := by
      rw [←eη,encode_app_val]; simp [encode,val,Atom.value]
    have isS : IsLastSplit (val (encode l)) p.value (argE Ω β) :=
      ⟨ev,Atom.principal gp.1,pl.ne',dvd_prefix gp.1 l fun a ha =>
        ⟨(g a (List.mem_append_left _ ha)).1,(List.pairwise_append.1 h).2.2 a ha p (by simp)⟩⟩
    have pre : val (encode l)=preE Ω β := by simp [preE,lastSplit_eq isS]
    have pre_eq : val (.sum D (encode l))=argD Ω β+preE Ω β := by rw [val,eD,pre]
    have nn : val (.sum D (encode (l++[p])))≠0 := by
      rw [val,eη]
      exact ((pos_iff_ne_zero.2 first.1).trans_le le_add_self).ne'
    have part : 0<termLength p.code := by
      change 0 < (if val p.arg=0 then 1 else termLength p.arg+4)
      split <;> omega
    have lp : termLength (encode (l++[p]))=termLength (encode l)+termLength p.code := by
      rw [encode_app_len]; simp [encode,termLength]
    obtain ⟨vl,zl⟩ := encode_valid_closed (fun a ha => g a (List.mem_append_left _ ha))
    refine ⟨.theta τ 0 (.sum D (encode l)),⟨ht,?_,vD,vl⟩,
      by simp [peak,zD,zl],?_,?_⟩
    · rw [pre_eq]; exact ((lt_thetaLimSup_iff_TLim (k := 0) L).1 hd').2
    · change thetaLim Ω 0 (val (.sum D (encode l)))=bar Ω β
      rw [pre_eq,bar_of_first first]
    · simp only [termLength,if_neg nn]
      split <;> omega


/-- Both bar branches for an arbitrary real principal term above its base,
with actual compatible source syntax constructed in each branch. -/
theorem bar_decrease {τ β : O} (ht : IsE1 τ) (T : IsTheta0 (baseΩ τ) β) (lb : τ<β) :
    ∃ c d : Code, Valid c ∧ Valid d ∧ peak c=0 ∧ peak d=0 ∧
      val c=β ∧ val d=bar (baseΩ τ) β ∧ termLength d<termLength c := by
  let Ω := baseΩ τ
  let L := baseLadder ht
  by_cases first : BarFirst Ω β
  · obtain ⟨D,vD,zD,eD⟩ := LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_closed_ordinal (argD Ω β)
    obtain ⟨R,vR,zR,eR⟩ := LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_closed_ordinal (argE Ω β)
    obtain ⟨h,g,e,_⟩ := normalize_data (deep_valid vR) zR
    have er := e.trans eR
    obtain ⟨d,vd,zd,ed,ld⟩ := bar_first_decrease ht T first (deep_valid vD) zD eD _ g h er
    obtain ⟨vr,zr⟩ := encode_valid_closed g
    obtain ⟨_,_,dom,_,eq,_,_,_⟩ := first_data L T first
    refine ⟨.theta τ 0 (.sum D (encode (normalize R))),d,?_,vd,by simp [peak,zD,zr],zd,?_,ed,ld⟩
    · exact ⟨ht,by rw [val,eD,er]; exact ((lt_thetaLimSup_iff_TLim (k := 0) L).1 dom).2,deep_valid vD,vr⟩
    · change thetaLim Ω 0 (val D+val (encode (normalize R)))=β
      rw [eD,er,eq]
  · exact bar_localization_witness ht T lb first

end
end LogicUnity.CrossRepo.Wilken2021W36BarMeasure

#print axioms LogicUnity.CrossRepo.Wilken2021W36BarMeasure.filled_subterm_le
#print axioms LogicUnity.CrossRepo.Wilken2021W36BarMeasure.bar_localization_decrease
#print axioms LogicUnity.CrossRepo.Wilken2021W36BarMeasure.bar_localization_witness
#print axioms LogicUnity.CrossRepo.Wilken2021W36BarMeasure.bar_first_decrease
#print axioms LogicUnity.CrossRepo.Wilken2021W36BarMeasure.bar_decrease
