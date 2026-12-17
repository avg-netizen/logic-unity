import LogicUnity.CrossRepo.Wilken2021W34LogMeasure
import LogicUnity.CrossRepo.Wilken2021W32IotaMeasure

namespace LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure
open Ordinal Order Set
open scoped Classical Ordinal Cardinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open LogicUnity.CrossRepo.Wilken2021W34LogMeasure

noncomputable section

/-- Guard every θ with its genuine limiting domain, not just a regular-cardinal cutoff. -/
def Deep : Code → Prop
  | .hole _ => True
  | .sum l r => Deep l ∧ Deep r
  | .theta t k c => IsE1 t ∧ val c < thetaLimSup (baseΩ t) (k+1) ∧ Deep c

theorem deep_valid {c : Code} (h : Deep c) : Valid c := by
  induction c with
  | hole => trivial
  | sum l r il ir => exact ⟨il h.1,ir h.2⟩
  | theta t k c ih =>
    exact ⟨h.1,((lt_thetaLimSup_iff_TLim (k := k) (baseLadder h.1)).1 h.2.1).2,ih h.2.2⟩

private theorem parse_deep {t x : O} (ht : IsE1 t) {m : ℕ} (h : TLim (baseΩ t) m x) :
    ∃ c, Deep c ∧ val c=x ∧ peak c<baseΩ t m := by
  induction h with
  | @lowΩ x hx => exact ⟨.hole x,trivial,rfl,hx⟩
  | @add x y _ _ ix iy =>
    obtain ⟨a,va,ea,pa⟩ := ix
    obtain ⟨b,vb,eb,pb⟩ := iy
    exact ⟨.sum a b,⟨va,vb⟩,by simp [val,ea,eb],max_lt pa pb⟩
  | @high k y hk h2 hy ih =>
    obtain ⟨c,vc,ec,pc⟩ := ih
    have dd := TLim_dom (baseLadder ht) hy hk h2
    exact ⟨.theta t k c,⟨ht,ec.symm ▸ dd,vc⟩,by simp [val,ec],pc⟩

theorem parse_deep_at {t x : O} (ht : IsE1 t) (hx : x < infOp t) :
    ∃ c, Deep c ∧ val c=x ∧ peak c<t := by
  have hc := hx.trans (infOp_lt_baseΩ_one ht)
  have T := (TLim_zero_iff_lt_oneInf (baseLadder ht) hc).2
    (show x<oneInf (baseΩ t) from hx)
  exact parse_deep ht T

private def replaceDeep (t p : O) : Code :=
  if h : t≤p ∧ p < infOp t ∧ IsE1 t then Classical.choose (parse_deep_at h.2.2 h.2.1) else .hole p

private theorem replaceDeep_data (t p : O) : Deep (replaceDeep t p) ∧ val (replaceDeep t p)=p := by
  unfold replaceDeep
  split
  · rename_i h
    have q := Classical.choose_spec (parse_deep_at h.2.2 h.2.1)
    exact ⟨q.1,q.2.1⟩
  · exact ⟨trivial,rfl⟩

private theorem replaceDeep_peak {t p : O} (ht : IsE1 t) (hp : p < infOp t) :
    peak (replaceDeep t p)<t := by
  unfold replaceDeep
  split
  · rename_i q
    exact (Classical.choose_spec (parse_deep_at q.2.2 q.2.1)).2.2
  · rename_i q
    exact not_le.1 (fun h => q ⟨h,hp,ht⟩)

private theorem subst_deep {f : O → Code} (v : ∀ p, Deep (f p) ∧ val (f p)=p) {c : Code}
    (h : Deep c) : Deep (subst f c) ∧ val (subst f c)=val c := by
  induction c with
  | hole p => exact v p
  | sum l r il ir =>
    obtain ⟨hl,el⟩ := il h.1
    obtain ⟨hr,er⟩ := ir h.2
    exact ⟨⟨hl,hr⟩,by simp [subst,val,el,er]⟩
  | theta t k c ih =>
    obtain ⟨hc,ev⟩ := ih h.2.2
    exact ⟨⟨h.1,ev.symm ▸ h.2.1,hc⟩,by simp [subst,val,ev]⟩

private theorem subst_peak_lt {f : O → Code} {c : Code} {z b : O}
    (h : peak c≤z) (s : ∀ p≤z, peak (f p)<b) : peak (subst f c)<b := by
  induction c with
  | hole p => exact s p h
  | sum l r il ir => exact max_lt (il ((le_max_left _ _).trans h)) (ir ((le_max_right _ _).trans h))
  | theta a k c ih => exact ih h

theorem deep_close {c : Code} (hc : Deep c) : ∃ d, Deep d ∧ peak d=0 ∧ val d=val c := by
  suffices H : ∀ p : O, ∀ c : Code, peak c=p → Deep c → ∃ d, Deep d ∧ peak d=0 ∧ val d=val c by
    exact H _ c rfl hc
  intro p
  induction p using Ordinal.lt_wf.induction with
  | h p ih =>
    intro c eq hc
    rcases eq_zero_or_pos (peak c) with z | nz
    · exact ⟨c,hc,z,rfl⟩
    let t := floorBase (peak c)
    let d := subst (replaceDeep t) c
    obtain ⟨vd,ed⟩ := subst_deep (replaceDeep_data t) hc
    have bp : peak d<t := subst_peak_lt le_rfl
      (fun _ h => replaceDeep_peak (floorBase_IsE1 _) (h.trans_lt (floorBase_cover _)))
    obtain ⟨e,ve,ze,ee⟩ := ih _ ((bp.trans_le (floorBase_le nz)).trans_eq eq) d rfl vd
    exact ⟨e,ve,ze,ee.trans ed⟩

theorem deep_closed_ordinal (x : O) : ∃ c, Deep c ∧ peak c=0 ∧ val c=x := by
  obtain ⟨c,v,e,_⟩ := parse_deep_at (floorBase_IsE1 x) (floorBase_cover x)
  obtain ⟨d,w,z,q⟩ := deep_close v
  exact ⟨d,w,z,q.trans e⟩

private theorem push_sub {a x : Atom} {l : List Atom} (h : x∈push a l) : x=a ∨ x∈l := by
  cases l with
  | nil => simpa [push] using h
  | cons b l =>
    rw [push] at h
    split at h
    · exact .inr h
    · exact List.mem_cons.1 h

private theorem append_sub {x : Atom} {l r : List Atom} (h : x∈appendNormal l r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact .inr h
  | cons a l ih =>
    rcases push_sub h with rfl | hx
    · exact .inl (by simp)
    · rcases ih hx with hl | hr
      · exact .inl (List.mem_cons_of_mem _ hl)
      · exact .inr hr

private theorem deep_encode {l : List Atom} : Deep (encode l) ↔ ∀ x∈l, Deep x.code := by
  induction l with | nil => simp [encode,Deep] | cons a l ih => simp [encode,Deep,ih]

theorem normalize_deep {c : Code} (h : Deep c) (z : peak c=0) : Deep (encode (normalize c)) := by
  induction c with
  | hole => trivial
  | sum a b ia ib =>
    have za := le_antisymm ((le_max_left _ _).trans_eq z) zero_le
    have zb := le_antisymm ((le_max_right _ _).trans_eq z) zero_le
    apply deep_encode.2
    intro x hx
    rcases append_sub hx with hm | hm
    · exact deep_encode.1 (ia h.1 za) x hm
    · exact deep_encode.1 (ib h.2 zb) x hm
  | theta t k c ih =>
    have e := (normalize_data (deep_valid h.2.2) z).2.2.1
    exact ⟨⟨h.1,e.symm ▸ h.2.1,ih h.2.2 z⟩,trivial⟩

private theorem omega1_le_card {t : O} (ht : IsE1 t) : (ω₁ : O)≤baseΩ t 1 := by
  let L := baseLadder ht
  rw [←L.card_ord 0,←Cardinal.ord_aleph,Cardinal.ord_le_ord]
  exact Cardinal.aleph_one_le_iff.2 (L.aleph0_lt 0)

private theorem baseAtom_deep {a : O} (h : IsE1 a) : Deep (baseAtom a) :=
  ⟨h,(baseLadder h).pos 1 |>.trans (Omega_lt_thetaLimSup (baseLadder h) 0),trivial⟩

private theorem log_eps {a : O} (ha : IsEps a) : log ω a=a := by
  conv_lhs => rw [←show ω^a=a from ha,log_opow one_lt_omega0]

/-- In a countable tail, a principal atom is either an epsilon (log leaves
the atom intact) or a genuine level-zero non-epsilon (log shortens it). -/
theorem log_atom {p : Atom} (h : Deep p.code) (z : peak p.code=0) (small : p.value<ω₁) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=log ω p.value ∧ termLength d≤termLength p.code := by
  by_cases ep : IsEps p.value
  · exact ⟨p.code,deep_valid h,z,(log_eps ep).symm,le_rfl⟩
  let L := baseLadder h.1
  have k0 : p.k=0 := by
    by_contra nz
    exact small.not_ge ((omega1_le_card h.1).trans
      ((L.strictMono.monotone (by omega)).trans (Omega_le_thetaLim L _ _)))
  rcases p with ⟨a,k,c⟩
  change k=0 at k0
  subst k
  change (IsE1 a ∧ val c<thetaLimSup (baseΩ a) 1 ∧ Deep c) at h
  have cs : val c<baseΩ a 1 := by
    by_contra x
    exact ep ((thetaLim_epsilon_iff (baseLadder h.1) h.2.1).2 (le_of_not_gt x)).1
  by_cases c0 : val c=0
  · have pval : val (.theta a 0 c)=a := by rw [val,c0,thetaLim_zero (baseLadder h.1),baseΩ_zero]
    have a1 : a=1 := h.1.resolve_right fun ea => by
      apply ep
      change IsEps (val (.theta a 0 c))
      rw [pval]
      exact ea
    refine ⟨.hole 0,trivial,rfl,?_,Nat.zero_le _⟩
    change 0=log ω (val (.theta a 0 c))
    rw [pval,a1,log_one_right]
  · obtain ⟨d,_,vd,_,zd,_,_,_,e,_,_,_,lt,_⟩ := low_theta_logs h.1 (deep_valid h.2.2) z c0 cs
    exact ⟨d,vd,zd,e,lt.le⟩

private theorem encode_append_val (l r : List Atom) : val (encode (l++r))=val (encode l)+val (encode r) := by
  induction l with
  | nil => simp [encode,val]
  | cons p l ih => simp [encode,val,ih,add_assoc]

private theorem encode_append_len (l r : List Atom) :
    termLength (encode (l++r))=termLength (encode l)+termLength (encode r) := by
  induction l with
  | nil => simp [encode,termLength]
  | cons p l ih => simp [encode,termLength,ih,add_assoc]

private theorem encode_last_dvd {p : Atom} (vp : Valid p.code) (l : List Atom)
    (h : ∀ a∈l, Valid a.code ∧ p.value≤a.value) : p.value∣val (encode l) := by
  induction l with
  | nil => exact dvd_zero _
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨u,eu⟩ := principal_dvd_of_le (Atom.principal vp) (Atom.pos vp).ne'
      (Atom.principal ha.1) (Atom.pos ha.1).ne' ha.2
    obtain ⟨v,ev⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨u+v,by change a.value+val (encode l)=_; rw [mul_add,←eu,←ev]⟩

theorem logend_countable {c : Code} (h : Deep c) (z : peak c=0) (small : val c<ω₁) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=logend (val c) ∧ termLength d≤termLength c := by
  obtain ⟨D,G,E,S⟩ := normalize_data (deep_valid h) z
  have V : ∀ p∈normalize c, Deep p.code := deep_encode.1 (normalize_deep h z)
  generalize eq : normalize c = l at D G E S V
  cases l using List.reverseRecOn with
  | nil =>
    have e : val c=0 := by simpa [encode,val] using E.symm
    exact ⟨.hole 0,trivial,rfl,by simp [val,e,logend],Nat.zero_le _⟩
  | append_singleton l p =>
    have pv := (G p (by simp)).1
    have pp := Atom.pos pv
    have E' : val c=val (encode l)+p.value := by
      rw [←E,encode_append_val]
      simp [encode,val,Atom.value]
    have ps : p.value<ω₁ := (le_add_self.trans_eq E'.symm).trans_lt small
    obtain ⟨d,vd,zd,ed,sd⟩ := log_atom (V p (by simp)) (G p (by simp)).2.1 ps
    have sp : IsLastSplit (val (encode l)) p.value (val c) :=
      ⟨E',Atom.principal pv,pp.ne',encode_last_dvd pv l fun a ha =>
        ⟨(G a (List.mem_append_left _ ha)).1,(List.pairwise_append.1 D).2.2 a ha p (by simp)⟩⟩
    have c0 : val c≠0 := (pp.trans_le (le_add_self.trans_eq E'.symm)).ne'
    refine ⟨d,vd,zd,?_,?_⟩
    · rw [ed,logend,if_neg c0,lastSplit_eq sp]
    · rw [encode_append_len] at S
      exact sd.trans (by simp [encode,termLength] at S; omega)
    
theorem zeta_countable {Ω : ℕ → O} {β : O} {c : Code} (h : Deep c) (z : peak c=0)
    (e : val c=argE Ω β) (small : val c<ω₁) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ val d=zetaDeg Ω β ∧ termLength d≤termLength c := by
  unfold zetaDeg
  split
  · exact ⟨.hole 0,trivial,rfl,rfl,Nat.zero_le _⟩
  · obtain ⟨d,v,q,r,s⟩ := logend_countable h z small
    exact ⟨d,v,q,r.trans (congrArg logend e),s⟩

/-- The actual countable epsilon λ-branch can always be transported to a
strictly shorter resolved representative, even when its ordinal increases. -/
theorem countable_lambda_decrease {τ β : O} (ht : IsE1 τ) (ct : τ<ω₁)
    (e : IsEps β) (l : τ<β) (u : β < infOp τ) :
    ∃ c d : Code, Valid c ∧ Valid d ∧ peak c=0 ∧ peak d=0 ∧
       val c=β ∧ val d=lambdaOp (baseΩ τ) (baseΩ β) β ∧ termLength d+4≤termLength c := by
  let Ω := baseΩ τ
  let L := baseLadder ht
  let B := baseLadder (.inr e)
  have A := evalTheta ht (epsP₁₉ e) l.le u
  have I : baseΩ β 0<oneInf Ω := u
  obtain ⟨ad, _, av⟩ := A.spec L
  have D0 : argD Ω β≠0 := by
    intro z
    have ze := argD_add_argE (Ω := Ω) β
    rw [z,zero_add] at ze
    have E : IsEps (thetaLim Ω 0 (arg0 Ω β)) := by rw [av]; exact e
    have T : Ω 0 < thetaLim Ω 0 (arg0 Ω β) := by rw [av]; exact l
    have aq := (thetaLim_epsilon_iff L ad).1 ⟨E,T⟩
    have q : argE Ω β < Ω 1 := mod_lt _ (L.pos 1).ne'
    rw [ze] at q
    exact q.not_ge aq
  obtain ⟨n,y,i⟩ := IT.total L B I (by simpa using l.le) (argD_mem_TRestr L A)
  change IT Ω (baseΩ β) n (argD Ω β) y at i
  have yq := iotaT_eq L B I i
  obtain ⟨p,q,vp,vq,zp,zq,ep,eq,lp⟩ :=
    LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.iota_code_transport ht (.inr e) u i
  obtain ⟨r,vr,zr,er⟩ := deep_closed_ordinal (argE Ω β)
  have sz : val r<ω₁ := by rw [er]; exact (argE_lt_self L A).trans (u.trans (infOp_lt_omega1 ht ct))
  obtain ⟨s,vs,zs,es,ls⟩ := zeta_countable vr zr er sz
  let c := Code.theta τ 0 (.sum p r)
  let d := Code.sum q s
  have ar : val (.sum p r)=arg0 Ω β := by rw [val,ep,er,argD_add_argE]
  have x0 : val (.sum p r)≠0 := by
    rw [val,ep,er]; exact ((pos_iff_ne_zero.2 D0).trans_le le_self_add).ne'
  refine ⟨c,d,?_,⟨vq,vs⟩,by simp [c,peak,zp,zr],by simp [d,peak,zq,zs],?_,?_,?_⟩
  · exact ⟨ht,ar.symm ▸ ((lt_thetaLimSup_iff_TLim L).1 ad).2,⟨vp,deep_valid vr⟩⟩
  · change thetaLim Ω 0 (val (.sum p r))=β
    rw [ar,av]
  · change val q+val s=lambdaOp Ω (baseΩ β) β
    rw [eq,es,lambdaOp_of_eps D0,yq]
  · change termLength (.sum q s)+4≤termLength (.theta τ 0 (.sum p r))
    simp only [termLength,if_neg x0,lp]
    omega

end
end LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure


#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_valid
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.parse_deep_at
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_close
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.deep_closed_ordinal
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.normalize_deep
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.log_atom
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.logend_countable
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.zeta_countable
#print axioms LogicUnity.CrossRepo.Wilken2021W35LambdaMeasure.countable_lambda_decrease
