import LogicUnity.Lanes.AstraA8.Frontier
namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

abbrev Color := ℕ→Bool
def dest (r : R) (x : ℕ) := r.1.getD (r.1.idxOf x+r.2) 0

/-- A source is active. A moved name and its destination have the same
color. Only the move to the lower cut can have active color. -/
def Ink (C : Color) (r : R) :=
  C (src r)=true ∧ (3≤hd r → ∀ x∈r.1, x<cutLo r →
    C (dest r x)=C x ∧ (C x=true → dest r x=cutLo r))

def Paint (C : Color) (P : Pat) := ∀ t∈P, Ink C t
def Colored (P : Pat) := Valid P ∧ Clean P ∧ ∃ C, Paint C P

variable {r : R} {i n m : ℕ} {C L : Color} {f : ℕ→ℕ} {S : ℕ→Prop}
    {P Q Z B : Pat}

theorem src_lt (t : RowAt i r) : src r<fromEnd r.1 2 := by
  unfold src
  split
  · exact fromEnd_strict t.increasing (by decide) (by decide) t.nontrivial
  · rw [t.own]; have := cuts t; omega

theorem hd_le (t : RowAt i r) {x : ℕ} (mem : x∈r.1) : hd r≤x := by
  have asc := t.increasing
  unfold hd
  cases h : r.1 with
  | nil => rw [h] at mem; contradiction
  | cons y l =>
    rw [h] at mem asc
    rcases List.mem_cons.mp mem with e|e
    · exact e.ge
    · exact ((List.pairwise_cons.mp asc).1 _ e).le

theorem band_entry (t : RowAt i r) {x : ℕ} (mem : x∈r.1) (low : x<cutLo r) :
    apEntry r.1 r.2 x=some (dest r x) := by
  have b := cuts t
  have le := hd_le t mem
  unfold apEntry
  erw [if_neg (show ¬cutHi r<x by omega),if_neg (not_lt.mpr le),if_pos low,if_pos mem]
  rfl

theorem dest_mem (t : RowAt i r) (h : 3≤hd r) {x : ℕ} (mem : x∈r.1) (low : x<cutLo r) :
    dest r x∈r.1 ∧ dest r x<fromEnd r.1 2 := by
  have bd := cuts t
  have hc : 3≤cutLo r := h.trans (head_le_cut t.increasing t.step_fits)
  have d : Dom r x := fun _=>⟨_,band_entry t mem low⟩
  have hi := (act_ren t h).low d (by omega)
  rw [act_eq t (band_entry t mem low)] at hi
  refine ⟨?_,by rw [t.own]; omega⟩
  have lo := act_band t d (hd_le t mem)
  rw [act_eq t (band_entry t mem low)] at lo
  unfold dest at lo ⊢
  by_cases k : r.1.idxOf x+r.2<r.1.length
  · rw [List.getD_eq_getElem _ _ k]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ (by omega)] at lo
    omega

theorem Ink.transport (a : Ink C r) (t : RowAt i r) (F : Ren n m S f)
    (s : ∀ x∈r.1,S x) (same : ∀ x∈r.1, x<fromEnd r.1 2 → L (f x)=C x) :
    Ink L (mapRow f r) := by
  have hs := s _ (head_mem t)
  have hc := s _ (end_mem (k:=r.2+2) (by omega) t.step_fits)
  constructor
  · rw [F.src r hs,same _ (src_mem t) (src_lt t)]
    exact a.1
  intro b y hy lt
  have h : 3≤hd r := by
    rw [F.head] at b
    by_contra! no
    rw [F.fix _ (by omega)] at b
    omega
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have lo : cutLo (mapRow f r)=f (cutLo r) := F.last _ _
  rw [lo] at lt
  have low := (F.cmp (s x hx) hc).mp lt
  have h' : x<cutLo r := low
  obtain ⟨u,v⟩ := dest_mem t h hx h'
  have de : dest (mapRow f r) (f x)=f (dest r x) := by
    simp only [dest,mapRow,F.idx (s _ hx) r.1 s,F.get]
  rw [de,lo,same _ u v,same _ hx (by rw [t.own]; have := cuts t; omega)]
  exact ⟨(a.2 h x hx h').1,fun z=>congrArg f ((a.2 h x hx h').2 z)⟩

theorem Paint.sub (a : Paint C P) (b : Q⊆P) : Paint C Q := fun _ h=>a _ (b h)

theorem Ink.change (a : Ink C r) (t : RowAt i r) (same : ∀ x,x < i →L x=C x) :
    Ink L r := by
  have h := src_lt t
  rw [t.own] at h
  constructor
  · rw [same _ h,a.1]
  intro b x hx low
  have hi := (dest_mem t b hx low).2
  rw [t.own] at hi
  rw [same _ hi,same x (by have := cuts t; omega)]
  exact a.2 b x hx low

/-- Paint a transported interval by pulling back its internal addresses. -/
theorem paint_append (w : Valid Q) (q : Paint L Q) (v : Valid P) (p : Paint C P)
    (sub : B⊆P) (F : Ren n Q.length S f) (s : OnRows S B)
    (same : ∀ x, S x → x≤n → L (f x)=C x) :
    ∃ J, Paint J (Q++B.map (mapRow f)) ∧ ∀ x,x≤Q.length→J x=L x := by
  let J : Color := fun x=>if x≤Q.length then L x else C (x-(Q.length-n))
  have stay : ∀ x,x≤Q.length→J x=L x := fun _ h=>if_pos h
  refine ⟨J,?_,stay⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨j,fit,rfl⟩ := List.getElem_of_mem h
    exact (q _ h).change (w.rows _ fit) (fun _ l=>stay _ (by omega))
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi⟩ := row_mem v (sub hu)
  apply (p u (sub hu)).transport hi F (s _ hu)
  intro x hx _
  by_cases l : x≤n
  · exact (stay _ (F.low (s _ hu x hx) l)).trans (same _ (s _ hu x hx) l)
  · have := F.le
    rw [F.shift _ (by omega)]
    simp [J,show ¬x+(Q.length-n)≤Q.length by omega]

theorem Ink.respect (t : RowAt i r) (a : Ink C r) (h : 3≤hd r) {x : ℕ} (s : Dom r x)
    (l : x<cutLo r) :
    C (act r x)=C x ∧ (C x=true → act r x≤cutLo r) := by
  have b := cuts t
  by_cases u : x<hd r
  · have e : act r x=x := by
      apply act_eq t
      unfold apEntry
      erw [if_neg (show ¬cutHi r<x by omega),if_pos u]
    rw [e]
    exact ⟨rfl,fun _=>l.le⟩
  have hx : x∈r.1 := by
    obtain ⟨y,hy⟩ := s l
    unfold apEntry at hy
    erw [if_neg (show ¬cutHi r<x by omega),if_neg u,if_pos l] at hy
    split at hy
    · assumption
    · contradiction
  rw [act_eq t (band_entry t hx l)]
  exact ⟨(a.2 h _ hx l).1,fun z=>((a.2 h _ hx l).2 z).le⟩

theorem colored_copy (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z)
    (p : Paint C Z) (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (same : ∀ x, Dom r x → x<cutLo r → C (act r x)=C x) :
    Colored (Z++(spanRows Z r).map (mapRow (act r))) := by
  have t := rowAt_last v
  have lo : 3≤cutLo r := h.trans (head_le_cut t.increasing t.step_fits)
  have F : Ren (cutLo r-1) Z.length (Dom r) (act r) := act_ren t h
  obtain ⟨J,a,_⟩ := paint_append vz p vz p (fun _ h=>sub_span h) F fit.dom
    (fun _ dx l=>same _ dx (by omega))
  exact ⟨copied_valid v (copied_of_fits v h fit),clean_copied v c h fit,J,a⟩

theorem paint_blocks {p : ℕ} (v : Valid (P++B)) (u : Paint C (P++B))
    (a : 3≤p) (e : P.length+1=p) (k : ℕ)
    (w : Valid (P++RawTransientClosure.copies p B k)) :
    ∃ J, Paint J (P++RawTransientClosure.copies p B k) ∧ ∀ x,x<p→J x=C x := by
  induction k with
  | zero =>
    simp only [RawTransientClosure.copies,List.append_nil]
    exact ⟨C,u.sub (List.subset_append_left ..),fun _ _=>rfl⟩
  | succ k ih =>
    let Q := P++RawTransientClosure.copies p B k
    have len : Q.length=P.length+B.length*k := by simp [Q,RawTransientClosure.copies_len]
    rw [RawTransientClosure.copies,←List.append_assoc] at w ⊢
    have low : base<+:Q := List.prefix_of_prefix_length_le w.starts
      (List.prefix_append ..) (by change 2≤Q.length; omega)
    have vq := w.prefix low (List.prefix_append ..)
    obtain ⟨L,ql,fix⟩ := ih vq
    have F : Ren (p-1) Q.length (fun _=>True) (sh p (B.length*k)) := by
      rw [len,show P.length=p-1 by omega]
      exact shift_ren a _
    obtain ⟨J,pj,st⟩ := paint_append vq ql v u (List.subset_append_right ..) F
      (fun _ _ _ _=>trivial) (fun x _ l=>by rw [sh,if_pos (by omega)]; exact fix _ (by omega))
    exact ⟨J,pj,fun _ l=>(st _ (by omega)).trans (fix _ l)⟩

theorem colored_pre (u : Colored Q) (e : P<+:Q) (b : base<+:P) : Colored P := by
  obtain ⟨v,c,C,p⟩ := u
  exact ⟨v.prefix b e,clean_pre c e,C,p.sub e.subset⟩

theorem colored_step (u : Colored P) (go : StepR rawStep Q P) : Colored Q := by
  obtain ⟨k,hk⟩ := go
  obtain ⟨v,c,C,p⟩ := u
  have w := raw_call_valid v hk
  have size : 2<P.length := by
    have lo := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case,show P.length=2 by omega]) hk
  have vz := v.dropLast size
  have pre := colored_pre (Q:=P) ⟨v,c,C,p⟩ (List.dropLast_prefix P) vz.starts
  cases e : Raw.case P with
  | zero => exact (step_zero e hk).elim
  | del => rwa [step_del e hk]
  | successor => rwa [step_succ e hk]
  | limit =>
    obtain ⟨Y,a,rfl,pa,le⟩ := limit_node v e
    rw [List.dropLast_concat] at vz pre
    rw [node_step v pa le] at hk
    cases hk
    have len : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
    have split := List.take_append_drop (a-1) Y
    have pp : Paint C Y := p.sub (List.subset_append_left ..)
    obtain ⟨J,hJ,_⟩ := paint_blocks (split.symm ▸ vz) (split.symm ▸ pp) pa len _ w
    exact ⟨w,clean_blocks (split.symm ▸ pre.2.1) (split.symm ▸ vz) pa len _,J,hJ⟩
  | M =>
    rcases nil_or_last P with rfl|⟨Z,r,rfl⟩
    · simp at size
    rw [List.dropLast_concat] at vz pre
    have t := rowAt_last v
    have a : 3≤hd r := by
      rcases c r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i,j,rfl⟩|⟨q,i,j,pa,rfl⟩|h
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact h.1
    have co : copied (Z++[r])≠none := by
      intro no
      unfold Raw.case at e
      rw [if_neg size.ne',if_pos no] at e
      contradiction
    have fit := fits_of_copy v a co
    rw [step_M e (m_run v pre.2.1 a fit) hk]
    exact colored_copy v vz pre.2.1 (p.sub (List.subset_append_left ..)) a fit
      (fun _ dx l=>((p r (by simp)).respect t a dx l).1)

theorem colored_closed : Closed Colored := ⟨colored_pre, colored_step⟩

theorem colored_ranked (u : Colored P) : Ranked P := by
  apply (clean_iff_lateClosure colored_closed).mpr _ P u.1 u.2.1 u
  intro Z t vz v c d h e jump
  obtain ⟨_,_,C,p⟩ := d
  obtain ⟨q,hq,l,late,_⟩ := jump
  have co : copied (Z++[t])≠none := by
    intro no
    unfold Raw.case at e
    rw [if_neg (by have := vz.base_len; simp; omega),if_pos no] at e
    contradiction
  obtain ⟨i,hi⟩ := row_mem vz (sub_span hq)
  have dx := (fits_of_copy v h co).dom _ hq _ (src_mem hi)
  have mu := (p t (by simp)).respect (rowAt_last v) h dx l
  exact (not_lt.mpr (mu.2 (p q (List.mem_append_left _ (sub_span hq))).1) late).elim

/-- A final transient may even move active sources strictly beyond the cut,
provided the old coloring is respected. -/
theorem top_ranked (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z)
    (p : Paint C Z) (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (same : ∀ x, Dom r x → x<cutLo r → C (act r x)=C x) : Ranked (Z++[r]) := by
  obtain ⟨α,a⟩ := colored_ranked (colored_copy v vz c p h fit same)
  exact ⟨α,.trans (high_case v h fit) (m_run v c h fit) a⟩

#print axioms colored_closed
#print axioms colored_ranked
#print axioms top_ranked

/-! The minimal coloring is computable. A parameter is forced active
precisely by a source occurrence or a move onto a source. -/

def forced (P : Pat) (x : ℕ) : Bool :=
  decide (∃ r∈P, src r=x ∨
    (3≤hd r ∧ x∈r.1 ∧ x<cutLo r ∧ dest r x=cutLo r))

theorem forced_le (p : Paint C P) (x : ℕ) (h : forced P x=true) : C x=true := by
  unfold forced at h
  obtain ⟨r,hr,e⟩ := of_decide_eq_true h
  rcases e with e|⟨b,m,l,e⟩
  · rw [←e]; exact (p _ hr).1
  rw [←((p _ hr).2 b x m l).1,e,←show src r=cutLo r from if_neg (not_lt.mpr b)]
  exact (p _ hr).1

theorem paint_forced (p : Paint C P) : Paint (forced P) P := by
  intro r hr
  have s : forced P (src r)=true := decide_eq_true ⟨r,hr,.inl rfl⟩
  refine ⟨s,?_⟩
  intro b x hx l
  obtain ⟨col,act⟩ := (p _ hr).2 b x hx l
  have hit : forced P x=true → dest r x=cutLo r := fun h=>act (forced_le p _ h)
  refine ⟨?_,hit⟩
  by_cases e : dest r x=cutLo r
  · have a : forced P x=true := decide_eq_true ⟨r,hr,.inr ⟨b,hx,l,e⟩⟩
    rw [a,e,←show src r=cutLo r from if_neg (not_lt.mpr b),s]
  · have l1 : forced P x≠true := fun h=>e (hit h)
    have l2 : forced P (dest r x)≠true := fun h=>e (act (col ▸ forced_le p _ h))
    simp [Bool.not_eq_true _ |>.mp l1,Bool.not_eq_true _ |>.mp l2]

instance (t : R) : Decidable (Nice t) := by
  let i := fromEnd t.1 2
  let j := fromEnd t.1 1
  let p := fromEnd t.1 3
  apply decidable_of_iff (t=([0,1,2,i,j],2) ∨
    (3≤p ∧ t=([0,1,2,p,i,j],3)) ∨ (3≤hd t ∧ suitable t.1=false))
  constructor
  · rintro (h|⟨l,h⟩|h)
    · exact .inl ⟨i,j,h⟩
    · exact .inr (.inl ⟨p,i,j,l,h⟩)
    · exact .inr (.inr h)
  · rintro (⟨u,v,rfl⟩|⟨q,u,v,l,rfl⟩|h)
    · exact .inl rfl
    · exact .inr (.inl ⟨l,rfl⟩)
    · exact .inr (.inr h)

instance (P : Pat) : Decidable (Clean P) := by unfold Clean; infer_instance
instance (C : Color) (t : R) : Decidable (Ink C t) := by unfold Ink; infer_instance
instance (C : Color) (P : Pat) : Decidable (Paint C P) := by unfold Paint; infer_instance
instance (P : Pat) : Decidable (Colored P) := by
  apply decidable_of_iff (OmegaLinedSeeds.patternSyntax P=true ∧ Clean P ∧ Paint (forced P) P)
  exact ⟨fun ⟨v,c,p⟩=>⟨valid_iff_syntax.mpr v,c,_,p⟩,
    fun ⟨v,c,_,p⟩=>⟨valid_iff_syntax.mp v,c,paint_forced p⟩⟩

#print axioms paint_forced
end LogicUnity.Lanes.AstraA8
