import LogicUnity.Lanes.AstraA7.Erase

namespace LogicUnity.Lanes.AstraA7.Erase
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier Band

def read (P : Pat) (i : ℕ) := P.getD i ([],0)
def Away (i x : ℕ) := x< i ∨ i+1<x
def Quiet (i : ℕ) (r : R) := ∀ x∈r.1, Away i x

/-- i is zero-based. The last two owners in the triple are i and i+1. -/
def Three (P : Pat) (i : ℕ) :=
  2≤ i ∧ ∃ a b : ℕ,
    read P (i-2)=([a,b,i-1,i],1) ∧
    read P (i-1)=([a,b,i-1,i,i+1],2) ∧
    read P i=([a,b,i-1,i,i+1,i+2],2)

def Safe (P : Pat) :=
  ∀ i, i<P.length → mark (read P i) →
    Three P i ∧ ∀ j, i<j → j<P.length → Quiet i (read P j)

theorem read_left {P : Pat} (D : Pat) {i : ℕ} (h : i<P.length) :
    read (P++D) i=read P i := List.getD_append _ _ _ _ h

theorem read_at {P : Pat} (v : Valid P) {i : ℕ} (h : i<P.length) :
    RowAt (i+1) (read P i) := by
  rw [read,List.getD_eq_getElem _ _ h]
  exact v.rows _ _

theorem Safe.left {P D : Pat} (s : Safe (P++D)) : Safe P := by
  intro i hi m
  obtain ⟨⟨h,a,b,e,f,g⟩,q⟩ := s i (by simp;omega) (by rw [read_left _ hi];exact m)
  rw [read_left _ (by omega)] at e f g
  refine ⟨⟨h,a,b,e,f,g⟩,fun j ij hj=>?_⟩
  rw [←read_left D hj]
  exact q j ij (by simp;omega)

theorem snoc {P : Pat} {t : R} (s : Safe P) (nt : ¬mark t)
    (q : ∀ i, i<P.length → mark (read P i) → Quiet i t) : Safe (P++[t]) := by
  have e : read (P++[t]) P.length=t := by simp [read]
  intro i hi m
  simp only [List.length_append,List.length_singleton] at hi
  have h : i<P.length := by
    by_contra b
    rw [show i=P.length by omega,e] at m; contradiction
  rw [read_left _ h] at m
  obtain ⟨⟨u,a,b,x,y,z⟩,later⟩ := s i h m
  refine ⟨⟨u,a,b,?_,?_,?_⟩,?_⟩
  · rw [read_left _ (by omega),x]
  · rw [read_left _ (by omega),y]
  · rw [read_left _ h,z]
  intro j ij hj
  by_cases jp : j<P.length
  · rw [read_left _ jp]; exact later j ij jp
  simp only [List.length_append,List.length_singleton] at hj
  rw [show j=P.length by omega,e]
  exact q _ h m

theorem Three.map {P Q : Pat} {i d : ℕ} (s : Three P i) (f : ℕ→ℕ)
    (up : ∀ x, i-1≤x → x≤ i+2 → f x=x+d)
    (go : ∀ j, i-2≤j → j≤ i → read Q (j+d)=mapRow f (read P j)) :
    Three Q (i+d) := by
  obtain ⟨h,a,b,e,g,l⟩ := s
  refine ⟨by omega,f a,f b,?_,?_,?_⟩
  · rw [show i+d-2=i-2+d by omega,go _ le_rfl (by omega),e]
    simp only [mapRow,List.map_cons,List.map_nil,up _ le_rfl (by omega),
      up i (by omega) (by omega),show i-1+d=i+d-1 by omega]
  · rw [show i+d-1=i-1+d by omega,go _ (by omega) (by omega),g]
    simp only [mapRow,List.map_cons,List.map_nil,up _ le_rfl (by omega),
      up i (by omega) (by omega),up (i+1) (by omega) (by omega),
      show i-1+d=i+d-1 by omega,show i+1+d=i+d+1 by omega]
  · rw [go _ (by omega) le_rfl,l]
    simp only [mapRow,List.map_cons,List.map_nil,up _ le_rfl (by omega),
      up i (by omega) (by omega),up (i+1) (by omega) (by omega),up (i+2) (by omega) le_rfl,
      show i-1+d=i+d-1 by omega,show i+1+d=i+d+1 by omega,show i+2+d=i+d+2 by omega]

theorem Three.keep {P Q : Pat} {i : ℕ} (s : Three P i)
    (go : ∀ j, j≤ i → read Q j=read P j) : Three Q i := by
  obtain ⟨h,a,b,e,g,l⟩ := s
  exact ⟨h,a,b,(go _ (by omega)).trans e,(go _ (by omega)).trans g,(go _ le_rfl).trans l⟩

theorem mark_map (f : ℕ→ℕ) (r : R) : mark (mapRow f r) ↔ mark r := by simp [mark,mapRow]

private theorem remapped {t r w : R} (h : remap t r=some w) :
    let f := fun x=>(apEntry t.1 t.2 x).getD 0
    w=mapRow f r ∧ ∀ x∈r.1, apEntry t.1 t.2 x=some (f x) := by
  intro f
  obtain ⟨u,cp,rfl⟩ := Option.map_eq_some_iff.mp h
  have rel := ap_rel cp
  have eq (x : ℕ) (hx : x∈r.1) : apEntry t.1 t.2 x=some (f x) := by
    obtain ⟨i,h,e⟩ := List.getElem_of_mem hx
    have e' := rel.get h (by rw [←rel.length_eq]; exact h)
    change apEntry t.1 t.2 r.1[i]=some _ at e'
    rw [e] at e'
    simp [f,e']
  refine ⟨?_,eq⟩
  unfold ap at cp
  split at cp
  · contradiction
  rw [optMap_eq_map eq] at cp
  rw [←Option.some.inj cp]
  rfl


theorem end_mem {s : Row} {l : ℕ} (pos : 0<l) (h : l≤s.length) :
    fromEnd s l∈s := by
  rw [fromEnd,List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem Safe.last {Z : Pat} {t : R} (s : Safe (Z++[t])) {i : ℕ}
    (hi : i<Z.length) (m : mark (read Z i)) : Quiet i t := by
  have h := (s i (by simp;omega) (by rw [read_left _ hi]; exact m)).2 Z.length hi (by simp)
  simpa [read] using h

private theorem cut_away {Z : Pat} {t : R} (s : Safe (Z++[t]))
    (tag : RowAt (Z.length+1) t) {i : ℕ} (hi : i<Z.length) (m : mark (read Z i)) :
    Away i (cutLo t) :=
  s.last hi m _ (end_mem (by omega) tag.step_fits)

theorem copied_safe {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (s : Safe (Z++[t])) (cp : copied (Z++[t])=some Q) : Safe Q := by
  obtain ⟨B,rfl,bl,items⟩ := copy_schedule v st cp
  have tag := rowAt_last v
  obtain ⟨cd,dn⟩ := cuts tag
  have pos : 0<cutLo t := by
    by_contra h
    have z : fromEnd t.1 (t.2+2)<1 := Nat.lt_succ_of_le (le_of_not_gt h)
    unfold copied at cp
    rw [List.getLast?_concat] at cp
    obtain ⟨u,l⟩ := t
    simp [copiedWith,z] at cp
  let d := Z.length+1-cutLo t
  have dd : d+cutLo t=Z.length+1 := by unfold d;omega
  let f (x : ℕ) := (apEntry t.1 t.2 x).getD 0
  have go (j : ℕ) (jl : cutLo t-1≤j) (jh : j+1<cutHi t) :
      read (Z++B) (j+d)=mapRow f (read Z j) ∧
      ∀ x∈(read Z j).1, apEntry t.1 t.2 x=some (f x) := by
    have fit : j+d-Z.length<B.length := by omega
    have r := remapped (items _ fit).1
    rw [show cutLo t-1+(j+d-Z.length)=j by omega] at r
    rw [read,List.getD_append_right _ _ _ _ (by omega),List.getD_eq_getElem _ _ fit]
    exact r
  have up (x : ℕ) (l : cutLo t≤x) (h : x≤cutHi t) : f x=x+d := by
    unfold f
    rw [entry_affine tag.increasing tag.step_fits l h,tag.own,Option.getD_some]
    unfold cutLo at dd; omega
  intro i hi m
  rw [List.length_append] at hi
  by_cases old : i<Z.length
  · rw [read_left _ old] at m
    obtain ⟨tr,q⟩ := s.left i old m
    have quiet := s.last old m
    have skip := cut_away s tag old m
    refine ⟨tr.keep (fun _ _=>read_left _ (by omega)),?_⟩
    intro j ij hj y hy
    by_cases orig : j<Z.length
    · rw [read_left _ orig] at hy
      exact q _ ij orig _ hy
    rw [List.length_append] at hj
    have step := go (j-d) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : d≤j)] at step
    rw [step.1] at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have hit := step.2 x hx
    by_cases small : x<t.1.headD 0
    · have fixed : f x=x := by
        unfold apEntry at hit
        split at hit
        · contradiction
        exact (Option.some.inj hit).symm
      rw [fixed]
      have lt := small.trans_le (head_le_cut tag.increasing tag.step_fits)
      change x<cutLo t at lt
      by_cases earlier : cutLo t< i
      · exact .inl (by omega)
      unfold Away at skip
      exact q _ (by omega) (by omega) x hx
    by_cases low : x<cutLo t
    · have eq : f x=t.1.getD (t.1.idxOf x+t.2) 0 := by
        unfold apEntry at hit
        change x<fromEnd t.1 (t.2+2) at low
        rw [if_neg (show ¬fromEnd t.1 (t.2+1)<x from not_lt.mpr (low.le.trans cd.le)),
          if_neg small,if_pos low] at hit
        split at hit
        · exact (Option.some.inj hit).symm
        contradiction
      rw [eq]
      by_cases fit : t.1.idxOf x+t.2<t.1.length
      · rw [List.getD_eq_getElem _ _ fit]; exact quiet _ (List.getElem_mem _)
      rw [List.getD_eq_default _ _ (by omega)]
      exact .inl (by have := tr.1; omega)
    have hi' : x≤cutHi t := by
      by_contra bad
      rw [apEntry,if_pos (show fromEnd t.1 (t.2+1)<x from lt_of_not_ge bad)] at hit
      contradiction
    rw [up x (by omega) hi']
    exact .inr (by omega)
  let k := i-d
  have kd : k+d=i := by unfold k; omega
  have ks : cutLo t-1≤k := by omega
  have ke : k+1<cutHi t := by omega
  have orig := (go k ks ke).1
  rw [kd] at orig
  rw [orig,mark_map] at m
  obtain ⟨tr,q⟩ := s.left k (by omega) m
  have skip := cut_away s tag (by omega) m
  unfold Away at skip
  have h2 := tr.1
  constructor
  · rw [←kd]
    exact tr.map f (fun x _ _=>up x (by omega) (by omega)) (fun j _ _=>(go j (by omega) (by omega)).1)
  intro j ij hj y hy
  rw [List.length_append] at hj
  have step := go (j-d) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d≤j)] at step
  rw [step.1] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have free := q (j-d) (by omega) (by omega) x hx
  have hit := step.2 x hx
  have apK : apEntry t.1 t.2 k=some i := by
    rw [entry_affine tag.increasing tag.step_fits (show cutLo t≤k by omega) (show k≤cutHi t by omega)
      ,tag.own]
    unfold cutLo at dd; congr 1; omega
  rcases free with l|r
  · exact .inl (apEntry_strict tag.increasing tag.step_pos tag.step_fits l hit apK)
  have apK' : apEntry t.1 t.2 (k+1)=some (i+1) := by
    rw [entry_affine tag.increasing tag.step_fits (show cutLo t≤k+1 by omega) ke.le,tag.own]
    unfold cutLo at dd; congr 1; omega
  exact .inr (apEntry_strict tag.increasing tag.step_pos tag.step_fits r apK' hit)
#print axioms copied_safe

open RawCompletionLocality

private theorem safe_chain {P : Pat} (v : Valid P) {i : ℕ}
    (q : ∀ j, i<j → j<P.length → Quiet i (read P j)) (l k x : ℕ)
    (a : Away i x) (fit : x≤P.length) : ∀ y∈chainXs P l k x, Away i y := by
  induction k generalizing x with
  | zero => simpa [chainXs] using a
  | succ k ih =>
    rw [chainXs]
    split
    · rename_i hx
      have small := predecessor_lt v (by omega : 0<x) fit
      have next : Away i (predecessor P x) := by
        rcases a with h|h
        · exact .inl (by omega)
        exact q (x-1) (by omega) (by omega) _ (end_mem (by decide : 0<3)
          (read_at v (show x-1<P.length by omega)).nontrivial)
      exact List.forall_mem_cons.mpr ⟨a,ih (predecessor P x) next (small.le.trans fit)⟩
    · simpa using a

private theorem safe_faces {i k : ℕ} {S : Row} {r : R} (ik : i<k)
    (q : Quiet i r) (qs : ∀ x∈S,Away i x) :
    ∀ u∈compBlock r (k+1) S, Quiet i u := by
  have aux (T : Row) (sub : ∀ x∈T,x∈S) (m : ℕ) :
      ∀ x∈completedCore r T ++ List.range' (k+1+1) m, Away i x := by
    intro x hx
    simp only [completedCore,List.mem_append,List.mem_range'] at hx
    rcases hx with ((h|h)|h)|h
    · exact q x (List.mem_of_mem_take h)
    · exact qs x (sub x h)
    · exact q x (List.mem_of_mem_drop ((List.dropLast_sublist _).subset h))
    · exact .inr (by omega)
  intro u hu
  simp only [compBlock,List.mem_append,List.mem_map,List.mem_singleton] at hu
  rcases hu with ⟨m,_,rfl⟩|rfl
  · exact aux _ (fun _ h=>List.mem_of_mem_take h) _
  · exact aux S (fun _ h=>h) _

private theorem before_mark {P : Pat} (v : Valid P) {k i : ℕ}
    (atK : k<P.length) (su : suitable P[k].1=true)
    (ne : inserted P (gapLo P[k]) (gapHi P[k])≠[])
    (h : Three P i) (ki : k< i) : k< i-2 := by
  obtain ⟨h,a,b,e,g,_⟩ := h
  have sk : suitable (read P k).1=true := by rw [read,List.getD_eq_getElem _ _ atK];exact su
  by_contra bad
  have near : k=i-2 ∨ k=i-1 := by omega
  rcases near with rfl'|rfl'
  · rw [rfl',e] at sk
    simp [suitable] at sk
  have idK : P[k]=([a,b,i-1,i,i+1],2) :=
    (List.getD_eq_getElem _ _ atK).symm.trans (by change read P k=_;rw [rfl',g])
  apply ne
  change Triv P P[k]
  apply triv_of_predecessor (gap_bounds (v.rows _ atK) su).1
  rw [idK]
  change fromEnd (read P (i-1-1)).1 3≤b
  rw [show i-1-1=i-2 by omega,e]
  exact le_rfl

theorem full_safe {P : Pat} (v : Valid P) (s : Safe P) {k : ℕ}
    (hk : k<P.length) (su : suitable P[k].1=true) : Safe (fullcomp P (k+1)) := by
  let r := P[k]
  let T := inserted P (gapLo r) (gapHi r)
  let S := T.insertionSort (·≤·)
  have e : fullcomp P (k+1)=comp P (k+1) T := by
    rw [fullcomp,Nat.add_sub_cancel,List.getElem?_eq_getElem hk]; rfl
  rw [e]
  by_cases emp : T=[]
  · simpa [emp,comp] using s
  rw [splice_relation k (List.getElem?_eq_getElem hk) emp]
  let Q := splice P k r S
  have ne : S≠[] := by
    have len : S.length=T.length := (List.perm_insertionSort ..).length_eq
    exact List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil emp; omega)
  have earlier (j : ℕ) (small : j<k) : read Q j=read P j := get_splice_earlier hk small r S
  have mid (j : ℕ) (l : k≤j) (h : j≤k+S.length) : read Q j∈compBlock r (k+1) S := by
    rw [show j=k+(j-k) by omega,read,get_splice_body hk r S (by omega)]
    rw [List.getD_eq_getElem _ _ (by rw [comp_block_length];omega)]
    exact List.getElem_mem _
  have later (j : ℕ) (kj : k<j) (bound : j<P.length) :
      read Q (j+S.length)=mapRow (bump (k+1) S.length) (read P j) :=
    get_splice_later kj bound r S
  have len : Q.length=P.length+S.length := by
    simp only [Q,splice,List.length_append,List.length_drop,List.length_map,List.length_take,
      comp_block_length];omega
  change Safe Q
  intro i hi m
  by_cases small : i<k
  · rw [earlier i small] at m
    obtain ⟨tr,q⟩ := s i (by omega) m
    refine ⟨tr.keep (fun j _=>earlier j (by omega)),?_⟩
    intro j ij hj
    by_cases l : j<k
    · rw [earlier _ l]; exact q j ij (by omega)
    by_cases b : j≤k+S.length
    · have quiet : Quiet i r := by
        have t := q k small hk
        rwa [read,List.getD_eq_getElem _ _ hk] at t
      apply safe_faces small quiet _ _ (mid j (by omega) b)
      intro x hx
      have inT : x∈T := (List.perm_insertionSort ..).mem_iff.mp hx
      have tag := v.rows k hk
      have gap := (gap_bounds tag su).2.1
      have high : Away i (gapHi r) := quiet _ (by
        rw [gapHi,List.getD_eq_getElem _ _ (by have := tag.step_fits; unfold r;omega)]
        exact List.getElem_mem _)
      exact safe_chain v q (gapLo r) (gapHi r) (gapHi r) high (by unfold r;omega) x
        (List.mem_of_mem_drop ((List.dropLast_sublist _).subset inT))
    have eq := later (j-S.length) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : S.length≤j)] at eq
    rw [eq]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have a := q (j-S.length) (by omega) (by omega) x hx
    unfold Away at a ⊢
    unfold bump
    split <;> omega
  by_cases b : i≤k+S.length
  · have high := faces_high r _ ne (suitable_size (v.rows k hk) su).2 _ (mid i (by omega) b)
    have := m.2
    omega
  let u := i-S.length
  have ui : u+S.length=i := by unfold u; omega
  have eq := later u (by omega) (by omega)
  rw [ui] at eq
  rw [eq,mark_map] at m
  obtain ⟨tr,q⟩ := s u (by omega) m
  have far := before_mark v hk su emp tr (by omega)
  constructor
  · rw [←ui]
    apply tr.map (bump (k+1) S.length)
    · intro x l _
      exact if_pos (by omega)
    exact fun j _ _=>later j (by omega) (by omega)
  intro j ij hj
  have eq' := later (j-S.length) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : S.length≤j)] at eq'
  rw [eq']
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have ax := q (j-S.length) (by omega) (by omega) x hx
  unfold Away at ax ⊢
  unfold bump
  split <;> omega
#print axioms full_safe

private theorem safe_fold {P : Pat} (v : Valid P) (s : Safe P) (ks : List ℕ)
    (ord : List.Pairwise (· > ·) ks)
    (live : ∀ k∈ks,∃ h : k<P.length,suitable P[k].1=true) :
    Safe (ks.foldl (fun X k=>fullcomp X (k+1)) P) := by
  induction ks generalizing P with
  | nil => exact s
  | cons i ks ih =>
    obtain ⟨hi,su⟩ := live i (by simp)
    obtain ⟨vv,pre,len⟩ := fullcomp_post v hi su
    rw [List.foldl_cons]
    apply ih vv (full_safe v s hi su) (List.pairwise_cons.mp ord).2
    intro j hj
    obtain ⟨hj',sj⟩ := live j (by simp [hj])
    have ji := (List.pairwise_cons.mp ord).1 j hj
    have e := pre.getElem (show j<(P.take i).length by simp; omega)
    rw [List.getElem_take] at e
    rw [e] at sj
    exact ⟨hj'.trans_le len,sj⟩

theorem safe_M {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable (Z++[t]))
    (s : Safe (Z++[t])) (run : M (Z++[t])=some Q) : Safe Q := by
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp run
  have vc := copied_valid v cp
  have sc := copied_safe v (stable_prefix v st (List.prefix_append ..)) s cp
  apply safe_fold vc sc
  · exact List.pairwise_lt_range.reverse.sublist (List.filter_sublist ..)
  · intro i hi
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    have h := List.mem_range.mp (List.mem_reverse.mp a)
    exact ⟨h,by rwa [List.getD_eq_getElem _ _ h] at b⟩

private theorem safe_iter {P Q : Pat} {a m : ℕ} (v : Valid P) (st : Stable P)
    (s : Safe P) (lo : 0<a) (hi : a≤P.length)
    (q : ∀ i, i<P.length → mark (read P i) → Away i a)
    (e : Eiter a m P=some Q) : Safe Q := by
  induction m generalizing P with
  | zero => exact Option.some.inj e ▸ s
  | succ m ih =>
    obtain ⟨D,cp,f⟩ := Option.bind_eq_some_iff.mp e
    have vv := valid_snoc v (expansionTag_at hi)
    have ss : Safe (P++[expansionTag a P.length]) := by
      apply snoc s (by simp [mark,expansionTag])
      intro i h u x hx
      have free := q i h u
      simp [expansionTag] at hx
      unfold Away at free ⊢
      omega
    have sc := copied_safe vv st ss cp
    obtain ⟨W,eW,vW,len⟩ := estep_total v lo hi
    obtain rfl := Option.some.inj (cp.symm.trans eW)
    apply ih vW (Estep_stable v st lo hi cp) sc (by omega) _ f
    intro i h u
    by_cases b : i<P.length
    · obtain ⟨B,rfl,_⟩ := copy_schedule vv st cp
      rw [read_left _ b] at u
      exact q i b u
    by_cases lt : a< i
    · exact .inl lt
    have tag : cutLo (expansionTag a P.length)=a := rfl
    obtain ⟨B,rfl,bl,items⟩ := copy_schedule vv st cp
    have il : i=P.length := by omega
    subst i
    rw [read,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      List.getD_eq_getElem _ _ (by simp only [List.length_append] at h;omega)] at u
    have first := (remapped (items 0 (by simp only [List.length_append] at h; omega)).1).1
    rw [first,mark_map,tag,Nat.add_zero] at u
    have bad := q (a-1) (by omega) u
    unfold Away at bad; omega

theorem safe_E {P Q : Pat} {m : ℕ} (v : Valid P) (st : Stable P)
    (s : Safe P) (lim : case P=.limit) (e : E P m=some Q) : Safe Q := by
  obtain ⟨Z,a,rfl,lo,hi⟩ := RawTransientClosure.limit_node v lim
  rw [E_concat] at e
  have he : fromEnd (nodeRow a (Z.length+1)).1 3=a := by
    rw [nodeRow,if_neg (by omega)];rfl
  rw [he] at e
  have vz := v.dropLast (by rw [List.length_append];omega)
  rw [List.dropLast_concat] at vz
  apply safe_iter vz (stable_prefix v st (List.prefix_append ..)) s.left (by omega) hi _ e
  intro i h u
  exact s.last h u a (by simp [nodeRow,show a≠0 by omega])

#print axioms safe_M
#print axioms safe_E
end LogicUnity.Lanes.AstraA7.Erase
