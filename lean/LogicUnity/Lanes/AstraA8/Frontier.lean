import LogicUnity.Lanes.AstraA8.Attach
namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {D : Pat→Prop} {H B Z : Pat} {r : R}

theorem repeat_acc (cl : Closed D) (v : Valid (H++B)) (c : Clean (H++B)) (a : A (H++B))
    (b : base<+:H) (k : ℕ)
    (w : Valid (H++RawTransientClosure.copies (H.length+1) B k))
    (d : D (H++RawTransientClosure.copies (H.length+1) B k))
    (early : ∀ t∈B,src t≤H.length→¬Bad D (src t) (hd t)) :
    A (H++RawTransientClosure.copies (H.length+1) B k) := by
  have lo : 3≤H.length+1 := Nat.succ_le_succ b.length_le
  induction k with
  | zero => simpa [RawTransientClosure.copies] using acc_pre v c a b (List.prefix_append ..)
  | succ k ih =>
    let K := H++RawTransientClosure.copies (H.length+1) B k
    have e : H++RawTransientClosure.copies (H.length+1) B (k+1)=
        K++B.map (mapRow (sh (H.length+1) (B.length*k))) := (List.append_assoc ..).symm
    have ck := clean_blocks c v lo rfl (k+1)
    rw [e] at w d ck ⊢
    have bk : base<+:K := b.trans (List.prefix_append ..)
    have ak := ih (w.prefix bk (List.prefix_append ..)) (cl.pre d (List.prefix_append ..) bk)
    have fr : Ren H.length K.length (fun _=>True) (sh (H.length+1) (B.length*k)) := by
      simp only [K,List.length_append,RawTransientClosure.copies_len]
      exact shift_ren lo _
    apply attach (E:=fun p h=>∃ t∈B,src t=p ∧ hd t=h ∧ p≤H.length) cl fr b bk ak _ v c a _ w ck d
    · rintro _ _ ⟨t,ht,rfl,rfl,hp⟩
      obtain ⟨i,hi⟩ := row_mem v (List.mem_append_right H ht)
      have := hd_src hi
      rw [sh,if_pos (by omega),sh,if_pos (by omega)]
      exact early t ht hp
    · exact ⟨fun _ _ _ _=>trivial,fun t ht h=>⟨t,ht,rfl,rfl,h⟩⟩

theorem limit_local (cl : Closed D) {p i j : ℕ} (pa : 3≤p)
    (v : Valid (Z++[([0,1,2,p,i,j],3)])) (vz : Valid Z) (c : Clean Z)
    (d : D (Z++[([0,1,2,p,i,j],3)])) (a : A Z)
    (early : ∀ t∈Z.drop (p-1),src t<p→¬Bad D (src t) (hd t)) : A (Z++[([0,1,2,p,i,j],3)]) := by
  refine Acc.intro _ ?_
  rintro Y ⟨k,hk⟩
  obtain ⟨le,run⟩ := node_run pa v k
  rw [run] at hk
  cases hk
  have b : base<+:Z.take (p-1) := List.prefix_of_prefix_length_le vz.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_; omega)
  have l : (Z.take (p-1)).length+1=p := by rw [List.length_take]; omega
  have w := raw_call_valid v run
  have dy := cl.step d ⟨k,run⟩
  have ans := repeat_acc (B:=Z.drop (p-1)) cl (by rwa [List.take_append_drop])
    (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop]) b (2^(k+1))
    (by rwa [l]) (by rwa [l]) (fun q h lq=>early q h (by omega))
  rwa [l] at ans

theorem limit_acc (cl : Closed D) {p i j : ℕ} (pa : 3≤p)
    (v : Valid (Z++[([0,1,2,p,i,j],3)])) (vz : Valid Z) (c : Clean Z)
    (d : D (Z++[([0,1,2,p,i,j],3)])) (a : A Z)
    (early : ∀ q,q<p→∀ h,¬Bad D q h) : A (Z++[([0,1,2,p,i,j],3)]) :=
  limit_local cl pa v vz c d a (fun _ _ l=>early _ l _)

theorem m_acc (cl : Closed D) (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z)
    (d : D (Z++[r])) (a : A Z) (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (safe : ∀ t∈spanRows Z r, src t<cutLo r →
      ¬Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t)) : A (Z++[r]) := by
  have t := rowAt_last v
  have l : 3≤cutLo r := h.trans (head_le_cut t.increasing t.step_fits)
  have b := cuts t
  let H := Z.take (cutLo r-1)
  have bh : base<+:H := List.prefix_of_prefix_length_le vz.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_; omega)
  have len : H.length=cutLo r-1 := by rw [List.length_take]; omega
  have pfx : H++spanRows Z r<+:Z := by
    unfold H spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have source := bh.trans (List.prefix_append H (spanRows Z r))
  have F : Ren H.length Z.length (Dom r) (act r) := by rw [len]; exact act_ren t h
  refine Acc.intro _ ?_
  rintro Y ⟨k,hk⟩
  have w := raw_call_valid v hk
  have dy := cl.step d ⟨k,hk⟩
  have eq := step_M (high_case v h fit) (m_run v c h fit) hk
  subst Y
  apply attach_exact (E:=fun p b sig=>∃ t∈spanRows Z r,
      src t<cutLo r ∧ src t=p ∧ hd t=b ∧ stamp t=sig)
    cl F bh vz.starts a _ (vz.prefix source pfx) (clean_pre c pfx)
    (acc_pre vz c a source pfx) _ w (clean_copied v c h fit) dy
  · rintro _ _ _ ⟨q,hq,lt,rfl,rfl,rfl⟩
    exact safe _ hq lt
  · exact ⟨fit.dom,fun q hq le=>⟨q,hq,by omega,rfl,rfl,rfl⟩⟩

def cost (p b : ℕ) := if b=p then 0 else b

theorem descent {t : R} {i j : ℕ} (a : RowAt i r) (h : 3≤hd r) (u : RowAt j t)
    (sup : ∀ x∈t.1,Dom r x) (l : src t<cutLo r)
    (cap : act r (src t)≤cutLo r) :
    act r (src t)<cutLo r ∨
      (act r (src t)=cutLo r ∧ cost (cutLo r) (act r (hd t))<cost (cutLo r) (hd r)) := by
  rcases cap.eq_or_lt with e|e
  · have d := sup _ (src_mem u)
    have lo : hd r≤src t := by
      by_contra! b
      have bd := cuts a
      have ex : act r (src t)=src t := by
        apply act_eq a
        unfold apEntry
        erw [if_neg (show ¬cutHi r<src t by omega),if_pos b]
      omega
    refine .inr ⟨e,?_⟩
    rcases (hd_src u).eq_or_lt with same|small
    · rw [same,e]; unfold cost; split_ifs <;> omega
    have hd' := sup _ (head_mem u)
    have lt := (act_ren a h).lt hd' d small
    obtain ⟨fix,low⟩ := external (b:=cutLo r-1) a (by omega) hd' (by omega)
    unfold cost; split_ifs <;> omega
  · exact .inl e

/-- A bad transported limit must return through the old gap, or through
a strictly intermediate image of an earlier parameter. -/
def Return (D : Pat→Prop) (Z : Pat) (r : R) (p : ℕ) :=
  (∃ u∈Z.drop (p-1), cutLo r≤src u ∧ src u<p ∧ Bad D (src u) (hd u)) ∨
  (∃ x, Dom r x ∧ x<cutLo r ∧ cutLo r<act r x ∧ act r x<p)

theorem gap_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    {t : R} (l : src t<cutLo r)
    (jump : cutLo r<act r (src t)) (zero : hd t=0)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : Return D Z r (act r (src t)) := by
  have a := rowAt_last v
  have hc : 3≤cutLo r := h.trans (head_le_cut a.increasing a.step_fits)
  have bd := cuts a
  have F := act_ren a h
  obtain ⟨B,u,su,_,_,s,_,vx,_,_,se,he,vw,vy,cy,dy,_,aw,fail⟩ := follow
  let W := Z++B.map (mapRow (act r))
  let q := mapRow (act r) u
  change src q=_ at se
  change hd q=_ at he
  change Valid W at vw
  change Valid (W++[q]) at vy
  change Clean (W++[q]) at cy
  change D (W++[q]) at dy
  change ¬ A (W++[q]) at fail
  rw [zero,F.fix 0 (by decide)] at he
  have nice := cy q (by simp) (by rw [(rowAt_last vy).own]; have := vw.base_len; omega)
  obtain ⟨i,j,eq⟩ : ∃ i j,q=([0,1,2,act r (src t),i,j],3) := by
    rcases nice with ⟨i,j,eq⟩|⟨p,i,j,_,eq⟩|hi
    · rw [eq] at se; change 2=_ at se; omega
    · rw [eq] at se; change p=_ at se
      exact ⟨i,j,by rw [eq,se]⟩
    · omega
  rw [eq] at vy dy fail
  have bound : act r (src t)≤Z.length := by
    have st := s u (by simp) _ (src_mem (rowAt_last vx))
    rw [su] at st
    exact F.low st (by omega)
  by_contra no
  apply fail
  apply limit_local cl (by omega) vy vw (clean_pre cy (List.prefix_append ..)) dy aw
  intro w hw lt bad
  unfold W at hw
  rw [List.drop_append_of_le_length (by omega)] at hw
  rcases List.mem_append.mp hw with old|new
  · by_cases low : src w<cutLo r
    · exact early _ low _ bad
    exact no (.inl ⟨w,old,by omega,lt,bad⟩)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp new
  obtain ⟨j,uz⟩ := row_mem vx
    (List.mem_append_left _ (List.mem_append_right _ hz))
  have sup := s z (List.mem_append_left _ hz)
  have ez := F.src z (sup _ (head_mem uz))
  rw [ez] at lt bad
  rw [F.head] at bad
  have low : src z<cutLo r := by
    by_contra! b
    rw [F.shift _ (by omega)] at lt
    omega
  by_cases cap : act r (src z)≤cutLo r
  · rcases descent a h uz sup low cap with e|⟨e,costlt⟩
    · exact early _ e _ bad
    rw [e] at bad
    exact small _ costlt bad
  exact no (.inr ⟨_,sup _ (src_mem uz),low,by omega,lt⟩)

/-- The copied row t uses a source in the moved band and that source
moves strictly beyond the lower cut. The failing extension over Z still carries the
original arity, step and transported parameters through the source. -/
def Jump (D : Pat→Prop) (Z : Pat) (r : R) :=
  ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
      (hd t=0 → Return D Z r (act r (src t)))

def LateClosure (D : Pat→Prop) :=
  ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) → D (Z++[r]) →
    3≤hd r → Raw.case (Z++[r])=.M → Jump D Z r → Ranked Z → Ranked (Z++[r])

theorem no_bad (cl : Closed D) (hyp : LateClosure D) : ∀ p b, ¬ Bad D p b := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p early =>
    suffices ∀ k b, cost p b=k → ¬ Bad D p b from fun b=>this _ b rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k small =>
      rintro b eq ⟨Z,r,vz,v,c,d,a,fail,rfl,rfl⟩
      have cz := clean_pre c (List.prefix_append Z [r])
      have t := rowAt_last v
      have nic := c r (by simp) (by rw [t.own]; have := vz.base_len; omega)
      apply fail
      rcases nic with ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|⟨h,_⟩
      · obtain ⟨nm,nl⟩ := root_case (i:=i) (j:=j) vz.starts
        refine Acc.intro _ ?_
        rintro Y ⟨k,hk⟩
        have aux : Y=Z := by
          cases e : Raw.case (Z++[([0,1,2,i,j],2)]) with
          | M => exact (nm e).elim
          | limit => exact (nl e).elim
          | zero => exact (step_zero e hk).elim
          | del => simpa using step_del e hk
          | successor => simpa using step_succ e hk
        rwa [aux]
      · exact limit_acc cl pa v vz cz d a early
      · have e : src r=cutLo r := if_neg (not_lt.mpr h)
        rw [e] at eq early small
        by_cases co : copied (Z++[r])=none
        · have cs : Raw.case (Z++[r])=.del := by
            unfold Raw.case
            rw [if_neg (by have := vz.base_len; simp; omega),if_pos co]
          refine Acc.intro _ ?_
          rintro Y ⟨k,hk⟩
          rwa [step_del cs hk,List.dropLast_concat]
        have fit := fits_of_copy v h co
        apply m_acc cl v vz cz d a h fit
        intro q hq l follow
        have bad := follow.bad
        by_cases late : cutLo r<act r (src q)
        · exact fail ((ranked_iff_acc v).mp (hyp Z r vz v c d h (high_case v h fit)
            ⟨q,hq,l,late,follow,fun zero=>gap_return cl v h early
              (fun _ lt=>small _ (lt.trans_eq eq) _ rfl) l late zero follow⟩ ((ranked_iff_acc vz).mpr a)))
        obtain ⟨j,u⟩ := row_mem vz (sub_span hq)
        rcases descent t h u (fit.dom _ hq) l (not_lt.mp late) with lt|⟨same,lower⟩
        · exact early _ lt _ bad
        · rw [same] at bad
          exact small _ (lower.trans_eq eq) _ rfl bad

theorem clean_iff_lateClosure (cl : Closed D) :
    (∀ P, Valid P → Clean P → D P → Ranked P) ↔ LateClosure D := by
  constructor
  · exact fun all Z r _ v c d _ _ _ _=>all _ v c d
  intro hyp P
  induction P using List.reverseRecOn with
  | nil =>
    intro v
    have := v.base_len; simp at this
  | append_singleton Z t ih =>
    intro v c d
    by_cases h : (Z++[t]).length=2
    · exact ⟨_,.zero (by simp [Raw.case,h])⟩
    have vz : Valid Z := by simpa using v.dropLast (by have := v.base_len; omega)
    have p := List.prefix_append Z [t]
    have a := (ranked_iff_acc vz).mp (ih vz (clean_pre c p) (cl.pre d p vz.starts))
    apply (ranked_iff_acc v).mpr
    by_contra no
    exact no_bad cl hyp _ _ ⟨Z,t,vz,v,c,d,a,no,rfl,rfl⟩

theorem all_clean_iff :
    (∀ P, Valid P → Clean P → Ranked P) ↔ LateClosure (fun _=>True) := by
  simpa only [true_implies] using clean_iff_lateClosure (D:=fun _=>True)
    ⟨fun _ _ _=>trivial,fun _ _=>trivial⟩

#print axioms gap_return
#print axioms clean_iff_lateClosure
#print axioms all_clean_iff
end LogicUnity.Lanes.AstraA8
