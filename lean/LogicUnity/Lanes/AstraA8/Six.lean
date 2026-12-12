import LogicUnity.Lanes.AstraA8.Relay
import LogicUnity.Lanes.AstraA8.Blocks

namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}

def Width (P : Pat) := ∀ r∈P,r.1.length≤6
def Six (P : Pat) := Valid P ∧ Clean P ∧ Width P

theorem width_copies (w : Width B) (p k : ℕ) : Width (RawTransientClosure.copies p B k) := by
  induction k with
  | zero => simp [RawTransientClosure.copies,Width]
  | succ k ih =>
    intro r m
    rcases List.mem_append.mp m with m|m
    · exact ih _ m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    simpa [mapRow] using w _ mt

theorem six_step (u : Six P) (go : StepR rawStep Q P) : Six Q := by
  obtain ⟨v,c,width⟩ := u
  refine ⟨raw_call_valid v go.choose_spec,clean_step v c go,?_⟩
  obtain ⟨k,hk⟩ := go
  have size : 2<P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case,show P.length=2 by omega]) hk
  have vz := v.dropLast size
  have pre := clean_pre c (List.dropLast_prefix P)
  have wz : Width P.dropLast := fun _ m=>width _ ((List.dropLast_prefix P).subset m)
  cases e : Raw.case P with
  | zero => exact (step_zero e hk).elim
  | del => rwa [step_del e hk]
  | successor => rwa [step_succ e hk]
  | limit =>
    obtain ⟨Y,a,rfl,pa,le⟩ := limit_node v e
    rw [List.dropLast_concat] at vz pre wz
    rw [node_step v pa le] at hk
    cases hk
    intro r m
    rcases List.mem_append.mp m with m|m
    · exact wz r (List.mem_of_mem_take m)
    exact width_copies (fun _ h=>wz _ (List.mem_of_mem_drop h)) _ _ _ m
  | M =>
    rcases nil_or_last P with rfl|⟨Z,r,rfl⟩
    · simp at size
    rw [List.dropLast_concat] at vz pre wz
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
    rw [step_M e (m_run v pre a fit) hk]
    intro q mq
    rcases List.mem_append.mp mq with m|m
    · exact wz q m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    simpa [mapRow] using wz t (sub_span mt)


theorem six_closed : Closed Six := by
  refine ⟨?_,six_step⟩
  rintro P Q ⟨v,c,w⟩ e b
  exact ⟨v.prefix b e,clean_pre c e,fun t m=>w _ (e.subset m)⟩

theorem six_only (u : RowAt i r) (len : r.1.length=6) :
    ∃ p,OnlyLate r p := by
  obtain ⟨s,k⟩ := r
  change s.length=6 at len
  obtain ⟨a,b,c,d,e,n,rfl⟩ : ∃ a b c d e n,s=[a,b,c,d,e,n] := by
    rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨n,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at len ⊢
  have ne : n=e+1 := by
    have x : e=i := u.own
    rw [x];exact u.next
  subst n
  have inc := u.increasing
  simp [Increasing,List.pairwise_cons] at inc
  have st : StepAllowed 6 k := u.step
  unfold StepAllowed at st
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · exact ⟨d,only_two (by omega) (by omega) (by omega) (by omega)⟩
  exact ⟨d,only_three (by omega) (by omega) (by omega) (by omega)⟩

/-- Read the band test for the jumping terminal directly on Z,
even if the terminal has evolved during the linked path. -/
def OldBand (Z : Pat) (r t : R) :=
  let p := act r (src t)
  ∀ y∈Z.drop (p-1), ∀ x∈y.1, act r (hd t)≤x → x<p →
    x≤cutLo r ∧ ∃ z∈t.1,z<src t ∧ act r z=x

theorem old_band {D : Pat→Prop} (v : Valid (Z++[r])) (h : 3≤hd r)
    (one : OnlyLate r (act r (src t))) (lt : src t<cutLo r)
    (jump : cutLo r<act r (src t)) (high : 3≤hd t)
    (f : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : OldBand Z r t := by
  obtain ⟨B,u,su,hu,sig',s,_,vx,_,_,se,he,vw,vy,_,_,_,aw,fail⟩ := f
  have a := rowAt_last v
  have F := act_ren a h
  have b := cuts a
  have hc : 3≤cutLo r := h.trans (head_le_cut a.increasing a.step_fits)
  let q := mapRow (act r) u
  let p := act r (src t)
  change src q=p at se
  change hd q=_ at he
  have du := s u (by simp)
  have ds := du _ (src_mem (rowAt_last vx))
  have dh := du _ (head_mem (rowAt_last vx))
  rw [su] at ds
  rw [hu] at dh
  have hi : 3≤hd q := he ▸ F.big dh high
  rw [src,if_neg (not_lt.mpr hi)] at se
  have ok := bad_fit (r:=q) vy vw aw fail hi
  have uq := rowAt_last vy
  have bound : p≤Z.length := F.low ds (by omega)
  have endBound : Z.length+1≤cutHi q := by
    have gt : p<cutHi q := se ▸ (cuts uq).1
    have mq : cutHi q∈q.1 := end_mem (by omega)
      (by have := uq.step_fits;change q.2+2≤q.1.length at this;omega)
    obtain ⟨x,mx,e⟩ := List.mem_map.mp mq
    by_cases low : x<cutLo r
    · have eq := one x (du _ mx) low (by omega)
      omega
    rw [←e,F.shift _ (by omega)];omega
  intro y my x mx lo l
  have mem : y∈spanRows (Z++B.map (mapRow (act r))) q := by
    have sub : Z.drop (p-1)<+:spanRows (Z++B.map (mapRow (act r))) q := by
      rw [spanRows,se,List.drop_append_of_le_length (by omega)]
      apply List.prefix_of_prefix_length_le (List.prefix_append ..) (List.take_prefix ..)
      simp only [List.length_take,List.length_append,List.length_drop];omega
    exact sub.subset my
  obtain ⟨w,e⟩ := ok y mem x mx
  have bq : cutLo q<cutHi q := (cuts uq).1
  have hit : x∈q.1 := by
    by_contra ne
    unfold apEntry at e
    erw [if_neg (show ¬cutHi q<x by omega),if_neg (show ¬x<hd q by omega),
      if_pos (show x<cutLo q by omega),if_neg ne] at e
    contradiction
  obtain ⟨z,mz,ez⟩ := List.mem_map.mp hit
  have zl : z<src t := (F.cmp (du _ mz) ds).mp (by omega)
  have m : z∈u.1.filter (fun x=>decide (x≤src u)) := List.mem_filter.mpr
    ⟨mz,decide_eq_true (by omega)⟩
  have row : u.1.filter (fun x=>decide (x≤src u))=t.1.filter (fun x=>decide (x≤src t)) :=
    congrArg (fun a : Stamp=>a.2.2) sig'
  rw [row] at m
  refine ⟨?_,z,(List.mem_filter.mp m).1,zl,ez⟩
  by_contra! big
  have := one z (du _ mz) (by omega) (by omega)
  omega

#print axioms old_band

def SixGap (Z : Pat) (r : R) :=
  r.1.length=6 ∧ ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
    Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
    let p := act r (src t)
    (t.1.length=6 ∧ 3≤hd t ∧ OldBand Z r t ∨
      ∃ y∈Z.drop (p-1), cutLo r≤src y ∧ src y<p ∧ Bad Six (src y) (hd y)) ∧
    (t.1.length=4 → act r (hd t)=cutLo r ∧ ClearAt (cutLo r) p Z ∧
      ∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad Six (src y) (hd y) ∧
        cost (cutLo r) (hd r)≤cost (cutLo r) (hd y))

theorem six_gap (u : Six (Z++[r])) (h : 3≤hd r) (go : Raw.case (Z++[r])=.M)
    (j : RelayJump Six Z r) : SixGap Z r := by
  obtain ⟨v,c,w⟩ := u
  obtain ⟨t,m,l,late,f,lim,tri,lo,pair⟩ := j
  have a := rowAt_last v
  have hc : 3≤cutLo r := h.trans (head_le_cut a.increasing a.step_fits)
  have bd := cuts a
  have vz : Valid Z := by simpa using v.dropLast (by simp;omega)
  have cz := clean_pre c (List.prefix_append Z [r])
  have cp : copied (Z++[r])≠none := by
    intro eq
    unfold Raw.case at go
    rw [if_neg (by simp;omega),if_pos eq] at go
    contradiction
  obtain ⟨i,ut⟩ := row_mem vz (sub_span m)
  have sup := (fits_of_copy v h cp).dom _ m
  have dom := sup _ (src_mem ut)
  have nice := c r (by simp) (by rw [a.own];omega)
  have ns : suitable r.1=false := by
    rcases nice with ⟨i,j,rfl⟩|⟨p,i,j,_,rfl⟩|h
    · change 3≤0 at h;omega
    · change 3≤0 at h;omega
    exact h.2
  have len : r.1.length=6 := by
    have := w r (by simp)
    have big : 4<r.1.length := by
      by_contra! small
      exact (Five.short_image a small dom l).not_gt late
    by_contra! ne
    simp [suitable,show r.1.length=5 by omega] at ns
  obtain ⟨p,one⟩ := six_only a len
  rw [←one _ dom l late] at one
  have niceT := nice_span vz cz hc t m
  have pairBack (size : t.1.length=4) : act r (hd t)=cutLo r := by
    have lt : hd t<src t := by
      rcases niceT with ⟨i,j,rfl⟩|⟨p,i,j,_,rfl⟩|high
      · simp at size
      · simp at size
      rw [src,if_neg (not_lt.mpr high.1)]
      have st := Five.short_step ut size.le
      have inc := ut.increasing
      rw [cutLo,fromEnd,hd,head_getD,st,size]
      rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by decide)
    rcases (lo size).eq_or_lt with eq|b
    · exact eq.symm
    have dh := sup _ (head_mem ut)
    exact ((act_ren a h).lt dh dom lt).ne (one _ dh (lt.trans l) b) |>.elim
  refine ⟨len,t,m,l,late,f,?_,fun sz=>⟨pairBack sz,pair sz (pairBack sz)⟩⟩
  rcases niceT with ⟨i,j,rfl⟩|⟨p,i,j,_,rfl⟩|hi
  · change 2<cutLo r at l
    change cutLo r<act r 2 at late
    rw [(act_ren a h).fix 2 le_rfl] at late;omega
  · exact .inr (old_gap one (lim rfl))
  have cap := w t (List.mem_append_left _ (sub_span m))
  have nt := ut.nontrivial
  by_cases six : t.1.length=6
  · exact .inl ⟨six,hi.1,old_band v h one l late hi.1 f⟩
  right
  by_cases three : t.1.length=3
  · exact old_gap one (tri three)
  have four : t.1.length=4 := by
    by_contra! n
    have := hi.2
    simp [suitable,show t.1.length=5 by omega] at this
  obtain ⟨_,y,my,eq,b,_⟩ := pair four (pairBack four)
  exact ⟨y,my,eq.ge,eq.trans_lt late,b⟩

theorem six_iff :
    (∀ P, Valid P → Clean P → Width P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        SixGap Z r → Ranked Z → Ranked (Z++[r]) := by
  constructor
  · exact fun all _ _ x _ _ _ _=>all _ x.1 x.2.1 x.2.2
  intro late P v c w
  apply (clean_iff_relayClosure six_closed).mpr _ P v c ⟨v,c,w⟩
  exact fun _ _ _ _ _ x h e j=>late _ _ x h e (six_gap x h e j)

#print axioms six_closed
#print axioms six_gap
#print axioms six_iff
end LogicUnity.Lanes.AstraA8

namespace LogicUnity.Lanes.AstraA8.Tests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves

def initial : Pat := base++[nodeRow 0 3,nodeRow 0 4,([3,4,5,6],1)]
def old := initial++[([3,5,6,7],1),([5,7,8],1)]
def return0 := old++[([3,4,5,6,8,9],2)]
def return1 := old++[([5,6,8,9],1)]
def return2 := old++[([3,6,8,9],1),([6,9,10],1)]
def return3 := old++[([3,6,8,9],1),([3,5,9,10],1),([5,10,11],1),([3,9,11,12],1)]

theorem old_return :
    Valid return0 ∧ Clean return0 ∧ Ranked return0 ∧
    rawStep return0 0=some return1 ∧ rawStep return1 0=some return2 ∧
    rawStep return2 0=some return3 := by
  refine ⟨valid_iff_syntax.mpr (by decide),by decide,?_,by decide,by decide,by decide⟩
  unfold return0
  apply top_ranked (C:=fun _=>true) (valid_iff_syntax.mpr (by decide))
    (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) (by decide) _ (by intros;rfl)
  exact fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)

def wide := initial++[([3,6,7],1),nodeRow 0 7,([3,5,6,7,8,9],3)]
def block0 := wide++[([3,4,5,6,9,10],2)]
def block1 := wide++[([5,6,9,10],1)]
def block4 := wide++[([3,9,10],1)]
def block3 := block4++[nodeRow 0 10]
def block2 := block3++[([3,6,9,10,11,12],3)]

theorem blocked_second :
    Valid block0 ∧ Clean block0 ∧ Ranked block0 ∧
    rawStep block0 0=some block1 ∧ rawStep block1 0=some block2 ∧
    Raw.case block2=.del ∧ rawStep block2 0=some block3 ∧ rawStep block3 0=some block4 := by
  refine ⟨valid_iff_syntax.mpr (by decide),by decide,?_,by decide,by decide,by decide,
    by decide,by decide⟩
  have aw : Ranked wide := by
    obtain ⟨α,h⟩ := colored_ranked (P:=wide.dropLast) (by decide)
    exact ⟨α,.del (by decide) h⟩
  have a : Ranked block4 := by
    unfold block4
    apply internal_copy (valid_iff_syntax.mpr (by decide)) (valid_iff_syntax.mpr (by decide))
      (by decide) aw (by decide) _ (by decide)
    exact fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)
  obtain ⟨α,ha⟩ := a
  have e : Ranked block3 := ⟨_,.succ (by decide) (by exact ha)⟩
  obtain ⟨_,he⟩ := e
  have f : Ranked block2 := ⟨_,.del (by decide) he⟩
  obtain ⟨_,hf⟩ := f
  have g : Ranked block1 := ⟨_,.trans (q:=block2) (by decide) (by decide) hf⟩
  obtain ⟨_,hg⟩ := g
  exact ⟨_,.trans (q:=block1) (by decide) (by decide) hg⟩

#print axioms old_return
#print axioms blocked_second
end LogicUnity.Lanes.AstraA8.Tests
