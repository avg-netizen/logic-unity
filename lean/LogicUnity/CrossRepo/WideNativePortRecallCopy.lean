import LogicUnity.CrossRepo.WideNativePortRecallNames

/-! One wide port recall moves the old first row and the
complete archive strictly before the active copy. It
transplants the first-row history without increasing depth. -/
namespace LogicUnity.CrossRepo.WideNativePortRecallCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeThirdPort WideNativeArchiveCarrier WideNativeArchiveWord
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortRecallNames
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideArchive

def forward (u v a c x : ℕ) : ℕ :=
  if x<u then x else if x=u then a else c+x-v

theorem f_u (u v a c : ℕ) : forward u v a c u=a := by simp [forward]

theorem f_aff {u v a c : ℕ} (lt : u<v) (i : ℕ) :
    forward u v a c (v+i)=c+i := by
  simp [forward,show ¬v+i<u by omega,show v+i≠u by omega]
  omega

theorem f_v {u v a c : ℕ} (lt : u<v) : forward u v a c v=c := by
  simpa only [Nat.add_zero] using f_aff (a:=a) (c:=c) lt 0

theorem entry {u v w a c x : ℕ} (uv : u<v) (vw : v<w) (xu : x≤w)
    (names : x<u ∨ x=u ∨ v≤x) :
    apEntry (firstRow3 u v w a c).1 3 x=some (forward u v a c x) := by
  rcases names with h|rfl|h
  · simp [firstRow3,apEntry,fromEnd,not_lt.mpr xu,h,forward]
  · simp [firstRow3,apEntry,fromEnd,forward,uv,not_lt.mpr xu,xu]
  · simp [firstRow3,apEntry,fromEnd,forward,not_lt.mpr xu,not_lt.mpr h,
      show ¬x<u by omega,show x≠u by omega]

structure LiftRoot {n : ℕ} (C : Carrier n) (Q : Pat) (a c : ℕ) where
  s : ℕ
  t : ℕ
  order : s<t
  below : t+2<C.u
  source : (⟨C.v,[firstRow3 s t (t+1) C.u C.v]⟩ : Slice).Present C.before
  history : FirstHistory (Q++[firstRow3 s t (t+1) a c]) a c C.depth

private theorem history_move {P Q : Pat} {u v d a c : ℕ}
    (H : FirstHistory P u v d) (keep : P<+:Q) (later : u<a)
    (order : a<c) (addr : Q.length+1=c) :
    ∃ s t,s<t ∧ t+2<u ∧ (⟨v,[firstRow3 s t (t+1) u v]⟩ : Slice).Present P ∧
      FirstHistory (Q++[firstRow3 s t (t+1) a c]) a c d := by
  cases H with
  | native lo uv read =>
    exact ⟨0,1,by decide,lo,read,.native (by omega) order ⟨Q,[],addr,by simp [firstRow3,firstRow,WideWarmRibbon.X_head]⟩⟩
  | shifted prev lo uv read =>
    exact ⟨_,_,prev.addresses.2,lo,read,
      .shifted (prev.extend (keep.trans (List.prefix_append ..))) (by omega) order
        ⟨Q,[],addr,by simp [firstRow3,firstRow,WideWarmRibbon.X_head]⟩⟩

theorem roots_exist {n : ℕ} (C : Carrier n) {Q : Pat} (keep : C.before<+:Q)
    {a c : ℕ} (later : C.u<a) (order : a<c) (addr : Q.length+1=c) :
    Nonempty (LiftRoot C Q a c) := by
  obtain ⟨s,t,hst,htu,source,history⟩ := history_move C.history keep later order addr
  exact ⟨⟨s,t,hst,htu,source,history⟩⟩

def transplanted {n : ℕ} {C : Carrier n} {Q : Pat} {a c : ℕ} (B : LiftRoot C Q a c)
    (keep : C.before<+:Q) (st : Stable Q) (later : C.u<a) (order : a<c) (addr : Q.length+1=c) :
    Carrier n where
  before := Q++[firstRow3 B.s B.t (B.t+1) a c]
  s := C.s
  t := C.t
  p := C.p
  u := a
  v := c
  port := c+1
  word := C.word
  s_t := C.s_t
  t_p := C.t_p
  p_u := C.p_u.trans later
  u_v := order
  v_port := by omega
  addr := by simp [addr]
  stable := stable_even_suffix st (by simp [firstRow3,suitable])
  base_in := C.base_in.trans (keep.trans (List.prefix_append ..))
  depth := C.depth
  history := B.history

theorem image_root {u v a c s t : ℕ} (uv : u<v) (tu : t+2<u) (st : s<t) :
    mapRow (forward u v a c) (firstRow3 s t (t+1) u v)=firstRow3 s t (t+1) a c := by
  have fix (x : ℕ) (h : x<u) : forward u v a c x=x := if_pos h
  simp only [firstRow3,mapRow,List.map_cons,List.map_nil,fix s (by omega),fix t (by omega),
    fix (t+1) (by omega),f_u,f_v uv,f_aff uv 1]

theorem read_copied {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    {Q : Pat} {a c : ℕ} (B : LiftRoot C Q a c) (d : ℕ)
    (keep : (C.copy d).before<+:Q) (big : Q.length≠1) :
    let tag := firstRow3 C.u C.v (C.copy d).port a c
    copied (Q++[tag])=some (Q++[firstRow3 B.s B.t (B.t+1) a c]++
      (C.layout.blocks C.port d).map (mapRow (forward C.u C.v a c))) := by
  let tag := firstRow3 C.u C.v (C.copy d).port a c
  let f := forward C.u C.v a c
  let S : Slice := ⟨C.v,[firstRow3 B.s B.t (B.t+1) C.u C.v]++C.layout.blocks C.port d⟩
  obtain ⟨L,R,atL,shape⟩ := source_prefix C adj d B.source keep
  change L.length+1=C.v at atL
  change Q=L++S.rows++R at shape
  have names : ∀ r∈S.rows,∀ x∈r.1,x≤(C.copy d).port ∧ (x<C.u ∨ x=C.u ∨ C.v≤x) := by
    intro r hr x hx
    have vp := (C.copy d).v_port
    change C.v<(C.copy d).port at vp
    have uv := C.u_v
    have st := B.order
    have tu := B.below
    rcases List.mem_append.mp hr with first|block
    · obtain rfl := List.mem_singleton.mp first
      simp [firstRow3] at hx
      omega
    · exact blocks_guard C d r block x hx
  have opt : optMap (fun r : Row×ℕ=>(ap r.1 tag.1 3).map (fun s=>(s,r.2))) S.rows=
      some (S.rows.map (mapRow f)) := by
    apply optMap_eq_map
    intro r hr
    have e : ap r.1 tag.1 3=some (r.1.map f) := by
      apply ap_of_entries
      · have uv := C.u_v
        simp [tag,firstRow3,fromEnd,show C.v≠0 by omega]
      · intro x hx
        have h := names r hr x hx
        exact entry C.u_v (C.copy d).v_port h.1 h.2
    rw [e]
    rfl
  have cp := copied_block (pre:=L) (blk:=S.rows) (mid:=R) (t:=tag.1) (l:=3)
    (by simp [tag,firstRow3]) atL (source_span C adj d B.s B.t)
    (by simpa only [shape,List.length_append] using big) opt
  have raw : copied (L++S.rows++R++[tag])=some (L++S.rows++R++S.rows.map (mapRow f)) := cp
  rw [←shape] at raw
  change copied (Q++[tag])=_
  rw [raw]
  simp [S,f,image_root C.u_v B.below B.order,List.append_assoc]

end LogicUnity.CrossRepo.WideNativePortRecallCopy

#print axioms LogicUnity.CrossRepo.WideNativePortRecallCopy.roots_exist
#print axioms LogicUnity.CrossRepo.WideNativePortRecallCopy.read_copied
