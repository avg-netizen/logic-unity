import LogicUnity.CrossRepo.WideNativeEmptyLead

/-! The short row at the bottom of an empty carrier reads
the same earlier-copy interval [v,w). It redirects the
first old head to v and the second to the moved port. -/
namespace LogicUnity.CrossRepo.WideNativeShortRecall

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortRecallNames WideNativePortRecallCopy WideNativePortRecallReplay
open LogicUnity.CrossRepo.WideWarmExit WideFirstHistory WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem short_entry {u v w x : ℕ} (uv : u<v) (vw : v<w) (bound : x≤w)
    (named : x<u ∨ x=u ∨ v≤x) :
    apEntry (shortZ u v w).1 1 x=some (forward u v v w x) := by
  rcases named with lo|rfl|high
  · simp [shortZ,apEntry,fromEnd,forward,lo,not_lt.mpr bound]
  · simp [shortZ,apEntry,fromEnd,forward,uv,not_lt.mpr bound,bound]
  · simp [shortZ,apEntry,fromEnd,forward,not_lt.mpr bound,not_lt.mpr high,
      show ¬x<u by omega,show x≠u by omega]

theorem short_copied {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {Q : Pat} (B : LiftRoot C Q C.v (C.copy d).port)
    (keep : (C.copy d).before<+:Q) (big : Q.length≠1) :
    let w := (C.copy d).port
    copied (Q++[shortZ C.u C.v w])=some (Q++[firstRow3 B.s B.t (B.t+1) C.v w]++
      (C.layout.blocks C.port d).map (mapRow (forward C.u C.v C.v w))) := by
  let w := (C.copy d).port
  let tag := shortZ C.u C.v w
  let f := forward C.u C.v C.v w
  let S : Slice := ⟨C.v,[firstRow3 B.s B.t (B.t+1) C.u C.v]++C.layout.blocks C.port d⟩
  obtain ⟨L,R,atL,shape⟩ := source_prefix C adj d B.source keep
  change L.length+1=C.v at atL
  change Q=L++S.rows++R at shape
  have names : ∀ r∈S.rows,∀ x∈r.1,x≤w ∧ (x<C.u ∨ x=C.u ∨ C.v≤x) := by
    intro r hr x hx
    have vp : C.v<w := (C.copy d).v_port
    have uv := C.u_v
    have st := B.order
    have tu := B.below
    rcases List.mem_append.mp hr with first|block
    · obtain rfl := List.mem_singleton.mp first
      simp [firstRow3] at hx
      omega
    · exact blocks_guard C d r block x hx
  have opt : optMap (fun r : Row×ℕ=>(ap r.1 tag.1 1).map (fun s=>(s,r.2))) S.rows=
      some (S.rows.map (mapRow f)) := by
    apply optMap_eq_map
    intro r hr
    have eff : ap r.1 tag.1 1=some (r.1.map f) := by
      apply ap_of_entries
      · have uv := C.u_v
        simp [tag,shortZ,fromEnd,show C.v≠0 by omega]
      · intro x hx
        have h := names r hr x hx
        exact short_entry C.u_v (C.copy d).v_port h.1 h.2
    rw [eff]
    rfl
  have h := copied_block (pre:=L) (blk:=S.rows) (mid:=R) (t:=tag.1) (l:=1)
    (by simp [tag,shortZ]) atL (source_span C adj d B.s B.t)
    (by simpa only [shape,List.length_append] using big) opt
  have raw : copied (L++S.rows++R++[tag])=some (L++S.rows++R++S.rows.map (mapRow f)) := h
  rw [←shape] at raw
  change copied (Q++[tag])=_
  rw [raw]
  simp [S,f,w,image_root C.u_v B.below B.order,List.append_assoc]

/-- Exact first-row provenance of a short recall, in addition
to its transplanted head and stable image. -/
structure ShortImage {n : ℕ} (C : Carrier n) (d : ℕ) (N : Carrier n) where
  s : ℕ
  t : ℕ
  order : s<t
  below : t+2<C.u
  source : (⟨C.v,[firstRow3 s t (t+1) C.u C.v]⟩ : Slice).Present C.before
  before_eq : N.before=(C.copy d).before++[firstRow3 s t (t+1) C.v (C.copy d).port]
  u_eq : N.u=C.v
  v_eq : N.v=(C.copy d).port
  sameLead : N.s=C.s ∧ N.t=C.t ∧ N.p=C.p

theorem short_recall_with_image {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {h : ℕ} (trace : LeadTrace C.before C.s C.t C.p h) :
    let K := C.copy d
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧ Nonempty (ShortImage C d N) ∧
      Replay 1 (K.before++[shortZ K.u K.v K.port]) (N.before++N.layout.blocks N.port d) := by
  let K := C.copy d
  let Q := K.before
  let a := C.v
  let c := K.port
  have keep : C.before<+:Q := List.prefix_append ..
  have addr : Q.length+1=c := K.addr
  have old : C.u<a := C.u_v
  have order : a<c := K.v_port
  obtain ⟨B⟩ := roots_exist C keep old order addr
  let N := transplanted B keep K.stable old order addr
  let r := shortZ K.u K.v K.port
  have big : Q.length≠1 := by have h : 2≤Q.length := K.base_in.length_le; omega
  have cp : copied (Q++[r])=some (N.before++N.layout.blocks N.port d) := by
    have copy := short_copied C adj d B List.prefix_rfl big
    dsimp only at copy
    rw [blocks_map B keep K.stable old order addr adj d] at copy
    exact copy
  have ready := N.stableBlocks d
  have move : M (Q++[r])=some (N.before++N.layout.blocks N.port d) := by
    apply M_of_triv cp
    intro s hs fit
    simpa only [List.append_nil] using ready [] s hs fit
  have ca := case_of_copy big cp (by simp [r,shortZ]) (by simp [r,shortZ])
  have nextTrace : LeadTrace N.before N.s N.t N.p h :=
    trace.extend (keep.trans (List.prefix_append ..))
  exact ⟨N,rfl,rfl,rfl,nextTrace,⟨⟨B.s,B.t,B.order,B.below,B.source,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩⟩⟩,
    .transient ca move (.done _)⟩

theorem short_recall {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {h : ℕ} (trace : LeadTrace C.before C.s C.t C.p h) :
    let K := C.copy d
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧
      Replay 1 (K.before++[shortZ K.u K.v K.port]) (N.before++N.layout.blocks N.port d) := by
  obtain ⟨N,a,w,e,h,_,run⟩ := short_recall_with_image C adj d trace
  exact ⟨N,a,w,e,h,run⟩

end LogicUnity.CrossRepo.WideNativeShortRecall

#print axioms LogicUnity.CrossRepo.WideNativeShortRecall.short_recall
