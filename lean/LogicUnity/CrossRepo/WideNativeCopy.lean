import LogicUnity.CrossRepo.WideNativeRequest

/-! The native caller reads the first finite word prefix,
not the much later swept tape. The two old roots and
the final promoted row have local completion witnesses. -/
namespace LogicUnity.CrossRepo.WideNativeCopy

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeRequest WideArchiveStore WideReadChart WideArchive
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionSecond WideCompletionRibbon
open LogicUnity.CrossRepo.WideCleanupPair WideWarmExit WideNormalizationTrace

def payload (n : ℕ) : Pat :=
  [nodeRow 0 3,nodeRow 0 4]++body n++promoted (7+3*n)

theorem prefix_shape (n : ℕ) : oldPrefix n=base++payload n := by
  simp [oldPrefix,payload,header,root3,List.append_assoc]

theorem payload_len (n : ℕ) : (payload n).length=9+3*n-3 := by
  simp [payload,body,promoted,repeatWord_length]
  omega

theorem payload_bound (n : ℕ) :
    ∀ r∈payload n,∀ x∈r.1,x≤9+3*n := by
  intro r hr x hx
  simp only [payload,body,promoted,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with ((rfl|rfl)|(inWord|rfl|rfl))|(rfl|rfl)
  · simp [nodeRow] at hx; omega
  · simp [nodeRow] at hx; omega
  · exact (repeatWord_bound n r inWord x hx).trans (by omega)
  · simp [nodeRow] at hx; omega
  · simp at hx; omega
  · simp at hx; omega
  · simp at hx; omega

def nativeName (a c x : ℕ) : ℕ :=
  if x=0 then a else if x=1 then c else if x=2 then c+1 else c+2+x-3

theorem native_entry {a c b x : ℕ} (large : 3<b) (ac : a<c) (ax : b<a) (bound : x≤b) :
    apEntry (evenRow [3,b] a c 2).1 5 x=some (nativeName a c x) := by
  have c1 : 0<c := by omega
  have a1 : 0<a := by omega
  have head : (evenRow [3,b] a c 2).1=[0,1,2,3,b,a,c,c+1,c+2,c+3] := by
    simp [evenRow,WideCompletionRibbon.head,List.range',Nat.add_assoc]
  rw [head]
  have hi : fromEnd ([0,1,2,3,b,a,c,c+1,c+2,c+3] : Row) 6=b := rfl
  have lo : fromEnd ([0,1,2,3,b,a,c,c+1,c+2,c+3] : Row) 7=3 := rfl
  have target : fromEnd ([0,1,2,3,b,a,c,c+1,c+2,c+3] : Row) 2=c+2 := rfl
  unfold apEntry
  rw [hi,lo,target,if_neg (not_lt.mpr bound)]
  by_cases xlo : x<3
  · have choices : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases choices with rfl|rfl|rfl
    all_goals simp [nativeName]
  · simp [xlo,nativeName,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]

theorem native_ap (a c b : ℕ) (lo : 3<b) (ac : a<c) (ba : b<a) (r : Row)
    (bd : ∀ x∈r,x≤b) :
    ap r (evenRow [3,b] a c 2).1 5=some (r.map (nativeName a c)) := by
  unfold ap
  have h : ¬((evenRow [3,b] a c 2).1.length<5+2 ∨ fromEnd (evenRow [3,b] a c 2).1 (5+2)=0) := by
    simp [evenRow,WideCompletionRibbon.head,fromEnd,List.range',Nat.add_assoc]
  rw [if_neg h]
  exact optMap_eq_map (fun x hx=>native_entry lo ac ba (bd x hx))

def image {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) : Pat :=
  (payload N.index).map (mapRow (nativeName C.anchor C.site))

theorem native_copied {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    copied (call C N)=some (C.fixed++image C N) := by
  have lower : 3<N.left := by rw [N.leftAt]; omega
  have before : N.left<C.anchor := by
    have := N.below; have := C.order; have := C.above; have := C.gap; omega
  have pre : N.prefixRows<+:C.source := ⟨evenRows [3,N.left] C.u C.v,N.shape.symm⟩
  obtain ⟨tail,e⟩ := (N.literalSource.trans (pre.trans C.kept))
  have fixed : C.fixed=base++payload N.index++tail := by
    rw [←prefix_shape,e]
  let tag := (evenRow [3,N.left] C.anchor C.site 2).1
  have length : 5+2≤tag.length := by simp [tag,evenRow,WideCompletionRibbon.head]
  have low : base.length+1=fromEnd tag (5+2) := rfl
  have high : (payload N.index).length=fromEnd tag (5+1)-fromEnd tag (5+2) := by
    change (payload N.index).length=N.left-3
    rw [payload_len,N.leftAt]
  have large : base.length+(payload N.index).length+tail.length≠1 := by simp [base]; omega
  have copy : optMap (fun r : Row×ℕ=>(ap r.1 tag 5).map (fun s=>(s,r.2))) (payload N.index)
      =some (image C N) := by
    unfold image
    apply optMap_eq_map
    intro r hr
    have bd : ∀ x∈r.1,x≤N.left := by
      rw [N.leftAt]
      exact payload_bound _ r hr
    rw [native_ap C.anchor C.site N.left lower C.siteAbove before r.1 bd]
    rfl
  have move := copied_block (t:=tag) (l:=5) (pre:=base) (mid:=tail) length low high large copy
  rw [←fixed] at move
  exact move

theorem copied_roots {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (i : ℕ) (lo : 3 ≤ i) :
    mapRow (nativeName C.anchor C.site) (nodeRow 0 i)=
      ([C.anchor,C.site,C.site+1,C.site+2+i-3,C.site+2+i+1-3],2) := by
  simp [nodeRow,mapRow,nativeName,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,
    show i+1≠0 by omega,show i+1≠1 by omega,show i+1≠2 by omega,Nat.add_assoc]

theorem seed_copy_pred {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    completionPredecessor (C.fixed++image C N) (C.site+2)=C.site+1 := by
  let r := mapRow (nativeName C.anchor C.site) (nodeRow 0 3)
  have shape : ∃ D,C.fixed++image C N=C.fixed++[r]++D := by
    refine ⟨([nodeRow 0 4]++body N.index++promoted (7+3*N.index)).map
      (mapRow (nativeName C.anchor C.site)),?_⟩
    simp [image,payload,r,List.append_assoc]
  obtain ⟨D,e⟩ := shape
  have present : (⟨C.site+2,[r]⟩ : Slice).Present (C.fixed++image C N) := ⟨C.fixed,D,C.fixedAt,e⟩
  rw [one_pred present]
  change fromEnd (mapRow (nativeName C.anchor C.site) (nodeRow 0 3)).1 3=C.site+1
  rw [copied_roots C N 3 (by decide)]
  rfl

theorem stable_image {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    Stable (C.fixed++image C N) := by
  apply stable_append_local C.stable
  intro r hr suitable'
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have fit : suitable s.1=true := by simpa [mapRow,suitable] using suitable'
  have pred : completionPredecessor (C.fixed++image C N) (C.site+1)=C.site := by
    rw [WideAlternatingSeam.predecessor_append _ _ (by have := C.fixedAt; omega)]
    exact head_pred C.history
  have root (i : ℕ) (lo : 3 ≤ i) :
      Local (C.fixed++image C N) (mapRow (nativeName C.anchor C.site) (nodeRow 0 i)) := by
    rw [copied_roots C N i lo]
    change C.site+1≤C.site ∨
      (C.site+1-1<(C.fixed++image C N).length ∧
        completionPredecessor (C.fixed++image C N) (C.site+1)≤C.site)
    have len := C.fixedAt
    exact Or.inr ⟨by simp only [List.length_append]; omega,pred.le⟩
  simp only [payload,body,promoted,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ((rfl|rfl)|(old|rfl|rfl))|(rfl|rfl)
  · exact root 3 (by decide)
  · exact root 4 (by decide)
  · rw [repeatWord_even _ s old] at fit
    contradiction
  · simp [nodeRow,suitable] at fit
  · simp [suitable] at fit
  · simp [suitable] at fit
  · have small : ∀ x≥3,nativeName C.anchor C.site x=C.site+2+x-3 := by
      intro x h
      simp [nativeName,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]
    change Local (C.fixed++image C N)
      (mapRow (nativeName C.anchor C.site) ([0,1,2,3,7+3*N.index,7+3*N.index+1,7+3*N.index+2],3))
    have e : nativeName C.anchor C.site 3=C.site+2 := by rw [small 3 (by decide)]; omega
    have a : (C.fixed++image C N).length>C.site+1 := by
      simp only [List.length_append,image,List.length_map,payload_len]
      have := C.fixedAt
      omega
    unfold Local
    simp only [mapRow,List.map_cons,List.map_nil,List.getD_cons_succ,List.getD_cons_zero]
    rw [e]
    have low : nativeName C.anchor C.site 2=C.site+1 := by simp [nativeName]
    rw [low]
    exact Or.inr ⟨by omega,(seed_copy_pred C N).le⟩

theorem native_replay {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    Replay 1 (call C N) (C.fixed++image C N) := by
  have large : C.fixed.length≠1 := by have := C.fixedAt; have := C.siteAbove; omega
  have copy := native_copied C N
  have c := case_of_copy large copy (by simp [evenRow,WideCompletionRibbon.head])
    (by simp [evenRow,WideCompletionRibbon.head])
  have useM := M_of_triv copy (fun r hr hs=>by simpa using stable_image C N [] r hr hs)
  exact .transient c useM (.done _)

end LogicUnity.CrossRepo.WideNativeCopy

#print axioms LogicUnity.CrossRepo.WideNativeCopy.native_replay
