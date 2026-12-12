import LogicUnity.CrossRepo.WideNativeCopy

/-! After the exact native copy, the promoted odd row
peels through the actual head history and reaches the
literal mixed limit over the copied native body. -/
namespace LogicUnity.CrossRepo.WideNativeTail

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideReadChart WideNativeRequest WideNativeCopy WideArchiveStore
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionSecond WideCompletionRibbon WideWarmRibbon WideWarmExit
open LogicUnity.CrossRepo.WideHeadHistory WideAlternatingSeam WideCleanupPair WideCleanupLocal
open LogicUnity.CrossRepo.WideNormalizationTrace WideArchive

def tailCall (u v j : ℕ) : Row×ℕ := ([u,v,v+1,v+2,j,j+1,j+2],3)

theorem tail_entries {u v j : ℕ} (uv : u<v) (lo : v+2<j) :
    (∀ x<u,apEntry (tailCall u v j).1 3 x=some x) ∧
    apEntry (tailCall u v j).1 3 u=some (v+2) ∧
    apEntry (tailCall u v j).1 3 v=some j ∧
    apEntry (tailCall u v j).1 3 (v+1)=some (j+1) ∧
    apEntry (tailCall u v j).1 3 (v+2)=some (j+2) := by
  constructor
  · intro x hx
    simp [tailCall,apEntry,fromEnd,hx,show ¬v+2<x by omega]
  · refine ⟨?_,?_,?_,?_⟩
    · simp [tailCall,apEntry,fromEnd,show ¬v+2<u by omega,show u<v+1 by omega]
    · simp [tailCall,apEntry,fromEnd,show ¬v+2<v by omega,show v<v+1 by omega,
        show ¬v<u by omega,show v≠u by omega,show u≠v by omega,List.idxOf_cons]
    · simp [tailCall,apEntry,fromEnd,show ¬v+2<v+1 by omega,show ¬v+1<u by omega]
    · simp [tailCall,apEntry,fromEnd,show ¬v+2<u by omega,show ¬v+2<v+1 by omega]
      omega

theorem tail_native_map {u v j : ℕ} (positive : 3<u) (uv : u<v) (lo : v+2<j) :
    ap ([0,1,2,3,u,v,v+1,v+2] : Row) (tailCall u v j).1 3=some (short (v+2) j).1 := by
  obtain ⟨fixed,hu,hv,h1,h2⟩ := tail_entries uv lo
  rw [ap,if_neg (by simp [tailCall,fromEnd])]
  simp only [optMap,short,fixed 0 (by omega),fixed 1 (by omega),fixed 2 (by omega),
    fixed 3 positive,hu,hv,h1,h2]

theorem tail_old_map {a b u v j : ℕ} (ab : a<b) (older : b+2<u) (uv : u<v)
    (lo : v+2<j) :
    ap (lastRow a b u v).1 (tailCall u v j).1 3=some (lastRow a b (v+2) j).1 := by
  obtain ⟨fixed,hu,hv,h1,h2⟩ := tail_entries uv lo
  rw [ap,if_neg (by simp [tailCall,fromEnd])]
  simp only [optMap,lastRow,fixed a (by omega),fixed b (by omega),fixed (b+1) (by omega),
    fixed (b+2) older,hu,hv,h1,h2]

theorem tail_return {Q : Pat} {u v d j : ℕ} (H : History Q u v d)
    (lo : v+2<j) (large : Q.length≠1) (stable : Stable Q) :
    Replay (d+1) (Q++[tailCall u v j]) (Q++[short (v+2) j]) := by
  cases H with
  | @native u v positive uv _ last =>
    have cp := one_copy (i:=v+1) rfl rfl (by decide : 5≤7) large last
      (tail_native_map positive uv lo) rfl
    exact step_from_copy large stable cp (by simp [short,suitable])
      (by simp [tailCall]) (by simp [tailCall])
  | @shifted s t u v d prev old uv pair =>
    have last := (split_pair pair).2
    have cp := one_copy (i:=v+1) rfl rfl (by decide : 5≤7) large last
      (tail_old_map prev.addresses.2 old uv lo) rfl
    have st := step_from_copy large stable cp (by simp [lastRow,suitable])
      (by simp [tailCall]) (by simp [tailCall])
    simpa only [Nat.add_comm] using st.append (prev.last_return (v+2) j large stable)

def imageBody {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) : Pat :=
  ([nodeRow 0 3,nodeRow 0 4]++body N.index).map (mapRow (nativeName C.anchor C.site))

def start {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) : ℕ :=
  C.site+6+3*N.index

theorem body_at {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    (C.fixed++imageBody C N).length+1=start C N := by
  have len := C.fixedAt
  simp [imageBody,start,body,repeatWord_length]
  omega

theorem split_image {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    image C N=imageBody C N++
      [firstRow C.anchor C.site (C.site+2) (start C N),tailCall C.anchor C.site (start C N)] := by
  unfold image imageBody payload
  rw [List.map_append]
  congr 1
  simp only [promoted,List.map_cons,List.map_nil,mapRow,firstRow,X_head,tailCall]
  have high (x : ℕ) (h : 3 ≤ x) : nativeName C.anchor C.site x=C.site+2+x-3 := by
    simp [nativeName,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]
  simp only [high 3 (by decide),high (7+3*N.index) (by omega),
    high (7+3*N.index+1) (by omega),high (7+3*N.index+2) (by omega)]
  have a : nativeName C.anchor C.site 0=C.anchor := by simp [nativeName]
  have b : nativeName C.anchor C.site 1=C.site := by simp [nativeName]
  have c : nativeName C.anchor C.site 2=C.site+1 := by simp [nativeName]
  simp only [a,b,c,start,Nat.add_sub_cancel]
  simp only [List.cons.injEq,Prod.mk.injEq,true_and,and_true] <;> omega

/-- Each suitable row of the copied body already
has its completion predecessor in the fixed head. -/
theorem body_local {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    ∀ r∈imageBody C N,suitable r.1=true → Local (C.fixed++imageBody C N) r := by
  intro r hr fit
  obtain ⟨s,src,rfl⟩ := List.mem_map.mp hr
  have ok : suitable s.1=true := by simpa [mapRow,suitable] using fit
  have pred : completionPredecessor (C.fixed++imageBody C N) (C.site+1)=C.site := by
    rw [predecessor_append _ _ (by have := C.fixedAt; omega)]
    exact head_pred C.history
  have rt (i : ℕ) (low : 3 ≤ i) :
      Local (C.fixed++imageBody C N) (mapRow (nativeName C.anchor C.site) (nodeRow 0 i)) := by
    rw [copied_roots C N i low]
    change C.site+1≤C.site ∨
      (C.site+1-1<(C.fixed++imageBody C N).length ∧
        completionPredecessor (C.fixed++imageBody C N) (C.site+1)≤C.site)
    have len := C.fixedAt
    exact Or.inr ⟨by simp only [List.length_append]; omega,pred.le⟩
  simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at src
  rcases src with (rfl|rfl)|(inWord|rfl|rfl)
  · exact rt 3 (by decide)
  · exact rt 4 (by decide)
  · rw [repeatWord_even _ s inWord] at ok
    contradiction
  · simp [nodeRow,suitable] at ok
  · simp [suitable] at ok

theorem body_stable {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    Stable (C.fixed++imageBody C N) := stable_append_local C.stable (body_local C N)

theorem native_mixed {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    Replay (2*C.depth+5) (call C N)
      (mixedLimit (C.fixed++imageBody C N) C.anchor C.site (C.site+2) (start C N)) := by
  let U := C.fixed++imageBody C N
  let j := start C N
  let a := C.site+2
  let F := firstRow C.anchor C.site a j
  let Q := U++[F]
  have jA : a<j := by dsimp [a,j,start]; omega
  have atU : U.length+1=j := body_at C N
  have inQ : C.fixed<+:Q := (List.prefix_append ..).trans (List.prefix_append ..)
  have H := C.history.extend inQ
  have stable : Stable Q :=
    stable_even_suffix (body_stable C N) (by simp [F,firstRow,X_head,suitable])
  have sz : Q.length≠1 := by
    have := List.IsPrefix.length_le inQ
    have := C.fixedAt
    have := C.siteAbove
    omega
  have baseQ : base<+:Q := by
    have root : base<+:oldPrefix N.index := by rw [prefix_shape]; exact List.prefix_append ..
    have older : N.prefixRows<+:C.source := ⟨evenRows [3,N.left] C.u C.v,N.shape.symm⟩
    exact root.trans (N.literalSource.trans (older.trans (C.kept.trans inQ)))
  have s2 : (⟨2,[([0,1,2,3],1)]⟩ : Slice).Present Q := by
    obtain ⟨D,e⟩ := baseQ
    exact ⟨[([0,1,2],1)],D,rfl,by simpa [base,List.append_assoc] using e.symm⟩
  have shift : copied (Q++[short a j])=some (Q++[Z a j (j+1)]) :=
    one_copy (i:=2) rfl rfl (by simp [short]) sz s2 rfl rfl
  have m₂ := step_from_copy sz stable shift (by simp [Z,suitable])
    (by simp [short]) (by simp [short])
  have src : (⟨j,[F]⟩ : Slice).Present Q := ⟨U,[],atU,by simp [Q]⟩
  have readF : copied (Q++[Z a j (j+1)])=some (Q++[firstRow C.anchor C.site j (j+1)]) :=
    one_copy (i:=j) rfl rfl (by decide : 3≤4) sz src
      (stepZ_map C.siteAbove (by dsimp [a]; omega) jA) rfl
  have m₃ := step_from_copy sz stable readF (by simp [firstRow,X_head,suitable])
    (by simp [Z]) (by simp [Z])
  have m₄ := H.first_return j (j+1) (by omega) sz stable
  have m₁ := tail_return H (by exact jA) sz stable
  have begin : C.fixed++image C N=Q++[tailCall C.anchor C.site j] := by
    rw [split_image]
    simp [U,Q,F,j,a,List.append_assoc]
  have finish : mixedLimit U C.anchor C.site a j=Q++[nodeRow j (j+1)] := rfl
  have length : 1+(C.depth+1)+1+1+(C.depth+1)=2*C.depth+5 := by omega
  rw [finish,←length]
  exact ((((native_replay C N).append (begin.symm ▸ m₁)).append m₂).append m₃).append m₄

end LogicUnity.CrossRepo.WideNativeTail

#print axioms LogicUnity.CrossRepo.WideNativeTail.native_mixed
