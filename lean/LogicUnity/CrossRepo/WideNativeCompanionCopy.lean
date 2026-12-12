import LogicUnity.CrossRepo.WideNativeCompanionSource

/-! The native companion's body has only the two fixed
completion coordinates at each suitable root. The first
copied companion is their immediate predecessor witness. -/
namespace LogicUnity.CrossRepo.WideNativeCompanionCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionSource WideNativeCompanionScope
open LogicUnity.CrossRepo.WideNativeWarmReduce WideNativeColdCopy WideArchiveStore WideReadChart WideXDrain
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTicket
open LogicUnity.CrossRepo.WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideArchive (Slice)

def destination (v old c : ℕ) : ℕ := c+1+old-(v+1)

def image {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) : Pat :=
  [hook B.s B.t B.p a c]++B.archive.tape.map (mapRow (rename C.anchor C.site a c))

theorem image_eq {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) :
    B.slice.rows.map (mapRow (rename C.anchor C.site a c)) =
      image B a c++[rootRow a c (destination C.site (cold C N i.1 i.2.1 i.2.2).owner c)] := by
  let j := (cold C N i.1 i.2.1 i.2.2).owner
  let f := rename C.anchor C.site a c
  have uv := C.siteAbove
  have gp := (cold C N i.1 i.2.1 i.2.2).owner_lo
  have fu : f C.anchor=a := by simp [f,rename]
  have fv : f C.site=c := by
    simp [f,rename,show ¬C.site<C.anchor by omega,show C.site≠C.anchor by omega]
  have f1 : f (C.site+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
  have fb (x : ℕ) (hx : C.site+1≤x) : f x=c+1+x-(C.site+1) := by
    simp [f,rename,show ¬x<C.anchor by omega,show x≠C.anchor by omega,show x≠C.site by omega]
  have fj : f j=destination C.site j c := by exact fb _ gp.le
  have fj1 : f (j+1)=destination C.site j c+1 := by
    have order : C.site+1<j := gp
    rw [fb _ (by omega),destination]
    omega
  change ([hook B.s B.t B.p C.anchor C.site]++B.archive.tape++[rootRow C.anchor C.site j]).map (mapRow f)=_
  rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,
    map_hook B.head_order B.cut_order B.older uv]
  simp only [image,rootRow,mapRow,List.map_cons,List.map_nil,fu,fv,f1,fj,fj1]
  rfl

theorem image_pred {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) (len : Q.length=c) (D : Pat) :
    completionPredecessor ((Q++image B a c)++D) (c+1)=c := by
  unfold completionPredecessor
  simp only [image,List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega),show c+1-1-Q.length=0 by omega]
  rfl

theorem image_local {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) (len : Q.length=c) (D : Pat) :
    ∀ r∈image B a c,suitable r.1=true → Local ((Q++image B a c)++D) r := by
  intro r hr fit
  simp only [image,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|old
  · simp [hook,suitable] at fit
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp old
    have fit0 : suitable s.1=true := by simpa [mapRow,suitable] using fit
    obtain ⟨j,l,rfl⟩ := B.archive.guarded s hs fit0
    let f := rename C.anchor C.site a c
    have uv := C.siteAbove
    have fu : f C.anchor=a := by simp [f,rename]
    have fv : f C.site=c := by simp [f,rename,show ¬C.site<C.anchor by omega,show C.site≠C.anchor by omega]
    have f1 : f (C.site+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
    change Local ((Q++image B a c)++D) (mapRow f ([C.anchor,C.site,C.site+1,j,l],2))
    simp only [mapRow,List.map_cons,List.map_nil,fu,fv,f1]
    change c+1≤c ∨ (c+1-1<((Q++image B a c)++D).length ∧
      completionPredecessor ((Q++image B a c)++D) (c+1)≤c)
    rw [image_pred B a c len D]
    exact Or.inr ⟨by simp only [List.length_append,image,List.length_cons,List.length_nil,
      List.length_map]; omega,le_rfl⟩

theorem native_copy {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) (len : Q.length=c)
    (large : Q.length≠1) (st : Stable Q) :
    let j := (cold C N i.1 i.2.1 i.2.2).owner
    Replay 1 (Q++[hook C.anchor C.site (j+1) a c])
      ((Q++image B a c)++[rootRow a c (destination C.site j c)]) ∧ Stable (Q++image B a c) := by
  let j := (cold C N i.1 i.2.1 i.2.2).owner
  let t := rootRow a c (destination C.site j c)
  let f := rename C.anchor C.site a c
  have vp : C.site+1<j+1 := (Nat.lt_succ_of_lt (cold C N i.1 i.2.1 i.2.2).owner_lo)
  have bound : ∀ r∈B.slice.rows,∀ x∈r.1,
      x≤j+1 ∧ (x<C.anchor ∨ x=C.anchor ∨ x=C.site ∨ C.site+1≤x) := by
    intro r hr x hx
    have b := names_bound B r hr x hx
    rw [B.stop] at b
    exact b
  have loc : ∀ r∈B.slice.rows.map (mapRow f),suitable r.1=true →
      Local (Q++B.slice.rows.map (mapRow f)) r := by
    rw [image_eq B a c,←List.append_assoc]
    intro r hr fit
    rcases List.mem_append.mp hr with head|tail
    · exact image_local B a c len _ r head fit
    · obtain rfl := List.mem_singleton.mp tail
      change c+1≤c ∨ (c+1-1<((Q++image B a c)++[t]).length ∧
        completionPredecessor ((Q++image B a c)++[t]) (c+1)≤c)
      rw [image_pred B a c len [t]]
      exact Or.inr ⟨by simp only [List.length_append,List.length_singleton]; omega,le_rfl⟩
  have run := hook_replay Q B.slice C.anchor C.site (j+1) a c C.siteAbove vp rfl B.stop
    B.present large bound st loc
  rw [image_eq B a c,←List.append_assoc] at run
  exact ⟨run,stable_append_local st (by simpa only [List.append_nil] using image_local B a c len [])⟩

end LogicUnity.CrossRepo.WideNativeCompanionCopy

#print axioms LogicUnity.CrossRepo.WideNativeCompanionCopy.native_copy
