import LogicUnity.CrossRepo.WideNativeColdCopy

/-! A native cold body’s terminal request rereads the
second root and the complete words. The result is a
literal bounded copy, before its completion pass. -/
namespace LogicUnity.CrossRepo.WideNativeTransfer

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideCompletionWord WideNativeRequest
open LogicUnity.CrossRepo.WideXDrain WideArchive WideWarmExit WideNormalizationTrace

def source (u v a n : ℕ) : Pat :=
  ([nodeRow 0 4]++repeatWord n).map (mapRow (nativeAt u v a))

def relocate (v a n x : ℕ) : ℕ :=
  if x<v+1 then x else if x=v+1 then a+1 else if x=a then a+2+3*n else a+3+3*n+x-(a+1)

def translated (u v a n : ℕ) : Pat := (source u v a n).map (mapRow (relocate v a n))

theorem named {u v a n : ℕ} (uv : u<v) (va : v+1<a) :
    ∀ r∈source u v a n,∀ x∈r.1,
      x≤a+2+3*n ∧ (x<v+1 ∨ x=v+1 ∨ x=a ∨ a+1≤x) := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have h : z≤5+3*n := by
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with rfl|w
    · simp [nodeRow] at hz; omega
    · exact repeatWord_bound n s w z hz
  unfold nativeAt
  split_ifs <;> omega

theorem entry {v a n x : ℕ} (va : v+1<a) (upper : x≤a+2+3*n)
    (defined : x<v+1 ∨ x=v+1 ∨ x=a ∨ a+1≤x) :
    apEntry (transfer v a n).1 2 x=some (relocate v a n x) := by
  rcases defined with lo|atV|atA|above
  · simp [transfer,apEntry,fromEnd,relocate,not_lt.mpr upper,lo]
  · subst x
    simp [transfer,apEntry,fromEnd,relocate,List.idxOf_cons,
      show ¬a+2+3*n<v+1 by omega,show v+1<a+1 by omega]
  · subst x
    simp [transfer,apEntry,fromEnd,relocate,List.idxOf_cons,
      show ¬a+2+3*n<a by omega,show ¬a<v+1 by omega,show a≠v+1 by omega,show v+1≠a by omega]
  · simp [transfer,apEntry,fromEnd,relocate,not_lt.mpr upper,
      show ¬x<v+1 by omega,show ¬x<a+1 by omega,show x≠v+1 by omega,show x≠a by omega]

theorem native_transfer_copy {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    copied F.prefixRows=some (F.prefixRows.dropLast++translated u v F.owner n) := by
  let A := F.owner
  let S : Slice := ⟨A+1,source u v A n⟩
  have reader : S.Present F.prefixRows.dropLast := transfer_source F form
  obtain ⟨U,V,atU,shape⟩ := reader
  change U.length+1=A+1 at atU
  change F.prefixRows.dropLast=U++source u v A n++V at shape
  have actual : F.prefixRows=F.prefixRows.dropLast++[transfer v A n] := by
    rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
  have len : (source u v A n).length=1+3*n := by simp [source,repeatWord_length,Nat.add_comm]
  have va := F.owner_lo
  have opt : optMap (fun r : Row×ℕ=>(ap r.1 (transfer v A n).1 2).map (fun s=>(s,r.2)))
      (source u v A n)=some (translated u v A n) := by
    apply optMap_eq_map
    intro r hr
    have ready (x : ℕ) (hx : x∈r.1) :
        apEntry (transfer v A n).1 2 x=some (relocate v A n x) :=
      let h := named F.head_order va r hr x hx
      entry va h.1 h.2
    have calcRow : ap r.1 (transfer v A n).1 2=some (r.1.map (relocate v A n)) := by
      unfold ap
      rw [if_neg (by simp [transfer,fromEnd])]
      exact optMap_eq_map ready
    rw [calcRow]
    rfl
  have wide : 2+2≤(transfer v A n).1.length := by simp [transfer]
  have baseAt : U.length+1=fromEnd (transfer v A n).1 (2+2) := atU
  have readLen : (source u v A n).length=
      fromEnd (transfer v A n).1 (2+1)-fromEnd (transfer v A n).1 (2+2) := by
    change (source u v A n).length=A+2+3*n-(A+1)
    rw [len]
    omega
  have top : U.length+(source u v A n).length+V.length≠1 := by
    have large := F.head_lo
    have ord := F.head_order
    dsimp [A] at atU
    omega
  have h : copied (U++source u v A n++V++[transfer v A n])=
      some (U++source u v A n++V++translated u v A n) :=
    copied_block (mid:=V) wide baseAt readLen top opt
  have e : F.prefixRows=U++source u v A n++V++[transfer v A n] := actual.trans (by rw [shape])
  rw [e] -- rewrite the source only; the right side reuses the dropLast equality
  rw [h,List.dropLast_concat]

theorem first_mapped_root (u v a n : ℕ) (uv : u<v) (va : v+1<a) :
    mapRow (relocate v a n) (mapRow (nativeAt u v a) (nodeRow 0 4))=
      ([u,v,a+1,a+3+3*n,a+4+3*n],2) := by
  simp [mapRow,nativeAt,nodeRow,relocate,show u<v+1 by omega,show v<v+1 by omega,
    show ¬a+1<v+1 by omega,show ¬a+2<v+1 by omega,show a+1≠v+1 by omega,show a+2≠v+1 by omega,
    show a+1≠a by omega,show a+2≠a by omega]
  congr 2 <;> omega

end LogicUnity.CrossRepo.WideNativeTransfer

#print axioms LogicUnity.CrossRepo.WideNativeTransfer.native_transfer_copy
#print axioms LogicUnity.CrossRepo.WideNativeTransfer.first_mapped_root
