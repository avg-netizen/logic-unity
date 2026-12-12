import LogicUnity.CrossRepo.WideNativeCompanionCopy
import LogicUnity.CrossRepo.WideFirstHistory

/-! The native companion returns a five-entry transient
root. A length-five row is not a genuine successor when
its head is translated; its old first-row chain is replayed. -/
namespace LogicUnity.CrossRepo.WideCompanionRootReturn

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionSource WideWarmExit WideWarmRibbon WideHeadHistory
open LogicUnity.CrossRepo.WideFirstHistory WideNormalizationTrace WideCleanupLocal
open LogicUnity.CrossRepo.WideArchive (Slice)

def rootMap (a c j x : ℕ) : ℕ :=
  if x<a then x else if x=a then c+1 else j+x-c

theorem root_entry {a c j x : ℕ} (ac : a<c) (upper : x≤c+1)
    (ok : x<a ∨ x=a ∨ c≤x) :
    apEntry (rootRow a c j).1 2 x=some (rootMap a c j x) := by
  rcases ok with lo|eq|hi
  · simp [rootRow,apEntry,fromEnd,rootMap,lo,not_lt.mpr upper]
  · subst x
    simp [rootRow,apEntry,fromEnd,rootMap,show a≤c+1 by omega,ac]
  · simp [rootRow,apEntry,fromEnd,rootMap,not_lt.mpr upper,show ¬x<a by omega,
      show x≠a by omega,show ¬x<c by omega]

theorem root_ap {a c j : ℕ} (ac : a<c) (s : Row)
    (upper : ∀ x∈s,x≤c+1) (named : ∀ x∈s,x<a ∨ x=a ∨ c≤x) :
    ap s (rootRow a c j).1 2=some (s.map (rootMap a c j)) :=
  ap_of_entries (by simp [rootRow,fromEnd,show c≠0 by omega])
    (fun x hx=>root_entry ac (upper x hx) (named x hx))

theorem root_native {a c j : ℕ} (a3 : 3<a) (ac : a<c) :
    ap [0,1,2,a,c,c+1] (rootRow a c j).1 2=some (nodeRow (c+1) j).1 := by
  have fixed (x : ℕ) (h : x<a) : rootMap a c j x=x := if_pos h
  have fa : rootMap a c j a=c+1 := by simp [rootMap]
  have fc : rootMap a c j c=j := by
    simp [rootMap,show ¬c<a by omega,show c≠a by omega]
  have fc1 : rootMap a c j (c+1)=j+1 := by
    simp [rootMap,show ¬c+1<a by omega,show c+1≠a by omega]
    omega
  rw [root_ap ac _ (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega)]
  simp [nodeRow,fixed 0 (by omega),fixed 1 (by omega),fixed 2 (by omega),fa,fc,fc1]

theorem root_peel {s t a c j : ℕ} (st : s<t) (ta : t+2<a) (ac : a<c) :
    ap (firstRow s t a c).1 (rootRow a c j).1 2=some (firstRow s t (c+1) j).1 := by
  have fixed (x : ℕ) (h : x<a) : rootMap a c j x=x := if_pos h
  have fa : rootMap a c j a=c+1 := by simp [rootMap]
  have fc : rootMap a c j c=j := by
    simp [rootMap,show ¬c<a by omega,show c≠a by omega]
  have fc1 : rootMap a c j (c+1)=j+1 := by
    simp [rootMap,show ¬c+1<a by omega,show c+1≠a by omega]
    omega
  rw [root_ap ac _ (by intro x hx; simp [firstRow,X_head] at hx; omega)
    (by intro x hx; simp [firstRow,X_head] at hx; omega)]
  simp [firstRow,X_head,fixed s (by omega),fixed t (by omega),fixed (t+1) (by omega),fa,fc,fc1]

theorem root_case {P B : Pat} {a c j : ℕ} (big : P.length≠1) (pos : 0<a)
    (copy : copied (P++[rootRow a c j])=some B) :
    case (P++[rootRow a c j])=.M := by
  have h : (P++[rootRow a c j]).length≠2 := by simp only [List.length_append,List.length_singleton]; omega
  rw [case,if_neg h,copy,if_neg (Option.some_ne_none _),kind,if_neg h,
    List.getLast?_append,List.getLast?_singleton]
  simp [rootRow,show a≠0 by omega]

theorem first_root_return {P : Pat} {a c d : ℕ} (H : FirstHistory P a c d)
    (j : ℕ) (size : P.length≠1) (st : Stable P) :
    Replay (d+1) (P++[rootRow a c j]) (P++[nodeRow (c+1) j]) := by
  cases H with
  | native lo ac first =>
    have cp := one_copy (i:=c) rfl rfl (by decide : 4≤5) size first
      (root_native (j:=j) lo ac) (by simp [nodeRow])
    exact .transient (root_case size (by omega) cp)
      (unchanged_completion st (by simp [nodeRow,suitable]) cp) (.done _)
  | @shifted s t a c d older gap ac first =>
    have cp := one_copy (i:=c) rfl rfl (by decide : 4≤5) size first
      (root_peel (j:=j) older.addresses.2 gap ac) rfl
    have next := older.first_return (c+1) j (by omega) size st
    exact .transient (root_case size (by omega) cp)
      (unchanged_completion st (by simp [firstRow,X_head,suitable]) cp) next

end LogicUnity.CrossRepo.WideCompanionRootReturn

#print axioms LogicUnity.CrossRepo.WideCompanionRootReturn.first_root_return
