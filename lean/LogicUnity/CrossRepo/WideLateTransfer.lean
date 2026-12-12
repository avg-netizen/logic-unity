import LogicUnity.CrossRepo.WidePackedBottom

/-! The packed read ends in its translated leading X.
The X transfers the exact initial even ladder; all middle
rows are retained, not replaced by a two-row fiction. -/
namespace LogicUnity.CrossRepo.WideLateTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmTall WideWarmEven
open LogicUnity.CrossRepo.WideWarmSweep WideHeadCompletion WideWarmSourceCopies WideWarmPair
open LogicUnity.CrossRepo.WideWarmExit (case_of_copy)
open LogicUnity.CrossRepo.WidePackedBottom WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupMiddle (transferRequest)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

structure Band {k : ℕ} (S : HeadSite k) where
  rows : Pat
  span : S.parent+rows.length=S.seam
  present : (⟨S.parent,rows++[leadX S]⟩ : Slice).Present S.preRows
  names : ∀ r∈rows,∀ x∈r.1,x≤S.start ∧ bottomNames S.u S.v x

def Band.slice {k : ℕ} {S : HeadSite k} (B : Band S) : Slice :=
  ⟨S.parent,B.rows++[leadX S]⟩

theorem packed_last {k : ℕ} (S : HeadSite k) (H : Packed S) (ne : S.spine≠[]) :
    S.spine.getLastD 0=S.v+S.spine.length+1 := by
  cases h : S.spine.length with
  | zero => exact (ne (List.length_eq_zero_iff.mp h)).elim
  | succ n =>
    rw [H.1,h,List.range'_concat]
    simp
    omega

theorem transfer_tail {k : ℕ} (S : HeadSite k) (pack : Packed S) (ne : S.spine≠[])
    (se : S.start=S.seam+1) (B : Band S)
    (e : Bool) (P : Pat) (a c : ℕ) (b : AnchorBottom S e a) (ac : a<c)
    (addr : P.length+1=c) (stable : Stable P) (retained : S.preRows<+:P)
    (finish : let Q := P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c
              let K := Q++B.rows.map (mapRow (bottomMap S.u S.v a c))
      ∀ r∈B.rows.map (mapRow (bottomMap S.u S.v a c)),suitable r.1=true→Local K r) :
    let Q := P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c
    let K := Q++B.rows.map (mapRow (bottomMap S.u S.v a c))
    Replay 2 (bottom S e P a c)
      (K++evens [S.u,S.v,S.v+1] S.spine (Q.length+1) (K.length+1)) := by
  let H := [S.u,S.v,S.v+1]
  let Q := P++evens H (bottomSpine S false) a c
  let f := bottomMap S.u S.v a c
  let G := B.rows.map (mapRow f)
  let K := Q++G
  let j := Q.length+1
  let n := K.length+1
  let w := bottomSpine S e
  let pad := parityPad e
  let t := tallRequest S.u S.v w a c pad
  have uv := S.head_increases
  have p := S.parent_large
  have low := S.parent_before
  have hi := S.seam_before
  have sp := B.span
  have top : S.start≤a := by cases e; exact (b.1 rfl).ge; exact (b.2 rfl).le
  have par := pack.2
  have vv (x : ℕ) (h : S.v≤x) : f x=c+x-S.v := by
    simp [f,bottomMap,show ¬x<S.u by omega,show x≠S.u by omega]
  have ua : f S.u=a := by simp [f,bottomMap]
  have fv : f S.v=c := by rw [vv _ le_rfl]; omega
  have len : j=c+S.spine.length+2 := by
    simp [j,Q,evens_length,bottomSpine,Nat.add_assoc] <;> omega
  have nn : n=j+B.rows.length := by simp only [n,K,G,List.length_append,List.length_map,j]; omega
  have fp : f S.parent=j := by rw [vv _ (by omega),len]; omega
  have fst : f S.seam=n := by rw [vv _ (by omega),nn,len]; omega
  have fnd : f (S.seam+1)=n+1 := by rw [vv _ (by omega),nn,len]; omega
  have fl : f (S.spine.getLastD 0)=c+(S.spine.length+1) := by
    rw [packed_last S pack ne,vv _ (by omega)]
    omega
  have lastImage : mapRow f (leadX S)=transferRequest a c (S.spine.length+1) j n := by
    simp only [leadX,X_head,transferRequest,mapRow,List.map_cons,List.map_nil,ua,fv,fl,fp,fst,fnd]
  let A := B.slice
  have stop : A.stop=S.start := by
    simp only [A,Band.slice,Slice.stop,List.length_append,List.length_singleton]
    omega
  have name : ∀ r∈A.rows,∀ x∈r.1,x≤S.start ∧ bottomNames S.u S.v x := by
    intro r hr x hx
    rcases List.mem_append.mp hr with φ|τ
    · exact B.names r φ x hx
    · obtain rfl := List.mem_singleton.mp τ
      simp only [leadX,X_head,packed_last S pack ne,List.mem_cons,List.not_mem_nil,or_false] at hx
      unfold bottomNames
      omega
  have sizes : P.length≠1 := by
    have hl := retained.length_le
    have h := S.start_at
    omega
  have cp := mapped_bottom S pack e b ac A rfl stop (B.present.extend retained) sizes name
  change copied (Q++[t])=some (Q++(B.rows++[leadX S]).map (mapRow f)) at cp
  rw [List.map_append,List.map_singleton,lastImage,←List.append_assoc] at cp
  change copied (Q++[t])=some (K++[transferRequest a c (S.spine.length+1) j n]) at cp
  have qStable : Stable Q := stable_even_suffix stable (evens_unsuitable H _ _ _ rfl)
  have kStable : Stable K := WideCleanupPair.stable_append_local qStable finish
  have mv := M_of_triv cp (by
    intro r hr suitableRow
    rcases List.mem_append.mp hr with old|new
    · exact kStable [_] r old suitableRow
    · obtain rfl := List.mem_singleton.mp new
      simp [transferRequest,suitable] at suitableRow)
  have nQ : Q.length≠1 := by have x := (List.prefix_append P (evens H (bottomSpine S false) a c)).length_le; omega
  have tsize : 7<t.1.length := by
    change 7<(tall S.u S.v w a c pad).length
    rw [tall_length]
    cases e <;> simp [w,bottomSpine,step,pad,parityPad] <;> omega
  have cc := case_of_copy nQ cp (by intro q; have h := q.2.1; omega : ¬(t.1.take 3=[0,1,2] ∧ t.1.length=6 ∧ t.2=3))
    (by omega : t.1.length≠5)
  have included : P++evens H S.spine a c<+:K := by
    dsimp only [K,Q]
    rw [show bottomSpine S false=S.spine++[S.parent] by simp [bottomSpine],
      evens_extend_public,←List.append_assoc]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  obtain ⟨D,hD⟩ := included
  have en : ∀ x∈S.spine,x<a := fun x hx=>((S.older x hx).trans (low.trans hi)).trans_le top
  have hn : ∀ x∈H,x<a := by intro x hx; simp [H] at hx; omega
  have mv2 := WideWarmTransfer.cleanup_middle_M P D H S.spine a c j n addr (by omega) hn ac en rfl (hD.symm ▸ kStable)
  rw [hD] at mv2
  have cp2 := WideWarmTransfer.copy_middle P D H S.spine a c j n addr (by omega) hn ac en
  change copied ((P++evens H S.spine a c++D)++[transferRequest a c (S.spine.length+1) j n])=some _ at cp2
  rw [hD] at cp2
  have nK : K.length≠1 := by dsimp [K]; simp only [List.length_append]; omega
  have cc2 := case_of_copy nK cp2 (by simp [transferRequest,show a≠0 by omega])
    (by simp [transferRequest])
  exact .transient cc mv (.transient cc2 mv2 (.done _))

end LogicUnity.CrossRepo.WideLateTransfer
