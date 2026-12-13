import LogicUnity.Lanes.AstraA8.HistorySparseSlice
import LogicUnity.Lanes.AstraA8.WideTransport

/-! A completion path in a sparsely transplanted suffix commutes up to its
first old-context node, if any. Only the residual path in the old context
needs an independent certificate. No bound on width or chain length. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {H K B : Pat} {q : R} {L : ℕ→Prop} {f : ℕ→ℕ} {lo x : ℕ} {T : Row}

theorem mapped_predecessor (F : Ren H.length K.length L f)
    (h : H.length<x) (b : x≤(H++B).length) :
    predecessor (K++B.map (mapRow f)) (f x)=f (predecessor (H++B) x) := by
  have oldIdx : x-1<(H++B).length := by omega
  have src : H.length≤x-1 := by omega
  have eq := F.shift _ h
  have len := F.le
  have dst : K.length≤f x-1 := by omega
  have idx : f x-1<(K++B.map (mapRow f)).length := by
    simp only [List.length_append,List.length_map] at b ⊢
    omega
  have z : f x-1-K.length=x-1-H.length := by omega
  unfold predecessor
  rw [List.getD_eq_getElem _ _ idx,List.getD_eq_getElem _ _ oldIdx,
    List.getElem_append_right dst,List.getElem_append_right src,List.getElem_map]
  have srcB : x-1-H.length<B.length := by simp only [List.length_append] at b; omega
  have dstB : f x-1-K.length<B.length := by omega
  have same : B[f x-1-K.length]=B[x-1-H.length] := by congr 1
  rw [same]
  exact F.last _ _

theorem predecessor_supported (v : Valid (H++B)) (on : OnRows L B)
    (h : H.length<x) (b : x≤(H++B).length) : L (predecessor (H++B) x) := by
  have idx : x-1<(H++B).length := by omega
  have cut : H.length≤x-1 := by omega
  have ihere : x-1-H.length<B.length := by simp only [List.length_append] at b; omega
  have r := v.rows _ idx
  unfold predecessor
  rw [List.getD_eq_getElem _ _ idx,List.getElem_append_right cut]
  apply on _ (List.getElem_mem _)
  have hn : 3≤(H++B)[x-1].1.length := r.nontrivial
  rw [List.getElem_append_right cut] at hn
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ (by omega : B[x-1-H.length].1.length-3<B[x-1-H.length].1.length)]
  exact List.getElem_mem _

/-- If a chain crosses the seam while still active, test the whole
remaining route at the first old node. Stop without a test if it
ends on a newly appended node. -/
def SeamDemand (Q : Pat) (cut lo : ℕ) (f : ℕ→ℕ) : ℕ→Row→Prop
  | x, [] => if x≤cut then Wide.Path Q (f lo) (f x) [] else True
  | x, y::ys => if x≤cut then Wide.Path Q (f lo) (f x) ((y::ys).map f)
                else SeamDemand Q cut lo f y ys

theorem path_iff_seam (F : Ren H.length K.length L f) (v : Valid (H++B))
    (on : OnRows L B) (lower : L lo) (b : x≤(H++B).length)
    (native : Wide.Path (H++B) lo x T) :
    Wide.Path (K++B.map (mapRow f)) (f lo) (f x) (T.map f) ↔
      SeamDemand (K++B.map (mapRow f)) H.length lo f x T := by
  induction T generalizing x with
  | nil =>
    by_cases old : x≤H.length
    · simp [SeamDemand,old]
    rw [List.map_nil,SeamDemand,if_neg old,iff_true,Wide.Path,mapped_predecessor F (by omega) b]
    change predecessor (H++B) x≤lo at native
    have p := predecessor_supported v on (by omega) b
    rcases native.eq_or_lt with e|lt
    · rw [e]
    exact (F.lt p lower lt).le
  | cons y ys ih =>
    by_cases old : x≤H.length
    · simp [SeamDemand,old]
    obtain ⟨eq,order,tail⟩ := native
    have b' : y≤(H++B).length := by
      have smaller := predecessor_lt v (by omega : 0<x) b
      omega
    have ysupp : L y := eq ▸ predecessor_supported v on (by omega) b
    rw [List.map_cons,SeamDemand,if_neg old,Wide.Path,mapped_predecessor F (by omega) b,eq,
      ih b' tail]
    simp [F.lt lower ysupp order]

theorem seam_trivial (inside : ∀ y∈x::T,H.length<y) :
    SeamDemand K H.length lo f x T := by
  induction T generalizing x with
  | nil =>
    have high := inside x (by simp)
    simp [SeamDemand,high.not_ge]
  | cons y ys ih =>
    have high := inside x (by simp)
    rw [SeamDemand,if_neg high.not_ge]
    exact ih (fun z hz=>inside z (List.mem_cons_of_mem _ hz))

theorem local_path (F : Ren H.length K.length L f) (v : Valid (H++B))
    (on : OnRows L B) (lower : L lo) (b : x≤(H++B).length)
    (native : Wide.Path (H++B) lo x T) (inside : ∀ y∈x::T,H.length<y) :
    Wide.Path (K++B.map (mapRow f)) (f lo) (f x) (T.map f) :=
  (path_iff_seam F v on lower b native).mpr (seam_trivial inside)

theorem path_above (native : Wide.Path (H++B) lo x T) (hi : lo<x) :
    ∀ y∈x::T, lo<y := by
  induction T generalizing x with
  | nil => simpa using hi
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|rest
    · exact hi
    exact ih native.2.2 native.2.1 _ rest

theorem routes_iff_seams (F : Ren H.length K.length L f) (v : Valid (H++B))
    (on : OnRows L B) :
    Routes (H++B) (K++B.map (mapRow f)) f B ↔
      ∀ r∈B, suitable r.1=true →
        SeamDemand (K++B.map (mapRow f)) H.length (gapLo r) f (gapHi r)
          (names (H++B) r).reverse := by
  unfold Routes
  apply forall_congr' fun r=>forall_congr' fun mt=>forall_congr' fun suit=>?_
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mt)
  have row := v.rows j hj
  rw [e] at row
  have bounds := gap_bounds row suit
  have highBound : gapHi r≤(H++B).length := by omega
  have native := (names_iff v bounds.1 highBound).mp rfl
  have size := suitable_size row suit
  have support : L (gapLo r) := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)]
    exact on _ mt _ (List.getElem_mem _)
  simpa only [gapLo,gapHi,mapRow,F.get,List.map_reverse] using
    (path_iff_seam F v on support highBound native)

theorem routes_of_internal_gaps (F : Ren H.length K.length L f) (v : Valid (H++B))
    (on : OnRows L B) (all : ∀ r∈B, suitable r.1=true → H.length≤gapLo r) :
    Routes (H++B) (K++B.map (mapRow f)) f B := by
  apply (routes_iff_seams F v on).mpr
  intro r mt suit
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mt)
  have row := v.rows j hj
  rw [e] at row
  have b := gap_bounds row suit
  have bound : gapHi r≤(H++B).length := by omega
  have native := (names_iff v b.1 bound).mp rfl
  have h := path_above native b.1
  exact seam_trivial (fun y my=>(all _ mt suit).trans_lt (h _ my))

#print axioms mapped_predecessor
#print axioms path_iff_seam
#print axioms local_path
#print axioms routes_iff_seams
#print axioms routes_of_internal_gaps
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
