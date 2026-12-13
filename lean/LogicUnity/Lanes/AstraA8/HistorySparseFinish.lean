import LogicUnity.Lanes.AstraA8.HistorySparseCompletion

/-! The arbitrary-width completion sweep accepts sparse actions when their
seam demands are met. When every gap starts in the appended region, the
demands are automatic and the exact original sparse action transports
the completed rows. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {H K B C D : Pat} {q : R} {L : ℕ→Prop} {f : ℕ→ℕ} {i n : ℕ}

/-- Values on unnamed old addresses can be clipped without changing
any retained support or the affine tail. -/
noncomputable def clip (L : ℕ→Prop) (i : ℕ) (f : ℕ→ℕ) (x : ℕ) : ℕ := by
  classical
  exact if x < i ∧ ¬L x then 0 else f x

theorem clip_eq {x : ℕ} (h : L x) : clip L i f x=f x := by
  unfold clip
  exact if_neg (fun bad=>bad.2 h)

theorem clip_map (on : OnRows L B) : B.map (mapRow (clip L i f))=B.map (mapRow f) := by
  apply List.map_congr_left
  intro r m
  unfold mapRow
  rw [List.map_congr_left (fun x h=>clip_eq (on _ m _ h))]

theorem Ren.clip (F : Ren H.length K.length L f) :
    Ren H.length K.length L (clip L (H.length+1) f) :=
  ⟨F.baseLen,F.le,F.small,fun x lo=>by rw [clip_eq (F.small _ lo),F.fix _ lo],
    F.high,fun x hi=>by rw [clip_eq (F.high _ hi),F.shift _ hi],
    fun x y lt=>by rw [clip_eq x,clip_eq y]; exact F.lt x y lt⟩

theorem clip_placement (F : Ren H.length K.length L f) :
    Placement (H.length+1) (clip L (H.length+1) f) := by
  have start : f (H.length+1)=K.length+1 := by rw [F.shift _ (by omega)]; have := F.le;omega
  refine ⟨?_,?_⟩
  · intro x lt
    rw [clip_eq (F.high (H.length+1) (by omega)),start]
    by_cases h : L x
    · rw [clip_eq h]
      exact Nat.lt_succ_of_le (F.low h (by omega))
    rw [clip,if_pos ⟨lt,h⟩]
    omega
  intro d
  rw [clip_eq (F.high _ (by omega)),clip_eq (F.high _ (by omega)),F.shift _ (by omega),start]
  have := F.le
  omega

theorem finish_of_seams (F : Ren H.length K.length L f) (v : Valid (H++B))
    (w : Valid (K++B.map (mapRow f))) (left : Stable H) (right : Stable K) (on : OnRows L B)
    (seams : ∀ r∈B, suitable r.1=true →
      SeamDemand (K++B.map (mapRow f)) H.length (gapLo r) (clip L (H.length+1) f)
        (gapHi r) (names (H++B) r).reverse) :
    finish (K++B.map (mapRow f))=
      K++((finish (H++B)).drop H.length).map (mapRow (clip L (H.length+1) f)) := by
  have e := clip_map (i:=H.length+1) (f:=f) on
  rw [←e] at w seams ⊢
  have move := clip_placement F
  have clipped := Ren.clip F
  have atCut : clip L (H.length+1) f (H.length+1)=K.length+1 := by
    rw [clipped.shift _ (by omega)]
    have := F.le;omega
  exact transport v w left right move atCut ((routes_iff_seams clipped v on).mpr seams)

theorem faces_support {T : Row} (row : ∀ x∈q.1,L x) (extra : ∀ x∈T,L x)
    (high : ∀ x, i≤x → L x) : OnRows L (compBlock q i T) := by
  have face (j d : ℕ) : ∀ x∈q.1.take q.2++T.take j++(q.1.drop q.2).dropLast++List.range' (i+1) d,L x := by
    intro x mx
    rcases List.mem_append.mp mx with m|m
    · rcases List.mem_append.mp m with m|m
      · rcases List.mem_append.mp m with m|m
        · exact row _ (List.mem_of_mem_take m)
        exact extra _ (List.mem_of_mem_take m)
      exact row _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast m))
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
    exact high _ (by omega)
  intro r mr x mx
  rw [faces] at mr
  rcases List.mem_append.mp mr with m|m
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact face _ _ _ mx
  obtain rfl := List.mem_singleton.mp m
  exact face _ _ _ mx

theorem sweep_support (rows : OnRows L B) (tail : OnRows L D)
    (namesOk : ∀ r∈B, suitable r.1=true → ∀ x∈names C r,L x)
    (high : ∀ x, i≤x → L x) : OnRows L (sweep C i B D) := by
  induction B generalizing i with
  | nil => exact tail
  | cons r R ih =>
    have body := ih (i:=i+1) (fun t m=>rows t (List.mem_cons_of_mem _ m))
      (fun t m=>namesOk t (List.mem_cons_of_mem _ m)) (fun x hx=>high x (by omega : i≤x))
    rw [sweep,place]
    by_cases h : suitable r.1=true
    · rw [if_pos h,put]
      intro t mt x mx
      rcases List.mem_append.mp mt with m|m
      · exact faces_support (rows _ (by simp)) (namesOk _ (by simp) h) high _ m _ mx
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
      unfold sh
      split
      · exact body _ mu _ mz
      exact high _ (by omega)
    rw [if_neg h]
    intro t mt x mx
    rcases List.mem_cons.mp mt with rfl|m
    · exact rows _ (by simp) _ mx
    exact body _ m _ mx

theorem internal_finish_support (F : Ren H.length K.length L f) (v : Valid (H++B))
    (left : Stable H) (on : OnRows L B) (all : ∀ r∈B, suitable r.1=true → H.length≤gapLo r) :
    OnRows L ((finish (H++B)).drop H.length) := by
  rw [finish_block v left,List.drop_left]
  apply sweep_support on (by simp only [OnRows,List.not_mem_nil];intros;contradiction)
  · intro r mr suit x mx
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mr)
    have row := v.rows j hj
    rw [e] at row
    have b := gap_bounds row suit
    have bd : gapHi r≤(H++B).length := by omega
    have native := (names_iff v b.1 bd).mp rfl
    have above := path_above native b.1 x (List.mem_cons_of_mem _ (List.mem_reverse.mpr mx))
    exact F.high _ ((all _ mr suit).trans_lt above)
  exact fun x hx=>F.high _ (by omega)

theorem finish_of_internal_gaps (F : Ren H.length K.length L f) (v : Valid (H++B))
    (w : Valid (K++B.map (mapRow f))) (left : Stable H) (right : Stable K) (on : OnRows L B)
    (all : ∀ r∈B, suitable r.1=true → H.length≤gapLo r) :
    finish (K++B.map (mapRow f))=K++((finish (H++B)).drop H.length).map (mapRow f) := by
  have m := clip_map (i:=H.length+1) (f:=f) on
  have seams := (routes_iff_seams (Ren.clip F) v on).mp
    (routes_of_internal_gaps (Ren.clip F) v on all)
  rw [m] at seams
  have completed := internal_finish_support F v left on all
  rw [finish_of_seams F v w left right on seams,clip_map completed]

#print axioms finish_of_seams
#print axioms sweep_support
#print axioms internal_finish_support
#print axioms finish_of_internal_gaps
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
