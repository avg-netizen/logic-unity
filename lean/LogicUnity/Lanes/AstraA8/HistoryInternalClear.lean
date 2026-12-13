import LogicUnity.Lanes.AstraA8.HistoryProfileInternalAnyM

/-! Old names fixed below the working cut cannot change from
nonsource to source under ordinary grafting and replication.
This does not assume a high caller head. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {p i j : ℕ} {t r : R} {H V B : Pat} {f : ℕ→ℕ}

theorem Clear.map_old_fixed_single (old : Clear Γ p [t])
    (native : RowAt i t) (mapped : RowAt j (mapRow f t))
    (fixed : ∀ x∈t.1,f x<p → f x=x) :
    Clear Γ p [mapRow f t] := by
  intro u mu y my
  obtain rfl := List.mem_singleton.mp mu
  by_cases high : p≤y
  · exact .inr (.inr (.inl high))
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  have ex := fixed x mx (by omega)
  rcases old t (by simp) x mx with low|saved|inside|free
  · exact .inl (ex.symm ▸ low)
  · exact .inr (.inl (ex.symm ▸ saved))
  · omega
  refine .inr (.inr (.inr ⟨fun k m=>ex.symm ▸ free.1 k m,?_⟩))
  intro eq
  have tgtHead : hd (mapRow f t)<p := (hd_src mapped).trans_lt (eq ▸ (lt_of_not_ge high))
  have hHead : hd (mapRow f t)=hd t := by
    rw [Loose.head native]
    exact fixed _ (head_mem native) (by rwa [←Loose.head native f])
  have srcEq : src (mapRow f t)=f (src t) := by
    unfold src
    rw [hHead]
    split
    · change fromEnd (t.1.map f) 3=f (fromEnd t.1 3)
      exact Loose.last f (by omega) native.nontrivial
    change fromEnd (t.1.map f) (t.2+2)=f (fromEnd t.1 (t.2+2))
    exact Loose.last f (by omega) native.step_fits
  have stay := fixed _ (src_mem native) (by rw [←srcEq,←eq];omega)
  exact free.2 (ex.symm.trans (eq.trans (srcEq.trans stay)))

theorem Clear.map_old_fixed (old : Clear Γ p B)
    (native : ∀ t∈B,∃ i,RowAt i t)
    (mapped : ∀ t∈B,∃ j,RowAt j (mapRow f t))
    (fixed : ∀ t∈B,∀ x∈t.1,f x<p → f x=x) :
    Clear Γ p (B.map (mapRow f)) := by
  intro u mem y ym
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,v⟩ := native t mt
  obtain ⟨_,w⟩ := mapped t mt
  exact (Clear.map_old_fixed_single (fun q mq x mx=>old q ((List.mem_singleton.mp mq).symm ▸ mt) x mx)
    v w (fixed t mt)) _ (by simp) y ym

theorem old_entry_of_internal_copy (row : RowAt i r) (inside : p≤cutLo r)
    {x : ℕ} (support : Dom r x) (below : act r x<p) : act r x=x := by
  by_cases prev : x<hd r
  · exact Loose.fix row prev
  exact ((act_band row support (by omega)).not_gt (below.trans_le inside)).elim

theorem internal_ordinary_clear (v : Valid (H++V++[r])) (link : H.length+1=p)
    (old : Clear Γ p (V++[r])) (baseLen : 2≤H.length) (internal : H.length<cutLo r)
    (fit : Fits r (spanRows (H++V) r)) :
    Clear Γ p (V++(spanRows (H++V) r).map (mapRow (act r))) := by
  let T := spanRows (H++V) r
  have sub : T⊆V := fun t mt=>tail_drop internal V (List.mem_of_mem_take mt)
  have recv := copied_of_fits_pos v (by omega) (by rw [List.length_append];omega) fit
  have mapped := copied_valid v recv
  have keeps : Clear Γ p (T.map (mapRow (act r))) :=
    Clear.map_old_fixed (fun t m=>old t (List.mem_append_left _ (sub m)))
      (fun t m=>row_mem v (List.mem_append_left _ (List.mem_append_right _ (sub m))))
      (fun t m=>row_mem mapped (List.mem_append_right _ (List.mem_map_of_mem m)))
      (fun t m x mx h=>old_entry_of_internal_copy (rowAt_last v) (by omega) (fit.dom _ m _ mx) h)
  intro t m x mx
  rcases List.mem_append.mp m with org|copy
  · exact old t (List.mem_append_left _ org) x mx
  exact keeps t copy x mx

theorem shift_copies_clear {a k : ℕ} (floor : p≤a) (old : Clear Γ p B)
    (rows : ∀ r∈B,∃ i,RowAt i r) (copyAfter : ∀ r∈B,∃ i, a ≤ i ∧ RowAt i r) :
    Clear Γ p (RawTransientClosure.copies a B k) := by
  induction k with
  | zero => simp [RawTransientClosure.copies,Clear]
  | succ n ih =>
    rw [RawTransientClosure.copies]
    have right := Clear.map_old_fixed (f:=sh a (B.length*n)) old rows (by
      intro t m
      obtain ⟨i,lo,r⟩ := copyAfter t m
      exact ⟨_,rowAt_shift r lo⟩) (by
      intro t m x mx lt
      by_cases before : x<a
      · exact if_pos before
      simp only [sh,if_neg before] at lt
      omega)
    intro t m x mx
    rcases List.mem_append.mp m with l|r
    · exact ih t l x mx
    exact right t r x mx

theorem internal_limit_clear (v : Valid (H++V++[([0,1,2,i,j,p],3)]))
    {c n : ℕ} (link : H.length+1=c) (inside : H.length < i)
    (old : Clear Γ c V) :
    Clear Γ c (V.take (i-1-H.length)++RawTransientClosure.copies i ((H++V).drop (i-1)) n) := by
  let T := (H++V).drop (i-1)
  have toV : T⊆V := tail_drop inside V
  have after (t : R) (m : t∈T) : ∃ k, i ≤ k ∧ RowAt k t := by
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem m
    have time : i-1+k<(H++V).length := by
      change k<((H++V).drop (i-1)).length at hk
      rw [List.length_drop] at hk
      omega
    have row := v.rows (i-1+k) (by rw [List.length_append];omega)
    rw [List.getElem_append_left time] at row
    have back : (H++V)[i-1+k]=t := by
      exact (List.getElem_drop (h:=hk)).symm.trans eq
    rw [back] at row
    exact ⟨_,by omega,row⟩
  have next := shift_copies_clear (k:=n) (show c ≤ i by omega)
    (fun t m=>old t (toV m)) (fun t m=>by obtain ⟨k,_,r⟩ := after t m;exact ⟨k,r⟩) after
  intro t m x mx
  rcases List.mem_append.mp m with pre|cp
  · exact old t (List.mem_of_mem_take pre) x mx
  exact next t cp x mx

/-- A changed finish has a specific open gap in the appended suffix.
No row in the unchanged stable prefix can witness it. -/
theorem changed_finish_has_appended_packet (v : Valid (H++V)) (s : Stable H)
    (changed : finish (H++V) ≠ H++V) :
    ∃ t∈V, suitable t.1=true ∧ names (H++V) t≠[] := by
  by_contra no
  apply changed
  apply finish_stable v
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable (H++V)[j].1=true → Triv (H++V) (H++V)[j]
  intro fit
  rcases List.mem_append.mp (List.getElem_mem h) with old|copy
  · exact s V _ old fit
  have eq : names (H++V) (H++V)[j]=[] := by
    by_contra openGap
    exact no ⟨_,copy,fit,openGap⟩
  unfold Triv
  rw [names,List.reverse_eq_nil_iff] at eq
  exact eq

#print axioms internal_ordinary_clear
#print axioms internal_limit_clear
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
