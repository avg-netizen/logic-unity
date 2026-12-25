import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamTyped
import LogicUnity.Lanes.AstraA2.Prefix

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.DotRankWidthFiveSeam

private theorem rel_left {α β : Type} {rel : α → β → Prop} {A B}
    (r:List.Forall₂ rel A B) {a:α} (m:a∈A) : ∃ b, b∈B ∧ rel a b := by
  induction r with
  | nil => contradiction
  | @cons x y xs ys xy _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨y,by simp,xy⟩
    · obtain ⟨v,mv,e⟩ := ih m
      exact ⟨v,List.mem_cons_of_mem _ mv,e⟩

private theorem rel_right {α β : Type} {rel : α → β → Prop} {A B}
    (r:List.Forall₂ rel A B) {b:β} (m:b∈B) : ∃ a, a∈A ∧ rel a b := by
  induction r with
  | nil => contradiction
  | @cons x y xs ys xy _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨x,by simp,xy⟩
    · obtain ⟨v,mv,e⟩ := ih m
      exact ⟨v,List.mem_cons_of_mem _ mv,e⟩

private theorem root_triv {H:Pat} (baseH:base<+:H) (z:Row) :
    Triv H ([0,1,2]++z,2) := by
  obtain ⟨D,rfl⟩ := baseH
  rfl

/-- All odd rows in a decorated tail are the same ordinary roots.
Any fixed stable base yields stable tails on both sides. -/
theorem aligned_stable {p h b c d : ℕ} {H P Q : Pat}
    (sH:Stable H) (baseH:base<+:H)
    (rel:Generic.Aligned (PairRel p h b c d) H P Q) : Stable P ∧ Stable Q := by
  obtain ⟨A,B,rfl,rfl,e⟩ := rel
  constructor
  · intro T r mr su
    rcases List.mem_append.mp mr with m|m
    · simpa only [List.append_assoc] using sH (A++T) r m su
    · obtain ⟨s,_,q⟩:=rel_left e m
      obtain ⟨z,_,rfl,_⟩ := root_only q su
      exact root_triv (baseH.trans ((List.prefix_append H A).trans (List.prefix_append ..))) z
  · intro T s ms su
    rcases List.mem_append.mp ms with m|m
    · simpa only [List.append_assoc] using sH (B++T) s m su
    · obtain ⟨r,_,q⟩:=rel_right e m
      obtain ⟨z,_,rfl,rfl⟩ := root_only q ((suit_same q).trans su)
      exact root_triv (baseH.trans ((List.prefix_append H B).trans (List.prefix_append ..))) z

private theorem fold_no_comp (Q:Pat) (ks:List ℕ)
    (h:∀ k∈ks,fullcomp Q (k+1)=Q) :
    ks.foldl (fun acc k=>fullcomp acc (k+1)) Q = Q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons,h k (by simp)]
    exact ih (fun j hj=>h j (by simp [hj]))

theorem M_eq_copy_stable {P Q:Pat} (c:copied P=some Q) (s:Stable Q) :
    M P=some Q := by
  unfold M
  rw [c,Option.map_some]
  congr 1
  apply fold_no_comp
  intro k hk
  have b : k<Q.length := List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hk).1)
  have su := (List.mem_filter.mp hk).2
  have get : Q[k]? = some (Q.getD k ([],0)) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  have mem : Q.getD k ([],0)∈Q := by
    rw [List.getD_eq_getElem _ _ b];exact List.getElem_mem _
  exact fullcomp_triv get (by simpa using s [] _ mem su)

/-- All actual M calls at a shared high four-row relay commute with the
typed decoration, including the full completion sweep. -/
theorem M_pair_aligned {p h b c d x y n:ℕ} {H A B:Pat}
    (hH:2≤H.length) (sH:Stable H) (baseH:base<+:H)
    (p3:3≤p) (hh:h<p) (hb:b<p) (hc:c<p) (hd:d<p)
    (rel:List.Forall₂ (PairRel p h b c d) A B)
    (px:p≤x) (xy:x<y) (yn:y<n)
    (at':(H++A).length+1=n) (lo:H.length+1≤y) :
    OptRel (Generic.Aligned (PairRel p h b c d) H)
      (M ((H++A)++[([x,y,n,n+1],1)]))
      (M ((H++B)++[([x,y,n,n+1],1)])) := by
  have m := pair_seam px xy yn
  have q:=Generic.copied_aligned rel m (fun _ _ r=>remap p3 hh hb hc hd m r) hH
    (by change H.length≤y-1;omega) (by change y-1-H.length+(n-y)≤A.length;simp only [List.length_append] at at';omega)
  cases ea : copied ((H++A)++[([x,y,n,n+1],1)]) with
  | none =>
    cases eb : copied ((H++B)++[([x,y,n,n+1],1)]) with
    | none => simp only [M,ea,eb,Option.map_none];exact .none
    | some Q => rw [ea,eb] at q;cases q
  | some P =>
    cases eb : copied ((H++B)++[([x,y,n,n+1],1)]) with
    | none => rw [ea,eb] at q;cases q
    | some Q =>
      rw [ea,eb] at q
      cases q with
      | some e =>
        have st:=aligned_stable sH baseH e.1
        rw [M_eq_copy_stable ea st.1,M_eq_copy_stable eb st.2]
        exact .some e.1

#print axioms aligned_stable
#print axioms M_eq_copy_stable
#print axioms M_pair_aligned
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
