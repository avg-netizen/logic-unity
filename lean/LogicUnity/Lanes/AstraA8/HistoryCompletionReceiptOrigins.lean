import LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlanner

/-! Exact old-name provenance through completion. A
pre-completion tile can be paid and still acquire a
new old-name obligation through an actual routed
insertion. Affine shifts cannot cause that failure. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {H B D C : Pat} {r : R} {i x : ℕ} {T : Row}

def UsesName (B : Pat) (x : ℕ) : Prop := ∃ r∈B,x∈r.1

theorem uses_append : UsesName (B++D) x ↔ UsesName B x ∨ UsesName D x := by
  simp only [UsesName,List.mem_append]
  constructor
  · rintro ⟨r,h|h,m⟩
    · exact .inl ⟨r,h,m⟩
    exact .inr ⟨r,h,m⟩
  · rintro (⟨r,h,m⟩|⟨r,h,m⟩)
    · exact ⟨r,.inl h,m⟩
    exact ⟨r,.inr h,m⟩

theorem uses_shift_old (old : x < i) :
    UsesName (B.map (mapRow (sh i T.length))) x ↔ UsesName B x := by
  constructor
  · rintro ⟨q,h,p⟩
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,my,e⟩ := List.mem_map.mp p
    have lt : y < i:= by
      by_contra! n
      rw [sh,if_neg (by omega : ¬y < i)] at e
      omega
    rw [sh,if_pos lt] at e
    exact ⟨q,mq,e ▸ my⟩
  · rintro ⟨q,h,m⟩
    exact ⟨mapRow (sh i T.length) q,List.mem_map_of_mem h,
      List.mem_map.mpr ⟨x,m,by simp [sh,old]⟩⟩

theorem mem_face_old_iff (row : RowAt i r) (old : x < i+1) (j d : ℕ) :
    x∈r.1.take r.2++T.take j++(r.1.drop r.2).dropLast++List.range' (i+1) d ↔
      x∈r.1 ∨ x∈T.take j := by
  have split : r.1.take r.2++(r.1.drop r.2).dropLast++[i+1]=r.1 := by
    rw [←List.dropLast_append_of_ne_nil (by simp;have := row.step_fits;omega),
      List.take_append_drop]
    have e := row_split_last row
    have k := congrArg List.dropLast e
    rw [List.dropLast_append_of_ne_nil (by simp)] at k
    rw [k,List.append_assoc]
    exact e.symm
  have range : x∉List.range' (i+1) d := by
    intro near
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp near
    omega
  conv_rhs => rw [←split]
  simp only [List.mem_append,List.mem_singleton,range,or_false,show x≠i+1 by omega]
  tauto

/-- A new old name appears in the completion faces
exactly when it was already on the row or is in the
routed insertion list. The last face witnesses the
reverse direction, even for an empty list. -/
theorem uses_compBlock_old (row : RowAt i r) (old : x < i+1) :
    UsesName (compBlock r i T) x ↔ x∈r.1 ∨ x∈T := by
  rw [faces,uses_append]
  constructor
  · rintro (⟨t,m,u⟩|⟨t,m,u⟩)
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
      exact ((mem_face_old_iff (T:=T) row old (k+1) (k+1)).mp u).imp_right List.mem_of_mem_take
    obtain rfl := List.mem_singleton.mp m
    exact ((mem_face_old_iff (T:=T) row old T.length (T.length+1)).mp u).imp_right List.mem_of_mem_take
  · intro q
    right
    refine ⟨_,List.mem_singleton_self _,?_⟩
    apply (mem_face_old_iff row old T.length (T.length+1)).mpr
    rwa [List.take_length]

/-- Across the full right-to-left sweep, low support is
the original support plus exactly the names requested
by each suitable row in the original, frozen tape. -/
theorem uses_sweep_old (old : x < i+1) (rows : ∀ j (h : j < B.length), RowAt (i+j) B[j]) :
    UsesName (sweep C i B D) x ↔
      UsesName B x ∨ UsesName D x ∨ ∃ r∈B,suitable r.1=true ∧ x∈names C r := by
  induction B generalizing i with
  | nil => simp [sweep,UsesName]
  | cons r B ih =>
    have row : RowAt i r := by
      have rr := rows 0 (by simp)
      change RowAt (i+0) r at rr
      exact rr
    have rest : ∀ j (h : j < B.length), RowAt (i+1+j) B[j] := by
      intro j h
      have rr := rows (j+1) (by simp;omega)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using rr
    have go := ih (i:=i+1) (by omega) rest
    have useCons {F : Pat} : UsesName (r::F) x ↔ x∈r.1 ∨ UsesName F x := by
      constructor
      · rintro ⟨u,m,mu⟩
        rcases List.mem_cons.mp m with rfl|j
        · exact .inl mu
        exact .inr ⟨u,j,mu⟩
      · rintro (h|⟨u,m,mu⟩)
        · exact ⟨r,List.mem_cons_self ..,h⟩
        exact ⟨u,List.mem_cons_of_mem _ m,mu⟩
    have readCons :
        (∃ u∈r::B,suitable u.1=true ∧ x∈names C u) ↔
          (suitable r.1=true ∧ x∈names C r) ∨ ∃ u∈B,suitable u.1=true ∧ x∈names C u := by
      constructor
      · rintro ⟨u,m,p⟩
        rcases List.mem_cons.mp m with rfl|j
        · exact .inl p
        exact .inr ⟨u,j,p⟩
      · rintro (p|⟨u,m,p⟩)
        · exact ⟨r,List.mem_cons_self ..,p⟩
        exact ⟨u,List.mem_cons_of_mem _ m,p⟩
    rw [sweep,place]
    by_cases good : suitable r.1=true
    · rw [if_pos good,put,uses_append,uses_compBlock_old row old,uses_shift_old old,go]
      rw [useCons,readCons]
      simp only [good,true_and]
      simp only [or_assoc,or_left_comm]
    · rw [if_neg good]
      simp only [useCons,readCons,go,good,Bool.false_eq_true,false_and,false_or]
      simp only [or_assoc,or_left_comm]

/-- Exact old-name interface for the actual completed
suffix of a valid tape behind a stable archive. -/
theorem uses_completed_old (v : Valid (H++B)) (stable : Stable H) (old : x < H.length+1) :
    UsesName ((finish (H++B)).drop H.length) x ↔
      UsesName B x ∨ ∃ r∈B,suitable r.1=true ∧ x∈names (H++B) r := by
  rw [finish_block v stable,List.drop_left,uses_sweep_old (by omega)]
  · simp [UsesName]
  intro j h
  have t := v.rows (H.length+j) (by simp;omega)
  rw [List.getElem_append_right (by omega : H.length≤H.length+j)] at t
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc,Nat.add_comm 1 j] using t

theorem paid_tile_finish_iff {Γ : List ℕ}
    (v : Valid (H++B)) (stable : Stable H)
    (initial : TileOlderPaid Γ (H++B) (H.length+1)) :
    TileOlderPaid Γ (finish (H++B)) (H.length+1) ↔
      ∀ r∈B,suitable r.1=true → ∀ x∈names (H++B) r,3≤x → x < H.length+1 → x∈Γ := by
  have init : ∀ x,UsesName B x → 3≤x → x < H.length+1 → x∈Γ := by
    rintro x ⟨r,m,h⟩ p b
    apply initial r _ x h p b
    simpa only [Nat.add_sub_cancel,List.drop_left] using m
  constructor
  · intro final r mr good x mx hi old
    obtain ⟨t,m,b⟩ := (uses_completed_old v stable old).mpr (.inr ⟨r,mr,good,mx⟩)
    exact final _ (by simpa only [Nat.add_sub_cancel] using m) _ b hi old
  intro secure r mr x mx hi old
  have m : r∈(finish (H++B)).drop H.length := by
    simpa only [Nat.add_sub_cancel] using mr
  rcases (uses_completed_old v stable old).mp ⟨r,m,mx⟩ with orig|⟨t,mt,good,chain⟩
  · exact init x orig hi old
  exact secure _ mt good _ chain hi old

#print axioms uses_completed_old
#print axioms paid_tile_finish_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
