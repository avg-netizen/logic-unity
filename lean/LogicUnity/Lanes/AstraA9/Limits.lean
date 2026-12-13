import LogicUnity.Lanes.AstraA9.Replay
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}

theorem Book.rootEnd (b : Book (P++[w5 x y z i])) :
    Book P ∧ P.length+1=i ∧ Live P (.level x y z) := by
  have h : 2 ≤ P.length := by
    have d := b.size
    simp at d
    by_contra! e
    have v := b.starts.eq_of_length (by simp [Raw.base]; omega)
    have t : w5 x y z i ∈ Raw.base := by rw [v]; simp
    simp [Raw.base,w5] at t
  obtain ⟨p,l⟩ := b.unsnoc h
  cases l with
  | root d t => exact ⟨p,d,t⟩

theorem Book.valid (b : Book P) : Valid P := by
  induction b with
  | base =>
    refine ⟨List.prefix_refl _,?_⟩
    intro i h; change i < 2 at h
    interval_cases i <;> exact ⟨by simp [Raw.base,Increasing],by simp [Raw.base],rfl,rfl,by
      simp [Raw.base,StepAllowed]⟩
  | @snoc P r b l ih =>
    apply valid_snoc ih
    cases l with
    | entry e t =>
      have := t.edgeOrd b
      have d := t.le
      simp only [Key.endAt] at d
      rw [e]; exact ⟨by simp [Increasing,w4]; omega,by simp [w4],rfl,rfl,by simp [w4,StepAllowed]⟩
    | root e t =>
      have := t.ord b
      have d := t.le
      simp only [Key.endAt] at d
      rw [e]; exact ⟨by simp [Increasing,w5]; omega,by simp [w5],rfl,rfl,by simp [w5,StepAllowed]⟩
    | node e t h v =>
      have := t.ord b
      have d := v.le
      simp only [Key.endAt] at d
      rw [e]; exact ⟨by simp [Increasing,w6]; omega,by simp [w6],rfl,rfl,by simp [w6,StepAllowed]⟩
    | pair e v =>
      obtain ⟨H,x,y,rfl⟩ := v
      obtain ⟨_,h,t⟩ := b.rootEnd
      have d := t.le
      simp only [Key.endAt] at d
      rw [e]; exact ⟨by simp [Increasing,w4]; omega,by simp [w4],rfl,rfl,by simp [w4,StepAllowed]⟩

theorem Key.fixed {f : ℕ → ℕ} (l : a.onNames (· ≤ a.endAt))
    (h : ∀ n ≤ a.endAt, f n = n) : a.rename f = a := by
  cases a with
  | link => exact congrArg₂ Key.link (h _ l.1) (h _ le_rfl)
  | level x y z => simp only [rename,h x l.1,h y l.2.1,h z le_rfl]
  | aim => exact congrArg Key.aim (h _ le_rfl)

theorem Book.lineMem (p : Book P) (b : Book (P++B)) (t : r∈B) :
    ∃ H, Line H r := by
  obtain ⟨A,D,rfl⟩ := List.append_of_mem t
  rw [← List.singleton_append,← List.append_assoc,← List.append_assoc] at b
  have h := p.size
  exact ⟨_,(b.pre (List.prefix_append _ D) (by simp;omega) |>.unsnoc (by simp;omega)).2⟩

/-- The first row may itself close lower levels. Every replica keeps
enough names for that first row, even after the original aim is gone. -/
theorem copies_book (p : Book P) (b : Book (P++B)) (e : P.length+1=j)
    (start : ∀ r D, B=r::D → First P r ∧ High (gate r) B) (n : ℕ) :
    Book (P++copies j B n) := by
  suffices Book (P++copies j B n) ∧ ∀ r D, B=r::D → High (gate r) (copies j B n) from this.1
  induction n with
  | zero => simp [copies,p,High]
  | succ n ih =>
    rw [copies,← List.append_assoc]
    constructor
    · apply replay (S:=fun _ => True) p ih.1 b (by simp [Supports]) ((shift_mono _ _).strictMonoOn _)
      · intro m; simp only [sh,List.length_append,copies_len]; split <;> omega
      intro t D d
      refine ⟨?_,fun z i u v w => ((start _ _ d).1 z i u v w).elim⟩
      intro a l _ h
      have u := l.bounds p
      rw [Key.fixed u.2.2 (by intro k hk; unfold sh; rw [if_pos (by omega)])]
      exact l.more ((ih.2 _ _ d).mono h)
    · intro t D d
      apply High.app.mpr
      refine ⟨ih.2 _ _ d,?_⟩
      intro v m
      obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,l⟩ := p.lineMem b h
      rw [gate_map l]
      have := (start _ _ d).2 r h
      unfold sh; split <;> omega

theorem limit_book (b : Book P) (l : Live P (.aim j)) (m : ℕ) :
    Book (P.take (j-1)++copies j (P.drop (j-1)) (2^(m+1))) := by
  obtain ⟨U,t,V,rfl,e,g,s,u,h⟩ := l.line b (l.aimLo b)
  change U.length+1=j at e
  rw [List.append_assoc, show j-1=U.length by omega,List.take_left,List.drop_left]
  rw [List.append_assoc] at b
  apply copies_book u b e
  intro r D d
  obtain ⟨rfl,rfl⟩ := List.cons.inj d
  refine ⟨g.first u,High.app.mpr ⟨by simp [High],s.mono ?_⟩⟩
  change gate t ≤ j
  cases h with
  | node d _ _ v =>
    have := v.le; simp only [Key.endAt] at this
    change _ ≤ j
    simp [gate,w6,fromEnd]; omega
  | _ => simp [gate,w4,w5,fromEnd] ; omega
end LogicUnity.Lanes.AstraA9
