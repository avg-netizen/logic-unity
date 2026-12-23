/-! ## The exact condition for every root -/

theorem Cross.down (h : Cross P Q) (e : rawStep P i = some A) (f : rawStep Q j = some B) (l : P.length = Q.length) : Cross A B := fun xs ys a b n m => by
  have := h (i::xs) (j::ys) a b (n.cons e) (m.cons f)
  rwa [scan₂_both l e f,scan₂_both l.symm f e] at this
theorem Fit.child (h : Fit P) (e : rawStep P i = some Q) : Fit Q := fit_cross.mpr ⟨(Reaches.call ⟨i,e⟩).ranked h.ranked,(fit_cross.mp h).2.down e e rfl⟩
theorem Fit.reach (h : Fit P) (w : Reaches P Q) : Fit Q := by
  induction w with
  | refl => exact h
  | tail _ e ih => obtain ⟨_,e⟩ := e; exact ih (h.child e)
/-- A tape whose calls all give one tape: the scan goes over to it. -/
theorem Fit.up (r : Ranked P) (e : rawStep P 0 = some Q) (one : ∀ i R, rawStep P i = some R → R = Q) (h : Fit Q) : Fit P := by
  refine fit_cross.mpr ⟨r,fun xs ys a b n m => ?_⟩
  cases xs with
  | nil =>
    cases ys with
    | nil => obtain rfl := Names.unique n m; simp [scan₂,BOPath.scan]
    | cons j ys =>
      have l := after_step n m
      have c := n.nil.1
      exact ⟨iff_of_false (by simp [scan₂,BOPath.scan]) l.not_gt,iff_of_true (by simp [scan₂,BOPath.scan,BOPath.drops,c]) l⟩
  | cons i xs =>
    cases ys with
    | nil =>
      have l := after_step m n
      have c := m.nil.1
      exact ⟨iff_of_true (by simp [scan₂,BOPath.scan,BOPath.drops,c]) l,iff_of_false (by simp [scan₂,BOPath.scan]) l.not_gt⟩
    | cons j ys =>
      obtain ⟨A,e1,n⟩ := n.tail
      obtain ⟨B,e2,m⟩ := m.tail
      obtain rfl := one _ _ e1
      obtain rfl := one _ _ e2
      rw [scan₂_both rfl e1 e2,scan₂_both rfl e2 e1]
      exact (fit_cross.mp h).2 _ _ _ _ n m
/-- **The exact condition**, for every valid ranked root: the scan is right if and only if it is right between any two children of each unstable limit tape that is reached. -/
theorem fit_iff (v : Valid P) (r : Ranked P) : Fit P ↔ ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, rawStep Q i = some A → rawStep Q j = some B → i < j → Cross A B := by
  constructor
  · intro h Q w _ _ i j A B e f _
    exact (fit_cross.mp (h.reach w)).2.down e f rfl
  · have h := (ranked_iff_acc v).mp r
    induction h with
    | intro P _ ih =>
      intro H
      have kid : ∀ {i Q}, rawStep P i = some Q → Fit Q := fun {i Q} e =>
        ih Q ⟨i,e⟩ (raw_call_valid v e) ((Reaches.call ⟨i,e⟩).ranked r) fun T w => H T ((Reaches.call ⟨i,e⟩).trans w)
      by_cases s : Stable P
      · exact (Tried.stable ⟨v,s,r⟩).fit
      cases c : Raw.case P with
      | zero => exact absurd (case_zero_stable v c) s
      | limit =>
        have ch : ∀ m, ∃ K, rawStep P m = some K := fun m => (required_valid_call v (i:=m) (by simp [CheckedRawCallOrder.needs,c])).imp fun _ h => h.1
        choose K hK using ch
        refine (fit_children c r hK).mpr fun m n => ?_
        rcases lt_trichotomy m n with l|rfl|l
        · exact H P (.refl _) c s m n _ _ (hK m) (hK n) l
        · exact (fit_cross.mp (kid (hK m))).2
        · exact (H P (.refl _) c s n m _ _ (hK n) (hK m) l).symm
      | del | successor =>
        have e : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
        exact .up r e (fun i R h => by simp [rawStep,c] at h; exact h.2.symm) (kid e)
      | M =>
        obtain ⟨X,m⟩ := M_exists c
        have e : rawStep P 0 = some X := by simp [rawStep,c,m]
        exact .up r e (fun i R h => by simp [rawStep,c,m] at h; exact h.2.symm) (kid e)
/-- **The condition of `sound_compare` is not necessary**, not even at roots with names: this holds for the six roots `rootG r c` with one successor row more, if they have a rank
(they have one under a normal measure). A call by rule 5 below them changes an earlier row, and the scan is right. -/
theorem sound_not_needed (hr : r ∈ threeF) (hc : c ∈ [3,4]) (rk : Ranked (rootG r c)) :
    let P := rootG r c++[sR 6]
    Valid P ∧ Ranked P ∧ P.length = 6 ∧ (∃ xs a, Names P xs a) ∧ Fit P ∧ ¬ Sound P := by
  intro P
  have go : Valid P ∧ Raw.case P = .successor ∧ P.length = 6 ∧ Raw.case (rootG r c) = .limit ∧ stableOK (rootG r c) = false ∧
      (∃ A X, rawStep (rootG r c) 0 = some A ∧ Raw.case A = .M ∧ M A = some X ∧ ¬ A.dropLast <+: X) := by
    simp only [threeF,List.mem_cons,List.not_mem_nil,or_false] at hr hc
    have key : ∀ r ∈ threeF, ∀ c ∈ [3,4], checkG r c = true := by decide +kernel
    have := key r (by simpa [threeF] using hr) c (by simpa using hc)
    simp only [checkG,Bool.and_eq_true,decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := this
    exact ⟨valid_iff_syntax.mpr h1,h2,h3,h4,h5,_,_,h6⟩
  obtain ⟨v,cs,l,cl,u,A,X,eA,cA,mA,np⟩ := go
  have dl : P.dropLast = rootG r c := List.dropLast_concat
  have st : rawStep P 0 = some (rootG r c) := by simp only [rawStep,cs]; rw [← dl]; rfl
  obtain ⟨x,hx⟩ := rk
  have vG := raw_call_valid v st
  refine ⟨v,⟨_,.succ cs (by rwa [dl])⟩,l,⟨[],x,P,rfl,cs,by rwa [dl]⟩,(Fit.free ⟨x,hx⟩ (six_free r hr c hc)).snoc cs,fun s => ?_⟩
  rcases s _ (.call ⟨0,st⟩) cl with s|k
  · have := (stableOK_iff vG).mpr s; rw [u] at this; cases this
  · exact np (k A X (.call ⟨0,eA⟩) cA mA)
