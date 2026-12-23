variable {P Q R S U V W E F L D T A B X : Pat} {r : Row × ℕ} {a b x y : O} {i j k l m n c z : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## The scan and its fuel -/

theorem scan_enough (h : xs.length+ys.length ≤ k) : BOPath.scan k P Q xs ys = BOPath.scan (xs.length+ys.length) P Q xs ys := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [scan_fuel k h,ih]
/-- The scan started at two tapes. -/
def scan₂ (P Q : Pat) (xs ys : List ℕ) : Bool := BOPath.scan (xs.length+ys.length) P Q xs ys
theorem earlier_eq : BOPath.earlier P xs ys = scan₂ P P xs ys := rfl
theorem scan₂_long (l : P.length < Q.length) (e : rawStep Q j = some R) : scan₂ P Q xs (j::ys) = scan₂ P R xs ys := by
  unfold scan₂
  rw [show xs.length+(j::ys).length = xs.length+ys.length+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
  dsimp only
  rw [if_pos l,e]; rfl
theorem scan₂_short (l : Q.length < P.length) (e : rawStep P i = some R) : scan₂ P Q (i::xs) ys = scan₂ R Q xs ys := by
  unfold scan₂
  rw [show (i::xs).length+ys.length = xs.length+ys.length+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
  dsimp only
  rw [if_neg (by omega),if_pos l,e]; rfl
theorem scan₂_both (l : P.length = Q.length) (e : rawStep P i = some R) (f : rawStep Q j = some S) : scan₂ P Q (i::xs) (j::ys) = scan₂ R S xs ys := by
  have : scan₂ P Q (i::xs) (j::ys) = BOPath.scan (xs.length+ys.length+1) R S xs ys := by
    unfold scan₂
    rw [show (i::xs).length+(j::ys).length = xs.length+ys.length+1+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),e,f]; rfl
  rw [this,scan_fuel _ le_rfl]; rfl

/-! ## Two tapes, one of them longer -/

/-- The scan orders the names of `P` and of `Q` as their ranks, in both directions. -/
def Cross (P Q : Pat) : Prop := ∀ xs ys, ∀ a b : O, Names P xs a → Names Q ys b → (scan₂ P Q xs ys = true ↔ a < b) ∧ (scan₂ Q P ys xs = true ↔ b < a)
theorem fit_cross : Fit P ↔ Ranked P ∧ Cross P P := by
  constructor
  · intro f
    refine ⟨f.ranked,fun xs ys a b n m => ?_⟩
    have key : ∀ {xs ys : List ℕ} {a b : O}, Names P xs a → Names P ys b → (scan₂ P P xs ys = true ↔ a < b) := fun {xs ys a b} n m => by
      have := f.lt (m:=number xs) (n:=number ys) (by rw [names,path_number]; exact n) (by rw [names,path_number]; exact m)
      rwa [earlierAt,path_number,path_number] at this
    exact ⟨key n m,key m n⟩
  · rintro ⟨r,h⟩
    exact ⟨r,fun n m => (h _ _ _ _ n m).1⟩
/-- `V` has `c` rows, and every walk from `P` that gets down to `c` rows gets there first at `V`. -/
inductive Gate (c : ℕ) : Pat → Pat → Prop
  | here {P : Pat} : P.length = c → Gate c P P
  | step {P V : Pat} : c < P.length → (∃ i Q, rawStep P i = some Q) → (∀ i Q, rawStep P i = some Q → Gate c Q V) → Gate c P V
theorem Gate.length (g : Gate c P V) : V.length = c := by
  induction g with
  | here h => exact h
  | step _ e _ ih => obtain ⟨i,Q,e⟩ := e; exact ih i Q e
theorem Gate.reaches (g : Gate c P V) : Reaches P V := by
  induction g with
  | here h => exact .refl _
  | step _ e _ ih => obtain ⟨i,Q,e⟩ := e; exact (Reaches.call ⟨i,e⟩).trans (ih i Q e)
/-- An address from `P` stays above `c` rows, and then the shorter tape is called earlier; or it passes `V`, and then the scan goes on from `V`. -/
theorem Gate.split (g : Gate c P V) (n : Names P ys b) (r : HasRankRaw V x) : 
    (x ≤ b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs ys = true ∧ scan₂ P E ys xs = false) ∨
    (∃ us vs, ys = us++vs ∧ Names V vs b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs ys = scan₂ E V xs vs ∧ scan₂ P E ys xs = scan₂ V E vs xs) := by
  induction g generalizing ys with
  | here h => exact .inr ⟨[],ys,rfl,n,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | @step P V l e h ih =>
    cases ys with
    | nil =>
      refine .inl ⟨?_,fun E hE xs => ⟨?_,?_⟩⟩
      · obtain ⟨T,w,c',ht⟩ := n
        obtain rfl := Option.some.inj w
        have st : rawStep P 0 = some P.dropLast := by simp [rawStep,c']
        have g := h 0 _ st
        obtain ⟨z,zs⟩ := walk_of_reaches g.reaches
        obtain ⟨y,le,hy⟩ := DotConeDescent.rank_below_walk ht zs
        exact (hasRankRaw_unique r hy).le.trans le
      · unfold scan₂
        cases xs <;> simp [BOPath.scan,hE,l]
      · unfold scan₂
        cases xs with
        | nil => simp [BOPath.scan]; omega
        | cons i xs => rw [show ([] : List ℕ).length+(i::xs).length = xs.length+1 by simp,BOPath.scan.eq_def]; dsimp only; rw [if_neg (by omega),if_pos (by omega)]
    | cons j ys =>
      obtain ⟨Q,st,n'⟩ := n.tail
      rcases ih j Q st n' r with ⟨le,s⟩|⟨us,vs,rfl,nv,s⟩
      · exact .inl ⟨le,fun E hE xs => by rw [scan₂_long (by omega) st,scan₂_short (by omega) st]; exact s E hE xs⟩
      · exact .inr ⟨j::us,vs,rfl,nv,fun E hE xs => by rw [scan₂_long (by omega) st,scan₂_short (by omega) st]; exact s E hE xs⟩
theorem Gate.lift (g : Gate c P V) (n : Names V vs b) : ∃ us, Names P (us++vs) b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs (us++vs) = scan₂ E V xs vs ∧ scan₂ P E (us++vs) xs = scan₂ V E vs xs := by
  induction g with
  | here h => exact ⟨[],n,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | step l e h ih =>
    obtain ⟨i,Q,e⟩ := e
    obtain ⟨us,m,s⟩ := ih i Q e n
    refine ⟨i::us,?_,fun E hE xs => by rw [List.cons_append,scan₂_long (by omega) e,scan₂_short (by omega) e]; exact s E hE xs⟩
    obtain ⟨T,w,c',ht⟩ := m
    exact ⟨T,by simp [RawCallOrder.walk,e,w],c',ht⟩
/-- **The exact condition for two tapes.** `E` has `c` rows, `V` is the tape of `c` rows below the longer tape `F`. The scan is right between `E` and `F` if and only if it is right between `E` and `V`
and one of the ranks of `E`, `F` is at most the rank of `V`. -/
theorem cross_iff {z : O} (hE : E.length = c) (g : Gate c F V) (rE : HasRankRaw E x) (rF : HasRankRaw F y) (rV : HasRankRaw V z) : Cross E F ↔ (x ≤ z ∨ y ≤ z) ∧ Cross E V := by
  constructor
  · intro h
    refine ⟨?_,fun xs vs a b n m => ?_⟩
    · by_contra q
      rw [not_or,not_le,not_le] at q
      obtain ⟨xs,n⟩ := exists_name rE q.1
      obtain ⟨ys,m⟩ := exists_name rF q.2
      rcases g.split m rV with ⟨_,s⟩|⟨us,vs,_,m',_⟩
      · exact lt_irrefl _ ((h _ _ _ _ n m).1.mp (s E hE xs).1)
      · exact lt_irrefl _ (Names.lt m' rV)
    · obtain ⟨us,m',s⟩ := g.lift m
      have := h _ _ _ _ n m'
      rwa [(s E hE xs).1,(s E hE xs).2] at this
  · rintro ⟨le,h⟩ xs ys a b n m
    rcases g.split m rV with ⟨zb,s⟩|⟨us,vs,rfl,m',s⟩
    · have ab : a < b := by
        rcases le with le|le
        · exact (Names.lt n rE).trans_le (le.trans zb)
        · exact absurd (Names.lt m rF) (le.trans zb).not_gt
      rw [(s E hE xs).1,(s E hE xs).2]
      exact ⟨iff_of_true rfl ab,iff_of_false (by simp) ab.not_gt⟩
    · rw [(s E hE xs).1,(s E hE xs).2]
      exact h _ _ _ _ n m'
theorem Cross.symm (h : Cross P Q) : Cross Q P := fun xs ys a b n m => (h ys xs b a m n).symm
