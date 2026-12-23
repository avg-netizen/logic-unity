/-! ## Without ranks -/

/-- The walk along `xs` passes a proper prefix of `Y`, or `Y` itself before its end. -/
def Through (P : Pat) (xs : List ℕ) (Y : Pat) : Prop := ∃ us ws U, xs = us++ws ∧ walk rawStep P us = some U ∧ U <+: Y ∧ (U = Y → ws ≠ [])
theorem Through.cons (e : rawStep P i = some Q) (h : Through Q xs Y) : Through P (i::xs) Y := by
  obtain ⟨us,ws,U,rfl,w,p,q⟩ := h
  exact ⟨i::us,ws,U,rfl,by simp [RawCallOrder.walk,e,w],p,q⟩
theorem Through.here (p : P <+: Y) (l : P.length < Y.length) : Through P xs Y := ⟨[],xs,P,rfl,rfl,p,fun e => absurd (congrArg List.length e) l.ne⟩
theorem nested_move (d : Nested P Q) (l : P.length < Q.length) (v : Valid Q) (s : Stable Q) (e : rawStep Q i = some R) : Nested P R := by
  have f : P <+: Q.dropLast := List.prefix_of_prefix_length_le (d.prefix l.le) (List.dropLast_prefix Q) (by rw [List.length_dropLast]; omega)
  exact .inl (f.trans (RawStablePrefixAccess.stable_step_prefix v s ⟨_,e⟩))
/-- **What the scan says without any rank**, for two valid stable nested tapes and two addresses of successor tapes `X`, `Y`: `true`, and then the walk to `X` passes a proper prefix of `Y` (or `Y` before its end);
or `false`, and then the walk to `Y` does so for `X`, or `X = Y`. -/
theorem scan_free : ∀ (k : ℕ) {P Q : Pat} {xs ys : List ℕ}, Valid P → Stable P → Valid Q → Stable Q → Nested P Q → walk rawStep P xs = some X → Raw.case X = .successor →
    walk rawStep Q ys = some Y → Raw.case Y = .successor → xs.length+ys.length ≤ k →
    (BOPath.scan k P Q xs ys = true ∧ Through P xs Y) ∨ (BOPath.scan k P Q xs ys = false ∧ (Through Q ys X ∨ X = Y))
  | 0,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    by_cases l : P.length < Q.length
    · exact .inl ⟨by simp [BOPath.scan,l],.here (d.prefix l.le) l⟩
    · refine .inr ⟨by simp [BOPath.scan]; omega,?_⟩
      rcases (not_lt.mp l).lt_or_eq with g|g
      · exact .inl (.here (d.symm.prefix g.le) g)
      · exact .inr (d.equal g.symm)
  | k+1,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    by_cases l : P.length < Q.length
    · rw [BOPath.scan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => obtain rfl := Option.some.inj hy; exact .inl ⟨rfl,.here (d.prefix l.le) l⟩
      | cons j js =>
        obtain ⟨R,e,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k vP sP (raw_call_valid vQ e) (raw_stable vQ sQ ⟨_,e⟩) (nested_move d l vQ sQ e) hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp id fun t => ⟨t.1,t.2.imp (Through.cons e) id⟩
    rw [BOPath.scan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => obtain rfl := Option.some.inj hx; exact .inr ⟨rfl,.inl (.here (d.symm.prefix g.le) g)⟩
      | cons i is =>
        obtain ⟨R,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) vQ sQ (nested_move d.symm g vP sP e).symm hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) id
    rw [if_neg g]
    obtain rfl := d.equal (by omega)
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj hx
      refine .inr ⟨rfl,?_⟩
      cases ys with
      | nil => exact .inr (Option.some.inj hy)
      | cons j js => exact .inl ⟨[],j::js,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
    | cons i is =>
      cases ys with
      | nil =>
        obtain rfl := Option.some.inj hy
        exact .inl ⟨by simp [BOPath.drops,cy],[],i::is,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
      | cons j js =>
        obtain ⟨A,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨B,f,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) (raw_call_valid vP f) (raw_stable vP sP ⟨_,f⟩) (siblings e f) hx cx hy cy
          (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,f,Option.getD_some,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) fun t => ⟨t.1,t.2.imp (Through.cons f) id⟩
/-- **One valid stable root, ranked or not.** -/
theorem earlier_free (v : Valid P) (s : Stable P) (hx : walk rawStep P xs = some X) (cx : Raw.case X = .successor) (hy : walk rawStep P ys = some Y) (cy : Raw.case Y = .successor) :
    (BOPath.earlier P xs ys = true ∧ Through P xs Y) ∨ (BOPath.earlier P xs ys = false ∧ (Through P ys X ∨ X = Y)) :=
  scan_free _ v s v s (.inl List.prefix_rfl) hx cx hy cy le_rfl
/-- **This also needs stability**: at the root `limR` the answer is `false`, the tapes differ, and the walk to the second does not pass a prefix of the first. -/
theorem free_needs_stable : ∃ X Y, walk rawStep limR adC = some X ∧ walk rawStep limR adA = some Y ∧ Raw.case X = .successor ∧ Raw.case Y = .successor ∧
    BOPath.earlier limR adC adA = false ∧ ¬ (Through limR adA X ∨ X = Y) := by
  refine ⟨comT 1++[sR 7],comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,scan_misses.1,?_⟩
  rintro (⟨us,ws,U,e,w,p,q⟩|h)
  · have m : us ∈ adA.inits := (List.mem_inits _ _).mpr ⟨ws,e.symm⟩
    have all : ∀ us ∈ adA.inits, ∀ U ∈ walk rawStep limR us, ¬ U <+: comT 1++[sR 7] := by decide +kernel
    exact all us m U w p
  · exact absurd (congrArg List.length h) (by decide)

/-! ## The completed form and the rank -/

/-- The rank of a tape that needs no limit call, by running it. -/
def runRk : ℕ → Pat → Option ℕ
  | 0,_ => none
  | n+1,P => match Raw.case P with
    | .zero => some 0
    | .del => runRk n P.dropLast
    | .successor => (runRk n P.dropLast).map (·+1)
    | .M => (M P).bind (runRk n)
    | .limit => none
theorem runRk_sound : ∀ n {P : Pat} {r : ℕ}, runRk n P = some r → HasRankRaw P (r : O)
  | 0,_,_,h => by cases h
  | n+1,P,r,h => by
    rw [runRk] at h
    cases c : Raw.case P with
    | zero => rw [c] at h; obtain rfl := Option.some.inj h; simpa using HasRankRaw.zero c
    | del => rw [c] at h; exact .del c (runRk_sound n h)
    | successor =>
      rw [c] at h
      obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
      have := HasRankRaw.succ c (runRk_sound n e)
      push_cast; exact this
    | M =>
      rw [c] at h
      obtain ⟨Q,e,h⟩ := Option.bind_eq_some_iff.mp h
      exact .trans c e (runRk_sound n h)
    | limit => rw [c] at h; cases h
def lowP : Pat := base++[([1,3,4],1),([1,3,4,5],1),([0,2,3,4,5,6],2),([0,1,2,6,7],2),([0,1,2,5,6,7,8],3)]
def lowV : Pat := lowP++[([0,1,2,3,4,5,6,7,8,9],4)]
def risP : Pat := base++[([0,3,4],1),([1,3,4,5],1),([0,1,2,5,6],2),([0,2,4,6,7],2)]
/-- **Completing the rows can lower the rank**, from 8 to 4 here; **a longer valid tape can have a smaller rank**: one row more than `lowP`, and rank 4. -/
theorem completed_lower : Valid lowP ∧ Valid lowV ∧ HasRankRaw lowP ((8 : ℕ) : O) ∧ HasRankRaw (completed lowP) ((4 : ℕ) : O) ∧ lowP <+: lowV ∧ HasRankRaw lowV ((4 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),valid_iff_syntax.mpr (by decide +kernel),runRk_sound 50 (by decide +kernel),runRk_sound 50 (by decide +kernel),List.prefix_append ..,runRk_sound 50 (by decide +kernel)⟩
/-- **It can also raise the rank**, from 1 to 2 here. -/
theorem completed_higher : Valid risP ∧ HasRankRaw risP ((1 : ℕ) : O) ∧ HasRankRaw (completed risP) ((2 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),runRk_sound 60 (by decide +kernel),runRk_sound 60 (by decide +kernel)⟩
