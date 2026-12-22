import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiTrace

namespace LogicUnity.CrossRepo.RoadWitnessReduce
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeTapeRecognition

variable {N l u : ℕ} {w : LaverFBridge.LTerm}

/-- A row acts with a stride iff the critical level is the head and each entry is sent
to the entry one stride later. -/
theorem row_zip (xs : List ℕ) (k : ℕ) :
    AppFiniteSourceSupply.Row N w xs k ↔ (∃ h : 0 < xs.length, sigN N w = xs[0]) ∧
      ∀ p ∈ xs.zip (xs.drop k), actN N w p.1 = p.2 := by
  unfold AppFiniteSourceSupply.Row
  refine and_congr Iff.rfl ⟨fun h p hp => ?_,fun h i hi => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have b : i + k < xs.length := by
      simp only [List.length_zip,List.length_drop] at hi
      omega
    have e := h i b
    simp only [List.getElem_zip,List.getElem_drop]
    rw [e]
    congr 1
    omega
  · have m : (xs[i],xs[i+k]) ∈ xs.zip (xs.drop k) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i,by simp only [List.length_zip,List.length_drop]; omega,?_⟩
      simp only [List.getElem_zip,List.getElem_drop]
      congr 2
      omega
    exact h _ m

theorem zip_big {a b roof : ℕ} {A B Tl Y : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) (hT : Tl.length = u) (hY : Y.length = u) :
    ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).zip
        (((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).drop (l+u)) =
      (a :: A).zip (b :: B) ++ Tl.zip Y ++ [(b,roof)] := by
  have e : (a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof] =
      ((a :: A) ++ Tl) ++ ((b :: B) ++ Y ++ [roof]) := by simp [List.append_assoc]
  have d : (((a :: A) ++ Tl) ++ ((b :: B) ++ Y ++ [roof])).drop (l+u) =
      (b :: B) ++ Y ++ [roof] := List.drop_left' (by rw [List.length_append,hA,hT])
  rw [e,d]
  have f : (b :: B) ++ Y ++ [roof] = ((b :: B) ++ Y) ++ [roof] := rfl
  conv_lhs => arg 2; rw [f]
  rw [List.zip_append (by rw [List.length_append,List.length_append,hA,hB,hT,hY]),
    List.zip_append (by rw [hA,hB])]
  simp

theorem zip_small {a b roof : ℕ} {A B : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) :
    ((a :: A) ++ (b :: B) ++ [roof]).zip (((a :: A) ++ (b :: B) ++ [roof]).drop l) =
      (a :: A).zip (b :: B) ++ [(b,roof)] := by
  have e : (a :: A) ++ (b :: B) ++ [roof] = (a :: A) ++ ((b :: B) ++ [roof]) := by
    simp [List.append_assoc]
  have d : ((a :: A) ++ ((b :: B) ++ [roof])).drop l = (b :: B) ++ [roof] :=
    List.drop_left' hA
  rw [e,d,List.zip_append (by rw [hA,hB])]
  simp

/-- **The completed row and the old row.** A word acts on the completed row
`A, T, B, Y, roof` with stride `l+u` iff it acts on the old row `A, B, roof` with stride `l`
and sends the requests `T` to the replies `Y`. -/
theorem row_complete {a b roof : ℕ} {A B Tl Y : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) (hT : Tl.length = u) (hY : Y.length = u) :
    AppFiniteSourceSupply.Row N w ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]) (l+u) ↔
      AppFiniteSourceSupply.Row N w ((a :: A) ++ (b :: B) ++ [roof]) l ∧ ∀ p ∈ Tl.zip Y, actN N w p.1 = p.2 := by
  rw [row_zip,row_zip,zip_big hA hB hT hY,zip_small hA hB]
  have h1 : (∃ h : 0 < ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).length,
      sigN N w = ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof])[0]) ↔ sigN N w = a := by
    constructor
    · rintro ⟨_,e⟩; exact e
    · intro e; exact ⟨by simp,e⟩
  have h2 : (∃ h : 0 < ((a :: A) ++ (b :: B) ++ [roof]).length,
      sigN N w = ((a :: A) ++ (b :: B) ++ [roof])[0]) ↔ sigN N w = a := by
    constructor
    · rintro ⟨_,e⟩; exact e
    · intro e; exact ⟨by simp,e⟩
  rw [h1,h2]
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨⟨s,fun p hp => h p (hp.elim (fun x => Or.inl (Or.inl x)) Or.inr)⟩,
      fun p hp => h p (Or.inl (Or.inr hp))⟩
  · rintro ⟨⟨s,h⟩,t⟩
    refine ⟨s,fun p hp => ?_⟩
    rcases hp with (x|x)|x
    · exact h p (Or.inl x)
    · exact t p x
    · exact h p (Or.inr x)

theorem foldr_max_le {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) : xs.foldr max 0 ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [List.foldr_cons]
    exact max_le (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem foldr_max_eq {xs : List ℕ} {m : ℕ} (mem : m ∈ xs) (h : ∀ x ∈ xs, x ≤ m) :
    xs.foldr max 0 = m :=
  le_antisymm (foldr_max_le h) (RealizeRowSolver.mem_max mem)


/-! ## Charts: dropping the inserted coordinates -/

/-- Drop the `u` coordinates inserted after index `i`. -/
def proj (i u : ℕ) (ys : List ℕ) : List ℕ := ys.take (i+1) ++ ys.drop (i+1+u)

/-- The renumbering of old indices in a completion. -/
def sh (i u x : ℕ) : ℕ := if i < x then x + u else x

variable {i : ℕ} {ys zs : List ℕ}

theorem read_proj (h : i+1+u ≤ ys.length) (x : ℕ) :
    RealizeTapeRecognition.read (proj i u ys) x = RealizeTapeRecognition.read ys (sh i u x) := by
  unfold RealizeTapeRecognition.read proj sh
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  congr 1
  by_cases c : i < x
  · rw [if_pos c,List.getElem?_append_right (by rw [List.length_take]; omega),
      List.getElem?_drop,List.length_take]
    congr 1
    omega
  · rw [if_neg c,List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take,if_pos (by omega)]

theorem map_read_proj (h : i+1+u ≤ ys.length) (r : List ℕ) :
    r.map (RealizeTapeRecognition.read (proj i u ys)) = (r.map (sh i u)).map (RealizeTapeRecognition.read ys) := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => read_proj h x

theorem sh_low {r : List ℕ} (h : ∀ x ∈ r, x ≤ i) : r.map (sh i u) = r := by
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun x hx => if_neg (by have := h x hx; omega)

theorem read_mono (s : ys.Pairwise (· < ·)) {x y : ℕ} (l : x ≤ y) (b : y < ys.length) :
    RealizeTapeRecognition.read ys x ≤ RealizeTapeRecognition.read ys y := by
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  · exact (RealizeTapePointwise.read_lt s l b).le

/-- A witness of the completed row gives a witness of the old row. -/
theorem witness_restrict {a b roof : ℕ} {A B Tl Y : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) (hT : Tl.length = u) (hY : Y.length = u)
    (top : ∀ x ∈ (a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof], x ≤ roof)
    (h : (RealizeRowSolver.witness ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]) (l+u)).isSome
      = true) :
    (RealizeRowSolver.witness ((a :: A) ++ (b :: B) ++ [roof]) l).isSome = true := by
  unfold RealizeRowSolver.witness at h ⊢
  rw [RealizeRowSolver.solve_iff] at h ⊢
  obtain ⟨w,p⟩ := h
  refine ⟨w,?_⟩
  have c1 : RealizeRowSolver.cut
      [⟨(a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof],l+u,true⟩] = roof+1 := by
    unfold RealizeRowSolver.cut
    rw [List.flatMap_singleton,foldr_max_eq (by simp) top]
  have top' : ∀ x ∈ (a :: A) ++ (b :: B) ++ [roof], x ≤ roof := by
    intro x hx
    apply top
    simp only [List.mem_append,List.mem_cons] at hx ⊢
    tauto
  have c2 : RealizeRowSolver.cut [⟨(a :: A) ++ (b :: B) ++ [roof],l,true⟩] = roof+1 := by
    unfold RealizeRowSolver.cut
    rw [List.flatMap_singleton,foldr_max_eq (by simp) top']
  simp only [RealizeRowSolver.passes,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq,c1] at p
  simp only [RealizeRowSolver.passes,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq,c2]
  rw [RealizeRowSolver.check_iff] at p ⊢
  exact ((row_complete hA hB hT hY).mp p).1

/-- The data of one full completion at row `i-1` of `P`: the row is `A, B, i+1` with
stride `l`, the sorted requests are `T`. -/
structure Step (P : Pat) (i l u a b : ℕ) (A B T : List ℕ) : Prop where
  pos : 0 < i
  row : P[i-1]? = some ((a :: A) ++ (b :: B) ++ [i+1],l)
  hA : (a :: A).length = l
  hB : (b :: B).length = l
  hT : T.length = u
  hu : 0 < u
  sorted : T.insertionSort (· ≤ ·) = T
  low : ∀ r ∈ P.take (i-1), ∀ x ∈ r.1, x ≤ i
  sAB : ∀ x ∈ (a :: A) ++ (b :: B), x ≤ i
  sT : ∀ x ∈ T, x ≤ i

variable {P : Pat} {a b : ℕ} {A B T : List ℕ}

theorem Step.le (st : Step P i l u a b A B T) : i ≤ P.length := by
  have h := st.row
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨lt,_⟩ := h
  have := st.pos
  omega

/-- The completion, written out. -/
theorem Step.comp_eq (st : Step P i l u a b A B T) :
    ∃ mids : List (Row × ℕ), mids.length = u ∧ comp P i T =
      P.take (i-1) ++ mids ++
        [((a :: A) ++ T ++ (b :: B) ++ List.range' (i+1) (u+1),l+u)] ++
        (P.drop i).map (fun r => (r.1.map (sh i u),r.2)) := by
  have t : List.take l ((a :: A) ++ (b :: B) ++ [i+1]) = a :: A := by
    rw [List.append_assoc]
    exact List.take_left' st.hA
  have d : (List.drop l ((a :: A) ++ (b :: B) ++ [i+1])).dropLast = b :: B := by
    rw [List.append_assoc,List.drop_left' st.hA,List.dropLast_concat]
  refine ⟨(List.range u).map (fun r =>
    ((a :: A) ++ T.take (r+1) ++ (b :: B) ++ List.range' (i+1) (r+1),l+r+1)),by simp,?_⟩
  unfold comp
  simp only [st.sorted,st.hT,st.row,if_neg st.hu.ne',t,d]
  rfl

/-- **Every admitted chart of a full completion projects to an admitted chart of the tape.** -/
theorem Step.project (st : Step P i l u a b A B T) (v : Valid P)
    (h : Admitted (comp P i T) ys) : Admitted P (proj i u ys) := by
  obtain ⟨mids,ml,e⟩ := st.comp_eq
  have hi := st.le
  have ip := st.pos
  have ql : (comp P i T).length = P.length + u := by
    rw [e]
    simp only [List.length_append,List.length_take,List.length_map,List.length_drop,
      List.length_cons,List.length_nil,ml]
    omega
  have yl : ys.length = P.length + u + 2 := by rw [h.length,ql]
  have yb : i+1+u ≤ ys.length := by omega
  refine ⟨v,?_,?_,?_⟩
  · unfold proj
    rw [List.length_append,List.length_take,List.length_drop]
    omega
  · have s : List.Sublist (proj i u ys) ys := by
      have q := (List.Sublist.refl (ys.take (i+1))).append
        (List.drop_sublist_drop_left ys (show i+1 ≤ i+1+u by omega))
      rwa [List.take_append_drop] at q
    exact h.sorted.sublist s
  · intro r hr
    have split : P = P.take (i-1) ++ (((a :: A) ++ (b :: B) ++ [i+1],l) :: P.drop i) := by
      have g := st.row
      rw [List.getElem?_eq_some_iff] at g
      obtain ⟨lt,eq⟩ := g
      have dr : P.drop (i-1) = P[i-1] :: P.drop (i-1+1) := List.drop_eq_getElem_cons lt
      rw [eq,show i-1+1 = i by omega] at dr
      rw [← dr,List.take_append_drop]
    rw [split] at hr
    unfold test
    rw [map_read_proj yb]
    rcases List.mem_append.mp hr with hr|hr
    · rw [sh_low (st.low r hr)]
      exact h.rows r (by rw [e]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hr)))
    rcases List.mem_cons.mp hr with rfl|hr
    · -- the completed row
      have fin : ((a :: A) ++ T ++ (b :: B) ++ List.range' (i+1) (u+1),l+u) ∈ comp P i T := by
        rw [e]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      have big := h.rows _ fin
      unfold test at big
      have e1 : ((a :: A) ++ (b :: B) ++ [i+1]).map (sh i u) =
          (a :: A) ++ (b :: B) ++ [i+1+u] := by
        rw [List.map_append,sh_low st.sAB]
        simp [sh]
      have e2 : List.range' (i+1) (u+1) = List.range' (i+1) u ++ [i+1+u] := by
        rw [List.range'_concat]
        simp
      rw [e1]
      rw [e2] at big
      simp only [List.map_append,List.map_cons,List.map_nil,← List.append_assoc] at big ⊢
      refine witness_restrict (Tl := T.map (RealizeTapeRecognition.read ys)) (Y := (List.range' (i+1) u).map (RealizeTapeRecognition.read ys))
        (by simpa using st.hA) (by simpa using st.hB) (by simp [st.hT]) (by simp) ?_ big
      intro x hx
      simp only [List.mem_append,List.mem_cons,List.mem_map,List.mem_nil_iff,or_false,
        List.mem_range'_1] at hx
      have key : ∀ z, z ≤ i+1+u → RealizeTapeRecognition.read ys z ≤ RealizeTapeRecognition.read ys (i+1+u) :=
        fun z hz => read_mono h.sorted hz (by omega)
      have ab := st.sAB
      simp only [List.mem_append,List.mem_cons] at ab
      rcases hx with ((((rfl|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)|(rfl|⟨z,hz,rfl⟩))|⟨z,hz,rfl⟩)|rfl
      · exact key _ (by have := ab a (Or.inl (Or.inl rfl)); omega)
      · exact key _ (by have := ab z (Or.inl (Or.inr hz)); omega)
      · exact key _ (by have := st.sT z hz; omega)
      · exact key _ (by have := ab b (Or.inr (Or.inl rfl)); omega)
      · exact key _ (by have := ab z (Or.inr (Or.inr hz)); omega)
      · exact key _ (by omega)
      · exact le_rfl
    · exact h.rows (r.1.map (sh i u),r.2) (by
        rw [e]
        simp only [List.mem_append,List.mem_map]
        exact Or.inr ⟨r,hr,rfl⟩)

end LogicUnity.CrossRepo.RoadWitnessReduce
