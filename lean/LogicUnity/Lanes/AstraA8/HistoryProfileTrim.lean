import LogicUnity.Lanes.AstraA8.HistoryProfileReplayExample

/-! A moved input's profile need only be retained as far as its least
requested lower cut. This is a precise finite state for one completion
sweep, not a uniform measure on successive M calls. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {W B D : Pat} {q r : R} {x i l h : ℕ}

def cutoffs (q : R) (B : Pat) (x : ℕ) : List ℕ :=
  ((B.filter fun r=>suitable r.1 && decide (gapHi r=x)).map
    (fun r=>act q (gapLo r)))

def floor (q : R) (B : Pat) (x : ℕ) : ℕ := (cutoffs q B x).min?.getD (act q x)

theorem floor_le (mr : r∈B) (s : suitable r.1=true) : floor q B (gapHi r)≤act q (gapLo r) := by
  apply List.min?_getD_le_of_mem
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨mr,by simp [s]⟩

def trimProfile (W : Pat) (q : R) (B : Pat) (x : ℕ) : Row :=
  (Profile W (act q x)).takeWhile (fun y=>decide (floor q B x<y))

def trimTable (W : Pat) (q : R) (B : Pat) : List (ℕ×Row) :=
  (inputs q).map (fun x=>(x,trimProfile W q B x))

theorem takeWhile_cut_twice (T : Row) (le : l≤h) :
    (T.takeWhile (fun z=>decide (l<z))).takeWhile (fun z=>decide (h<z)) =
      T.takeWhile (fun z=>decide (h<z)) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    by_cases m : h<a
    · have g : l<a := le.trans_lt m
      simp [decide_eq_true m,decide_eq_true g,ih]
    by_cases g : l<a
    · simp [m,g]
    simp [m,g]

theorem trimNames (mr : r∈B) (s : suitable r.1=true) :
    tableNames (trimTable W q B) (act q) r=tableNames (profileTable W q) (act q) r := by
  rw [tableNames,tableNames,trimTable,lookup_index_map,profileTable_lookup]
  by_cases h : gapHi r∈inputs q
  · simp only [if_pos h,Option.getD_some,trimProfile]
    rw [takeWhile_cut_twice _ (floor_le mr s)]
  rw [if_neg h,if_neg h]

theorem sweep_trim (sub : B⊆spanRows W q) :
    profileSweep (trimTable W q (spanRows W q)) (act q) i B D =
      profileSweep (profileTable W q) (act q) i B D := by
  induction B generalizing i with
  | nil => rfl
  | cons r B ih =>
    rw [profileSweep,profileSweep,ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    by_cases s : suitable r.1=true
    · rw [if_pos s,if_pos s,trimNames (sub (by simp)) s]
    rw [if_neg s,if_neg s]

theorem literal_M_trimmed (v : Valid (W++[q])) (st : Stable W) (h : 3≤hd q)
    (fit : Fits q (spanRows W q)) :
    M (W++[q]) =
      some (W++profileSweep (trimTable W q (spanRows W q)) (act q) (W.length+1) (spanRows W q) []) := by
  rw [sweep_trim (fun _ m=>m)]
  exact literal_M_replay v st h fit

/-- Equality of the retained profile data is sufficient for equality
of the whole completed append, not just of its length. The two old
prefixes need not be equal. -/
theorem same_completed_suffix {V X Y : Pat}
    (v : Valid (W++[q])) (w : Valid (V++[q])) (sW : Stable W) (sV : Stable V)
    (h : 3≤hd q) (wFit : Fits q (spanRows W q)) (vFit : Fits q (spanRows V q))
    (len : W.length=V.length) (same : spanRows W q=spanRows V q)
    (data : trimTable W q (spanRows W q)=trimTable V q (spanRows V q))
    (runW : M (W++[q])=some X) (runV : M (V++[q])=some Y) :
    X.drop W.length=Y.drop V.length := by
  rw [literal_M_trimmed v sW h wFit,Option.some.injEq] at runW
  rw [literal_M_trimmed w sV h vFit,Option.some.injEq] at runV
  rw [←runW,←runV,List.drop_left,List.drop_left,len,data,same]

open SeamExample in
theorem trimmed_fixture :
    (∀ b, floor literalTag (spanRows (literalPrefix b) literalTag) 3=2) ∧
    trimTable (literalPrefix false) literalTag (spanRows (literalPrefix false) literalTag)=[(3,[4])] ∧
    trimTable (literalPrefix true) literalTag (spanRows (literalPrefix true) literalTag)=[(3,[4,3])] ∧
    (∀ b, M (literalPrefix b++[literalTag]) =
      some (literalPrefix b++profileSweep (trimTable (literalPrefix b) literalTag
        (spanRows (literalPrefix b) literalTag)) (act literalTag)
        ((literalPrefix b).length+1) (spanRows (literalPrefix b) literalTag) [])) := by
  refine ⟨?_,by decide,by decide,?_⟩
  · intro b; cases b <;> decide
  intro b
  exact literal_M_trimmed (valid_literal b) (stable_literal b) (by decide) (literal_fits b)

#print axioms trimNames
#print axioms literal_M_trimmed
#print axioms same_completed_suffix
#print axioms trimmed_fixture
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
