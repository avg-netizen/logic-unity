import LogicUnity.Lanes.AstraA8.HistorySparseProfiles

/-! Compute one completion profile per moved input of a stable literal
M call, then replay every completion from this table. The table contains
no output from an artificial probe or subsequent completed tape. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {W B D : Pat} {q r : R} {i x : ℕ}

def profileTable (W : Pat) (q : R) : List (ℕ×Row) :=
  (inputs q).map (fun x=>(x,Profile W (act q x)))

theorem lookup_index_map {α : Type} (data : ℕ→α) (T : List ℕ) (x : ℕ) :
    (T.map (fun y=>(y,data y))).lookup x = if x∈T then some (data x) else none := by
  induction T with
  | nil => simp
  | cons y T ih =>
    by_cases h : x=y
    · subst y; simp
    have no : (x == y)=false := Bool.eq_false_iff.mpr (fun e=>h (beq_iff_eq.mp e))
    simp [List.lookup,no,h,ih]

theorem profileTable_lookup :
    (profileTable W q).lookup x =
      if x∈inputs q then some (Profile W (act q x)) else none :=
  lookup_index_map (fun y=>Profile W (act q y)) _ _

theorem profileTable_length (W : Pat) (row : RowAt i q) : (profileTable W q).length=arity q := by
  rw [profileTable,List.length_map,(lengths row).1]

def tableNames (T : List (ℕ×Row)) (f : ℕ→ℕ) (r : R) : Row :=
  (((T.lookup (gapHi r)).getD []).takeWhile (fun y=>decide (f (gapLo r)<y))).reverse

theorem tableNames_eq (v : Valid (W++[q])) (st : Stable W) (h : 3≤hd q)
    (fit : Fits q (spanRows W q)) (mem : r∈spanRows W q) (suit : suitable r.1=true) :
    tableNames (profileTable W q) (act q) r =
      names (W++(spanRows W q).map (mapRow (act q))) (mapRow (act q) r) := by
  rw [literal_profile v st h fit mem suit,tableNames,profileTable_lookup]
  by_cases hit : gapHi r∈inputs q
  · rw [if_pos hit,if_pos hit,Option.getD_some]
  rw [if_neg hit,if_neg hit,Option.getD_none,List.takeWhile_nil,List.reverse_nil]

/-- Replay the descending completion sweep without re-reading the old
predecessor path separately for each copied row. -/
def profileSweep (T : List (ℕ×Row)) (f : ℕ→ℕ) : ℕ→Pat→Pat→Pat
  | _,[],D => D
  | i,r::B,D =>
    let s := mapRow f r
    let suffix := profileSweep T f (i+1) B D
    if suitable r.1 then put s i (tableNames T f r) suffix else s::suffix

theorem profileSweep_eq (v : Valid (W++[q])) (st : Stable W) (h : 3≤hd q)
    (fit : Fits q (spanRows W q)) (sub : B⊆spanRows W q) :
    profileSweep (profileTable W q) (act q) i B D =
      sweep (W++(spanRows W q).map (mapRow (act q))) i (B.map (mapRow (act q))) D := by
  induction B generalizing i with
  | nil => rfl
  | cons r B ih =>
    rw [profileSweep,List.map_cons,sweep,place,
      ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    have suit_eq : suitable (mapRow (act q) r).1=suitable r.1 := by
      simp only [mapRow,suitable,List.length_map]
    rw [suit_eq]
    by_cases s : suitable r.1=true
    · rw [if_pos s,if_pos s,tableNames_eq v st h fit (sub (by simp)) s]
    rw [if_neg s,if_neg s]

theorem literal_M_replay (v : Valid (W++[q])) (st : Stable W) (h : 3≤hd q)
    (fit : Fits q (spanRows W q)) :
    M (W++[q]) =
      some (W++profileSweep (profileTable W q) (act q) (W.length+1) (spanRows W q) []) := by
  have c := copied_of_fits v h fit
  have run := (finish_copy v c).1
  rw [run,finish_block (copied_valid v c) st,
    profileSweep_eq v st h fit (fun _ m=>m)]

theorem profile_read_prefix (L₁ L₂ : ℕ) (ord : L₁≤L₂) :
    ((Profile W (act q x)).takeWhile (fun y=>decide (L₂<y))) <+:
      ((Profile W (act q x)).takeWhile (fun y=>decide (L₁<y))) :=
  profile_prefix L₁ L₂ ord

#print axioms profileTable_lookup
#print axioms tableNames_eq
#print axioms literal_M_replay
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
