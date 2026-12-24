import LogicUnity.CrossRepo.RoadCrossRootThirdCallRows
import LogicUnity.CrossRepo.RoadCrossRootMainOpen
/-! Second reading of `RoadCrossRootThirdCall` and `…Rows`. Scratch, no module: the theorems in other words, derived from them. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadThird
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open scoped Ordinal
abbrev O := Ordinal.{0}

/-- `Unary` is: the tape falls under rule 2, 3 or 5 (not rule 1, not rule 4), and Q is its call. -/
theorem unary_iff {P Q : Pat} : Calc.Unary P Q ↔ Raw.case P ≠ .limit ∧ ∃ j, rawStep P j = some Q := by
  unfold Calc.Unary rawStep
  cases h : Raw.case P <;> simp

/-- **`class_rows` in other words**: a row of the class has at most 6 entries, or it has 7, it is at least the third row, the row before has 6 entries and the one before that has 5. -/
def RowsOK (Q : Pat) : Prop := ∀ i r, Q[i]? = some r →
  r.1.length ≤ 6 ∨ r.1.length = 7 ∧ ∃ j s t, i = j+2 ∧ Q[j+1]? = some s ∧ s.1.length = 6 ∧ Q[j]? = some t ∧ t.1.length = 5

theorem tri_get {b : List ℕ} : ∀ {x y : ℕ}, Third.Tri x y b ↔ ∀ i z, b[i]? = some z → z ≤ 6 ∨ z = 7 ∧ (x::y::b)[i+1]? = some 6 ∧ (x::y::b)[i]? = some 5 := by
  induction b with
  | nil => intro x y; simp [Third.Tri]
  | cons c b ih =>
    intro x y
    rw [Third.Tri,ih]
    constructor
    · rintro ⟨a,h⟩ (_|i) z e
      · simp at e; subst e; simpa using a
      · simpa using h i z (by simpa using e)
    · intro h
      exact ⟨by simpa using h 0 c rfl,fun i z e => by simpa using h (i+1) z (by simpa using e)⟩

theorem rows_iff {Q : Pat} : RowsOK Q ↔ Third.Tri 0 0 (lens Q) := by
  rw [tri_get]
  have g : ∀ i z : ℕ, (lens Q)[i]? = some z ↔ ∃ r : Row × ℕ, Q[i]? = some r ∧ r.1.length = z := by intro i z; simp [lens,List.getElem?_map]
  constructor
  · intro h i z e
    obtain ⟨r,hr,rfl⟩ := (g _ _).mp e
    rcases h i r hr with k|⟨k,j,s,t,rfl,hs,ls,ht,lt⟩
    · exact .inl k
    · exact .inr ⟨k,by simpa using (g _ _).mpr ⟨s,hs,ls⟩,by simpa using (g _ _).mpr ⟨t,ht,lt⟩⟩
  · intro h i r hr
    rcases h i _ ((g _ _).mpr ⟨r,hr,rfl⟩) with k|⟨k,a,b⟩
    · exact .inl k
    · match i with
      | 0 => simp at b
      | 1 => simp at b
      | j+2 =>
        obtain ⟨s,hs,ls⟩ := (g (j+1) 6).mp (by simpa using a)
        obtain ⟨t,ht,lt⟩ := (g j 5).mp (by simpa using b)
        exact .inr ⟨k,j,s,t,rfl,hs,ls,ht,lt⟩

theorem my_rows {Q : Pat} (t : TreeIn Q) : RowsOK Q := rows_iff.mpr (class_rows t)

/-- **`class_call` in other words**: P valid and not under rule 4, its call Q in the class: |Q| ≤ 3|P| - 7 (so |P| ≥ 5). Neither tape needs a rank here. -/
theorem my_call {P Q : Pat} {j : ℕ} (v : Valid P) (n : Raw.case P ≠ .limit) (h : rawStep P j = some Q) (t : TreeIn Q) :
    Q.length ≤ 3*P.length-7 ∧ 5 ≤ P.length := by
  have := class_call t v (unary_iff.mpr ⟨n,j,h⟩)
  have := Calc.Gen.Count.tree_least t
  omega

/-- `my_call` gives `class_call` back. -/
theorem back {P Q : Pat} (t : TreeIn Q) (v : Valid P) (h : Calc.Unary P Q) : Q.length+7 ≤ 3*P.length := by
  obtain ⟨n,j,e⟩ := unary_iff.mp h
  have := my_call v n e t
  omega

/-- The least number of rows of a tape of the class with rank x. -/
def LeastRows (x : O) (L : ℕ) : Prop := IsLeast {n | ∃ R, TreeIn R ∧ HasRankRaw R x ∧ R.length = n} L

/-- In `one_call` the number `6 + wN eC f` is this L. -/
theorem least_is {f : NONote} (h : Att (.low f)) : LeastRows (ε_ f.repr) (6+wN eC f.1) := by
  obtain ⟨Q,t,_,r,l,_⟩ := class_flat h
  refine ⟨⟨Q,t,r,l⟩,?_⟩
  rintro _ ⟨R,k,s,rfl⟩
  exact (tapeS_good h).2.2.2 R k s

/-- **`one_call` in other words, and at every rank of the class**: P valid of rank x, one call under rule 2, 3 or 5 into the class. If L is the least number of rows of the class at x, then L+7 ≤ 3|P|. -/
theorem my_one {P Q : Pat} {x : O} {L j : ℕ} (l : LeastRows x L) (v : Valid P) (r : HasRankRaw P x)
    (n : Raw.case P ≠ .limit) (h : rawStep P j = some Q) (t : TreeIn Q) : L+7 ≤ 3*P.length := by
  obtain ⟨⟨R,k,s,_⟩,low⟩ := l
  obtain ⟨D,_,_,e⟩ := class_ranks.mp ⟨R,k,s⟩
  have u := unary_iff.mpr ⟨n,j,h⟩
  have q : HasRankRaw Q x := calls_rank (by subst e; cases D <;> exact eps_not_succ _) (.single u) r
  have := low ⟨Q,t,q,rfl⟩
  have := class_call t v u
  omega

/-- The library's `one_call` is the case x = ε_f. -/
theorem one_back {f : NONote} (h : Att (.low f)) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) : 6+wN eC f.1+7 ≤ 3*P.length := by
  obtain ⟨n,j,e⟩ := unary_iff.mp u
  exact my_one (least_is h) v r n e t

/-- What is missing for `ThirdOn` with one call: at most three rows of P. -/
theorem three_short {L p : ℕ} : L+7 ≤ 3*p ↔ L+16 ≤ 3*(p+3) := by omega

/-- `third_of_narrow` also holds at L = 20, that is `wN eC f = 14`. -/
theorem narrow_20 {f : NONote} (h : Att (.low f)) (b : wN eC f.1 = 14) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) (n : ∀ r ∈ Q, r.1.length ≤ 6) : 6+wN eC f.1+16 ≤ 3*P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := narrow_call t v u n
  omega
end LogicUnity.CrossRepo.ReadThird
#print axioms LogicUnity.CrossRepo.ReadThird.unary_iff
#print axioms LogicUnity.CrossRepo.ReadThird.my_rows
#print axioms LogicUnity.CrossRepo.ReadThird.back
#print axioms LogicUnity.CrossRepo.ReadThird.one_back
#print axioms LogicUnity.CrossRepo.ReadThird.narrow_20
