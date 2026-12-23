/-! ## The eight roots with five rows -/

/-- Row 3 of six of the eight roots. -/
def threeF : List (Row × ℕ) := [([2,3,4],1),([0,2,3,4],1),([1,2,3,4],1)]
def rootG (r : Row × ℕ) (c : ℕ) : Pat := base++[r,([0,1,3,4,5],2),([0,1,2,c,5,6],3)]
def growB (P : Pat) : Bool := P.all fun r => decide (r.1.length = 5 → r.2 = 2 ∧ r.1.getD 1 0 < fromEnd (P.getD (r.1.getD 2 0-1) ([],0)).1 3)
theorem growB_iff : growB P = true ↔ AllGrow P := by simp only [growB,List.all_eq_true,decide_eq_true_eq]; rfl
/-- **Six of the eight roots reach no successor tape**: they have no names at all. -/
theorem six_free : ∀ r ∈ threeF, ∀ c ∈ [3,4], ∀ Q, Reaches (rootG r c) Q → Raw.case Q ≠ .successor := by
  have key : ∀ r ∈ threeF, ∀ c ∈ [3,4], OmegaLinedSeeds.patternSyntax (rootG r c) = true ∧ Raw.case (rootG r c) = .limit ∧ growB (rootG r c).dropLast = true ∧
      (rootG r c).dropLast.getLast? = some ([0,1,3,(rootG r c).dropLast.length,(rootG r c).dropLast.length+1],2) := by decide +kernel
  intro r hr c hc Q w
  obtain ⟨k1,k2,k3,k4⟩ := key r hr c hc
  exact limit_free (valid_iff_syntax.mpr k1) k2 (growB_iff.mp k3) ⟨3,le_rfl,k4⟩ w
/-- Without names the scan has nothing to compare. -/
theorem Fit.free (r : Ranked P) (h : ∀ Q, Reaches P Q → Raw.case Q ≠ .successor) : Fit P := by
  refine ⟨r,fun {m n a b} t _ => ?_⟩
  obtain ⟨Q,w,c,_⟩ := t
  exact absurd c (h Q (walk_reaches w))
/-- The eight roots. -/
def eightF : List Pat := [rootF 3,rootF 4]++threeF.flatMap fun r => [rootG r 3,rootG r 4]
/-- **All valid tapes with at most five rows**: the test fails on the eight roots and on no other. -/
theorem eight_iff (v : Valid P) (l : P.length ≤ 5) : tameB P.length P = false ↔ P ∈ eightF := by
  have run : ∀ k ∈ [0,1,2,3], ∀ P ∈ tapes k, (tameB P.length P == !decide (P ∈ eightF)) = true := by decide +kernel
  have b := v.base_len
  have m : P ∈ tapes (P.length-2) := (tapes_iff _ P).mpr ⟨v,by omega⟩
  have := run (P.length-2) (by simp; omega) P m
  rw [beq_iff_eq] at this
  rw [this]; simp
/-- **All roots with at most five rows.** For a valid ranked root with at most five rows the scan of A-R2022 orders the names as their ranks, and the canonical names are the ordinals below the rank, if and only if
the root is not one of `rootF 3`, `rootF 4`. Whether these two have a rank is not said. -/
theorem five_iff (v : Valid P) (r : Ranked P) (l : P.length ≤ 5) : Fit P ↔ P ≠ rootF 3 ∧ P ≠ rootF 4 := by
  constructor
  · intro f
    exact ⟨fun e => five_not_fit.1 (e ▸ f),fun e => five_not_fit.2 (e ▸ f)⟩
  rintro ⟨n3,n4⟩
  cases t : tameB P.length P with
  | true => exact (Tried.mk v r t).fit
  | false =>
    have m := (eight_iff v l).mp t
    simp only [eightF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,n3,n4,false_or,List.mem_flatMap] at m
    obtain ⟨q,hq,e⟩ := m
    refine .free r fun Q w => ?_
    rcases e with rfl|rfl
    · exact six_free q hq 3 (by simp) Q w
    · exact six_free q hq 4 (by simp) Q w
/-- With at most four rows there is no exception. -/
theorem four_fit (v : Valid P) (r : Ranked P) (l : P.length ≤ 4) : Fit P :=
  (five_iff v r (by omega)).mpr ⟨fun e => by rw [e] at l; exact absurd l (by decide),fun e => by rw [e] at l; exact absurd l (by decide)⟩
/-- **What a rank of one of the two roots would mean**: a root with five rows with two addresses of one tape that the scan calls earlier, and an address of a greater rank that it calls earlier than a smaller one. -/
theorem five_wrong (h : P = rootF 3 ∨ P = rootF 4) (r : Ranked P) :
    ∃ xs ys zs, ∃ a b : O, Names P xs a ∧ Names P ys a ∧ BOPath.earlier P xs ys = true ∧ Names P zs b ∧ a < b ∧ BOPath.earlier P zs ys = true := by
  rcases h with rfl|rfl
  · exact clash_three.wrong rootF_valid.1 r
  · exact clash_four.wrong rootF_valid.2 r
/-- **The least number of rows with an exception**: six, if neither of the two roots has a rank; five, if one has. -/
theorem least_rows : (∃ P, Valid P ∧ Ranked P ∧ P.length = 5 ∧ ¬ Fit P) ↔ Ranked (rootF 3) ∨ Ranked (rootF 4) := by
  constructor
  · rintro ⟨P,v,r,l,f⟩
    by_contra h
    rw [not_or] at h
    exact f ((five_iff v r l.le).mpr ⟨fun e => h.1 (e ▸ r),fun e => h.2 (e ▸ r)⟩)
  · rintro (r|r)
    · exact ⟨_,rootF_valid.1,r,by decide,five_not_fit.1⟩
    · exact ⟨_,rootF_valid.2,r,by decide,five_not_fit.2⟩
/-- With six rows there is one, and its rank is known. -/
theorem six_exists : Valid limR ∧ HasRankRaw limR ω ∧ limR.length = 6 ∧ ¬ Fit limR := ⟨limR_valid,limR_rank,rfl,limR_not_fit⟩
