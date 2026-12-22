import LogicUnity.CrossRepo.RoadCrossRootWalkTrans

/-!
# CROSS-ROOT: one name for each ordinal, on names with cuts

`qiNormalizeC T fuel i`: find the least root in which the ordinal of the name `i` has a name
(one comparison with the name of each smaller root, itself returned by the navigator), then
run the navigator from that root on the tape that `i` names.

* `qiNormalizeC_sound`: whatever it returns denotes the same ordinal.
* **`qiNormalizeC_spec`**: two names of one ordinal, in any roots, have the same normal form
  from some fuel on; its root is the least root in which the ordinal has a name.
* `qiNormalizeC_iff`: so equality of ordinals is equality of normal forms.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {a b : O} {fuel fuel' : ℕ} {i j k : CutAddr} {m n : ℕ}

/-- The first argument at or after `s`, among `k+1` of them, at which `p` holds; the last
one if there is none. -/
def firstTrue (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,s => s
  | k+1,s => if p s then s else firstTrue p k (s+1)

theorem firstTrue_le (p : ℕ → Bool) : ∀ (k s : ℕ), firstTrue p k s ≤ s + k
  | 0,s => le_rfl
  | k+1,s => by
    rw [firstTrue]
    split
    · omega
    · have := firstTrue_le p k (s+1)
      omega

theorem firstTrue_min (p : ℕ → Bool) : ∀ (k s j : ℕ), s ≤ j → j < firstTrue p k s → p j = false
  | 0,s,j,l,h => by
    rw [firstTrue] at h
    omega
  | k+1,s,j,l,h => by
    rw [firstTrue] at h
    by_cases c : p s = true
    · rw [if_pos c] at h
      omega
    · rw [if_neg c] at h
      rcases Nat.eq_or_lt_of_le l with rfl|x
      · simpa using c
      · exact firstTrue_min p k (s+1) j x h

theorem firstTrue_true (p : ℕ → Bool) : ∀ (k s : ℕ), p (s+k) = true → p (firstTrue p k s) = true
  | 0,s,h => h
  | k+1,s,h => by
    rw [firstTrue]
    by_cases c : p s = true
    · rw [if_pos c]
      exact c
    · rw [if_neg c]
      exact firstTrue_true p k (s+1) (by rwa [Nat.add_assoc,Nat.add_comm 1 k])

/-- The ordinal of `i` has a name in root `m`: either `m` is not below the root of `i`, or
`i` is below the name of the root `m` in the root of `i`. -/
def canLowerC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) (m : ℕ) : Bool :=
  decide (i.1 ≤ m) ||
    match nameFor T fuel i.1 (family T m) with
    | some bs => ltCut T i (i.1,bs)
    | none => false

def leastRootC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : ℕ :=
  firstTrue (canLowerC T fuel i) i.1 0

/-- **The normal form of a name with cuts.** -/
def qiNormalizeC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  lowerC T fuel i (leastRootC T fuel i)

theorem below_own (g : Jumps T F) (p : denotesC T i a) : a < ceilingAt (stage F i.1) := by
  obtain ⟨xs,t⟩ := CNames.expand (rootAt g i.1).1 p
  exact t.lt (rootAt g i.1).2

theorem boundary_denotes (g : Jumps T F) {bs : List Step}
    (h : nameFor T fuel n (family T m) = some bs) :
    denotesC T (n,bs) (ceilingAt (stage F m)) := by
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g (nameFor_sound h)
  rwa [hasRankRaw_unique rx (rootAt g m).2] at dx

theorem canLowerC_sound (g : Jumps T F) (p : denotesC T i a)
    (h : canLowerC T fuel i m = true) : a < ceilingAt (stage F m) := by
  rcases Bool.or_eq_true_iff.mp h with x|x
  · exact (below_own g p).trans_le ((ceiling_strict g).monotone (of_decide_eq_true x))
  · cases e : nameFor T fuel i.1 (family T m) with
    | none => simp [e] at x
    | some bs =>
      simp only [e] at x
      exact (comparisonC g p (boundary_denotes g e)).mp x

/-- One fuel for the names of all smaller roots. -/
theorem boundary_fuel (g : Jumps T F) (n : ℕ) :
    ∀ k, k ≤ n → ∃ f, ∀ m, m < k → ∃ bs, nameFor T f n (family T m) = some bs
  | 0,_ => ⟨0,fun m h => (Nat.not_lt_zero m h).elim⟩
  | k+1,l => by
    obtain ⟨f,h⟩ := boundary_fuel g n k (by omega)
    obtain ⟨f',bs,hb,_⟩ := boundary_cut g (show k < n by omega)
    refine ⟨max f f',fun m lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with x|rfl
    · obtain ⟨cs,hc⟩ := h m x
      exact ⟨cs,nameFor_mono (le_max_left _ _) hc⟩
    · exact ⟨bs,nameFor_mono (le_max_right _ _) hb⟩

theorem canLowerC_complete (g : Jumps T F) (p : denotesC T i a) :
    ∃ f, ∀ fuel, f ≤ fuel → ∀ m, a < ceilingAt (stage F m) → canLowerC T fuel i m = true := by
  obtain ⟨f,h⟩ := boundary_fuel g i.1 i.1 le_rfl
  refine ⟨f,fun fuel l m lt => ?_⟩
  rcases Nat.lt_or_ge m i.1 with x|x
  · obtain ⟨bs,hb⟩ := h m x
    have e := nameFor_mono l hb
    have c := (comparisonC g p (boundary_denotes g e)).mpr lt
    simp only [canLowerC,e,c,Bool.or_true]
  · simp [canLowerC,x]

/-- From some fuel on, `leastRootC` is the least root in which the ordinal has a name. -/
theorem leastRootC_spec (g : Jumps T F) (p : denotesC T i a) :
    ∃ f, ∀ fuel, f ≤ fuel → leastRootC T fuel i ≤ i.1 ∧
      a < ceilingAt (stage F (leastRootC T fuel i)) ∧
      ∀ m, a < ceilingAt (stage F m) → leastRootC T fuel i ≤ m := by
  obtain ⟨f,h⟩ := canLowerC_complete g p
  refine ⟨f,fun fuel l => ?_⟩
  have own : canLowerC T fuel i (0 + i.1) = true := by simp [canLowerC]
  refine ⟨by simpa [leastRootC] using firstTrue_le (canLowerC T fuel i) i.1 0,
    canLowerC_sound g p (firstTrue_true _ i.1 0 own),fun m lt => ?_⟩
  by_contra c
  have x := firstTrue_min (canLowerC T fuel i) i.1 0 m (Nat.zero_le m) (by
    rw [leastRootC] at c
    omega)
  rw [h fuel l m lt] at x
  cases x

theorem lowerC_mono (l : fuel ≤ fuel') (h : lowerC T fuel i m = some k) :
    lowerC T fuel' i m = some k := by
  obtain ⟨U,e,z⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp z
  rw [lowerC,e,Option.bind_some,nameFor_mono l hn]
  rfl

theorem qiNormalizeC_sound (g : Jumps T F) (p : denotesC T i a)
    (h : qiNormalizeC T fuel i = some k) : denotesC T k a :=
  (lowerC_sound g h p).2

/-- **Equal ordinals give equal names.** Two names of one ordinal, in any two roots, have the
same normal form from some fuel on. The normal form denotes the ordinal, and its root is the
least root in which the ordinal has a name. -/
theorem qiNormalizeC_spec (g : Jumps T F) (p : denotesC T i a) (q : denotesC T j a) :
    ∃ f, ∀ fuel, f ≤ fuel → ∃ k, qiNormalizeC T fuel i = some k ∧
      qiNormalizeC T fuel j = some k ∧ denotesC T k a ∧
      ∀ n, (∃ c, denotes T (n,c) a) ↔ k.1 ≤ n := by
  obtain ⟨f₁,h₁⟩ := leastRootC_spec g p
  obtain ⟨f₂,h₂⟩ := leastRootC_spec g q
  -- the least root, read off at the fuel `max f₁ f₂`
  obtain ⟨le₁,lt₁,min₁⟩ := h₁ (max f₁ f₂) (le_max_left _ _)
  obtain ⟨le₂,lt₂,min₂⟩ := h₂ (max f₁ f₂) (le_max_right _ _)
  have same : leastRootC T (max f₁ f₂) i = leastRootC T (max f₁ f₂) j :=
    le_antisymm (min₁ _ lt₂) (min₂ _ lt₁)
  obtain ⟨f₃,k₁,e₁⟩ := lowerC_halts g le₁ p lt₁
  obtain ⟨f₄,k₂,e₂⟩ := lowerC_halts g le₂ q lt₂
  refine ⟨max (max f₁ f₂) (max f₃ f₄),fun fuel l => ?_⟩
  have l₁ : f₁ ≤ fuel := (le_max_left _ _).trans ((le_max_left _ _).trans l)
  have l₂ : f₂ ≤ fuel := (le_max_right _ _).trans ((le_max_left _ _).trans l)
  obtain ⟨_,a₁,b₁⟩ := h₁ fuel l₁
  obtain ⟨_,a₂,b₂⟩ := h₂ fuel l₂
  have r₁ : leastRootC T fuel i = leastRootC T (max f₁ f₂) i :=
    le_antisymm (b₁ _ lt₁) (min₁ _ a₁)
  have r₂ : leastRootC T fuel j = leastRootC T (max f₁ f₂) i := by
    rw [same]
    exact le_antisymm (b₂ _ lt₂) (min₂ _ a₂)
  have x₁ := lowerC_mono ((le_max_left f₃ f₄).trans ((le_max_right _ _).trans l)) e₁
  have x₂ := lowerC_mono ((le_max_right f₃ f₄).trans ((le_max_right _ _).trans l)) e₂
  rw [← same] at x₂
  obtain ⟨c₁,d₁⟩ := lowerC_sound g x₁ p
  obtain ⟨c₂,d₂⟩ := lowerC_sound g x₂ q
  -- the two results are in one root and denote one ordinal, so they name one tape
  have eq : k₁ = k₂ := by
    obtain ⟨U,u,z⟩ := Option.bind_eq_some_iff.mp x₁
    obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp z
    obtain ⟨V,v,z'⟩ := Option.bind_eq_some_iff.mp x₂
    obtain ⟨ms',hn',rfl⟩ := Option.map_eq_some_iff.mp z'
    have t := name_unique g (i:=(_,ms)) (j:=(_,ms')) rfl d₁ d₂
    rw [nameFor_sound hn,nameFor_sound hn'] at t
    obtain rfl := Option.some.inj t
    rw [Option.some.inj (hn.symm.trans hn')]
  subst eq
  refine ⟨k₁,by rw [qiNormalizeC,r₁]; exact x₁,by rw [qiNormalizeC,r₂]; exact x₂,d₁,fun n => ?_⟩
  rw [c₁]
  constructor
  · rintro ⟨c,v⟩
    exact min₁ n ((named (dataAt g n).2).mp ⟨c,v⟩)
  · intro le
    exact (named (dataAt g n).2).mpr (lt₁.trans_le ((ceiling_strict g).monotone le))

/-- Equality of ordinals is equality of normal forms. -/
theorem qiNormalizeC_iff (g : Jumps T F) (p : denotesC T i a) (q : denotesC T j b) :
    a = b ↔ ∃ f, ∀ fuel, f ≤ fuel →
      (qiNormalizeC T fuel i).isSome = true ∧ qiNormalizeC T fuel i = qiNormalizeC T fuel j := by
  constructor
  · rintro rfl
    obtain ⟨f,h⟩ := qiNormalizeC_spec g p q
    refine ⟨f,fun fuel l => ?_⟩
    obtain ⟨k,x,y,_⟩ := h fuel l
    exact ⟨by rw [x]; rfl,x.trans y.symm⟩
  · rintro ⟨f,h⟩
    obtain ⟨s,e⟩ := h f le_rfl
    obtain ⟨k,x⟩ := Option.isSome_iff_exists.mp s
    obtain ⟨Q,w,_,r⟩ := qiNormalizeC_sound g p x
    obtain ⟨Q',w',_,r'⟩ := qiNormalizeC_sound g q (e ▸ x)
    obtain rfl : Q = Q' := Option.some.inj (w.symm.trans w')
    exact hasRankRaw_unique r r'

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.canLowerC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.canLowerC_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.leastRootC_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_iff
