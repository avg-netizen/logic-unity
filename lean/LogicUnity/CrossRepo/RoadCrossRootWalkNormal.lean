import LogicUnity.CrossRepo.RoadCrossRootWalkTrans

/-!
# CROSS-ROOT: one name for each ordinal, on names with cuts

`qiNormalizeC T fuel i`: find the least root in which the ordinal of the name `i` has a name
(one comparison with the name of each smaller root, itself returned by the navigator), then
run the navigator from that root on the tape that `i` names.

* `qiNormalizeC_sound`: at every fuel, whatever it returns denotes the same ordinal, and its
  root is the least root in which the ordinal has a name.
* **`qiNormalizeC_unique`**: two names of one ordinal, in any two roots, with any two fuels:
  whatever is returned is the same name. `qiNormalizeC_halts`: it is returned from some fuel
  on. `qiNormalizeC_iff`: equality of ordinals is equality of normal forms.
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

/-- The least root in which the ordinal of `i` has a name: for `m = 0, 1, …` below the root
of `i`, compare `i` with the name of the root `m`, which the navigator returns. `none` if a
name of a smaller root is not returned within the fuel. -/
def leastFrom (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : ℕ → ℕ → Option ℕ
  | 0,m => some m
  | k+1,m =>
    match nameFor T fuel i.1 (family T m) with
    | none => none
    | some bs => if ltCut T i (i.1,bs) then some m else leastFrom T fuel i k (m+1)

def leastRootC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option ℕ := leastFrom T fuel i i.1 0

/-- **The normal form of a name with cuts.** -/
def qiNormalizeC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (leastRootC T fuel i).bind fun r => lowerC T fuel i r

theorem below_own (g : Jumps T F) (p : denotesC T i a) : a < ceilingAt (stage F i.1) := by
  obtain ⟨xs,t⟩ := CNames.expand (rootAt g i.1).1 p
  exact t.lt (rootAt g i.1).2

theorem boundary_denotes (g : Jumps T F) {bs : List Step}
    (h : nameFor T fuel n (family T m) = some bs) :
    denotesC T (n,bs) (ceilingAt (stage F m)) := by
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g (nameFor_sound h)
  rwa [hasRankRaw_unique rx (rootAt g m).2] at dx

/-- Whatever `leastFrom` returns is the least root at or after `m`. -/
theorem leastFrom_sound (g : Jumps T F) (p : denotesC T i a) :
    ∀ (k m : ℕ) {r : ℕ}, m + k = i.1 → leastFrom T fuel i k m = some r →
      r ≤ i.1 ∧ a < ceilingAt (stage F r) ∧ ∀ t, m ≤ t → t < r → ¬ a < ceilingAt (stage F t)
  | 0,m,r,e,h => by
    obtain rfl := Option.some.inj h
    rw [Nat.add_zero] at e
    subst e
    exact ⟨le_rfl,below_own g p,fun t x y => by omega⟩
  | k+1,m,r,e,h => by
    rw [leastFrom] at h
    cases c : nameFor T fuel i.1 (family T m) with
    | none => simp [c] at h
    | some bs =>
      simp only [c] at h
      have cmp := comparisonC g p (boundary_denotes g c)
      by_cases lt : ltCut T i (i.1,bs) = true
      · rw [if_pos lt] at h
        obtain rfl := Option.some.inj h
        exact ⟨by omega,cmp.mp lt,fun t x y => by omega⟩
      · rw [if_neg lt] at h
        obtain ⟨x,y,z⟩ := leastFrom_sound g p k (m+1) (by omega) h
        refine ⟨x,y,fun t l u => ?_⟩
        rcases Nat.eq_or_lt_of_le l with rfl|w
        · exact fun v => lt (cmp.mpr v)
        · exact z t w u

/-- **Whatever `leastRootC` returns is the least root in which the ordinal has a name.** -/
theorem leastRootC_sound (g : Jumps T F) (p : denotesC T i a) {r : ℕ}
    (h : leastRootC T fuel i = some r) :
    r ≤ i.1 ∧ a < ceilingAt (stage F r) ∧ ∀ t, a < ceilingAt (stage F t) → r ≤ t := by
  obtain ⟨x,y,z⟩ := leastFrom_sound g p i.1 0 (Nat.zero_add _) h
  exact ⟨x,y,fun t v => le_of_not_gt fun w => z t (Nat.zero_le t) w v⟩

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

theorem leastFrom_halts (h : ∀ m, m < i.1 → ∃ bs, nameFor T fuel i.1 (family T m) = some bs) :
    ∀ (k m : ℕ), m + k = i.1 → ∃ r, leastFrom T fuel i k m = some r
  | 0,m,_ => ⟨m,rfl⟩
  | k+1,m,e => by
    obtain ⟨bs,c⟩ := h m (by omega)
    rw [leastFrom]
    simp only [c]
    by_cases lt : ltCut T i (i.1,bs) = true
    · exact ⟨m,by rw [if_pos lt]⟩
    · rw [if_neg lt]
      exact leastFrom_halts h k (m+1) (by omega)

theorem leastRootC_halts (g : Jumps T F) (i : CutAddr) :
    ∃ f, ∀ fuel, f ≤ fuel → ∃ r, leastRootC T fuel i = some r := by
  obtain ⟨f,h⟩ := boundary_fuel g i.1 i.1 le_rfl
  refine ⟨f,fun fuel l => leastFrom_halts (fun m x => ?_) i.1 0 (Nat.zero_add _)⟩
  obtain ⟨bs,hb⟩ := h m x
  exact ⟨bs,nameFor_mono l hb⟩

theorem lowerC_mono (l : fuel ≤ fuel') (h : lowerC T fuel i m = some k) :
    lowerC T fuel' i m = some k := by
  obtain ⟨U,e,z⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp z
  rw [lowerC,e,Option.bind_some,nameFor_mono l hn]
  rfl

/-- **Soundness, at every fuel.** A returned normal form denotes the ordinal, and its root is
the least root in which the ordinal has a name. -/
theorem qiNormalizeC_sound (g : Jumps T F) (p : denotesC T i a)
    (h : qiNormalizeC T fuel i = some k) :
    denotesC T k a ∧ ∀ n, (∃ c, denotes T (n,c) a) ↔ k.1 ≤ n := by
  obtain ⟨r,e,x⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,lt,least⟩ := leastRootC_sound g p e
  obtain ⟨c,d⟩ := lowerC_sound g x p
  refine ⟨d,fun n => ?_⟩
  rw [c]
  constructor
  · rintro ⟨c,v⟩
    exact least n ((named (dataAt g n).2).mp ⟨c,v⟩)
  · intro le
    exact (named (dataAt g n).2).mpr (lt.trans_le ((ceiling_strict g).monotone le))

/-- **Equal ordinals give equal names, at every fuel.** Two names of one ordinal, in any two
roots: whatever the normal form returns on them, with any two fuels, is the same name. -/
theorem qiNormalizeC_unique (g : Jumps T F) (p : denotesC T i a) (q : denotesC T j a)
    {k k' : CutAddr} (h : qiNormalizeC T fuel i = some k)
    (h' : qiNormalizeC T fuel' j = some k') : k = k' := by
  obtain ⟨r,e,x⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r',e',x'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,lt,least⟩ := leastRootC_sound g p e
  obtain ⟨_,lt',least'⟩ := leastRootC_sound g q e'
  obtain rfl : r = r' := le_antisymm (least _ lt') (least' _ lt)
  obtain ⟨_,d⟩ := lowerC_sound g x p
  obtain ⟨_,d'⟩ := lowerC_sound g x' q
  obtain ⟨U,u,z⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp z
  obtain ⟨V,v,z'⟩ := Option.bind_eq_some_iff.mp x'
  obtain ⟨ms',hn',rfl⟩ := Option.map_eq_some_iff.mp z'
  have t := name_unique g (i:=(r,ms)) (j:=(r,ms')) rfl d d'
  rw [nameFor_sound hn,nameFor_sound hn'] at t
  obtain rfl := Option.some.inj t
  have y := nameFor_mono (le_max_left fuel fuel') hn
  have y' := nameFor_mono (le_max_right fuel fuel') hn'
  rw [Option.some.inj (y.symm.trans y')]

/-- **Totality.** From some fuel on the normal form is returned. -/
theorem qiNormalizeC_halts (g : Jumps T F) (p : denotesC T i a) :
    ∃ f, ∀ fuel, f ≤ fuel → ∃ k, qiNormalizeC T fuel i = some k := by
  obtain ⟨f₁,h₁⟩ := leastRootC_halts g i
  obtain ⟨r,e⟩ := h₁ f₁ le_rfl
  obtain ⟨le,lt,_⟩ := leastRootC_sound g p e
  obtain ⟨f₂,k,x⟩ := lowerC_halts g le p lt
  refine ⟨max f₁ f₂,fun fuel l => ?_⟩
  obtain ⟨r',e'⟩ := h₁ fuel ((le_max_left _ _).trans l)
  obtain ⟨_,lt',least'⟩ := leastRootC_sound g p e'
  obtain ⟨_,_,least⟩ := leastRootC_sound g p e
  obtain rfl : r = r' := le_antisymm (least _ lt') (least' _ lt)
  exact ⟨k,by rw [qiNormalizeC,e',Option.bind_some]; exact lowerC_mono ((le_max_right _ _).trans l) x⟩

/-- Equality of ordinals is equality of normal forms. -/
theorem qiNormalizeC_iff (g : Jumps T F) (p : denotesC T i a) (q : denotesC T j b)
    {k k' : CutAddr} (h : qiNormalizeC T fuel i = some k)
    (h' : qiNormalizeC T fuel' j = some k') : k = k' ↔ a = b := by
  constructor
  · rintro rfl
    obtain ⟨Q,w,_,r⟩ := (qiNormalizeC_sound g p h).1
    obtain ⟨Q',w',_,r'⟩ := (qiNormalizeC_sound g q h').1
    obtain rfl : Q = Q' := Option.some.inj (w.symm.trans w')
    exact hasRankRaw_unique r r'
  · rintro rfl
    exact qiNormalizeC_unique g p q h h'

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.leastRootC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.leastRootC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.qiNormalizeC_iff
