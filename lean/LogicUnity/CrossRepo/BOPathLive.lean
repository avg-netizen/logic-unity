import LogicUnity.CrossRepo.BOPathGap

/-!
# Live walks in a valid stable cone without deletions

Only M steps tie. At a positive limit step the loss is at least ω.
These facts are inherited by every node of the original BO tree.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawMacroLeaves (Ranked)

structure Root (P : Pat) : Prop where
  valid : Valid P
  stable : Stable P
  free : NoDel P
  ranked : Ranked P

theorem bo : Root Named.bo where
  valid := valid_iff_syntax.mpr (by decide)
  stable := stable_of_local (by decide)
  free := noDel_bo
  ranked := ⟨_,ConeDownJointStack.rank_bo⟩

theorem compact (n : ℕ) : Root (BOGainLimit.compact (n+1)) where
  valid := BOGainLimit.compact_valid _
  stable := BOGainLimit.compact_stable _
  free := noDel_compact _
  ranked := ⟨_,BOGainLimit.compact_rank n⟩

theorem Root.child (h : Root P) (e : rawStep P i = some Q) : Root Q := by
  obtain ⟨_,r⟩ := h.ranked
  obtain ⟨_,_,d⟩ := rank_below_call r ⟨_,e⟩
  exact ⟨raw_call_valid h.valid e,raw_stable h.valid h.stable ⟨_,e⟩,
    h.free.child e,_,d⟩

theorem Root.reached (h : Root P) (w : Reaches P Q) : Root Q := by
  induction w with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨_,e⟩ := step
    exact ih (h.child e)

theorem Root.decrease (h : Root P) (e : rawStep P i = some Q)
    (r : HasRankRaw P a) (t : HasRankRaw Q b) :
    (Raw.case P = .M ∧ i = 0 ∧ b = a) ∨
    (Raw.case P = .successor ∧ i = 0 ∧ a = b+1) ∨
    (Raw.case P = .limit ∧ b+ω ≤ a) := by
  have l := h.free.here
  cases r with
  | zero c => simp [rawStep,c] at e
  | del c _ => contradiction
  | succ c d =>
    have u : i=0 ∧ P.dropLast=Q := by simpa [rawStep,c] using e
    obtain ⟨z,rfl⟩ := u
    exact .inr (.inl ⟨c,z,by rw [hasRankRaw_unique d t]⟩)
  | trans c f d =>
    have u : i=0 ∧ M P = some Q := by
      exact (show i=0 ∧ M P = some Q by simpa [rawStep,c] using e)
    have eq := Option.some.inj (f.symm.trans u.2)
    subst Q
    exact .inl ⟨c,u.1,hasRankRaw_unique t d⟩
  | lim g qs c f d =>
    exact .inr (.inr ⟨c,limit_gap h.valid h.stable h.free (.lim g qs c f d) t c
      (i:=i) (by simpa [rawStep,c] using e)⟩)

theorem Root.strict_iff (h : Root P) (e : rawStep P i = some Q)
    (r : HasRankRaw P a) (t : HasRankRaw Q b) : b < a ↔ Raw.case P ≠ .M := by
  rcases h.decrease e r t with ⟨c,_,eq⟩|⟨c,_,eq⟩|⟨c,l⟩
  · simp [eq,c]
  · exact iff_of_true (eq.symm ▸ lt_add_one b) (by rw [c];decide)
  · exact iff_of_true ((lt_add_of_pos_right _ omega0_pos).trans_le l) (by rw [c];decide)

def Result (P : Pat) (xs : List ℕ) (a : O) : Prop :=
  ∃ Q, walk rawStep P xs = some Q ∧ HasRankRaw Q a

theorem Result.nil (w : Result P [] a) : HasRankRaw P a := by
  obtain ⟨_,e,r⟩ := w
  exact (Option.some.inj e).symm ▸ r

theorem Result.tail (w : Result P (i::xs) a) :
    ∃ Q, rawStep P i = some Q ∧ Result Q xs a := by
  obtain ⟨R,e,r⟩ := w
  obtain ⟨Q,q,f⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨Q,q,R,f,r⟩

theorem Result.cons (w : Result Q xs a) (e : rawStep P i = some Q) :
    Result P (i::xs) a := by
  obtain ⟨R,f,r⟩ := w
  exact ⟨R,by simp [walk,e,f],r⟩

theorem Result.le (w : Result P xs b) (r : HasRankRaw P a) : b ≤ a := by
  obtain ⟨_,e,t⟩ := w
  obtain ⟨_,l,q⟩ := DotConeDescent.rank_below_walk r e
  exact hasRankRaw_unique q t ▸ l

theorem Result.unique (w : Result P xs a) (z : Result P xs b) : a = b := by
  obtain ⟨Q,e,r⟩ := w
  obtain ⟨R,f,t⟩ := z
  have d := Option.some.inj (e.symm.trans f)
  subst R
  exact hasRankRaw_unique r t

def drops : Pat → List ℕ → Bool
  | _,[] => false
  | P,i::xs =>
    if Raw.case P = .M then
      match rawStep P i with
      | some Q => drops Q xs
      | none => false
    else true

theorem drops_iff (h : Root P) (r : HasRankRaw P a) (w : Result P xs b) :
    drops P xs = true ↔ b < a := by
  induction xs generalizing P a with
  | nil => simp [drops,hasRankRaw_unique w.nil r]
  | cons i xs ih =>
    obtain ⟨Q,e,z⟩ := w.tail
    have k := h.child e
    obtain ⟨d,t⟩ := k.ranked
    by_cases m : Raw.case P=.M
    · have eq : d=a := le_antisymm
        (Result.le (xs:=[i]) ⟨Q,by simp [walk,e],t⟩ r)
        (not_lt.mp (mt (h.strict_iff e r t).mp (not_not.mpr m)))
      subst a
      simpa [drops,m,e] using ih k t z
    · exact iff_of_true (by simp [drops,m]) ((z.le t).trans_lt ((h.strict_iff e r t).mpr m))


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.bo
#print axioms LogicUnity.CrossRepo.BOPath.compact
#print axioms LogicUnity.CrossRepo.BOPath.Root.decrease
#print axioms LogicUnity.CrossRepo.BOPath.Root.strict_iff
#print axioms LogicUnity.CrossRepo.BOPath.drops_iff

