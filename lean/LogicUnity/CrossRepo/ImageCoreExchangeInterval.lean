import LogicUnity.CrossRepo.ImageCoreExchangePull

/-!
# Order alone cannot account for the obstruction

The remaining intervals below a common upper bound have nonincreasing
order types. After an initial segment they are isomorphic. The shift
on one of these intervals fixes all points outside it.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}


open scoped Ordinal

structure IntervalShift (a t b : Ω) (f : Ω → Ω) : Prop where
  start : a < t
  stop : t < b
  strict : StrictMono f
  first : f a = t
  fixed : ∀ x, x < a ∨ b ≤ x → f x = x
  onto : ∀ y, t ≤ y → ∃ x, a ≤ x ∧ f x = y

theorem shift_of_equal (u : a < t) (v : t < b)
    (e : typeLT (Set.Ico a b) = typeLT (Set.Ico t b)) :
    ∃ f, IntervalShift a t b f := by
  classical
  let g : Set.Ico a b ≃o Set.Ico t b := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp e).some
  let f (x : Ω) : Ω := if h : x ∈ Set.Ico a b then (g ⟨x,h⟩).1 else x
  have fx (x : Ω) (h : x < a ∨ b ≤ x) : f x = x := by
    apply dif_neg
    exact fun m => h.elim (not_lt.mpr m.1) (not_le.mpr m.2)
  have on (x : Ω) (h : x ∈ Set.Ico a b) : f x = (g ⟨x,h⟩).1 := dif_pos h
  have ord : StrictMono f := by
    intro x y xy
    by_cases m : x ∈ Set.Ico a b
    · rw [on x m]
      by_cases n : y ∈ Set.Ico a b
      · rw [on y n]
        exact g.strictMono (show (⟨x,m⟩ : Set.Ico a b) < ⟨y,n⟩ from xy)
      · have l := le_of_not_gt fun l => n ⟨m.1.trans xy.le,l⟩
        rw [fx _ (.inr l)]
        exact (g ⟨x,m⟩).2.2.trans_le l
    · rcases lt_or_ge x a with l|l
      · rw [fx _ (.inl l)]
        by_cases n : y ∈ Set.Ico a b
        · rw [on y n]
          exact l.trans_le (u.le.trans (g ⟨y,n⟩).2.1)
        simpa only [f,dif_neg n] using xy
      · have o : b ≤ x := le_of_not_gt fun j => m ⟨l,j⟩
        rw [fx _ (.inr o),fx _ (.inr (o.trans xy.le))]
        exact xy
  have so (y : Ω) (ty : t ≤ y) : ∃ x, a ≤ x ∧ f x = y := by
    rcases lt_or_ge y b with h|h
    · obtain ⟨x,w⟩ := g.surjective ⟨y,ty,h⟩
      exact ⟨x.1,x.2.1,(on _ x.2).trans (congrArg Subtype.val w)⟩
    exact ⟨y,(u.trans v).le.trans h,fx _ (.inr h)⟩
  obtain ⟨x,ax,hx⟩ := so t le_rfl
  refine ⟨f,u,v,ord,le_antisymm ((ord.monotone ax).trans_eq hx) ?_,fx,so⟩
  have ha : a ∈ Set.Ico a b := ⟨le_rfl,u.trans v⟩
  rw [on _ ha]
  exact (g ⟨a,ha⟩).2.1

variable {B : ℕ → Ω}

theorem tail_shifts (inc : StrictMono B) (lt : ∀ i, B i < b) :
    ∃ n, ∀ i j, n ≤ i → i < j → ∃ f, IntervalShift (B i) (B j) b f := by
  let σ (i : ℕ) := typeLT (Set.Ico (B i) b)
  have m : Antitone σ := by
    intro i j ij
    exact Ordinal.type_mono (fun _ h => ⟨(inc.monotone ij).trans h.1,h.2⟩)
  have ne := Set.range_nonempty σ
  obtain ⟨n,hn⟩ := wellFounded_lt.min_mem (Set.range σ) ne
  refine ⟨n,fun i j ni ij => shift_of_equal (inc ij) (lt j) ?_⟩
  exact le_antisymm ((m ni).trans (hn.le.trans
    (wellFounded_lt.min_le (s:=Set.range σ) (Set.mem_range_self j)))) (m ij.le)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shift_of_equal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tail_shifts
