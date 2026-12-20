import LogicUnity.CrossRepo.JointPinsCardinalClubs

/-!
# Sharpness for clubs and prescribing the omitted image

In every seed gap the first family of lifted clubs without a common
point has the full cofinality of the first gap. At the omitted image,
any smaller family of club conditions can be imposed alongside all
the order comparisons of a set below that cofinality.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

variable {A : Set (Set Ω)} {F : Set (IterUlt M)}

def clubMisses (M : NormalMeasure Ω) (n : ℕ) : Set Cardinal.{u} :=
  {c | ∃ A : Set (Set Ω), #A = c ∧ (∀ T ∈ A, IsClub T) ∧ ¬ Hits M n A}

theorem club_cofinal (b : #A < Order.cof D) (h : ∀ T ∈ A, IsClub T) (x : I) (l : x < s 1) :
    ∃ y : I, x < y ∧ y < s 1 ∧ ∀ T ∈ A, MemLift M T y := by
  obtain ⟨f,rfl⟩ := below_unary l
  obtain ⟨g,t,u⟩ := moving_clubs b (fun T : A => fun _ => T.val)
    (fun T _ => h _ T.property) f
  exact ⟨unaryAt M 0 g,unary_lt.mpr (Filter.mem_of_superset Filter.univ_mem fun a _ => t a),
    unaryAt_lt_nextSeed M 0 g,fun T m => u ⟨T,m⟩⟩

theorem club_hits (b : #A < Order.cof D) (h : ∀ T ∈ A, IsClub T) (n : ℕ) : Hits M n A := by
  obtain ⟨y,l,u,v⟩ := club_cofinal b h _ (seed_strictMono M Nat.zero_lt_one)
  exact Hits.mono (Nat.zero_le n) ⟨y,l,u,v⟩

variable (M) in
theorem club_upper_witness (n : ℕ) : ∃ c ∈ clubMisses M n, c ≤ Order.cof D := by
  obtain ⟨A,h,l⟩ := Order.exists_cof_eq D
  choose g hg using fun x : A => unaryAt_cofinal_below_nextSeed M 0 x.val.property
  let T (x : A) := {b : Ω | ∀ a < b, g x a < b}
  have u (x : A) : IsClub (T x) := club_closure M _
  refine ⟨#(Set.range T),⟨Set.range T,rfl,?_,?_⟩,mk_range_le.trans_eq l⟩
  · rintro _ ⟨x,rfl⟩
    exact u x
  rintro ⟨y,b,v,r⟩
  obtain ⟨f,q,_⟩ := unaryAt_cofinal_below_nextSeed M n v
  obtain ⟨x,t,p⟩ := h ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f⟩
  let z : A := ⟨x,t⟩
  have kk : unaryAt M n f < unaryAt M n (g z) := by
    let d (i : ℕ) := n+i
    have inc : StrictMono d := fun _ _ u => Nat.add_lt_add_left u _
    have l := shift_strictMono M _ inc (lt_of_le_of_lt
      (show unaryAt M 0 f ≤ x.val from p) (hg z).1)
    rw [shift_unaryAt,shift_unaryAt] at l
    exact l
  have w : unaryAt M n (g z) < y := by
    apply (lt_iff_ae _ _).mpr
    refine (((unary_value M n (g z)).inter (val_seed n)).inter
      (((lt_iff_ae _ _).mp b).inter (lift_ae.mp (r _ (Set.mem_range_self z))))).mono ?_
    rintro t ⟨⟨e,d⟩,a,v⟩
    exact lt_of_eq_of_lt e (v _ (lt_of_eq_of_lt (Eq.symm d) a))
  exact q.asymm (kk.trans w)

variable (M) in
theorem club_exact (n : ℕ) : IsLeast (clubMisses M n) (Order.cof D) := by
  have w (c) (t : c ∈ clubMisses M n) : Order.cof D ≤ c := by
    obtain ⟨A,e,h,u⟩ := t
    exact le_of_not_gt fun l => u (club_hits (e.trans_lt l) h n)
  obtain ⟨c,b,m⟩ := club_upper_witness M n
  exact ⟨le_antisymm m (w c b) ▸ b,fun _ t => w _ t⟩

theorem order_at (small : #F < Order.cof D) {P : I → Prop}
    (high : ∀ p < s 1, ∃ q, p < q ∧ q < s 1 ∧ P q) :
    ∃ g, Function.LeftInverse g k ∧ P (g (s 1)) ∧ (∀ x, k (g x) ≤ x) ∧
      ∀ x ∈ F, ∀ y, x < y → g x < g y := by
  classical
  let V (x : I) := {z : I // k z ≤ x ∧ (x = s 1 → P z)}
  have reflect (p : I) (t : k p ≤ s 1) : p < s 1 := by
    refine (skip_mover M).mono.lt_iff_lt.mp (lt_of_le_of_lt t ?_)
    rw [k_seed_succ M 0]
    exact seed_strictMono M (Nat.lt_succ_self 1)
  have step (x : I) (prev : ∀ y, y < x → V y) :
      ∃ z : V x, (∀ p, k p = x → z.val = p) ∧
        ∀ y ∈ F, ∀ l : y < x, (prev y l).val < z.val := by
    by_cases m : x ∈ Set.range k
    · obtain ⟨p,rfl⟩ := m
      have t := (skip_mover M).mono
      have n : k p ≠ s 1 := by
        intro h
        have v := reflect p h.le
        exact v.ne (((skip_mover M).fix p v).symm.trans h)
      exact ⟨⟨p,le_rfl,fun h => (n h).elim⟩,fun q e => t.injective e.symm,
        fun y _ l => t.lt_iff_lt.mp ((prev y l).property.1.trans_lt l)⟩
    let B := F ∩ Set.Iio x
    have sB : #B < Order.cof D := (mk_le_mk_of_subset Set.inter_subset_left).trans_lt small
    obtain ⟨q,l,b⟩ := bound_family sB x (fun y : B => (prev y.val y.property.2).val)
      fun y => (prev y.val y.property.2).property.1.trans_lt y.property.2
    by_cases e : x = s 1
    · obtain ⟨p,u,t,v⟩ := high q (reflect _ (l.trans_eq e))
      have w : k p ≤ x := ((skip_mover M).fix p t).trans_le (t.le.trans_eq e.symm)
      exact ⟨⟨p,w,fun _ => v⟩,fun _ h => (m ⟨_,h⟩).elim,
        fun y i a => (b ⟨y,i,a⟩).trans u⟩
    exact ⟨⟨q,l,fun h => (e h).elim⟩,fun _ h => (m ⟨_,h⟩).elim,fun y i a => b ⟨y,i,a⟩⟩
  choose f hf using step
  let G : ∀ x, V x := wellFounded_lt.fix f
  have eq (x : I) : G x = f x (fun y _ => G y) := wellFounded_lt.fix_eq _ _
  refine ⟨fun x => (G x).val,?_,(G (s 1)).property.2 rfl,fun x => (G x).property.1,?_⟩
  · intro z
    change (G (k z)).val = z
    rw [eq (k z)]
    exact (hf _ _).1 z rfl
  intro x h y l
  change (G x).val < (G y).val
  rw [eq y]
  exact (hf y (fun t _ => G t)).2 x h l

theorem order_clubs (small : #F < Order.cof D)
    (b : #A < Order.cof D) (h : ∀ T ∈ A, IsClub T) :
    ∃ r : I → I, (∀ z, r (k z) = k (j z)) ∧
      (∀ x ∈ F, ∀ y, x < y → r x < r y) ∧ (∀ T ∈ A, MemLift M T (r (s 1))) := by
  obtain ⟨g,t,l,_,u⟩ := order_at (P:=fun x => ∀ T ∈ A, MemLift M T x)
    small (club_cofinal b h)
  refine ⟨k ∘ j ∘ g,?_,fun x v y w => (skip_mover M).mono (up_strict (u x v y w)),?_⟩
  · intro z
    simp only [Function.comp_apply,t z]
  intro T m
  exact (shift_memLift_iff _ _ skipSecond_strict _ _).mpr
    ((shift_memLift_iff _ _ succ_strict _ _).mpr (l T m))

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.club_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.club_hits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.club_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.order_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.order_clubs
