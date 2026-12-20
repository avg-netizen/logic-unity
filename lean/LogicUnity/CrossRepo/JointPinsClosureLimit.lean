import LogicUnity.CrossRepo.JointPinsClosureProjection

/-!
# Restart at a limit with a final interval of least tops

For a level `t`, let `a` be the first limit strictly above it. In any
finite test, one more level witness ensures that points at or above
`a` are sent strictly above all the lower test points. An upper point
landing below `a` then lands on a level. That pair has to be fixed and
can be absorbed into the new fixed prefix. Only motions at roofs at
least `a` can obstruct restart here.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


structure LevelBand (t a : Ω) : Prop where
  low : t < a
  all : ∀ r, t ≤ r → r < a → Level r
  lim : ∀ r < a, ∃ u < a, r < u

def Quiet (a c : Ω) := ∀ m (x y : ℕ → Ω), E m x y → a ≤ y m → y m < c →
  ∀ i < m, x i < a → x i = y i

include hreg in
theorem successor_level (l : Level t) (s : t ⋖ a) : Level a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,c⟩ := exists_covBy_of_noMaxOrder a
  by_contra hn
  have h : Age (o) a b := (age_iff hreg ((botElem_le hreg _).trans_lt s.lt) c.lt.le).mpr (by
    intro u v w
    exact le_of_not_gt (fun j => hn (le_antisymm (c.le_of_lt j) w ▸ v)))
  obtain ⟨f,g,k⟩ := Level.response l h (s.lt.trans c.lt) (F:={a})
    (by intro z m; rw [Finset.mem_singleton.mp m]; exact c.lt)
  exact s.2 (k a (by simp) s.lt) (g.bound a (by simp))

theorem band_at (l : Level t) : ∃ a ≤ S, LevelBand t a := by
  have ts : t < S := by
    obtain ⟨_,_,v⟩ := l
    exact leastTop_lt_stageOne hreg v
  let A := {a : Ω | t < a ∧ ∀ z, ¬ z ⋖ a}
  have hs : S ∈ A := ⟨ts,JointPinsStageTwoTest.stageOne_not_covBy hreg⟩
  obtain ⟨a,⟨lo,k⟩,minA⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,hs⟩
  refine ⟨a,le_of_not_gt (minA _ hs),lo,?_,?_⟩
  · intro r
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro tr ra
      rcases tr.eq_or_lt with rfl|v
      · exact l
      have ex : ∃ u, u ⋖ r := by
        by_contra! h
        exact minA r ⟨v,h⟩ ra
      obtain ⟨u,g⟩ := ex
      exact successor_level hreg (ih u g.lt (g.le_of_lt v) (g.lt.trans ra)) g
  intro r ra
  by_contra! f
  exact k r ⟨ra,fun u h v => h.not_ge (f u v)⟩

theorem LevelBand.upper (W : LevelBand t a) (r : p < a) :
    ∃ u < a, p ≤ u ∧ t ≤ u ∧ Level u :=
  ⟨max p t,max_lt r W.low,le_max_left _ _,le_max_right _ _,
    W.all _ (le_max_right _ _) (max_lt r W.low)⟩

theorem LevelBand.closed (W : LevelBand t a) (e : E n x y) {i : ℕ}
    (v : i ≤ n) (u : x i < a) : y i < a := by
  obtain ⟨d,b,r,_,l⟩ := W.upper u
  exact lt_of_le_of_lt (le_of_not_gt (fun k => r.not_gt (Level.above l e v k))) b

theorem LevelBand.guard (W : LevelBand t a) (F : Finset Ω) :
    ∃ r < a, t ≤ r ∧ Level r ∧ ∀ z ∈ F, z < a → z ≤ r := by
  classical
  let G := insert t (F.filter (· < a))
  have n : G.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have l : G.max' n < a :=
    (Finset.mem_insert.mp (G.max'_mem n)).elim (fun i => i.trans_lt W.low)
      (fun i => (Finset.mem_filter.mp i).2)
  have u := G.le_max' t (Finset.mem_insert_self _ _)
  exact ⟨_,l,u,W.all _ u l,fun z i j => G.le_max' z
    (Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨i,j⟩)))⟩

def resetAt (a : Ω) (f : Ω → Ω) (p : Ω) : Ω := if p < a then p else f p

omit [WellFoundedLT Ω] in
theorem reset_order {F : Finset Ω} {f : Ω → Ω} (mo : OrderOn F f)
    (low : ∀ z ∈ F, z < a → z ≤ b) (high : ∀ z ∈ F, a ≤ z → b < f z) :
    OrderOn F (resetAt a f) := by
  intro p i q j pq
  simp only [resetAt]
  split_ifs with hp hq hq
  · exact pq
  · exact (low _ i hp).trans_lt (high _ j (le_of_not_gt hq))
  · exact (hp (pq.trans hq)).elim
  exact mo _ i _ j pq

/-- The low pair may have copied above the cut. The high pair may have
copied below it. Only a pair high on both sides remains outside the prefix. -/
theorem reset_split {F : Finset Ω} {f : Ω → Ω} (W : LevelBand t a)
    (k : Quiet a c) (H : E m x y) (below : y m < c) (above : a ≤ y m)
    (mem : ∀ i ≤ m, x i ∈ F ∧ y i ∈ F)
    (mo : OrderOn F f) (guard : ∀ v ∈ F, a ≤ v → t < f v)
    (E' : E m (f ∘ x) (f ∘ y)) :
    (∀ i ≤ m, x i = y i) ∨
      ∃ j ≤ m, a ≤ (f ∘ x) j ∧ (∀ i < j, x i = y i ∧ resetAt a f (x i) < a) ∧
        (∀ i, j ≤ i → i ≤ m → a ≤ x i) := by
  have early (i) (v : i ≤ m) (h : ¬ (a ≤ x i ∧ a ≤ f (x i))) :
      x i = y i ∧ resetAt a f (x i) < a := by
    rcases lt_or_ge (x i) a with r|r
    · have d : i < m := v.eq_or_lt.resolve_left (fun w =>
        above.not_gt (w ▸ W.closed H v r))
      exact ⟨k _ _ _ H above below _ d r,by simp [resetAt,r]⟩
    have s : f (x i) < a := lt_of_not_ge (fun u => h ⟨r,u⟩)
    have l := W.all _ (guard _ (mem i v).1 r).le s
    refine ⟨(H.shape.le _ v).eq_or_lt.resolve_right ?_,by simp [resetAt,r.not_gt,s]⟩
    intro g
    exact lt_irrefl _ (Level.above l E' v (mo _ (mem i v).1 _ (mem i v).2 g))
  by_cases ex : ∃ i, i ≤ m ∧ a ≤ x i ∧ a ≤ f (x i)
  · let j := Nat.find ex
    have T : j ≤ m ∧ a ≤ x j ∧ a ≤ f (x j) := Nat.find_spec ex
    refine .inr ⟨j,T.1,T.2.2,fun i v => early i (v.le.trans T.1)
      (fun r => Nat.find_min ex v ⟨v.le.trans T.1,r⟩),?_⟩
    intro i v b
    rcases v.eq_or_lt with rfl|d
    · exact T.2.1
    exact T.2.1.trans (H.shape.left _ _ d b).le
  exact .inl (fun i v => (early i v (fun g => ex ⟨i,v,g⟩)).1)

theorem restart_limit (W : LevelBand t a) (k : Quiet a c)
    (e : E n x y) (roof : y n ≤ c) (sn : s ≤ n) (v : a ≤ x s)
    (fixed : ∀ i < s, x i = y i) (inc : ∀ i j, i < j → j < s → z i < z j)
    (sm : ∀ i < s, z i < a) :
    E n (replacePrefix x s z) (replacePrefix y s z) := by
  classical
  suffices main : ∀ b : Ω, ∀ n (x y : ℕ → Ω), E n x y → y n = b → b ≤ c →
      ∀ s ≤ n, a ≤ x s → (∀ i < s, x i = y i) →
        ∀ z : ℕ → Ω, (∀ i j, i < j → j < s → z i < z j) → (∀ i < s, z i < a) →
          E n (replacePrefix x s z) (replacePrefix y s z) from
    main _ n x y e rfl roof _ sn v fixed z inc sm
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro n x y e yb bc s sn hs _fixed z inc sm
    subst b
    rcases Nat.eq_zero_or_pos s with rfl|s0
    · exact e.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])
    have big (i) (j : s ≤ i) (v : i ≤ n) : a ≤ x i := by
      rcases j.eq_or_lt with rfl|d
      · exact hs
      exact hs.trans (e.shape.left _ _ d v).le
    have xn := big _ sn le_rfl
    have yn := xn.trans (e.shape.le _ le_rfl)
    have sm' (i) (j : i < s) : z i ≤ z (s-1) := by
      rcases (show i ≤ s-1 by omega).eq_or_lt with d|d
      · exact (congrArg z d).le
      exact (inc _ _ d (by omega)).le
    refine unfold_E.mpr ⟨rep_shape e sn ((sm _ (by omega : s-1 < s)).trans_le hs)
      inc sm',?_⟩
    intro F low
    rw [replacePrefix,if_neg sn.not_gt] at low
    obtain ⟨r,ra,tr,L,guard⟩ := W.guard F
    obtain ⟨f,R,H⟩ := Level.response L e (ra.trans_le yn) low
    let g := resetAt a f
    have higher (v) (j : v ∈ F) (q : a ≤ v) := H v j (ra.trans_le q)
    have order : OrderOn F g := reset_order R.mono guard higher
    refine ⟨g,order,?_,?_,?_,?_⟩
    · intro p _ h
      rw [replacePrefix,if_pos s0] at h
      exact if_pos (h.trans (sm _ s0))
    · intro i v j
      simp only [replacePrefix] at j ⊢
      split at j <;> rename_i d
      · simp only [if_pos d]
        exact if_pos (sm _ d)
      simp only [if_neg d]
      exact (if_neg (not_lt.mpr ((big i (le_of_not_gt d) v).trans
        (e.shape.le _ v)))).trans (R.pin i v j)
    · intro p j
      rw [replacePrefix,if_neg sn.not_gt]
      rcases lt_or_ge p a with d|d
      · simpa [g,resetAt,d] using d.trans_le xn
      simpa [g,resetAt,d.not_gt] using R.bound _ j
    intro m X Y h mem
    have V := R.keep _ _ _ h mem
    rcases lt_or_ge (Y m) a with d|d
    · have sy (i) (v : i ≤ m) : Y i < a := by
        rcases v.eq_or_lt with rfl|j
        · exact d
        exact (h.shape.right _ _ j le_rfl).trans d
      exact h.congr (fun i j => (if_pos ((h.shape.le _ j).trans_lt (sy _ j))).symm)
        (fun i j => (if_pos (sy _ j)).symm)
    rcases reset_split W k h ((low _ (mem _ le_rfl).2).trans_le bc) d mem
      R.mono (fun _ j u => tr.trans_lt (higher _ j u)) V with A|⟨j,jm,w,B,J⟩
    · have sh : ∀ i j, i < j → j ≤ m → (g ∘ X) i < (g ∘ X) j :=
        fun _ _ b v => order _ (mem _ (b.trans_le v).le).1 _ (mem _ v).1
          (h.shape.left _ _ b v)
      exact (E.refl sh).congr (fun _ _ => rfl) (fun _ b => congrArg g (A _ b))
    have vm : (f ∘ Y) m < y n := (R.bound _ (mem m le_rfl).2).trans_le (e.shape.le _ le_rfl)
    have Z := ih _ vm m _ _ V rfl (vm.le.trans bc) j jm w
      (fun i b => congrArg f (B _ b).1) (g ∘ X)
      (fun _ _ b v => order _ (mem _ ((b.trans v).le.trans jm)).1 _
        (mem _ (v.le.trans jm)).1 (h.shape.left _ _ b (v.le.trans jm)))
      (fun _ b => (B _ b).2)
    refine Z.congr ?_ ?_
    · intro i v
      rcases lt_or_ge i j with b|b
      · simp [replacePrefix,b]
      simp [replacePrefix,b.not_gt,g,resetAt,(J _ b v).not_gt]
    intro i v
    rcases lt_or_ge i j with b|b
    · simp [replacePrefix,b,(B _ b).1]
    simp [replacePrefix,b.not_gt,g,resetAt,((J _ b v).trans (h.shape.le _ v)).not_gt]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.band_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.restart_limit

