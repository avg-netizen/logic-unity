import LogicUnity.CrossRepo.RoadCrossRootMainTrackResFrame

/-!
# Track A: arrows on the core of the patterns of order two

The values of the names of patterns are the ordinals below C (`coreBound`), with Carlson's relations R₁ and R₂.

* `no_critical_point`: if maps of the core that preserve R₁ fix a and send b as high as one likes, then a ≤₁ b fails.
* `core_no_laws`: hence no family over the core whose arrows preserve R₁ has the laws, for no choice of arrows,
  marks and supports. By `core_some_unreached` the law that fails is "every name becomes a mark".
* `moved`: all other laws can be had, with arrows that preserve and reflect R₁ and R₂ (`moved_frame`, `moved_keeps`):
  the words act on the points β, β+1, β+2, … and fix all other ordinals. Here β is 0, or a+1 with a ≤₁ a+ω;
  in the second case the fixed point a stands in the relation R₁ to all points that move (`moved_related`).
* `core_marks_stay`: a family over the core with the laws, whose arrows need not preserve R₁, would have a name that is no
  mark (no such family is known).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal
open RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound mem_unmarkedMaxima_iff_carlsonHardWall
  add_one_lt_coreBound)

universe u

/-! ### Facts about R₁ and R₂ -/

theorem core_wall {a : Ordinal.{0}} (h : a < coreBound) : ∃ c, a < c ∧ c < coreBound ∧ ¬ R1 a c := by
  obtain ⟨W,m,l⟩ := unmarkedMaxima_cofinal_coreBound h
  obtain ⟨k,w⟩ := mem_unmarkedMaxima_iff_carlsonHardWall.mp m
  have s : W < W + 1 := Order.lt_add_one_iff.mpr le_rfl
  exact ⟨W+1,l.trans_lt s,add_one_lt_coreBound k,w a l _ s⟩

/-- There are two ordinals below C in the relation R₂. -/
theorem core_pair : ∃ a b, a < b ∧ b < coreBound ∧ R2 a b := by
  let P : Str ℚ := ⟨{0, 1}, fun x y => x ≤ y, fun x y => x ≤ y⟩
  have hP : P.IsPattern := ⟨fun _ _ _ _ h => h,fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ => le_rfl,
    fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h _ _ => h,
    fun _ _ _ _ _ _ h _ _ _ => h⟩
  obtain ⟨h,e,c,_⟩ := exists_minimal_copy_in_core P hP
  have m0 : (0 : ℚ) ∈ P.U := by simp [P]
  have m1 : (1 : ℚ) ∈ P.U := by simp [P]
  exact ⟨h 0,h 1,e.2.1 0 m0 1 m1 (by norm_num),c 1 m1,
    (e.2.2 0 m0 1 m1).2.mp (show (0 : ℚ) ≤ 1 by norm_num)⟩

/-- A successor is not ≤₁ a greater ordinal. -/
theorem succ_free {c v : Ordinal.{0}} (h : c + 1 < v) : ¬ R1 (c+1) v := by
  intro r
  have s : c < c + 1 := Order.lt_add_one_iff.mpr le_rfl
  obtain ⟨f,k⟩ := R1_copy' r {c,c+1} (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact s.trans h
    · rw [Finset.mem_singleton.mp m]; exact h)
  have a : c ∈ ({c,c+1} : Finset Ordinal.{0}) := by simp
  have b : c + 1 ∈ ({c,c+1} : Finset Ordinal.{0}) := by simp
  have l := k.2.2.1 c a (c+1) b s
  rw [k.2.1 c a s] at l
  exact absurd (k.1 (c+1) b) (not_lt.mpr (Order.add_one_le_of_lt l))

theorem zero_free {v : Ordinal.{0}} (h : 0 < v) : ¬ R1 0 v := by
  intro r
  obtain ⟨f,k⟩ := R1_copy' r {0} (by intro z m; rw [Finset.mem_singleton.mp m]; exact h)
  exact not_lt_zero (k.1 0 (Finset.mem_singleton_self _))

/-- No smaller ordinal is ≤₂ a successor. -/
theorem not_two_succ {a c : Ordinal.{0}} (h : a ≤ c) : ¬ R2 a (c+1) := by
  intro r
  have s : c < c + 1 := Order.lt_add_one_iff.mpr le_rfl
  have lim : ∀ d < a, d + 1 < a := by
    intro d l
    rcases (Order.add_one_le_of_lt l).lt_or_eq with k|k
    · exact k
    · rw [← k] at r h
      exact (succ_free (h.trans_lt s) (R2_R1 r)).elim
  have cof : CofinalCopies R1 R2 ∅ (n := 1) (fun _ _ => False) (fun _ _ => False) a := by
    intro d l
    refine ⟨{d+1},?_,by simp,fun _ _ => ⟨False.elim,False.elim⟩⟩
    intro y m
    rw [Finset.mem_singleton.mp m]
    exact ⟨Order.lt_add_one_iff.mpr le_rfl,lim d l⟩
  obtain ⟨Y,k,n,-⟩ := R2_cofinal r ∅ (by simp) _ _ cof c s
  rw [Finset.empty_union] at n
  obtain ⟨y,m⟩ := Finset.card_pos.mp (by rw [n]; exact Nat.one_pos)
  exact absurd (k y m).2 (not_lt.mpr (Order.add_one_le_of_lt (k y m).1))

/-- There is an ordinal a with a ≤₁ a+ω < C. -/
theorem core_long : ∃ a, a + ω < coreBound ∧ R1 a (a + ω) := by
  obtain ⟨a,b,l,k,r⟩ := core_pair
  have n : ∀ n : ℕ, a + n < b := by
    intro n
    induction n with
    | zero => simpa using l
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      rcases (Order.add_one_le_of_lt ih).lt_or_eq with e|e
      · exact e
      · rw [← e] at r
        exact (not_two_succ (le_self_add : a ≤ a + n) r).elim
  have m : a + ω ≤ b := by
    refine le_of_forall_lt fun c h => ?_
    rcases lt_or_ge c a with q|q
    · exact q.trans l
    · obtain ⟨d,rfl⟩ := le_iff_exists_add.mp q
      obtain ⟨n',rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left a).mp h)
      exact n n'
  exact ⟨a,m.trans_lt k,R1_between (R2_R1 r) le_self_add m⟩

/-! ### No critical points -/

/-- **Maps of the core with a critical point destroy R₁.** If for every c below C some map of ordinals that preserves
R₁ below C fixes a and sends b to c or higher, then a ≤₁ b fails. -/
theorem no_critical_point {a b : Ordinal.{0}} (ha : a < coreBound) (hb : b < coreBound)
    (h : ∀ c < coreBound, ∃ g : Ordinal.{0} → Ordinal.{0},
      (∀ x < coreBound, ∀ y < coreBound, R1 x y → R1 (g x) (g y)) ∧ g a = a ∧ c ≤ g b) : ¬ R1 a b := by
  intro r
  obtain ⟨c,l,k,n⟩ := core_wall ha
  obtain ⟨g,p,f,m⟩ := h c k
  have q := p a ha b hb r
  rw [f] at q
  exact n (R1_between q l.le m)

/-! ### Families over the core -/

/-- The names of the family have the ordinals below C as values; equality and order are those of the values. -/
structure OverCore (F : Family.{u}) (val : F.Name → Ordinal.{0}) : Prop where
  same : ∀ x y, F.same x y ↔ val x = val y
  below : ∀ x y, F.below x y ↔ val x < val y
  lt : ∀ x, val x < coreBound
  onto : ∀ a < coreBound, ∃ x, val x = a

/-- The arrows preserve R₁. -/
structure Keeps (F : Family.{u}) (val : F.Name → Ordinal.{0}) : Prop where
  act : ∀ c x y, R1 (val x) (val y) → R1 (val (F.act c x)) (val (F.act c y))
  skip : ∀ i x y, R1 (val x) (val y) → R1 (val (F.skip i x)) (val (F.skip i y))

variable {H : Leveled} {F : Family.{u}} {val : F.Name → Ordinal.{0}}

theorem Keeps.skips (K : Keeps F val) (w : List ℕ) {x y : F.Name} (h : R1 (val x) (val y)) :
    R1 (val (F.skips w x)) (val (F.skips w y)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact K.skip i _ _ ih

/-- An omission lowers no ordinal. -/
theorem OverCore.le_skip (V : OverCore F val) (T : Frame H F) (i : ℕ) (x : F.Name) : val x ≤ val (F.skip i x) := by
  suffices h : ∀ a : Ordinal.{0}, ∀ x, val x = a → val x ≤ val (F.skip i x) from h _ x rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x e
    by_contra l
    rw [not_le] at l
    exact absurd ((V.below _ _).mp ((T.skip_below i _ _).mpr ((V.below _ _).mpr l)))
      (not_lt.mpr (ih _ (e ▸ l) _ rfl))

theorem OverCore.le_skips (V : OverCore F val) (T : Frame H F) (w : List ℕ) (x : F.Name) :
    val x ≤ val (F.skips w x) := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact ih.trans (V.le_skip T i _)

/-- If two marks are in the relation R₁, the lower one is in this relation to all later marks. -/
theorem related_marks (V : OverCore F val) (T : Frame H F) (K : Keeps F val) {m n : ℕ} (l : m < n)
    (h : R1 (val (F.mark m)) (val (F.mark n))) (k : ℕ) (hk : m ≤ k) : R1 (val (F.mark m)) (val (F.mark k)) := by
  let c := numeral n
  have fix : point H c m = m := (point_fixed c m).mpr (by rw [index_numeral]; exact l)
  have up (j : ℕ) (hj : n ≤ j) : j < point H c j := by
    refine lt_of_le_of_ne ((point_mono c).id_le j) fun e => ?_
    have := (point_fixed (H := H) c j).mp e.symm
    rw [index_numeral] at this
    omega
  have step : ∀ t : ℕ, ∃ j, n + t ≤ j ∧ R1 (val (F.mark m)) (val (F.mark j)) := by
    intro t
    induction t with
    | zero => exact ⟨n,le_rfl,h⟩
    | succ t ih =>
      obtain ⟨j,a,r⟩ := ih
      refine ⟨point H c j,by have := up j (by omega); omega,?_⟩
      have q := K.act c _ _ r
      rwa [(V.same _ _).mp (T.mark_act c m),(V.same _ _).mp (T.mark_act c j),fix] at q
  obtain ⟨j,a,r⟩ := step k
  have mono : ∀ {a b : ℕ}, a ≤ b → val (F.mark a) ≤ val (F.mark b) := by
    intro a b l
    rcases l.lt_or_eq with l|rfl
    · exact ((V.below _ _).mp ((T.mark_below _ _).mpr l)).le
    · exact le_rfl
  exact R1_between r (mono hk) (mono (by omega))

/-- **No family over the core whose arrows preserve R₁ has the laws**, whatever the arrows, marks, supports and
fresh products are. -/
theorem core_no_laws (V : OverCore F val) (K : Keeps F val) : ¬ Laws H F := by
  intro T
  have S := ((laws_iff_frame F).mp T).1
  obtain ⟨a,b,l,lb,r⟩ := core_pair
  obtain ⟨x,rfl⟩ := V.onto a (l.trans lb)
  obtain ⟨y,rfl⟩ := V.onto b lb
  obtain ⟨w,m,n,p,q⟩ := T.pair x y
  have h := K.skips w (R2_R1 r)
  rw [(V.same _ _).mp p,(V.same _ _).mp q] at h
  have mn : m < n := by
    rw [← T.mark_below]
    exact T.below_same p q ((T.skips_below w _ _).mpr ((V.below _ _).mpr l))
  obtain ⟨c,l',k,no⟩ := core_wall (V.lt (F.mark m))
  obtain ⟨z,rfl⟩ := V.onto c k
  obtain ⟨v,j,e⟩ := T.reached z
  have zj : val z ≤ val (F.mark j) := by
    rw [← (V.same _ _).mp e]
    exact V.le_skips S v z
  have mj : m ≤ j := by
    by_contra t
    exact absurd (l'.trans_le zj) (not_lt.mpr ((V.below _ _).mp ((T.mark_below j m).mpr (not_le.mp t))).le)
  exact no (R1_between (related_marks V S K mn h j mj) l'.le zj)

/-- The law that fails is "every name becomes a mark". -/
theorem core_some_unreached (V : OverCore F val) (K : Keeps F val) (T : Frame H F) : ∃ x, ¬ F.Reached x := by
  by_contra h
  push Not at h
  exact core_no_laws V K ((laws_iff_frame F).mpr ⟨T,h⟩)

/-- Without the condition on R₁: a family over the core with the laws would have a name that is no mark. No such family
is known. -/
theorem core_marks_stay (V : OverCore F val) (T : Laws H F) : ∃ x, ∀ n, ¬ F.same x (F.mark n) := by
  by_contra h
  push Not at h
  obtain ⟨a,la,-⟩ := core_long
  have lt : ω < coreBound := lt_of_le_of_lt le_add_self la
  obtain ⟨x,hx⟩ := V.onto ω lt
  obtain ⟨n,e⟩ := h x
  have g : ∀ k : ℕ, ∃ m < n, val (F.mark m) = k := by
    intro k
    obtain ⟨y,hy⟩ := V.onto k ((natCast_lt_omega0 k).trans lt)
    obtain ⟨m,d⟩ := h y
    refine ⟨m,?_,by rw [← hy]; exact ((V.same _ _).mp d).symm⟩
    rw [← T.mark_below,V.below,← (V.same _ _).mp e,← (V.same _ _).mp d,hx,hy]
    exact natCast_lt_omega0 k
  choose f hf hv using g
  have inj : Function.Injective fun k => (⟨f k,hf k⟩ : Fin n) := by
    intro i j d
    have d' : f i = f j := congrArg Fin.val d
    have := (hv i).symm.trans ((congrArg (fun t => val (F.mark t)) d').trans (hv j))
    exact_mod_cast this
  exact not_injective_infinite_finite _ inj

/-! ### An action of the words on names of patterns -/

/-- β, β+1, β+2, … are in no relation to greater ordinals, and look alike from below. -/
structure Free (β : Ordinal.{0}) : Prop where
  up : ∀ (n : ℕ) v, β + n < v → ¬ R1 (β+n) v
  one : ∀ u < β, ∀ n : ℕ, R1 u β → R1 u (β+n)
  two : ∀ u < β, ∀ n : ℕ, ¬ R2 u (β+n)

theorem succ_up {β : Ordinal.{0}} (h : ∀ v, β < v → ¬ R1 β v) (n : ℕ) (v : Ordinal.{0}) (l : β + n < v) :
    ¬ R1 (β+n) v := by
  cases n with
  | zero => simpa using h v (by simpa using l)
  | succ n =>
    rw [Nat.cast_succ,← add_assoc] at l ⊢
    exact succ_free l

theorem free_zero : Free 0 :=
  ⟨succ_up fun _ => zero_free,fun _ h => (not_lt_zero h).elim,fun _ h => (not_lt_zero h).elim⟩

theorem free_succ {a : Ordinal.{0}} (r : R1 a (a+ω)) : Free (a+1) := by
  have e (n : ℕ) : a + 1 + n = a + (n+1 : ℕ) := by
    rw [add_assoc]
    congr 1
    exact_mod_cast Nat.add_comm 1 n
  refine ⟨succ_up fun _ => succ_free,fun u h n k => ?_,fun u h n k => ?_⟩
  · have l : u ≤ a := Order.lt_add_one_iff.mp h
    have p := R1_between k l (Order.lt_add_one_iff.mpr le_rfl : a < a+1).le
    refine R1_trans p (R1_between r (by rw [e]; exact le_self_add) ?_)
    rw [e]
    exact ((add_lt_add_iff_left a).mpr (natCast_lt_omega0 _)).le
  · rw [e,Nat.cast_succ,← add_assoc] at k
    exact not_two_succ ((Order.lt_add_one_iff.mp h).trans le_self_add) k

section
variable (β : Ordinal.{0}) (f : ℕ → ℕ)

open Classical in
/-- Move β+n to β+f(n) and fix all other ordinals. -/
noncomputable def shift (a : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ n : ℕ, a = β + n then β + f h.choose else a

variable {β f}

theorem add_nat_inj {m n : ℕ} (h : β + m = β + n) : m = n := by
  exact_mod_cast (add_right_injective β) h

theorem shift_at (n : ℕ) : shift β f (β+n) = β + f n := by
  have h : ∃ m : ℕ, β + n = β + m := ⟨n,rfl⟩
  rw [shift,dif_pos h,← add_nat_inj h.choose_spec]

theorem shift_off {a : Ordinal.{0}} (h : ∀ n : ℕ, a ≠ β + n) : shift β f a = a :=
  dif_neg fun ⟨n,e⟩ => h n e

/-- Three kinds of ordinals. -/
theorem kinds (β a : Ordinal.{0}) : (∃ n : ℕ, a = β + n) ∨ ((∀ n : ℕ, a ≠ β + n) ∧ a < β) ∨
    ((∀ n : ℕ, a ≠ β + n) ∧ ∀ n : ℕ, β + n < a) := by
  rcases lt_or_ge a β with l|l
  · exact Or.inr (Or.inl ⟨fun n e => absurd l (not_lt.mpr (e ▸ le_self_add)),l⟩)
  obtain ⟨d,rfl⟩ := le_iff_exists_add.mp l
  rcases lt_or_ge d ω with k|k
  · obtain ⟨n,rfl⟩ := lt_omega0.mp k
    exact Or.inl ⟨n,rfl⟩
  · have t (n : ℕ) : β + n < β + d := (add_lt_add_iff_left β).mpr ((natCast_lt_omega0 n).trans_le k)
    exact Or.inr (Or.inr ⟨fun n e => (t n).ne' e,t⟩)

theorem shift_mono (m : StrictMono f) : StrictMono (shift β f) := by
  intro a b l
  rcases kinds β a with ⟨i,rfl⟩|⟨na,la⟩|⟨na,la⟩ <;> rcases kinds β b with ⟨j,rfl⟩|⟨nb,lb⟩|⟨nb,lb⟩
  · rw [shift_at,shift_at]
    have : i < j := by exact_mod_cast (add_lt_add_iff_left β).mp l
    exact (add_lt_add_iff_left β).mpr (by exact_mod_cast m this)
  · exact absurd (l.trans lb) (not_lt.mpr le_self_add)
  · rw [shift_at,shift_off nb]; exact lb _
  · rw [shift_off na,shift_at]; exact la.trans_le le_self_add
  · rwa [shift_off na,shift_off nb]
  · rwa [shift_off na,shift_off nb]
  · exact absurd l (la j).not_gt
  · exact absurd ((la 0).trans l) (not_lt.mpr (lb.le.trans le_self_add))
  · rwa [shift_off na,shift_off nb]

/-- The move preserves and reflects both relations. -/
theorem shift_rel (B : Free β) (m : StrictMono f) (a b : Ordinal.{0}) :
    (R1 (shift β f a) (shift β f b) ↔ R1 a b) ∧ (R2 (shift β f a) (shift β f b) ↔ R2 a b) := by
  have s := shift_mono (β := β) m
  rcases eq_or_ne a b with rfl|ne
  · exact ⟨iff_of_true (R1_refl _) (R1_refl _),iff_of_true (R2_refl _) (R2_refl _)⟩
  rcases lt_or_gt_of_ne ne with l|l
  swap
  · exact ⟨iff_of_false (fun h => absurd (R1_le h) (not_le.mpr (s l))) (fun h => absurd (R1_le h) (not_le.mpr l)),
      iff_of_false (fun h => absurd (R2_le h) (not_le.mpr (s l))) (fun h => absurd (R2_le h) (not_le.mpr l))⟩
  have sl := s l
  rcases kinds β a with ⟨i,rfl⟩|⟨na,la⟩|⟨na,la⟩
  · rw [shift_at] at sl ⊢
    exact ⟨iff_of_false (B.up _ _ sl) (B.up _ _ l),
      iff_of_false (fun h => B.up _ _ sl (R2_R1 h)) (fun h => B.up _ _ l (R2_R1 h))⟩
  · rw [shift_off na]
    rcases kinds β b with ⟨j,rfl⟩|⟨nb,-⟩|⟨nb,-⟩
    · rw [shift_at]
      have one (n : ℕ) : R1 a (β+n) ↔ R1 a β := ⟨fun h => R1_between h la.le le_self_add,B.one a la n⟩
      exact ⟨(one _).trans (one _).symm,iff_of_false (B.two a la _) (B.two a la _)⟩
    · rw [shift_off nb]; exact ⟨Iff.rfl,Iff.rfl⟩
    · rw [shift_off nb]; exact ⟨Iff.rfl,Iff.rfl⟩
  · have nb : ∀ n : ℕ, b ≠ β + n := fun n e => absurd (l.trans_le e.le) (la n).not_gt
    rw [shift_off na,shift_off nb]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem add_nat_lt {a : Ordinal.{0}} (h : a < coreBound) (n : ℕ) : a + n < coreBound := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact add_one_lt_coreBound ih

theorem shift_lt (h : β < coreBound) {a : Ordinal.{0}} (l : a < coreBound) : shift β f a < coreBound := by
  rcases kinds β a with ⟨n,rfl⟩|⟨n,-⟩|⟨n,-⟩
  · rw [shift_at]; exact add_nat_lt h _
  · rwa [shift_off n]
  · rwa [shift_off n]

end

/-- A pattern with a marked point for each ordinal below C. -/
theorem named {a : Ordinal.{0}} (h : a < coreBound) : ∃ p : PointedPattern, p.iota = a :=
  (corePoint_iff_pointed a).mp ((corePoint_iff_lt_coreBound a).mpr h)

section
variable (H) {β : Ordinal.{0}} (h : β < coreBound)

/-- The words act on the names of β, β+1, … as on the critical points; all other names stay. -/
noncomputable def moved : Family.{0} where
  Name := PointedPattern
  same p q := p.iota = q.iota
  below p q := p.iota < q.iota
  act c p := (named (shift_lt (f := point H c) h p.lt_coreBound)).choose
  skip i p := (named (shift_lt (f := slot H i) h p.lt_coreBound)).choose
  mark n := (named (add_nat_lt h n)).choose
  supp p := {i | shift β (slot H i) p.iota ≠ shift β (slot H (i+1)) p.iota}
  fresh p q r := (¬ q.iota < p.iota ∧ r.iota = p.iota) ∨ (q.iota < p.iota ∧ r.iota = q.iota)

theorem moved_act (c : Code) (p : PointedPattern) : ((moved H h).act c p).iota = shift β (point H c) p.iota :=
  (named (shift_lt (f := point H c) h p.lt_coreBound)).choose_spec

theorem moved_skip (i : ℕ) (p : PointedPattern) : ((moved H h).skip i p).iota = shift β (slot H i) p.iota :=
  (named (shift_lt (f := slot H i) h p.lt_coreBound)).choose_spec

theorem moved_mark (n : ℕ) : ((moved H h).mark n).iota = β + n := (named (add_nat_lt h n)).choose_spec

theorem moved_over : OverCore (moved H h) PointedPattern.iota :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun p => p.lt_coreBound,fun _ l => named l⟩

theorem slot_mono (i : ℕ) : StrictMono (slot H i) := fun a b l => ((points_laws H).skip_below i a b).mpr l

/-- All laws hold except "every name becomes a mark". -/
theorem moved_frame : Frame H (moved H h) where
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  act_same c x y e := by
    change ((moved H h).act c x).iota = ((moved H h).act c y).iota
    rw [moved_act,moved_act,show x.iota = y.iota from e]
  skip_same i x y e := by
    change ((moved H h).skip i x).iota = ((moved H h).skip i y).iota
    rw [moved_skip,moved_skip,show x.iota = y.iota from e]
  below_same {x y x' y'} e k l := by
    change x'.iota < y'.iota
    rw [← show x.iota = x'.iota from e,← show y.iota = y'.iota from k]
    exact l
  apart {x y} e l := (ne_of_lt (show x.iota < y.iota from l)) e
  linear x y := lt_trichotomy (PointedPattern.iota x) (PointedPattern.iota y)
  below_trans {x y z} l k := lt_trans (show x.iota < y.iota from l) k
  mark_below m n := by
    change ((moved H h).mark m).iota < ((moved H h).mark n).iota ↔ _
    rw [moved_mark,moved_mark,add_lt_add_iff_left,Nat.cast_lt]
  mark_act c n := by
    change ((moved H h).act c _).iota = _
    rw [moved_act,moved_mark,moved_mark,shift_at]
  mark_skip i n := by
    change ((moved H h).skip i _).iota = _
    rw [moved_skip,moved_mark,moved_mark,shift_at]
  act_below c x y := by
    change ((moved H h).act c x).iota < ((moved H h).act c y).iota ↔ _
    rw [moved_act,moved_act]
    exact (shift_mono (point_mono c)).lt_iff_lt
  skip_below i x y := by
    change ((moved H h).skip i x).iota < ((moved H h).skip i y).iota ↔ _
    rw [moved_skip,moved_skip]
    exact (shift_mono (slot_mono H i)).lt_iff_lt
  faces {i j} l x := by
    change ((moved H h).skip (j+1) ((moved H h).skip i x)).iota = ((moved H h).skip i ((moved H h).skip j x)).iota
    rw [moved_skip,moved_skip,moved_skip,moved_skip]
    rcases kinds β (PointedPattern.iota x) with ⟨n,e⟩|⟨n,-⟩|⟨n,-⟩
    · rw [e,shift_at,shift_at,shift_at,shift_at,
        show slot H (j+1) (slot H i n) = slot H i (slot H j n) from (points_laws H).faces l n]
    · simp only [shift_off n]
    · simp only [shift_off n]
  reuse i c x := by
    change ((moved H h).skip i ((moved H h).act c x)).iota = ((moved H h).act _ ((moved H h).skip i x)).iota
    rw [moved_skip,moved_act,moved_act,moved_skip]
    rcases kinds β (PointedPattern.iota x) with ⟨n,e⟩|⟨n,-⟩|⟨n,-⟩
    · rw [e,shift_at,shift_at,shift_at,shift_at,
        show slot H i (point H c n) = point H (.app (orbitWord i) c) (slot H i n) from (points_laws H).reuse i c n]
    · simp only [shift_off n]
    · simp only [shift_off n]
  supp_iff x i := by
    change _ ↔ ¬ ((moved H h).skip i x).iota = ((moved H h).skip (i+1) x).iota
    rw [moved_skip,moved_skip]
    rfl
  fresh_iff _ _ _ := Iff.rfl

/-- Every name becomes a mark (and is one) or is fixed by all arrows. -/
theorem moved_split : (moved H h).Split := by
  have off {x : PointedPattern} (n : ∀ n : ℕ, x.iota ≠ β + n) : (moved H h).Fixed x :=
    ⟨fun c => (moved_act H h c x).trans (shift_off n),fun i => (moved_skip H h i x).trans (shift_off n)⟩
  intro x
  rcases kinds β (PointedPattern.iota x) with ⟨n,e⟩|⟨n,-⟩|⟨n,-⟩
  · exact Or.inl ⟨[],n,e.trans (moved_mark H h n).symm⟩
  · exact Or.inr (off n)
  · exact Or.inr (off n)

/-- **The arrows are embeddings of the core with both relations.** -/
theorem moved_keeps (B : Free β) :
    (∀ c x y, (R1 ((moved H h).act c x).iota ((moved H h).act c y).iota ↔ R1 x.iota y.iota) ∧
      (R2 ((moved H h).act c x).iota ((moved H h).act c y).iota ↔ R2 x.iota y.iota)) ∧
    ∀ i x y, (R1 ((moved H h).skip i x).iota ((moved H h).skip i y).iota ↔ R1 x.iota y.iota) ∧
      (R2 ((moved H h).skip i x).iota ((moved H h).skip i y).iota ↔ R2 x.iota y.iota) := by
  constructor
  · intro c x y
    rw [moved_act,moved_act]
    exact shift_rel B (point_mono c) _ _
  · intro i x y
    rw [moved_skip,moved_skip]
    exact shift_rel B (slot_mono H i) _ _

end

/-- **An action of the words on names of patterns**: all laws except "every name becomes a mark", and a fixed point is
in the relation R₁ to all points that move. That the arrows preserve and reflect R₁ and R₂ is `moved_keeps`, for the
`Free β` given here. -/
theorem moved_related (H : Leveled) : ∃ (β a : Ordinal.{0}) (h : β < coreBound), a < β ∧ Free β ∧
    Frame H (moved H h) ∧ (moved H h).Split ∧ ∀ n, R1 a ((moved H h).mark n).iota := by
  obtain ⟨a,l,r⟩ := core_long
  have h : a + 1 < coreBound := add_one_lt_coreBound (le_self_add.trans_lt l)
  have s : a < a + 1 := Order.lt_add_one_iff.mpr le_rfl
  refine ⟨a+1,a,h,s,free_succ r,moved_frame H h,moved_split H h,fun n => ?_⟩
  rw [moved_mark]
  exact (free_succ r).one a s n (R1_between r s.le ((add_le_add_iff_left a).mpr one_lt_omega0.le))

end LogicUnity.CrossRepo.MainTrack
