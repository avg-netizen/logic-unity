import LogicUnity.CrossRepo.AlgebraGappedShift

/-!
# Application on increasing maps of the slots

The critical slot c belongs to the right operand. We require the output
to dominate the right operand from f(c) onward and to hit f(g(c)) there.
The least candidate is computed from those requirements. We use it as
an application only on pairs where the full intertwining equation holds.
-/

namespace LogicUnity.CrossRepo.RealizeSlotApplication

abbrev Slot := ℕ → ℕ

def Critical (f : Slot) (c : ℕ) : Prop :=
  StrictMono f ∧ (∀ n < c, f n = n) ∧ c < f c

def app (f g : Slot) (c n : ℕ) : ℕ :=
  if n < f c then n else max (g n) (n + (f (g c) - f c))

def Intertwines (f g : Slot) (c : ℕ) : Prop :=
  ∀ n, app f g c (f n) = f (g n)

variable {f g j : Slot} {a b c : ℕ}

theorem app_critical (hf : StrictMono f) (hg : Critical g c) :
    Critical (app f g c) (f c) := by
  have gt := hf hg.2.2
  refine ⟨?_, fun i l => if_pos l, ?_⟩
  · intro x y h
    have s := hg.1 h
    simp only [app]
    split_ifs <;> omega
  · simp only [app,lt_self_iff_false,if_false]
    omega

theorem app_least (h : StrictMono j) (first : f (g c) ≤ j (f c))
    (tail : ∀ n, f c ≤ n → g n ≤ j n) : ∀ n, app f g c n ≤ j n := by
  intro n
  unfold app
  split
  · exact h.id_le _
  next l =>
    have le := le_of_not_gt l
    have d : j (f c) + (n - f c) ≤ j n := by
      have aux : ∀ k, j (f c) + k ≤ j (f c + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (h (Nat.lt_succ_self _)))
      simpa [Nat.add_sub_of_le le] using aux (n - f c)
    have : f c ≤ j (f c) := h.id_le (f c)
    exact max_le (tail _ le) (by omega)

/-- The first n outputs use only the first n values of g and two
entries of f, independently of any continuation. -/
theorem app_prefix {u v : Slot} {n : ℕ} (e : f c = u c) (d : f (g c) = u (v c))
    (s : ∀ i < n, g i = v i) : ∀ i < n, app f g c i = app u v c i := by
  intro i hi
  simp only [app,e,d,s i hi]

def cut (j : Slot) (a n : ℕ) : ℕ := if n < a then n else j n

theorem cut_critical (hj : StrictMono j) (ha : a < j a) : Critical (cut j a) a := by
  refine ⟨?_,fun i h => if_pos h,by simpa [cut] using ha⟩
  intro x y h
  have iy : y ≤ j y := hj.id_le y
  have := hj h
  simp only [cut]
  split_ifs <;> omega

private theorem disp (hj : StrictMono j) (l : a ≤ b) : b + (j a - a) ≤ j b := by
  induction b, l using Nat.le_induction with
  | base => have : a ≤ j a := hj.id_le a; omega
  | succ b _ ih => have : j b < j (b+1) := hj (Nat.lt_succ_self b); omega

/-- An infinite partial algebra. All ordered pairs of cuts of the same
map are admissible. The image cut is computed from the inputs. -/
theorem cut_app (hj : StrictMono j) (l : a ≤ b) :
    app (cut j a) (cut j b) b = cut j (j b) := by
  have s : b ≤ j b := hj.id_le b
  funext n
  simp only [app,cut,if_neg (not_lt_of_ge l),if_neg (lt_irrefl b),
    if_neg (not_lt_of_ge (l.trans s))]
  by_cases h : n < j b
  · simp [h]
  have u := le_of_not_gt h
  simp [h,not_lt_of_ge (s.trans u),max_eq_left (disp hj u)]

theorem cut_intertwines (hj : StrictMono j) (l : a ≤ b) :
    Intertwines (cut j a) (cut j b) b := by
  intro n
  rw [cut_app hj l]
  by_cases h : n < b
  · simp only [cut,if_pos h]
    split
    · exact if_pos (show n < j b from h.trans_le (hj.id_le b))
    · exact if_pos (hj h)
  · have s := (le_of_not_gt h)
    simp [cut,h,not_lt_of_ge (l.trans s),not_lt_of_ge (hj.monotone s),
      not_lt_of_ge ((l.trans s).trans (hj.id_le n))]

theorem cut_ld (hj : StrictMono j) (ab : a ≤ b) (bc : b ≤ c) :
    app (cut j a) (app (cut j b) (cut j c) c) (j c) =
    app (app (cut j a) (cut j b) b) (app (cut j a) (cut j c) c) (j c) := by
  rw [cut_app hj bc, cut_app hj ab, cut_app hj (ab.trans bc),
    cut_app hj ((ab.trans bc).trans (hj.id_le c)), cut_app hj (hj.monotone bc)]

/-- Infinite family of generators. The four-slot prefix is fixed, the
rest can be any strictly increasing continuation with j(4) ≥ 7. -/
structure Profile (j : Slot) : Prop where
  mono : StrictMono j
  pre : ∀ n < 4, j n = if n < 2 then n + 1 else n + 2
  room : 7 ≤ j 4

def K (j : Slot) := app j j 0
def R (j : Slot) := app (K j) j 0
def P (j : Slot) := app j (K j) 1
def Q (j : Slot) := app j (R j) 0

theorem Profile.zero (h : Profile j) : j 0 = 1 := h.pre 0 (by decide)
theorem Profile.one (h : Profile j) : j 1 = 2 := h.pre 1 (by decide)
theorem Profile.two (h : Profile j) : j 2 = 4 := h.pre 2 (by decide)
theorem Profile.high (h : Profile j) (n : ℕ) (hn : 4 ≤ n) : n + 3 ≤ j n := by
  have := disp h.mono hn
  have := h.room
  omega

theorem Profile.k (h : Profile j) : K j = cut j 1 := by
  simpa [K,show cut j 0 = j from by funext n; simp [cut],h.zero] using
    (cut_app (a := 0) (b := 0) h.mono le_rfl)

theorem Profile.p (h : Profile j) : P j = cut j 2 := by
  unfold P
  rw [h.k]
  simpa [show cut j 0 = j from by funext n; simp [cut],h.one] using
    (cut_app (a := 0) (b := 1) h.mono (by decide))

theorem Profile.r (h : Profile j) (n : ℕ) :
    R j n = if n < 2 then n + 2 else j n := by
  simp only [R,app,h.k,h.zero,cut]
  simp only [Nat.zero_lt_one,if_true,lt_self_iff_false,if_false,h.one,Nat.sub_zero,
    Nat.not_lt_zero]
  by_cases hn : n < 4
  · rw [h.pre n hn]; split_ifs <;> omega
  · have := h.high n (by omega); split_ifs <;> omega

theorem Profile.q (h : Profile j) (n : ℕ) :
    Q j n = if n < 1 then n else max (j n) (n + 3) := by
  simp only [Q,app,h.r,h.zero]
  by_cases hn : n < 2
  · interval_cases n <;> simp [h.one,h.two]
  · simp [hn,h.two]

theorem Profile.k_critical (h : Profile j) : Critical (K j) 1 := by
  rw [h.k]; exact cut_critical h.mono (by rw [h.one]; decide)

theorem Profile.r_critical (h : Profile j) : Critical (R j) 0 := by
  have e := app_critical h.k_critical.1 (show Critical j 0 from
    ⟨h.mono, by simp, by rw [h.zero]; decide⟩)
  rw [show K j 0 = 0 by rw [h.k]; rfl] at e
  exact e

theorem Profile.ld (h : Profile j) :
    P j = app (K j) (K j) 1 ∧ Q j = app (P j) (K j) 1 := by
  constructor
  · rw [h.p,h.k,cut_app h.mono le_rfl,h.one]
  · funext n
    rw [h.q,h.p,h.k]
    simp only [app,cut]
    simp only [show 1 < 2 by decide, if_true, lt_self_iff_false,if_false,h.one]
    rw [h.two]
    by_cases hn : n < 2
    · interval_cases n <;> simp [h.one]
    · simp [show n ≠ 0 by omega]

theorem Profile.intertwines (h : Profile j) :
    Intertwines j j 0 ∧ Intertwines (K j) j 0 ∧
    Intertwines j (K j) 1 ∧ Intertwines (K j) (K j) 1 ∧
    Intertwines j (R j) 0 ∧ Intertwines (P j) (K j) 1 := by
  have jc : cut j 0 = j := by funext n; simp [cut]
  refine ⟨by simpa only [jc] using cut_intertwines (a:=0) (b:=0) h.mono le_rfl, ?_,
    by rw [h.k]; simpa only [jc] using cut_intertwines (a:=0) (b:=1) h.mono (by decide),
    by rw [h.k]; exact cut_intertwines h.mono le_rfl, ?_, ?_⟩
  · intro n
    change R j (K j n) = _
    rw [h.r,h.k]
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · simp [cut,h.zero,h.one]
    · have ge : 2 ≤ j n := h.one ▸ h.mono.monotone (show 1 ≤ n from pos)
      simp [cut, pos.ne',not_lt_of_ge ge,show j n ≠ 0 by omega]
  · intro n
    change Q j (j n) = _
    rw [h.q,h.r]
    by_cases l : n < 2
    · interval_cases n <;> simp [h.zero,h.one,h.two,h.pre 3 (by decide)]
    · have ge := h.mono.monotone (le_of_not_gt l)
      rw [h.two] at ge
      have := h.high _ ge
      simp [l,show ¬ j n < 1 by omega,max_eq_left this]
  · intro n
    rw [← h.ld.2,h.q,h.p,h.k]
    by_cases l : n < 2
    · interval_cases n <;> simp [cut,h.one,h.two]
    · have ge := h.mono.monotone (le_of_not_gt l)
      rw [h.two] at ge
      have := h.high _ ge
      simp [cut,l,show n ≠ 0 by omega,show j n ≠ 0 by omega,show ¬ j n < 2 by omega,
        max_eq_left this]

/-- The basic rule is partial. Even this family cannot use it for R applied to j. -/
theorem Profile.boundary (h : Profile j) : ¬ Intertwines (R j) j 0 := by
  intro bad
  have e := bad 0
  simp [app,h.r,h.zero,h.two] at e

def generator (n : ℕ) : ℕ :=
  if n < 2 then n + 1 else if n < 4 then n + 2 else n + 3

theorem generator_profile : Profile generator := by
  constructor
  · intro n m lt; simp only [generator]; split_ifs <;> omega
  · intro n l; simp [generator,l]
  · decide


/-- Duplicate each slot, retaining the order inside each pair. This
leaves space for a nonempty completion request between two old pins. -/
def twice (f : Slot) (n : ℕ) := 2 * f (n / 2) + n % 2

theorem twice_mono (hf : StrictMono f) : StrictMono (twice f) := by
  intro n m l
  unfold twice
  rcases (show n / 2 ≤ m / 2 by omega).eq_or_lt with e|e
  · rw [e]; omega
  · have := hf e; omega

theorem twice_critical (hf : Critical f c) : Critical (twice f) (2*c) := by
  refine ⟨twice_mono hf.1, ?_, ?_⟩
  · intro n l
    rw [twice,hf.2.1 _ (by omega)]
    omega
  · rw [twice,show 2*c/2=c by omega]; have := hf.2.2; omega

theorem twice_app (f g : Slot) (c : ℕ) :
    app (twice f) (twice g) (2*c) = twice (app f g c) := by
  funext n
  have even (u : Slot) (x : ℕ) : twice u (2*x) = 2 * u x := by simp [twice]
  rw [app,even,even,even]
  simp only [twice,app]
  split_ifs <;> omega

theorem twice_intertwines (h : Intertwines f g c) :
    Intertwines (twice f) (twice g) (2*c) := by
  intro n
  rw [twice_app]
  have comp (u v : Slot) : twice u (twice v n) = 2 * u (v (n/2)) + n%2 := by
    unfold twice
    rw [show (2 * v (n/2) + n%2)/2 = v (n/2) by omega]
    omega
  rw [comp,comp,h]

end LogicUnity.CrossRepo.RealizeSlotApplication

#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.app_least
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.cut_intertwines
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.cut_ld
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.Profile.intertwines
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.Profile.ld
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.Profile.boundary
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.twice_app
#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.twice_intertwines

namespace LogicUnity.CrossRepo.RealizeSlotApplication

/-- Minimality under two iterated application equations. Only the first
two orbit steps are fixed. The required room at slots 2 and 4 follows. -/
theorem least_generator {j : Slot} (inc : StrictMono j) (z : j 0 = 1) (o : j 1 = 2)
    (kr : Intertwines (K j) j 0) (jr : Intertwines j (R j) 0) :
    ∀ n, generator n ≤ j n := by
  have ke : K j = cut j 1 := by
    simpa [K,show cut j 0 = j from by funext n; simp [cut],z] using
      (cut_app (a:=0) (b:=0) inc le_rfl)
  have r2 : R j 2 = j 2 := by
    have e := kr 1
    change R j (K j 1) = K j (j 1) at e
    simpa [ke,cut,o] using e
  have r (n : ℕ) : R j n = max (j n) (n + 2) := by simp [R,app,ke,cut,z,o]
  have low : 4 ≤ j 2 := by rw [r] at r2; omega
  have high : 7 ≤ j 4 := by
    rcases low.eq_or_lt with e|l
    · have E := jr 2
      rw [r2,← e] at E
      have r0 : R j 0 = 2 := by rw [r,z]; decide
      simp only [app,r0,z,← e] at E
      simp at E
      omega
    · have := disp inc (show 2 ≤ 4 by decide); omega
  intro n
  unfold generator
  split
  · have := disp inc (show 0 ≤ n by omega); omega
  · rename_i h
    have := disp inc (le_of_not_gt h)
    split
    · omega
    next l => have := disp inc (le_of_not_gt l); omega

end LogicUnity.CrossRepo.RealizeSlotApplication

#print axioms LogicUnity.CrossRepo.RealizeSlotApplication.least_generator
