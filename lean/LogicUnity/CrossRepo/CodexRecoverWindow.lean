import LogicUnity.CrossRepo.RoadRecoverApply
import LogicUnity.CrossRepo.CodexLiveRecoverLocalAge
import LogicUnity.CrossRepo.GeminiRecoverThirdBandModFourThree
import LogicUnity.CrossRepo.GeminiRecoverUpperBandParity
import LogicUnity.CrossRepo.GeminiRecoverThirdBandModFourZero
import LogicUnity.CrossRepo.GeminiRecoverThirdBandModFourTwo
import LogicUnity.CrossRepo.GeminiRecoverScaledBand

/-!
# RECOVER (row 12). Simultaneous transfer in windows of critical bands

Range bounds for single signatures can sometimes be lifted to arbitrary finite
tuples. The same substitution must read every live label on the window.
The bounds themselves must be read by that substitution as well.
-/

namespace LogicUnity.CrossRepo.CodexRecoverWindow

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas
open RoadRecover (Pattern Shows Observes)
open CodexRecoverOrdinal (atPoint)
open CodexLiveRecoverLetters (letter point_letter)
open scoped Classical
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'
local notation "A" => universeAlgebra ho
local notation "A'" => universeAlgebra ho'
local notation "C" => universeComp ho
local notation "C'" => universeComp ho'
variable (z : Self ho) (z' : Self ho')
local notation "G" => gamma (universeAlgebra ho) z
local notation "G'" => gamma (universeAlgebra ho') z'
set_option quotPrecheck false in
local notation "F" => (actualCore z).act
set_option quotPrecheck false in
local notation "F'" => (actualCore z').act
variable {x s t : Set.Iio o} {y r u' : Set.Iio o'}
variable {d k : ℕ} {a b : Option Code} {W : Set Code} {ι : Type} {P : Pattern ι}
open GeminiRecoverTwoPoints (bandBase bandBase_band EqBandSig eqBandSig EqBandAtlas)
open CodexLiveRecoverRooted
set_option quotPrecheck false in
local notation "D" => data z
variable {i j : ℕ}
open CodexLiveRecoverColour
open CodexLiveRecoverBandMap
open GeminiRecoverTwoPoints (pureCode topCodeBare)
variable {f : ι → Set.Iio o} {g : ι → Set.Iio o'}


open AppDyadicCritical RealizeAbstractRestriction
open CodexLiveRecoverAlphabet
open GeminiRecoverUpperBandParity (iterApp num_sub_agree live_at_sub_two_subset
  branchA_of_even branchB_of_odd act_num_gamma_ge_of_value_eq_top)
open GeminiRecoverThirdBandModFourThree (firstHit_sub_three_odd
  value_sub_three_self_next_mod_four_three no_low_live_sub_three_mod_four_three)

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {m n h q r : ℕ}

def run (h q : ℕ) := iterApp (value (2^(h+1))) q

/-- The two original cuts m,n are simulated by stages k,d of a new generator.
Only labels that can land below the upper cut require a preimage. -/
structure Scale (m n h q k d : ℕ) : Prop where
  large : n ≤ h
  ord : m ≤ n
  ord' : k ≤ d
  pos : 0 < q
  bound : q ≤ 2^(h+1)
  left : run h q (2^k) = 2^m
  right : run h q (2^d) = 2^n
  read : ∀ a, 0 < a → a ≤ 2^n → value (2^n) a (2^m) < 2^n →
    ∃ j, 0 < j ∧ j ≤ 2^d ∧ run h q j = a

/-- Every word is tested, including all negative facts and loops. -/
def Copies (m n : ℕ) (f : ι → O) (g : ι → O') : Prop :=
  (∀ i, G' m ≤ g i ∧ g i < G' n) ∧ Shows C' z' Set.univ (picture z f) g

def Transfer (m n : ℕ) (ι : Type) : Prop :=
  ∀ f : ι → O, (∀ i, G m ≤ f i ∧ f i < G n) → ∃ g, Copies z z' m n f g

theorem gamma_eq (s : Scale m n h q k d) {p j : ℕ} (l : p ≤ n) (e : run h q (2^j) = 2^p) :
    gamma A (num A z q) j = G p := by
  have a := num_sub_agree z s.pos s.bound (2^j) (Nat.two_pow_pos _)
  unfold run at e
  rw [e] at a
  exact a.crit (.inr ((RealizeAbstractTables.strict A z).monotone (l.trans s.large)))

theorem visible (s : Scale m n h q k d) {a j : ℕ} (l : 0 < j) (e : run h q j = a)
    (b : t < G n) :
    (A).act (num A z a) x = t ↔ (A).act (num A (num A z q) j) x = t := by
  have u := num_sub_agree z s.pos s.bound j l
  unfold run at e
  rw [e] at u
  have v := (b.trans_le ((RealizeAbstractTables.strict A z).monotone s.large)).le
  exact ⟨fun r => (u.act x (.inr (r.le.trans v))).trans r,
    fun r => (u.act x (.inl (r.le.trans v))).symm.trans r⟩

theorem dead {a : ℕ} (l : m ≤ n) (p : 0 < a) (u : a ≤ 2^n)
    (h : ¬value (2^n) a (2^m) < 2^n) (e : G m ≤ x) (b : t < G n) :
    (A).act (num A z a) x ≠ t := by
  have v := value_range p u (Nat.two_pow_pos m) (pow_le_pow_right₀ (by decide : 1 ≤ 2) l)
  have r := act_num_gamma_ge_of_value_eq_top z p u l (le_antisymm v.2.1 (le_of_not_gt h))
  exact (b.trans_le (r.trans (((A).act_strictMono _).monotone e))).ne'

theorem rescale (s : Scale m n h q k d)
    (core : Transfer (num A z q) (num A' z' q) k d ι) : Transfer z z' m n ι := by
  intro f r
  let Z := num A z q
  let Z' := num A' z' q
  have a : gamma A Z d = G n := gamma_eq z s le_rfl s.right
  have b : gamma A' Z' d = G' n := gamma_eq z' s le_rfl s.right
  have u : gamma A Z k = G m := gamma_eq z s s.ord s.left
  have v : gamma A' Z' k = G' m := gamma_eq z' s s.ord s.left
  obtain ⟨g,t,p⟩ := core f fun i =>
    ⟨u.trans_le (r i).1,(r i).2.trans_eq a.symm⟩
  have t' : ∀ i, g i < G' n := fun i => (t i).2.trans_eq b
  have r' : ∀ i, G' m ≤ g i := fun i => v.symm.trans_le (t i).1
  have letters' : Shows C' Z' (letters d) (picture Z f) g :=
    ⟨p.1,fun w _ => p.2 w (Set.mem_univ w)⟩
  refine ⟨g,fun i => ⟨r' i,t' i⟩,fun i j => p.1 i j,?_⟩
  intro w _ i j
  change F' (some w) (g i) = g j ↔ F (some w) (f i) = f j
  rw [via_letter z' _ (t' j),via_letter z _ (r j).2]
  let c := letterOf n (some w)
  let a := c.val+1
  have ap : 0 < a := Nat.zero_lt_succ _
  have an : a ≤ 2^n := c.isLt
  change (A').act (num A' z' a) (g i) = g j ↔ (A).act (num A z a) (f i) = f j
  by_cases live : value (2^n) a (2^m) < 2^n
  · obtain ⟨j',jp,jd,y⟩ := s.read a ap an live
    rw [visible z' s jp y (t' j),visible z s jp y (r j).2]
    have e := numeral Z Z' letters' ⟨j'-1,by omega⟩ i j
    unfold output at e
    simp only [Nat.sub_add_cancel jp] at e
    exact e.symm
  exact iff_of_false (dead z' s.ord ap an live (r' i) (t' j))
    (dead z s.ord ap an live (r i).1 (r j).2)


theorem from_complete (s : k ≤ d) (core : Complete z z' d ι) : Transfer z z' k d ι := by
  intro f r
  obtain ⟨g,t,p⟩ := core (letters d) (picture z f) ⟨f,fun i => (r i).2,sees z f _⟩
  refine ⟨g,fun i => ⟨?_,t i⟩,read z z' p (fun i => (r i).2) (sees z _ _)⟩
  exact le_of_not_gt fun e => (r i).1.not_gt ((threshold z z' p i s).mpr e)

theorem transfer (s : Scale m n h q k d)
    (core : Complete (num A z q) (num A' z' q) d ι) : Transfer z z' m n ι :=
  rescale z z' s (from_complete _ _ s.ord' core)

theorem scaled_iff (s : Scale m n h q k d) :
    Transfer z z' m n ι ↔ Transfer (num A z q) (num A' z' q) k d ι := by
  refine ⟨?_,rescale z z' s⟩
  intro a f r
  let Z := num A z q
  let Z' := num A' z' q
  have u : gamma A Z k = G m := gamma_eq z s s.ord s.left
  have v : gamma A' Z' k = G' m := gamma_eq z' s s.ord s.left
  have l : gamma A Z d = G n := gamma_eq z s le_rfl s.right
  have b : gamma A' Z' d = G' n := gamma_eq z' s le_rfl s.right
  obtain ⟨g,t,p⟩ := a f fun i => ⟨u.symm.trans_le (r i).1,(r i).2.trans_eq l⟩
  have top (i) := (t i).2.trans_eq b.symm
  refine ⟨g,fun i => ⟨v.trans_le (t i).1,top i⟩,p.1,?_⟩
  intro w _ i j
  change (actualCore Z').act (some w) (g i) = g j ↔ (actualCore Z).act (some w) (f i) = f j
  rw [via_letter Z' _ (top j),via_letter Z _ (r j).2]
  let a := (letterOf d (some w)).val + 1
  change (A').act (num A' Z' a) (g i) = g j ↔ (A).act (num A Z a) (f i) = f j
  have pos : 0 < a := Nat.zero_lt_succ _
  rw [← visible z' s pos rfl (t j).2,← visible z s pos rfl ((r j).2.trans_eq l)]
  let w' := run h q a
  change (A').act (num A' z' w') (g i) = g j ↔ (A).act (num A z w') (f i) = f j
  rw [← point_letter,← point_letter]
  exact p.2 (letter w') (Set.mem_univ _) i j

#print axioms scaled_iff
#print axioms transfer


/-- For even n use the substitution from the next odd stage. -/
theorem scale_even (b : 4 ≤ n) (e : Even n) :
    Scale (n-2) n (n+1) (2^(n-2)) 0 2 := by
  have o : Odd (n+1) := by obtain ⟨u,r⟩ := e;exact ⟨u,by omega⟩
  obtain ⟨a,c,_⟩ := branchB_of_odd (n:=n+1) (by omega) o
  rw [show n+1-3=n-2 by omega,show n+1-2=n-1 by omega] at a
  rw [show n+1-3=n-2 by omega,show n+1-1=n by omega] at c
  refine ⟨by omega,by omega,by decide,Nat.two_pow_pos _,
    Nat.pow_le_pow_right (by decide) (by omega),rfl,c,?_⟩
  intro i p u l
  rcases live_at_sub_two_subset b p u l with rfl|rfl|rfl|rfl
  · exact (l.ne (branchA_of_even b e).1).elim
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,a⟩
  exact ⟨4,by decide,by decide,c⟩

theorem scale_odd (b : 5 ≤ n) (o : Odd n) :
    Scale (n-2) n n (2^(n-3)) 1 3 := by
  obtain ⟨a,c,f⟩ := branchB_of_odd b o
  refine ⟨le_rfl,by omega,by decide,Nat.two_pow_pos _,
    Nat.pow_le_pow_right (by decide) (by omega),a,f,?_⟩
  intro i p u l
  rcases live_at_sub_two_subset (by omega : 4 ≤ n) p u l with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,a⟩
  · exact ⟨4,by decide,by decide,c⟩
  exact ⟨8,by decide,by decide,f⟩

theorem run_eq (n q j : ℕ) :
    run n q j = GeminiRecoverThirdBand.iterApp (value (2^(n+1))) q j := by
  unfold run
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j => rw [iterApp,GeminiRecoverThirdBand.iterApp,ih]

theorem scale_three (b : 7 ≤ n) (e : n % 4 = 3) :
    Scale (n-3) n n (2^(n-3)) 0 3 := by
  have o : Odd n := ⟨n/2,by omega⟩
  have hp := firstHit_sub_three_odd (by omega : 5 ≤ n) o
  have w := GeminiRecoverThirdBand.iterApp_sub_three_all (by omega : 5 ≤ n) hp
    (value_sub_three_self_next_mod_four_three b e)
  have step (j) (jp : 0 < j) (ju : j ≤ 8) : run n (2^(n-3)) j = j * 2^(n-3) :=
    (run_eq _ _ _).trans (w _ jp ju)
  refine ⟨le_rfl,by omega,by decide,Nat.two_pow_pos _,
    Nat.pow_le_pow_right (by decide) (by omega),rfl,(branchB_of_odd (by omega : 5 ≤ n) o).2.2,?_⟩
  intro i p u l
  have il : 2^(n-3) ≤ i := le_of_not_gt fun v =>
    l.ne (no_low_live_sub_three_mod_four_three b e i p v)
  rcases GeminiRecoverThirdBand.live_at_sub_three_ge_eighth (by omega : 5 ≤ n) hp il u l
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨2,by decide,by decide,step _ (by decide) (by decide)⟩
  · exact ⟨3,by decide,by decide,step _ (by decide) (by decide)⟩
  · exact ⟨4,by decide,by decide,step _ (by decide) (by decide)⟩
  · exact ⟨5,by decide,by decide,step _ (by decide) (by decide)⟩
  · exact ⟨6,by decide,by decide,step _ (by decide) (by decide)⟩
  exact ⟨8,by decide,by decide,step _ (by decide) (by decide)⟩

theorem small [Finite ι] (l : m ≤ n) (b : n ≤ 3) : Transfer z z' m n ι := by
  intro f v
  obtain ⟨g,r,p⟩ := (CodexLiveRecoverLocalAge.all_three z z' b
    (P:=picture z f) (W:=letters n)).mp ⟨f,fun i => (v i).2,sees z f _⟩
  refine ⟨g,fun i => ⟨?_,r i⟩,read z z' p (fun i => (v i).2) (sees z f _)⟩
  exact le_of_not_gt fun t => (v i).1.not_gt ((threshold z z' p i l).mpr t)

theorem via_three [Finite ι] (s : Scale m n h q k d) (b : d ≤ 3) :
    Transfer z z' m n ι :=
  transfer z z' s fun _ _ => (CodexLiveRecoverLocalAge.all_three _ _ b).mp

theorem two [Finite ι] (n : ℕ) : Transfer z z' (n-2) n ι := by
  by_cases h : n ≤ 3
  · exact small z z' (by omega) h
  rcases Nat.even_or_odd n with e|e
  · exact via_three z z' (scale_even (by omega) e) (by decide)
  have : 5 ≤ n := by obtain ⟨_,l⟩ := e;omega
  exact via_three z z' (scale_odd this e) le_rfl

theorem three [Finite ι] (e : n % 4 = 3) : Transfer z z' (n-3) n ι := by
  by_cases h : n ≤ 3
  · exact small z z' (by omega) h
  exact via_three z z' (scale_three (by omega) e) le_rfl

#print axioms two
#print axioms three

theorem run_four (n q j : ℕ) :
    run n q j = GeminiRecoverThirdBandEven.iterApp (value (2^(n+1))) q j := by
  unfold run
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j => rw [iterApp,GeminiRecoverThirdBandEven.iterApp,ih]

theorem scale_four (b : 4 ≤ n) (e : n % 4 = 0) :
    Scale (n-3) n n (2^(n-4)) 1 4 := by
  have w := GeminiRecoverThirdBandModFourZero.shiftMatches4_mod_four_zero b e
  have step (j) (jp : 0 < j) (ju : j ≤ 16) : run n (2^(n-4)) j = j * 2^(n-4) :=
    (run_four _ _ _).trans (w _ jp ju)
  refine ⟨le_rfl,by omega,by decide,Nat.two_pow_pos _,
    Nat.pow_le_pow_right (by decide) (by omega),?_,?_,?_⟩
  · rw [step _ (by decide) (by decide), ←pow_add,show 1+(n-4)=n-3 by omega]
  · rw [step _ (by decide) (by decide), ←pow_add,show 4+(n-4)=n by omega]
  intro i p u l
  have ip : 2^(n-4) ≤ i := by
    by_cases x : n = 4
    · subst n;exact p
    exact le_of_not_gt fun v => l.ne
      (GeminiRecoverThirdBandModFourZero.noLowLiveEven_mod_four_zero (by omega : 8 ≤ n) e i p v)
  obtain ⟨k,r,t,y,_⟩ := GeminiRecoverThirdBandEven.live_at_sub_three_even_subset b
    (show Even n from ⟨n/2,by omega⟩) ip u l
  exact ⟨k,r,t,(step _ r t).trans y.symm⟩

theorem mod_four_zero (b : 4 ≤ n) (e : n % 4 = 0) :
    Transfer z z' (n-3) n ι ↔ Transfer (num A z (2^(n-4))) (num A' z' (2^(n-4))) 1 4 ι :=
  scaled_iff z z' (scale_four b e)

#print axioms mod_four_zero

/-- A linear block of numerals and divisibility of the live rows suffice.
This uses the table at n+1 for the action and n for the live rows. -/
theorem block (l : r ≤ m) (b : m ≤ n)
    (div : ∀ a, 0 < a → a ≤ 2^n → value (2^n) a (2^m) < 2^n → 2^r ∣ a)
    (linear : ∀ j, 1 ≤ j → j ≤ 2^(n-r) → run n (2^r) j = j * 2^r) :
    Scale m n n (2^r) (m-r) (n-r) := by
  have c : m-r ≤ n-r := by omega
  refine ⟨le_rfl,b,c,Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega),?_,?_,?_⟩
  · rw [linear _ (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) c),←pow_add,
      Nat.sub_add_cancel l]
  · rw [linear _ (Nat.two_pow_pos _) le_rfl,←pow_add,Nat.sub_add_cancel (l.trans b)]
  intro a p u t
  obtain ⟨j,rfl⟩ := div _ p u t
  have jp : 1 ≤ j := Nat.pos_of_ne_zero (by intro g;rw [g,Nat.mul_zero] at p;omega)
  have ju : j ≤ 2^(n-r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [←pow_add,Nat.add_sub_of_le (l.trans b)]
    exact u
  exact ⟨j,jp,ju,(linear j jp ju).trans (Nat.mul_comm _ _)⟩

theorem run_step (f : ∀ j, 1 ≤ j → j < 2^(n-r) →
    value (2^(n+1)) (j * 2^r) (2^r) = (j+1) * 2^r) :
    ∀ j, 1 ≤ j → j ≤ 2^(n-r) → run n (2^r) j = j * 2^r := by
  intro j p u
  unfold run
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => rw [iterApp,Nat.one_mul]
    | succ j =>
      rw [iterApp,ih (by omega) (by omega)]
      exact f _ (by omega) u

theorem scale_nine : Scale 6 9 9 16 2 5 :=
  block (m:=6) (n:=9) (r:=4) (by decide) (by decide)
    (fun _ p u t => GeminiRecoverScaledBand.live_sub_three_div_sixteen (n:=9) (by decide) p u t)
    (run_step (n:=9) (r:=4) GeminiRecoverScaledBand.iter_step_stage_nine)

theorem scale_six (l : 6 ≤ n) (e : Even n)
    (low : GeminiRecoverThirdBandModFourTwo.LowLiveMod4Two n)
    (shift : GeminiRecoverThirdBandModFourTwo.ShiftMatches6 n) :
    Scale (n-3) n n (2^(n-6)) 3 6 := by
  have s := block (m:=n-3) (n:=n) (r:=n-6) (by omega) (by omega)
  rw [show n-3-(n-6)=3 by omega,show n-(n-6)=6 by omega] at s
  apply s
  · intro a p u t
    obtain ⟨k,_,_,y,_⟩ :=
      GeminiRecoverThirdBandModFourTwo.live_at_sub_three_mod_four_two_subset l e low p u t
    exact ⟨k,y.trans (Nat.mul_comm _ _)⟩
  intro j p u
  exact (run_four _ _ _).trans (shift _ p u)

theorem scale_ten : Scale 7 10 10 16 3 6 :=
  scale_six (n:=10) (by decide) ⟨5,rfl⟩
    GeminiRecoverThirdBandModFourTwo.lowLiveMod4Two_ten
    GeminiRecoverThirdBandModFourTwo.shiftMatches6_ten

theorem nine_iff :
    Transfer z z' 6 9 ι ↔ Transfer (num A z 16) (num A' z' 16) 2 5 ι :=
  scaled_iff z z' scale_nine

theorem ten_iff :
    Transfer z z' 7 10 ι ↔ Transfer (num A z 16) (num A' z' 16) 3 6 ι :=
  scaled_iff z z' scale_ten

#print axioms block
#print axioms nine_iff
#print axioms ten_iff


/-! ## Reading windows on all their active endpoints -/

def Same (W : Set Code) (f : ι → O) :=
  ∃ g : ι → O', (∀ i, Bands z z' (f i) (g i)) ∧ Shows C' z' W (picture z f) g

theorem keep_bands (p : Shows C' z' Set.univ (picture z f) g) (i : ι) :
    Bands z z' (f i) (g i) :=
  fun k => threshold z z' (d:=k) ⟨p.1,fun w _ => p.2 w (Set.mem_univ w)⟩ i le_rfl

theorem Same.mono {V : Set Code} (h : Same z z' W f) (u : V ⊆ W) :
    Same z z' V f := by
  obtain ⟨g,b,p⟩ := h
  exact ⟨g,b,p.1,fun w e => p.2 _ (u e)⟩

theorem Same.subset (h : Same z z' W f) (S : Set ι) :
    Same z z' W (fun i : S => f i.val) := by
  obtain ⟨g,b,p⟩ := h
  exact ⟨fun i => g i.val,fun i => b _,fun i j => p.1 _ _,fun _ e _ _ => p.2 _ e _ _⟩

theorem Same.shows (h : Same z z' W f) (u : Shows C z W P f) : Observes C' z' W P := by
  obtain ⟨g,_,p⟩ := h
  exact ⟨g,fun i j => (p.1 i j).trans (u.1 i j),fun w l i j =>
    (p.2 w l i j).trans (u.2 w l i j)⟩

theorem Transfer.same (h : Transfer z z' m n ι) (l : ∀ i, G m ≤ f i ∧ f i < G n) :
    Same z z' W f := by
  obtain ⟨g,_,p⟩ := h f l
  exact Same.mono z z' (W:=Set.univ) ⟨g,keep_bands z z' p,p⟩ (Set.subset_univ W)

def Good (m n : ℕ) : Prop :=
  m ≤ n ∧ (n ≤ 3 ∨ n ≤ m+2 ∨ (n ≤ m+3 ∧ n%4=3))

theorem good [Finite ι] (e : Good m n) : Transfer z z' m n ι := by
  obtain ⟨l,h⟩ := e
  rcases h with h|h|⟨h,o⟩
  · exact small z z' l h
  · intro f v
    have u := (RealizeAbstractTables.strict A z).monotone (show n-2 ≤ m by omega)
    obtain ⟨g,_,p⟩ := two z z' n f (fun i => ⟨u.trans (v i).1,(v i).2⟩)
    exact ⟨g,fun i => ⟨le_of_not_gt fun t => (v i).1.not_gt ((keep_bands z z' p i m).mpr t),
      (keep_bands z z' p i n).mp (v i).2⟩,p⟩
  intro f v
  have u := (RealizeAbstractTables.strict A z).monotone (show n-3 ≤ m by omega)
  obtain ⟨g,_,p⟩ := three z z' o f (fun i => ⟨u.trans (v i).1,(v i).2⟩)
  exact ⟨g,fun i => ⟨le_of_not_gt fun t => (v i).1.not_gt ((keep_bands z z' p i m).mpr t),
    (keep_bands z z' p i n).mp (v i).2⟩,p⟩

open GeminiRecoverActiveCoreLift (CoversActive ActiveCore coversActive_activeCore fin_active_core_lift)

theorem active [Finite ι] {S : Set ι} (e : CoversActive W (picture z f) S)
    (h : Same z z' W (fun i : S => f i.val)) : Observes C' z' W (picture z f) := by
  obtain ⟨g,_,p⟩ := h
  exact fin_active_core_lift z z' W (picture z f) S e ⟨f,sees z _ _⟩ ⟨g,p⟩

theorem active_window [Finite ι] {S : Set ι} (e : CoversActive W (picture z f) S)
    (l : Good m n) (v : ∀ i ∈ S, G m ≤ f i ∧ f i < G n) :
    Observes C' z' W (picture z f) :=
  active z z' e (Transfer.same z z' (good z z' l) (fun i => v i.val i.property))

#print axioms active_window


/-! ## Pasting simultaneously transferred pieces

Assign a different natural number to each piece. Points in distinct pieces
must be in distinct bands. No bound is imposed on the number of pieces.
-/
def Partition (W : Set Code) (f : ι → O) (c : ι → ℕ) : Prop :=
  (∀ i j, band z (f i) = band z (f j) → c i = c j) ∧
  ∀ w ∈ W, ∀ i j, F (some w) (f i) = f j → c i = c j

def slice (f : ι → O) (c : ι → ℕ) (p : ℕ) : {i // c i = p} → O := fun i => f i.val

theorem band_lt {x y : O} (l : band z x < band z y) : x < y :=
  lt_of_not_ge fun h => l.not_ge (bands_mono z h)

theorem band_of_bands (p : Bands z z' x y) : band z x = band z' y :=
  le_antisymm ((reads z _ _).mp ((p _).mpr ((reads z' _ _).mpr le_rfl)))
    ((reads z' _ _).mp ((p _).mp ((reads z _ _).mpr le_rfl)))

theorem paste {c : ι → ℕ} (e : Partition z W f c)
    (h : ∀ p, Same z z' W (slice f c p)) : Same z z' W f := by
  choose g b t using h
  let u := fun i => g (c i) ⟨i,rfl⟩
  have eq (i) (v : ℕ) (p : c i = v) : u i = g v ⟨i,p⟩ := by subst v;rfl
  have v (i) : Bands z z' (f i) (u i) := b (c i) ⟨i,rfl⟩
  have split (i j) (p : c i ≠ c j) :
      u i < u j ↔ f i < f j := by
    have a := band_of_bands z z' (v i)
    have d := band_of_bands z z' (v j)
    rcases lt_or_gt_of_ne (mt (e.1 i j) p) with l|l
    · exact iff_of_true (band_lt z' (a ▸ d ▸ l)) (band_lt z l)
    exact iff_of_false (band_lt z' (a ▸ d ▸ l)).not_gt (band_lt z l).not_gt
  refine ⟨fun i => tag z' (u i) (c i),fun i k => (v i k).trans (inside z' _ _ _).symm,?_,?_⟩
  · intro i j
    change tag z' (u i) (c i) < tag z' (u j) (c j) ↔ f i < f j
    by_cases p : c i = c j
    · have a : u i = g (c j) ⟨i,p⟩ := eq i _ p
      rw [a,p]
      have r : g (c j) ⟨i,p⟩ < u j ↔ f i < f j := (t (c j)).1 ⟨i,p⟩ ⟨j,rfl⟩
      have m : StrictMono (fun x => tag z' x (c j)) := fun _ _ h => increasing z' h _ _
      exact m.lt_iff_lt.trans r
    refine ⟨fun q => (split i j p).mp (lt_of_not_ge fun l => ?_),fun q =>
      increasing z' ((split i j p).mpr q) _ _⟩
    rcases l.eq_or_lt with a|a
    · exact p (e.1 _ _ ((band_of_bands z z' (v i)).trans
        ((congrArg (band z') a.symm).trans (band_of_bands z z' (v j)).symm)))
    exact q.asymm (increasing z' a _ _)
  intro w l i j
  change F' (some w) (tag z' (u i) (c i)) = tag z' (u j) (c j) ↔ F (some w) (f i) = f j
  rw [CodexLiveRecoverColour.action,identifies]
  by_cases p : c i = c j
  · have a : u i = g (c j) ⟨i,p⟩ := eq i _ p
    rw [a,and_iff_left p]
    exact (t (c j)).2 _ l ⟨i,p⟩ ⟨j,rfl⟩
  exact iff_of_false (fun h => p h.2) (fun h => p (e.2 _ l i j h))

#print axioms paste


theorem pieces [Finite ι] {c : ι → ℕ} (e : Partition z W f c)
    (h : ∀ p, ∃ m n, Good m n ∧ ∀ i, c i = p → G m ≤ f i ∧ f i < G n) :
    Same z z' W f := by
  apply paste z z' e
  intro p
  obtain ⟨_,_,l,a⟩ := h p
  exact Transfer.same z z' (good z z' l) (fun i => a i.val i.property)

theorem active_pieces [Finite ι] {S : Set ι} (e : CoversActive W (picture z f) S)
    (c : S → ℕ) (b : Partition z W (fun i : S => f i.val) c)
    (h : ∀ p, ∃ m n, Good m n ∧ ∀ i : S, c i = p → G m ≤ f i.val ∧ f i.val < G n) :
    Observes C' z' W (picture z f) :=
  active z z' e (pieces z z' b h)

def Cluster (W : Set Code) (f : ι → O) :=
  ∀ c : ι → ℕ, Partition z W f c → ∀ i j, c i = c j

def Wide (f : ι → O) :=
  ∀ m n, Good m n → ¬∀ i, G m ≤ f i ∧ f i < G n

def Bad (f : ι → O) := ¬ Observes C' z' Set.univ (picture z f)

theorem same_univ (h : Observes C' z' Set.univ (picture z f)) : Same z z' Set.univ f := by
  obtain ⟨g,p⟩ := h
  exact ⟨g,keep_bands z z' p,p⟩

theorem Bad.wide [Finite ι] (h : Bad z z' f) : Wide z f := by
  intro m n b u
  exact h (Same.shows z z' (Transfer.same z z' (good z z' b) u) (sees z _ _))

theorem missing_piece {c : ι → ℕ} (e : Partition z Set.univ f c)
    (h : Bad z z' f) : ∃ p, Bad z z' (slice f c p) := by
  by_contra! d
  apply h
  exact Same.shows z z' (paste z z' e (fun p => same_univ z z' (not_not.mp (d p)))) (sees z _ _)

theorem cluster_cut (e : Cluster z W f) {d : ℕ} (a : ∃ i, f i < G d) (b : ∃ j, G d ≤ f j) :
    ∃ w ∈ W, ∃ i j, F (some w) (f i) = f j ∧ f i < G d ∧ G d ≤ f j := by
  by_contra! h
  let c : ι → ℕ := fun i => if f i < G d then 0 else 1
  have u : Partition z W f c := by
    constructor
    · intro i j p
      unfold c
      simp only [reads,p]
    intro w l i j k
    unfold c
    have t : f i < G d ↔ f j < G d := by
      refine ⟨fun p => h w l i j k p,fun p => ?_⟩
      exact ((actualCore z).act_strict (some w)).le_apply.trans_lt (k.trans_lt p)
    simp only [t]
  obtain ⟨i,l⟩ := a
  obtain ⟨j,r⟩ := b
  have v := e c u i j
  simp [c,l,r.not_gt] at v

#print axioms active_pieces
#print axioms cluster_cut


/-! ## An obstruction of least arity -/

def Recovery := ∀ (J : Type) [Finite J] (V : Set Code), V.Finite → ∀ Q : Pattern J,
    Observes C z V Q → Observes C' z' V Q

def Minimal (f : ι → O) := Bad z z' f ∧
  ∀ S : Set ι, S ≠ Set.univ → Observes C' z' Set.univ (picture z (fun i : S => f i.val))

theorem minimal_of_bad [Finite ι] (h : Bad z z' f) (cap : ∀ i, f i < G d) :
    ∃ J : Type, ∃ _ : Finite J, ∃ g : J → O, Minimal z z' g ∧ ∀ i, g i < G d := by
  letI := Fintype.ofFinite ι
  let E : Set ℕ := {n | ∃ J : Type, ∃ a : Fintype J,
    @Fintype.card J a = n ∧ ∃ g : J → O, Bad z z' g ∧ ∀ i, g i < G d}
  have en : E.Nonempty := ⟨_,ι,inferInstance,rfl,f,h,cap⟩
  obtain ⟨n,mem,min⟩ := (wellFounded_lt (α:=ℕ)).has_min E en
  obtain ⟨J,i,rfl,g,l,w⟩ := mem
  letI := i
  refine ⟨J,inferInstance,g,⟨l,?_⟩,w⟩
  intro S a
  by_contra b
  have e : ∃ x, x ∉ S := by
    by_contra! r
    exact a (Set.eq_univ_of_forall r)
  obtain ⟨x,t⟩ := e
  have f : Fintype.card S < Fintype.card J := Fintype.card_subtype_lt t
  exact min _ ⟨S,inferInstance,rfl,_,b,fun i => w i.val⟩ f

theorem minimal_cluster (h : Minimal z z' f) : Cluster z Set.univ f := by
  intro c r i j
  obtain ⟨p,b⟩ := missing_piece z z' r h.1
  have all : {i | c i = p} = (Set.univ : Set ι) := by
    by_contra n
    exact b (h.2 _ n)
  have hit (a : ι) : c a = p := Set.eq_univ_iff_forall.mp all a
  exact (hit i).trans (hit j).symm

theorem minimal_active [Finite ι] (h : Minimal z z' f) :
    ∀ i, i ∈ ActiveCore Set.univ (picture z f) := by
  intro i
  by_contra a
  have s : ActiveCore Set.univ (picture z f) ≠ Set.univ := fun e => a (e.symm ▸ Set.mem_univ i)
  exact h.1 (fin_active_core_lift z z' _ _ _ (coversActive_activeCore _ _)
    ⟨f,sees z f _⟩ (h.2 _ s))

theorem minimal_injective (h : Minimal z z' f) : Injective f := by
  intro i j e
  by_contra b
  let S : Set ι := {k | k ≠ i}
  have s : S ≠ Set.univ := by
    intro t
    have h : i ∈ S := t.symm ▸ Set.mem_univ i
    exact h rfl
  obtain ⟨g,p⟩ := h.2 S s
  let r : ι → S := fun k => if h : k = i then ⟨j,Ne.symm b⟩ else ⟨k,h⟩
  have a (k) : f (r k).val = f k := by
    by_cases l : k = i
    · subst k;simp [r,e]
    simp [r,l]
  apply h.1
  refine ⟨fun k => g (r k),fun k l => (p.1 (r k) (r l)).trans ?_,
    fun w t k l => (p.2 w t (r k) (r l)).trans ?_⟩
  · change f (r k).val < f (r l).val ↔ f k < f l
    rw [a,a]
  change F (some w) (f (r k).val) = f (r l).val ↔ F (some w) (f k) = f l
  rw [a,a]


theorem minimal_floor [Finite ι] (h : Minimal z z' f) (i : ι) : G 0 ≤ f i := by
  by_contra! p
  have fix (w : Code) : F (some w) (f i) = f i :=
    (A).crit_fix _ _ (p.trans_le (critical_floor z w))
  obtain ⟨w,_,j,l,a⟩ := minimal_active z z' h i
  change f i < f j ∨ f j < f i at l
  change F (some w) (f i) = f j ∨ F (some w) (f j) = f i at a
  have e : f i = f j := by
    rcases a with u|u
    · exact (fix w).symm.trans u
    exact ((actualCore z).act_strict (some w)).injective ((fix w).trans u.symm)
  exact l.elim (fun a => a.ne e) (fun a => a.ne' e)

def Frame (m n : ℕ) (f : ι → O) :=
  (∀ i, G m ≤ f i ∧ f i < G n) ∧
  (∃ i, f i < G (m+1)) ∧ ∃ j, G (n-1) ≤ f j

theorem extremes [Finite ι] (h : Minimal z z' f) : ∃ m n, Frame z m n f := by
  have ne : Nonempty ι := by
    by_contra a
    exact Bad.wide z z' h.1 0 0 ⟨le_rfl,.inl (by decide)⟩ fun i => (a ⟨i⟩).elim
  letI := Fintype.ofFinite ι
  obtain ⟨i,_,u⟩ := Finset.exists_min_image Finset.univ (fun i => band z (f i)) Finset.univ_nonempty
  obtain ⟨j,_,v⟩ := Finset.exists_max_image Finset.univ (fun i => band z (f i)) Finset.univ_nonempty
  let m := band z (f i) - 1
  let n := band z (f j)
  have pos (a : ι) : 0 < band z (f a) := lt_of_not_ge fun t =>
    (minimal_floor z z' h a).not_gt ((reads z _ _).mpr t)
  refine ⟨m,n,fun a => ⟨?_,(reads z _ _).mpr (v a (Finset.mem_univ _))⟩,⟨i,?_⟩,⟨j,?_⟩⟩
  · apply le_of_not_gt
    rw [reads]
    have := u a (Finset.mem_univ _)
    have p := pos i
    unfold m
    omega
  · rw [reads]
    unfold m
    omega
  apply le_of_not_gt
  rw [reads]
  have p := pos j
  unfold n
  omega

theorem hit_all_cuts (h : Cluster z W f) (r : Frame z m n f)
    (l : m < k) (u : k < n) :
    ∃ w ∈ W, ∃ i j, F (some w) (f i) = f j ∧ f i < G k ∧ G k ≤ f j := by
  obtain ⟨i,a⟩ := r.2.1
  obtain ⟨j,b⟩ := r.2.2
  have mono := (RealizeAbstractTables.strict A z).monotone
  exact cluster_cut z h ⟨i,a.trans_le (mono l)⟩ ⟨j,(mono (by omega : k ≤ n-1)).trans b⟩

def OneSource (f : ι → O) := ∃ x, ∀ j, ∃ w : Option Code, F w x = f j

theorem rooted (h : OneSource z f) (r : Frame z m n f) (u : n ≤ 6) :
    Observes C' z' Set.univ (picture z f) := by
  obtain ⟨x,a⟩ := h
  obtain ⟨i,_⟩ := r.2.1
  choose w v using a
  have lo : x < G n := ((actualCore z).act_strict (w i)).le_apply.trans_lt ((v i).trans_lt (r.1 i).2)
  have e : (fun j => F (w j) x) = f := funext v
  have p : Rooted z n Set.univ (picture z f) := by
    refine ⟨x,lo,w,fun j => (v j).trans_lt (r.1 j).2,?_⟩
    rw [e]
    exact sees z _ _
  exact observes z' (to_limited z' (CodexLiveRecoverRooted.transfer z z'
    (GeminiRecoverAtlasSix.atlas_eq_through_six z z' u).le p))

#print axioms minimal_cluster
#print axioms minimal_injective
#print axioms minimal_active
#print axioms extremes
#print axioms hit_all_cuts
#print axioms rooted

/-! ## Finite test at each cutoff -/
theorem code_hit (w : Code) (b : t < G n) (e : F (some w) x = t) :
    ∃ v ∈ letters n, F (some v) x = t := by
  let a := letterOf n (some w)
  refine ⟨pureCode a.val,⟨a,rfl⟩,?_⟩
  exact (letter_action z _ a _).trans ((via_letter z _ b).mp e)

theorem lift_cluster (p : Cluster z Set.univ f) (b : ∀ i, f i < G n) :
    Cluster z (letters n) f := by
  intro c e
  apply p c
  refine ⟨e.1,?_⟩
  intro w _ i j l
  obtain ⟨_,v,y⟩ := code_hit z w (b j) l
  exact e.2 _ v _ _ y

theorem lift_active (p : ∀ i, i ∈ ActiveCore Set.univ (picture z f))
    (b : ∀ i, f i < G n) :
    ∀ i, i ∈ ActiveCore (letters n) (picture z f) := by
  intro i
  obtain ⟨w,_,j,l,a⟩ := p i
  rcases a with a|a
  · obtain ⟨v,k,e⟩ := code_hit z w (b j) a
    exact ⟨v,k,j,l,.inl e⟩
  obtain ⟨v,k,e⟩ := code_hit z w (b i) a
  exact ⟨v,k,j,l,.inr e⟩

structure Challenge (m n : ℕ) (f : ι → O) : Prop where
  frame : Frame z m n f
  distinct : Injective f
  active : ∀ i, i ∈ ActiveCore (letters n) (picture z f)
  cluster : Cluster z (letters n) f
  top : 4 ≤ n
  width : m + 3 ≤ n
  extra : n%4 = 3 → m+4 ≤ n
  sources : n ≤ 6 → ¬OneSource z f

theorem challenge [Finite ι] (h : Minimal z z' f) (r : Frame z m n f) :
    Challenge z m n f := by
  have l : m ≤ n := by
    obtain ⟨i,_⟩ := r.2.1
    exact ((RealizeAbstractTables.strict A z).lt_iff_lt.mp
      ((r.1 i).1.trans_lt (r.1 i).2)).le
  have w : ¬Good m n := fun g => Bad.wide z z' h.1 _ _ g r.1
  unfold Good at w
  have b (i) := (r.1 i).2
  exact ⟨r,minimal_injective z z' h,lift_active z (minimal_active z z' h) b,
    lift_cluster z (minimal_cluster z z' h) b,by omega,by omega,by omega,
    fun u p => h.1 (rooted z z' p r u)⟩

def Below (d : ℕ) := ∀ (I : Type) [Finite I], Complete z z' d I

def Test (d : ℕ) := ∀ (I : Type) [Finite I] (m n : ℕ) (f : I → O),
  n ≤ d → Challenge z m n f → Observes C' z' (letters n) (picture z f)

theorem finite_test : Below z z' d ↔ Test z z' d := by
  constructor
  · intro h I i m n f l a
    exact observes z' (CodexLiveRecoverLocalAge.down z z' (h I) l _ _
      ⟨f,fun j => (a.frame.1 j).2,sees z _ _⟩)
  intro test I i W P v
  obtain ⟨f,r,s⟩ := v
  by_cases a : Bad z z' f
  · obtain ⟨J,i,g,h,u⟩ := minimal_of_bad z z' a r
    obtain ⟨m,n,t⟩ := extremes z z' h
    have nd : n ≤ d := by
      obtain ⟨j,k⟩ := t.2.2
      have l := (RealizeAbstractTables.strict A z).lt_iff_lt.mp (k.trans_lt (u j))
      omega
    obtain ⟨g',p⟩ := test J _ _ _ nd (challenge z z' h t)
    exact (h.1 ⟨g',read z z' p (fun j => (t.1 j).2) (sees z _ _)⟩).elim
  obtain ⟨g,b,t⟩ := same_univ z z' (not_not.mp a)
  exact ⟨g,fun j => (b j d).mp (r j),fun j k => (t.1 j k).trans (s.1 j k),
    fun w l j k => (t.2 w (Set.mem_univ w) j k).trans (s.2 w l j k)⟩

theorem recover_iff : Recovery z z' ↔ ∀ d, Test z z' d := by
  constructor
  · intro h d
    exact (finite_test z z').mp fun I _ => (CodexLiveRecoverLocalAge.local_iff z z').mp (h I) d
  intro h I i
  exact (CodexLiveRecoverLocalAge.local_iff z z').mpr fun d => (finite_test z z').mpr (h d) I

#print axioms challenge
#print axioms finite_test
#print axioms recover_iff

/-! ## Eliminate the changed generators

Finite age is unchanged by replacing either mover by a numeral in
that mover. Transfer therefore reduces to the same original pair.
-/
universe w
variable {o'' : Ordinal.{w}} {ho'' : IsSuccPrelimit o''}

theorem compose (z'' : Self ho'') (h : Transfer z z' m n ι) (r : Transfer z' z'' m n ι) :
    Transfer z z'' m n ι := by
  intro f u
  obtain ⟨g,b,p⟩ := h f u
  obtain ⟨t,l,a⟩ := r g b
  exact ⟨t,l,fun i j => (a.1 i j).trans (p.1 i j),fun w e i j =>
    (a.2 w e i j).trans (p.2 w e i j)⟩

theorem numeral_age [Finite ι] (p : 0 < q) (h : W.Finite) (P : Pattern ι) :
    Observes C (num A z q) W P ↔ Observes C z W P := by
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => rfl
    | succ q =>
      rw [RealizeAbstractTables.succ A z (Nat.succ_pos q)]
      exact RoadRecover.app_observes_iff _ _ h P

theorem to_num [Finite ι] (p : 0 < q) (b : k ≤ d) : Transfer z (num A z q) k d ι :=
  from_complete _ _ b ((CodexLiveRecoverLocalAge.local_iff z (num A z q)).mp
    (fun _ h P => (numeral_age z p h P).mpr) d)

theorem from_num [Finite ι] (p : 0 < q) (b : k ≤ d) : Transfer (num A z q) z k d ι :=
  from_complete _ _ b ((CodexLiveRecoverLocalAge.local_iff (num A z q) z).mp
    (fun _ h P => (numeral_age z p h P).mp) d)

theorem window_iff [Finite ι] (s : Scale m n h q k d) :
    Transfer z z' m n ι ↔ Transfer z z' k d ι := by
  rw [scaled_iff z z' s]
  constructor
  · intro r
    exact compose _ _ _ (to_num z s.pos s.ord') (compose _ _ _ r (from_num z' s.pos s.ord'))
  intro r
  exact compose _ _ _ (from_num z s.pos s.ord') (compose _ _ _ r (to_num z' s.pos s.ord'))

theorem zero_iff [Finite ι] (l : 4 ≤ n) (e : n % 4 = 0) :
    Transfer z z' (n-3) n ι ↔ Transfer z z' 1 4 ι :=
  window_iff z z' (scale_four l e)

theorem nine_fixed [Finite ι] : Transfer z z' 6 9 ι ↔ Transfer z z' 2 5 ι :=
  window_iff z z' scale_nine

theorem ten_fixed [Finite ι] : Transfer z z' 7 10 ι ↔ Transfer z z' 3 6 ι :=
  window_iff z z' scale_ten

#print axioms window_iff
#print axioms zero_iff
#print axioms nine_fixed
#print axioms ten_fixed

/-! ## Removing redundant three-band tests -/
def Repeat (n : ℕ) := 7 ≤ n ∧ (n ≤ 10 ∨ n%4 = 0 ∨ n%4 = 3)

theorem from_prior [Finite ι] (e : Repeat n) (h : Below z z' (n-1)) :
    Transfer z z' (n-3) n ι := by
  have via (m d : ℕ) (p : m ≤ d) (l : d < n) : Transfer z z' m d ι :=
    from_complete z z' p (CodexLiveRecoverLocalAge.down z z' (h ι) (by omega))
  obtain ⟨l,r⟩ := e
  by_cases p : n%4 = 3
  · exact three z z' p
  by_cases q : n%4 = 0
  · exact (zero_iff z z' (by omega) q).mpr (via 1 4 (by decide) (by omega))
  rcases (show n = 9 ∨ n = 10 by omega) with rfl|rfl
  · exact (nine_fixed z z').mpr (via 2 5 (by decide) (by decide))
  exact (ten_fixed z z').mpr (via 3 6 (by decide) (by decide))

def Reduced (d : ℕ) :=
  ∀ (I : Type) [Finite I] (m n : ℕ) (f : I → O), n ≤ d →
    Challenge z m n f → (Repeat n → m + 4 ≤ n) →
    Observes C' z' (letters n) (picture z f)

theorem reduced_iff : Below z z' d ↔ Reduced z z' d := by
  refine ⟨fun h I _ m n f u c _ => (finite_test z z').mp h I m n f u c,?_⟩
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro t
    apply (finite_test z z').mpr
    intro I i m n f v c
    by_cases e : Repeat n → m + 4 ≤ n
    · exact t I m n f v c e
    push Not at e
    obtain ⟨p,w⟩ := e
    have l := p.1
    have h := ih (n-1) (by omega) (fun J _ a b g k => t J a b g (by omega))
    have u : m = n-3 := by have := c.width;omega
    subst m
    exact Same.shows z z' (Transfer.same z z' (from_prior z z' p h) c.frame.1)
      (sees z _ _)

theorem final_test : Recovery z z' ↔ ∀ d, Reduced z z' d := by
  rw [recover_iff]
  exact forall_congr' fun _ => (finite_test z z').symm.trans (reduced_iff z z')

#print axioms from_prior
#print axioms reduced_iff
#print axioms final_test


end LogicUnity.CrossRepo.CodexRecoverWindow

