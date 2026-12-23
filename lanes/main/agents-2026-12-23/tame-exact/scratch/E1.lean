import LogicUnity.CrossRepo.RoadCrossRootWqoFit

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Count
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
open Notation (pathOf number path_number number_path)
namespace Unst

variable {P Q R S U V W E F L D T A B X : Pat} {r : Row × ℕ} {a b x y : O} {i j k l m n c z : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## The scan and its fuel -/

theorem scan_enough (h : xs.length+ys.length ≤ k) : BOPath.scan k P Q xs ys = BOPath.scan (xs.length+ys.length) P Q xs ys := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [scan_fuel k h,ih]
/-- The scan started at two tapes. -/
def scan₂ (P Q : Pat) (xs ys : List ℕ) : Bool := BOPath.scan (xs.length+ys.length) P Q xs ys
theorem earlier_eq : BOPath.earlier P xs ys = scan₂ P P xs ys := rfl
theorem scan₂_long (l : P.length < Q.length) (e : rawStep Q j = some R) : scan₂ P Q xs (j::ys) = scan₂ P R xs ys := by
  unfold scan₂
  rw [show xs.length+(j::ys).length = xs.length+ys.length+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
  dsimp only
  rw [if_pos l,e]; rfl
theorem scan₂_short (l : Q.length < P.length) (e : rawStep P i = some R) : scan₂ P Q (i::xs) ys = scan₂ R Q xs ys := by
  unfold scan₂
  rw [show (i::xs).length+ys.length = xs.length+ys.length+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
  dsimp only
  rw [if_neg (by omega),if_pos l,e]; rfl
theorem scan₂_both (l : P.length = Q.length) (e : rawStep P i = some R) (f : rawStep Q j = some S) : scan₂ P Q (i::xs) (j::ys) = scan₂ R S xs ys := by
  have : scan₂ P Q (i::xs) (j::ys) = BOPath.scan (xs.length+ys.length+1) R S xs ys := by
    unfold scan₂
    rw [show (i::xs).length+(j::ys).length = xs.length+ys.length+1+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),e,f]; rfl
  rw [this,scan_fuel _ le_rfl]; rfl

/-! ## Two tapes, one of them longer -/

/-- The scan orders the names of `P` and of `Q` as their ranks, in both directions. -/
def Cross (P Q : Pat) : Prop := ∀ xs ys, ∀ a b : O, Names P xs a → Names Q ys b → (scan₂ P Q xs ys = true ↔ a < b) ∧ (scan₂ Q P ys xs = true ↔ b < a)
theorem fit_cross : Fit P ↔ Ranked P ∧ Cross P P := by
  constructor
  · intro f
    refine ⟨f.ranked,fun xs ys a b n m => ?_⟩
    have key : ∀ {xs ys : List ℕ} {a b : O}, Names P xs a → Names P ys b → (scan₂ P P xs ys = true ↔ a < b) := fun {xs ys a b} n m => by
      have := f.lt (m:=number xs) (n:=number ys) (by rw [names,path_number]; exact n) (by rw [names,path_number]; exact m)
      rwa [earlierAt,path_number,path_number] at this
    exact ⟨key n m,key m n⟩
  · rintro ⟨r,h⟩
    exact ⟨r,fun n m => (h _ _ _ _ n m).1⟩
/-- `V` has `c` rows, and every walk from `P` that gets down to `c` rows gets there first at `V`. -/
inductive Gate (c : ℕ) : Pat → Pat → Prop
  | here {P : Pat} : P.length = c → Gate c P P
  | step {P V : Pat} : c < P.length → (∃ i Q, rawStep P i = some Q) → (∀ i Q, rawStep P i = some Q → Gate c Q V) → Gate c P V
theorem Gate.length (g : Gate c P V) : V.length = c := by
  induction g with
  | here h => exact h
  | step _ e _ ih => obtain ⟨i,Q,e⟩ := e; exact ih i Q e
theorem Gate.reaches (g : Gate c P V) : Reaches P V := by
  induction g with
  | here h => exact .refl _
  | step _ e _ ih => obtain ⟨i,Q,e⟩ := e; exact (Reaches.call ⟨i,e⟩).trans (ih i Q e)
/-- An address from `P` stays above `c` rows, and then the shorter tape is called earlier; or it passes `V`, and then the scan goes on from `V`. -/
theorem Gate.split (g : Gate c P V) (n : Names P ys b) (r : HasRankRaw V x) : 
    (x ≤ b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs ys = true ∧ scan₂ P E ys xs = false) ∨
    (∃ us vs, ys = us++vs ∧ Names V vs b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs ys = scan₂ E V xs vs ∧ scan₂ P E ys xs = scan₂ V E vs xs) := by
  induction g generalizing ys with
  | here h => exact .inr ⟨[],ys,rfl,n,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | @step P V l e h ih =>
    cases ys with
    | nil =>
      refine .inl ⟨?_,fun E hE xs => ⟨?_,?_⟩⟩
      · obtain ⟨T,w,c',ht⟩ := n
        obtain rfl := Option.some.inj w
        have st : rawStep P 0 = some P.dropLast := by simp [rawStep,c']
        have g := h 0 _ st
        obtain ⟨z,zs⟩ := walk_of_reaches g.reaches
        obtain ⟨y,le,hy⟩ := DotConeDescent.rank_below_walk ht zs
        exact (hasRankRaw_unique r hy).le.trans le
      · unfold scan₂
        cases xs <;> simp [BOPath.scan,hE,l]
      · unfold scan₂
        cases xs with
        | nil => simp [BOPath.scan]; omega
        | cons i xs => rw [show ([] : List ℕ).length+(i::xs).length = xs.length+1 by simp,BOPath.scan.eq_def]; dsimp only; rw [if_neg (by omega),if_pos (by omega)]
    | cons j ys =>
      obtain ⟨Q,st,n'⟩ := n.tail
      rcases ih j Q st n' r with ⟨le,s⟩|⟨us,vs,rfl,nv,s⟩
      · exact .inl ⟨le,fun E hE xs => by rw [scan₂_long (by omega) st,scan₂_short (by omega) st]; exact s E hE xs⟩
      · exact .inr ⟨j::us,vs,rfl,nv,fun E hE xs => by rw [scan₂_long (by omega) st,scan₂_short (by omega) st]; exact s E hE xs⟩
theorem Gate.lift (g : Gate c P V) (n : Names V vs b) : ∃ us, Names P (us++vs) b ∧ ∀ E : Pat, E.length = c → ∀ xs, scan₂ E P xs (us++vs) = scan₂ E V xs vs ∧ scan₂ P E (us++vs) xs = scan₂ V E vs xs := by
  induction g with
  | here h => exact ⟨[],n,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | step l e h ih =>
    obtain ⟨i,Q,e⟩ := e
    obtain ⟨us,m,s⟩ := ih i Q e n
    refine ⟨i::us,?_,fun E hE xs => by rw [List.cons_append,scan₂_long (by omega) e,scan₂_short (by omega) e]; exact s E hE xs⟩
    obtain ⟨T,w,c',ht⟩ := m
    exact ⟨T,by simp [RawCallOrder.walk,e,w],c',ht⟩
/-- **The exact condition for two tapes.** `E` has `c` rows, `V` is the tape of `c` rows below the longer tape `F`. The scan is right between `E` and `F` if and only if it is right between `E` and `V`
and one of the ranks of `E`, `F` is at most the rank of `V`. -/
theorem cross_iff {z : O} (hE : E.length = c) (g : Gate c F V) (rE : HasRankRaw E x) (rF : HasRankRaw F y) (rV : HasRankRaw V z) : Cross E F ↔ (x ≤ z ∨ y ≤ z) ∧ Cross E V := by
  constructor
  · intro h
    refine ⟨?_,fun xs vs a b n m => ?_⟩
    · by_contra q
      rw [not_or,not_le,not_le] at q
      obtain ⟨xs,n⟩ := exists_name rE q.1
      obtain ⟨ys,m⟩ := exists_name rF q.2
      rcases g.split m rV with ⟨_,s⟩|⟨us,vs,_,m',_⟩
      · exact lt_irrefl _ ((h _ _ _ _ n m).1.mp (s E hE xs).1)
      · exact lt_irrefl _ (Names.lt m' rV)
    · obtain ⟨us,m',s⟩ := g.lift m
      have := h _ _ _ _ n m'
      rwa [(s E hE xs).1,(s E hE xs).2] at this
  · rintro ⟨le,h⟩ xs ys a b n m
    rcases g.split m rV with ⟨zb,s⟩|⟨us,vs,rfl,m',s⟩
    · have ab : a < b := by
        rcases le with le|le
        · exact (Names.lt n rE).trans_le (le.trans zb)
        · exact absurd (Names.lt m rF) (le.trans zb).not_gt
      rw [(s E hE xs).1,(s E hE xs).2]
      exact ⟨iff_of_true rfl ab,iff_of_false (by simp) ab.not_gt⟩
    · rw [(s E hE xs).1,(s E hE xs).2]
      exact h _ _ _ _ n m'
theorem Cross.symm (h : Cross P Q) : Cross Q P := fun xs ys a b n m => (h ys xs b a m n).symm

/-! ## Where the longer child gets down to the length of the shorter one -/

theorem completed_long (P : Pat) : P.length ≤ (completed P).length := by
  have : ∀ is : List ℕ, ∀ X : Pat, (∀ i ∈ is, i < X.length) → X.length ≤ (is.foldl (fun X i => fullcomp X (i+1)) X).length := by
    intro is
    induction is with
    | nil => exact fun _ _ => le_rfl
    | cons i is ih =>
      intro X h
      have l := RawStableSweep.full_length (P:=X) (h i List.mem_cons_self)
      have le : X.length ≤ (fullcomp X (i+1)).length := by omega
      exact le.trans (ih _ fun j m => (h j (List.mem_cons_of_mem _ m)).trans_le le)
  exact this _ P fun i m => by simpa using (List.mem_filter.mp m).1
theorem zero_two (c : Raw.case P = .zero) : P.length = 2 := by
  by_contra q
  unfold Raw.case at c
  rw [if_neg q] at c
  split at c
  · cases c
  unfold kind at c
  rw [if_neg q] at c
  split at c
  · cases c
  split at c
  · cases c
  split at c <;> cases c
theorem gate_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : Gate D.length P D := by
  have h := (ranked_iff_acc v).mp r
  clear r
  induction h with
  | intro P _ ih =>
    by_cases l : D.length = P.length
    · exact d.eq_of_length l ▸ .here rfl
    have le := d.length_le
    have g : D <+: P.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
    have nz : Raw.case P ≠ .zero := fun c => by
      exact absurd (zero_two c) (by omega)
    have ex : ∃ i Q, rawStep P i = some Q := by
      obtain ⟨Q,e,_⟩ := required_valid_call v (i:=0) (by cases c : Raw.case P <;> simp_all [CheckedRawCallOrder.needs])
      exact ⟨0,Q,e⟩
    exact .step (by omega) ex fun i Q e => ih Q ⟨i,e⟩ (raw_call_valid v e) (raw_stable v s ⟨i,e⟩) (g.trans (RawStablePrefixAccess.stable_step_prefix v s ⟨i,e⟩))
/-- The first rows of the completed form, as many as `P` has. -/
def cut (P : Pat) : Pat := (completed P).take P.length
/-- **Two cases, and no other.** `E` is unstable and a prefix of `F`, and no unstable limit tape is below `F`. Then `F` gets down to `E` itself, by taking rows away, or to the first rows of the completed form of `E`. -/
theorem gate_two : ∀ (N : ℕ) {F : Pat}, F.length ≤ N → Valid F → Ranked F → Tame F → Valid E → ¬ Stable E → E <+: F → Gate E.length F E ∨ Gate E.length F (cut E)
  | 0,F,l,v,_,_,_,_,_ => by have := v.base_len; omega
  | N+1,F,l,v,r,t,vE,u,p => by
    by_cases q : E.length = F.length
    · exact .inl (p.eq_of_length q ▸ .here rfl)
    have le := p.length_le
    have uF : ¬ Stable F := fun s => u (stable_prefix v s p)
    have p' : E <+: F.dropLast := List.prefix_of_prefix_length_le p (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)
    have down (c : Raw.case F = .del ∨ Raw.case F = .successor) : Gate E.length F E ∨ Gate E.length F (cut E) := by
      have e : rawStep F 0 = some F.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      have w : Reaches F F.dropLast := .call ⟨0,e⟩
      have one : ∀ i Q, rawStep F i = some Q → Q = F.dropLast := fun i Q h => by
        rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm
      exact (gate_two N (by rw [List.length_dropLast]; omega) (raw_call_valid v e) (w.ranked r) (t.step w) vE u p').imp
        (fun g => .step (by omega) ⟨0,_,e⟩ fun i Q h => one i Q h ▸ g) fun g => .step (by omega) ⟨0,_,e⟩ fun i Q h => one i Q h ▸ g
    cases c : Raw.case F with
    | zero => exact absurd (case_zero_stable v c) uF
    | limit => exact absurd (t F (.refl _) c) uF
    | del => exact down (.inl c)
    | successor => exact down (.inr c)
    | M =>
      obtain ⟨X,m⟩ := M_exists c
      have e : rawStep F 0 = some X := by simp [rawStep,c,m]
      have w : Reaches F X := .call ⟨0,e⟩
      have b := M_begin vE p (by omega) m
      have cl : (cut E).length = E.length := by rw [cut,List.length_take,Nat.min_eq_left (completed_long E)]
      have pc : cut E <+: X := (List.take_prefix _ _).trans b
      have g := gate_prefix (raw_call_valid v e) (RawStableSweep.M_stabilizes v m) (w.ranked r) pc (by rw [cl]; have := vE.base_len; omega)
      rw [cl] at g
      exact .inr (.step (by omega) ⟨0,_,e⟩ fun i Q h => by simp [rawStep,c,m] at h; exact h.2 ▸ g)

/-! ## One limit tape -/

/-- For a limit tape the scan is right if and only if it is right between any two children. -/
theorem fit_children {K : ℕ → Pat} (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) : Fit L ↔ ∀ m n, Cross (K m) (K n) := by
  rw [fit_cross,and_iff_right r]
  constructor
  · intro h m n xs ys a b n1 n2
    have := h (m::xs) (n::ys) a b (n1.cons (kid m)) (n2.cons (kid n))
    rwa [scan₂_both rfl (kid m) (kid n),scan₂_both rfl (kid n) (kid m)] at this
  · intro h xs ys a b n1 n2
    cases xs with
    | nil => have := n1.nil.1; rw [c] at this; cases this
    | cons m xs =>
      cases ys with
      | nil => have := n2.nil.1; rw [c] at this; cases this
      | cons n ys =>
        obtain ⟨A,e1,n1⟩ := n1.tail
        obtain ⟨B,e2,n2⟩ := n2.tail
        obtain rfl := Option.some.inj ((kid m).symm.trans e1)
        obtain rfl := Option.some.inj ((kid n).symm.trans e2)
        rw [scan₂_both rfl (kid m) (kid n),scan₂_both rfl (kid n) (kid m)]
        exact h m n xs ys a b n1 n2
/-- **The exact condition at a limit tape** with the children `K m`: the scan is right for `L` if and only if it is right for each child and, for `m < n`, between `K m` and the tape `V m n` with as many rows below `K n`,
and one of the ranks of `K m`, `K n` is at most that of `V m n`. -/
theorem limit_fit {K : ℕ → Pat} {V : ℕ → ℕ → Pat} {x : ℕ → O} {z : ℕ → ℕ → O} (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (rk : ∀ m, HasRankRaw (K m) (x m))
    (g : ∀ m n, m < n → Gate (K m).length (K n) (V m n)) (rv : ∀ m n, m < n → HasRankRaw (V m n) (z m n)) :
    Fit L ↔ (∀ m, Fit (K m)) ∧ ∀ m n, m < n → (x m ≤ z m n ∨ x n ≤ z m n) ∧ Cross (K m) (V m n) := by
  rw [fit_children c r kid]
  constructor
  · exact fun h => ⟨fun m => fit_cross.mpr ⟨⟨_,rk m⟩,h m m⟩,fun m n l => (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mp (h m n)⟩
  · rintro ⟨h1,h2⟩ m n
    rcases lt_trichotomy m n with l|rfl|l
    · exact (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mpr (h2 m n l)
    · exact (fit_cross.mp (h1 m)).2
    · exact ((cross_iff rfl (g n m l) (rk n) (rk m) (rv n m l)).mpr (h2 n m l)).symm

/-- **A sufficient condition.** If the longer children get down to the shorter ones by calls, and no unstable limit tape is below a child, then the scan is right for `L`, stable or not. -/
theorem fit_of_drop {K : ℕ → Pat} (v : Valid L) (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (g : ∀ m n, m < n → Gate (K m).length (K n) (K m)) : Fit L := by
  have w : ∀ m, Reaches L (K m) := fun m => .call ⟨m,kid m⟩
  choose x rk using fun m => (w m).ranked r
  have f : ∀ m, Fit (K m) := fun m => (Tried.of (raw_call_valid v (kid m)) ⟨_,rk m⟩ (t m)).fit
  exact (limit_fit c r kid rk g (z:=fun m _ => x m) fun m _ _ => rk m).mpr ⟨f,fun m n _ => ⟨.inl le_rfl,(fit_cross.mp (f m)).2⟩⟩
/-- **How a wrong answer arises.** If the shorter child `K m` and the longer child `K n` both have a rank above that of the tape `V` of the same length below `K n`, the scan is wrong at `L`. -/
theorem limit_unfit {A B : Pat} {z : O} (eA : rawStep L m = some A) (eB : rawStep L n = some B) (g : Gate A.length B V) (rA : HasRankRaw A x) (rB : HasRankRaw B y) (rV : HasRankRaw V z)
    (l1 : z < x) (l2 : z < y) : ¬ Fit L := by
  intro f
  refine not_or.mpr ⟨l1.not_ge,l2.not_ge⟩ ((cross_iff rfl g rA rB rV).mp ?_).1
  intro xs ys a b n1 n2
  have := (fit_cross.mp f).2 (m::xs) (n::ys) a b (n1.cons eA) (n2.cons eB)
  rwa [scan₂_both rfl eA eB,scan₂_both rfl eB eA] at this

theorem child_prefix (c : Raw.case L = .limit) {K : ℕ → Pat} (kid : ∀ m, rawStep L m = some (K m)) (h : m < n) : K m <+: K n := by
  have e : ∀ m, E L (m+1) = some (K m) := fun m => by have := kid m; simpa [rawStep,c] using this
  have one : ∀ m, K m <+: K (m+1) := fun m => by
    have h := e (m+1)
    rw [DotConeDescent.E_add,e m,Option.bind_some,Eiter] at h
    obtain ⟨R,h,h'⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h'
    have := RawPersistentPrefix.copied_preserves h
    rwa [List.dropLast_concat] at this
  induction n, h using Nat.le_induction with
  | base => exact one m
  | succ n _ ih => exact ih.trans (one n)
/-- **The exact condition for an unstable limit tape with no unstable limit tape below its children.** `x m` is the rank of the child `K m`. For `m < n` either the longer child gets down to the shorter one by taking rows away,
or `z`, the rank of `cut (K m)`, is not below both ranks and the scan is right between `K m` and `cut (K m)`, two tapes of the same length. -/
theorem simple_limit {K : ℕ → Pat} {x : ℕ → O} (v : Valid L) (c : Raw.case L = .limit) (u : ¬ Stable L) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (rk : ∀ m, HasRankRaw (K m) (x m)) :
    Fit L ↔ ∀ m n, m < n → Gate (K m).length (K n) (K m) ∨ ∃ z, HasRankRaw (cut (K m)) z ∧ (x m ≤ z ∨ x n ≤ z) ∧ Cross (K m) (cut (K m)) := by
  have w : ∀ m, Reaches L (K m) := fun m => .call ⟨m,kid m⟩
  have vk : ∀ m, Valid (K m) := fun m => raw_call_valid v (kid m)
  have uk : ∀ m, ¬ Stable (K m) := fun m s => dropLast_unstable c u (stable_prefix (vk m) s (RawPersistentPrefix.expansion_preserves (by have := kid m; simpa [rawStep,c] using this : E L (m+1) = some (K m))))
  have f : ∀ m, Fit (K m) := fun m => (Tried.of (vk m) ⟨_,rk m⟩ (t m)).fit
  have two : ∀ m n, m < n → Gate (K m).length (K n) (K m) ∨ Gate (K m).length (K n) (cut (K m)) := fun m n h => gate_two _ le_rfl (vk n) ⟨_,rk n⟩ (t n) (vk m) (uk m) (child_prefix c kid h)
  rw [fit_children c r kid]
  constructor
  · intro h m n l
    refine (two m n l).imp id fun g => ?_
    obtain ⟨z,hz⟩ := (((w n).trans g.reaches)).ranked r
    exact ⟨z,hz,(cross_iff rfl g (rk m) (rk n) hz).mp (h m n)⟩
  · intro h
    have up : ∀ m n, m < n → Cross (K m) (K n) := fun m n l => by
      have drop (g : Gate (K m).length (K n) (K m)) : Cross (K m) (K n) := (cross_iff rfl g (rk m) (rk n) (rk m)).mpr ⟨.inl le_rfl,(fit_cross.mp (f m)).2⟩
      rcases h m n l with g|⟨z,hz,q⟩
      · exact drop g
      · rcases two m n l with g|g
        · exact drop g
        · exact (cross_iff rfl g (rk m) (rk n) hz).mpr q
    intro m n
    rcases lt_trichotomy m n with l|rfl|l
    · exact up m n l
    · exact (fit_cross.mp (f m)).2
    · exact (up n m l).symm

/-! ## A root that fails the test and is harmless -/

abbrev pR (n : ℕ) : Row × ℕ := ([1,n,n+1,n+2],1)
theorem case_pR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[pR n]) = .del := by
  refine case_del (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) ?_
  rw [last_call (i:=n) (j:=n+1) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)]
  have : ((P++[sR n]).drop (n-1)).take (n+1-n) = [sR n] := by
    rw [List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
  rw [this,optMap_none]
  · rfl
  have a1 : 2 < n := by omega
  have z1 : 2 ≠ n := by omega
  have z2 : n ≠ 0 := by omega
  have z3 : n ≠ 1 := by omega
  simp [ap,optMap,apEntry,fromEnd,a1,z1,z2,z3]
/-- `k` blocks of three rows, each of them taken away by calls. -/
def dT : ℕ → Pat
  | 0 => base
  | k+1 => dT k++[sR (3*k+3),pR (3*k+3),rR (3*k+3)]
theorem dT_len : ∀ k, (dT k).length = 3*k+2
  | 0 => rfl
  | k+1 => by rw [dT,List.length_append,dT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem dT_base : ∀ k, base <+: dT k
  | 0 => List.prefix_rfl
  | k+1 => (dT_base k).trans (List.prefix_append ..)
theorem dT_valid : ∀ k, Valid (dT k)
  | 0 => valid_base
  | k+1 => by
    have l := dT_len k
    have a := valid_snoc (dT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
    have b := valid_snoc a (r:=pR (3*k+3)) (by
      rw [List.length_append,List.length_singleton,l]
      refine ⟨by simp [RawOrderedCopy.Increasing],by simp,by simp [fromEnd],by simp [fromEnd],by simp [StepAllowed]⟩)
    have c := valid_snoc b (r:=rR (3*k+3)) (by rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton,l]; exact at_rR (by omega))
    simpa [dT] using c
theorem dT_split (k : ℕ) : dT (k+1) = dT k++[sR (3*k+3)]++[pR (3*k+3)]++[rR (3*k+3)] := by simp [dT]
/-- The three calls that take a block away. -/
theorem dT_calls (k : ℕ) : Raw.case (dT (k+1)) = .del ∧ Raw.case (dT k++[sR (3*k+3)]++[pR (3*k+3)]) = .del ∧ Raw.case (dT k++[sR (3*k+3)]) = .successor := by
  have l := dT_len k
  have b := dT_base k
  refine ⟨?_,case_pR (by omega) (by omega),case_sR b (by omega)⟩
  rw [dT_split]
  exact case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
theorem dT_rank : ∀ k, HasRankRaw (dT k) ((k : ℕ) : O)
  | 0 => by simpa using HasRankRaw.zero (p:=dT 0) rfl
  | k+1 => by
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    refine .del c1 ?_
    rw [dT_split,List.dropLast_concat]
    refine .del c2 ?_
    rw [List.dropLast_concat]
    have := HasRankRaw.succ c3 (by rw [List.dropLast_concat]; exact dT_rank k)
    push_cast; exact this
theorem gate_drop (c : Raw.case P = .del ∨ Raw.case P = .successor) (l : N < P.length) (g : Gate N P.dropLast V) : Gate N P V := by
  have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
  refine .step l ⟨0,_,e⟩ fun i Q h => ?_
  have : Q = P.dropLast := by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm
  exact this ▸ g
theorem dT_gate (j : ℕ) : ∀ k, j ≤ k → Gate (dT j).length (dT k) (dT j)
  | k,h => by
    rcases h.eq_or_lt with rfl|h
    · exact .here rfl
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    have lj := dT_len j
    have lk := dT_len k
    refine gate_drop (.inl c1) (by rw [dT_len,dT_len]; omega) ?_
    rw [dT_split,List.dropLast_concat]
    refine gate_drop (.inl c2) (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rw [List.dropLast_concat]
    refine gate_drop (.inr c3) (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rw [List.dropLast_concat]
    exact dT_gate j k (by omega)
theorem dT_tame : ∀ k, Tame (dT k)
  | 0 => stable_tame valid_base (case_zero_stable valid_base rfl)
  | k+1 => by
    obtain ⟨c1,c2,c3⟩ := dT_calls k
    have go : ∀ {P : Pat}, (Raw.case P = .del ∨ Raw.case P = .successor) → Tame P.dropLast → Tame P := fun {P} c t => by
      have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      exact (tame_drop e (fun i R h => by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm) (by rcases c with c|c <;> rw [c] <;> decide)).mpr t
    refine go (.inl c1) ?_
    rw [dT_split,List.dropLast_concat]
    refine go (.inl c2) ?_
    rw [List.dropLast_concat]
    refine go (.inr c3) ?_
    rw [List.dropLast_concat]
    exact dT_tame k
theorem dT_add (k : ℕ) : ∀ j, dT k++((dT j).drop 2).map (sh (3*k)) = dT (k+j)
  | 0 => by simp [dT,base]
  | j+1 => by
    have l := dT_len j
    rw [dT,List.drop_append_of_le_length (by omega),List.map_append,← List.append_assoc,dT_add k j,← Nat.add_assoc,dT]
    congr 1
    have a0 : ¬ 3*j+3 < 3 := by omega
    have a1 : ¬ 3*j+3+1 < 3 := by omega
    have a2 : ¬ 3*j+3+2 < 3 := by omega
    have a3 : ¬ 3*j+3+3 < 3 := by omega
    simp [sh,a0,a1,a2,a3]; omega
theorem step_dT (k : ℕ) : Estep 3 (dT k) = some (dT (k+k)) := by
  have l := dT_len k
  unfold Estep
  rw [last_call (i:=3) (j:=(dT k).length+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) le_rfl]
  rw [List.take_of_length_le (by rw [List.length_drop]; omega),show 3-1 = 2 from rfl,← dT_add k k]
  rw [optMap_eq_map (g:=sh (3*k))]
  · rfl
  intro r m
  have key : ∀ x ∈ r.1, x ≤ (dT k).length+1 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rw' := (dT_valid k).rows i hi
    exact (rw'.entry_le hx).trans (by omega)
  have : ap r.1 [3,(dT k).length+1,(dT k).length+2] 1 = some (r.1.map fun x => if x < 3 then x else x+3*k) := by
    unfold ap
    rw [if_neg (by simp [fromEnd])]
    refine optMap_eq_map fun x hx => ?_
    have q := key x hx
    have n1 : ¬ (dT k).length+1 < x := by omega
    by_cases x3 : x < 3
    · simp [apEntry,fromEnd,n1,x3]
    · simp [apEntry,fromEnd,n1,x3]; omega
  rw [this]; rfl
theorem iter_dT : ∀ m k, Eiter 3 m (dT k) = some (dT (k*2^m))
  | 0,k => by simp [Eiter]
  | m+1,k => by
    rw [Eiter,step_dT k,Option.bind_some,iter_dT m (k+k)]
    congr 2; rw [pow_succ]; ring
/-- **The harmless root**: six rows. -/
def harmR : Pat := dT 1++[([0,1,2,3,6,7],3)]
theorem harmR_case : Raw.case harmR = .limit := by decide +kernel
theorem harmR_call (m : ℕ) : rawStep harmR m = some (dT (2^(m+1))) := by
  simp only [rawStep,harmR_case]
  have := iter_dT (m+1) 1
  rw [one_mul] at this
  rw [← this]; rfl
theorem harmR_valid : Valid harmR := valid_iff_syntax.mpr (by decide +kernel)
theorem harmR_rank : HasRankRaw harmR ω := by
  have r := HasRankRaw.lim (p:=harmR) (fun m => ((2^(m+1) : ℕ) : O)) (fun m => dT (2^(m+1))) harmR_case
    (fun m => by have := harmR_call m; simpa only [rawStep,harmR_case] using this) fun m => dT_rank _
  have e : (⨆ m, ((2^(m+1) : ℕ) : O)) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le
    · refine omega0_le.mpr fun n => le_trans ?_ (Ordinal.le_iSup _ n)
      have : n < 2^n := Nat.lt_two_pow_self
      exact_mod_cast (by rw [pow_succ]; omega : n ≤ 2^(n+1))
  rwa [e] at r
/-- **The answer to the first question is no.** This root has six rows and rank `ω`, so it has names for all natural numbers; it is an unstable limit tape and fails the test; and the scan is right for all its names. -/
theorem harmless : Valid harmR ∧ HasRankRaw harmR ω ∧ harmR.length = 6 ∧ tameB harmR.length harmR = false ∧ Fit harmR := by
  refine ⟨harmR_valid,harmR_rank,rfl,by decide +kernel,?_⟩
  exact fit_of_drop harmR_valid harmR_case ⟨_,harmR_rank⟩ harmR_call (fun m => dT_tame _) fun m n l => dT_gate _ _ (Nat.pow_le_pow_right (by omega) (by omega))
/-- **With fewer rows there is no harmless root with names**: a valid ranked root with at most five rows that fails the test and has a name is one of the two roots of `five_not_fit`. -/
theorem least_harmless (v : Valid P) (l : P.length ≤ 5) (t : tameB P.length P = false) (n : Names P xs a) : ¬ Fit P := by
  have m := (eight_iff v l).mp t
  simp only [eightF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at m
  obtain ⟨Q,w,c,_⟩ := n
  rcases m with (rfl|rfl)|⟨q,hq,e⟩
  · exact five_not_fit.1
  · exact five_not_fit.2
  · rcases e with rfl|rfl
    · exact absurd c (six_free q hq 3 (by simp) Q (walk_reaches w))
    · exact absurd c (six_free q hq 4 (by simp) Q (walk_reaches w))

/-- The finite check for `sound_not_needed`. -/
def patternSyntaxB (r : Row × ℕ) (c : ℕ) : Bool :=
  let P := rootG r c++[sR 6]
  let A := (rawStep (rootG r c) 0).getD []
  let X := (M A).getD []
  OmegaLinedSeeds.patternSyntax P && decide (Raw.case P = .successor) && decide (P.length = 6) && decide (Raw.case (rootG r c) = .limit) && decide (stableOK (rootG r c) = false) &&
    decide (rawStep (rootG r c) 0 = some A ∧ Raw.case A = .M ∧ M A = some X ∧ ¬ A.dropLast <+: X)

/-! ## The exact condition for every root -/

theorem Cross.down (h : Cross P Q) (e : rawStep P i = some A) (f : rawStep Q j = some B) (l : P.length = Q.length) : Cross A B := fun xs ys a b n m => by
  have := h (i::xs) (j::ys) a b (n.cons e) (m.cons f)
  rwa [scan₂_both l e f,scan₂_both l.symm f e] at this
theorem Fit.child (h : Fit P) (e : rawStep P i = some Q) : Fit Q := fit_cross.mpr ⟨(Reaches.call ⟨i,e⟩).ranked h.ranked,(fit_cross.mp h).2.down e e rfl⟩
theorem Fit.reach (h : Fit P) (w : Reaches P Q) : Fit Q := by
  induction w with
  | refl => exact h
  | tail _ e ih => obtain ⟨_,e⟩ := e; exact ih (h.child e)
/-- A tape whose calls all give one tape: the scan goes over to it. -/
theorem Fit.up (r : Ranked P) (e : rawStep P 0 = some Q) (one : ∀ i R, rawStep P i = some R → R = Q) (h : Fit Q) : Fit P := by
  refine fit_cross.mpr ⟨r,fun xs ys a b n m => ?_⟩
  cases xs with
  | nil =>
    cases ys with
    | nil => obtain rfl := Names.unique n m; simp [scan₂,BOPath.scan]
    | cons j ys =>
      have l := after_step n m
      have c := n.nil.1
      exact ⟨iff_of_false (by simp [scan₂,BOPath.scan]) l.not_gt,iff_of_true (by simp [scan₂,BOPath.scan,BOPath.drops,c]) l⟩
  | cons i xs =>
    cases ys with
    | nil =>
      have l := after_step m n
      have c := m.nil.1
      exact ⟨iff_of_true (by simp [scan₂,BOPath.scan,BOPath.drops,c]) l,iff_of_false (by simp [scan₂,BOPath.scan]) l.not_gt⟩
    | cons j ys =>
      obtain ⟨A,e1,n⟩ := n.tail
      obtain ⟨B,e2,m⟩ := m.tail
      obtain rfl := one _ _ e1
      obtain rfl := one _ _ e2
      rw [scan₂_both rfl e1 e2,scan₂_both rfl e2 e1]
      exact (fit_cross.mp h).2 _ _ _ _ n m
/-- **The exact condition**, for every valid ranked root: the scan is right if and only if it is right between any two children of each unstable limit tape that is reached. -/
theorem fit_iff (v : Valid P) (r : Ranked P) : Fit P ↔ ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, rawStep Q i = some A → rawStep Q j = some B → i < j → Cross A B := by
  constructor
  · intro h Q w _ _ i j A B e f _
    exact (fit_cross.mp (h.reach w)).2.down e f rfl
  · have h := (ranked_iff_acc v).mp r
    induction h with
    | intro P _ ih =>
      intro H
      have kid : ∀ {i Q}, rawStep P i = some Q → Fit Q := fun {i Q} e =>
        ih Q ⟨i,e⟩ (raw_call_valid v e) ((Reaches.call ⟨i,e⟩).ranked r) fun T w => H T ((Reaches.call ⟨i,e⟩).trans w)
      by_cases s : Stable P
      · exact (Tried.stable ⟨v,s,r⟩).fit
      cases c : Raw.case P with
      | zero => exact absurd (case_zero_stable v c) s
      | limit =>
        have ch : ∀ m, ∃ K, rawStep P m = some K := fun m => (required_valid_call v (i:=m) (by simp [CheckedRawCallOrder.needs,c])).imp fun _ h => h.1
        choose K hK using ch
        refine (fit_children c r hK).mpr fun m n => ?_
        rcases lt_trichotomy m n with l|rfl|l
        · exact H P (.refl _) c s m n _ _ (hK m) (hK n) l
        · exact (fit_cross.mp (kid (hK m))).2
        · exact (H P (.refl _) c s n m _ _ (hK n) (hK m) l).symm
      | del | successor =>
        have e : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
        exact .up r e (fun i R h => by simp [rawStep,c] at h; exact h.2.symm) (kid e)
      | M =>
        obtain ⟨X,m⟩ := M_exists c
        have e : rawStep P 0 = some X := by simp [rawStep,c,m]
        exact .up r e (fun i R h => by simp [rawStep,c,m] at h; exact h.2.symm) (kid e)
/-- **The condition of `sound_compare` is not necessary**, not even at roots with names: this holds for the six roots `rootG r c` with one successor row more, if they have a rank
(they have one under a normal measure). A call by rule 5 below them changes an earlier row, and the scan is right. -/
theorem sound_not_needed (hr : r ∈ threeF) (hc : c ∈ [3,4]) (rk : Ranked (rootG r c)) :
    let P := rootG r c++[sR 6]
    Valid P ∧ Ranked P ∧ P.length = 6 ∧ (∃ xs a, Names P xs a) ∧ Fit P ∧ ¬ Sound P := by
  intro P
  have go : Valid P ∧ Raw.case P = .successor ∧ P.length = 6 ∧ Raw.case (rootG r c) = .limit ∧ stableOK (rootG r c) = false ∧
      (∃ A X, rawStep (rootG r c) 0 = some A ∧ Raw.case A = .M ∧ M A = some X ∧ ¬ A.dropLast <+: X) := by
    simp only [threeF,List.mem_cons,List.not_mem_nil,or_false] at hr hc
    have key : ∀ r ∈ threeF, ∀ c ∈ [3,4], patternSyntaxB r c = true := by decide +kernel
    have := key r (by simpa [threeF] using hr) c (by simpa using hc)
    simp only [patternSyntaxB,Bool.and_eq_true,decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := this
    exact ⟨valid_iff_syntax.mpr h1,h2,h3,h4,h5,_,_,h6⟩
  obtain ⟨v,cs,l,cl,u,A,X,eA,cA,mA,np⟩ := go
  have dl : P.dropLast = rootG r c := List.dropLast_concat
  have st : rawStep P 0 = some (rootG r c) := by simp only [rawStep,cs]; rw [← dl]; rfl
  obtain ⟨x,hx⟩ := rk
  have vG := raw_call_valid v st
  refine ⟨v,⟨_,.succ cs (by rwa [dl])⟩,l,⟨[],x,P,rfl,cs,by rwa [dl]⟩,(Fit.free ⟨x,hx⟩ (six_free r hr c hc)).snoc cs,fun s => ?_⟩
  rcases s _ (.call ⟨0,st⟩) cl with s|k
  · have := (stableOK_iff vG).mpr s; rw [u] at this; cases this
  · exact np (k A X (.call ⟨0,eA⟩) cA mA)

/-! ## A finite certificate for equal ranks -/

/-- A call by rule 1 or rule 3 comes next: it does not change the rank. -/
def quiet (P : Pat) : Bool := decide (Raw.case P = .M ∨ Raw.case P = .del)
def next (P : Pat) : Pat := (rawStep P 0).getD []
theorem quiet_step (h : quiet P = true) : rawStep P 0 = some (next P) := by
  rcases (decide_eq_true_eq.mp h) with c|c
  · obtain ⟨Q,m⟩ := M_exists c
    simp [next,rawStep,c,m]
  · simp [next,rawStep,c]
theorem quiet_only (h : quiet P = true) (e : rawStep P i = some Q) : i = 0 ∧ Q = next P := by
  have s := quiet_step h
  have : i = 0 := by rcases (decide_eq_true_eq.mp h) with c|c <;> · simp [rawStep,c] at e; exact e.1
  subst this
  exact ⟨rfl,(Option.some.inj (s.symm.trans e)).symm⟩
theorem quiet_rank (h : quiet P = true) : HasRankRaw P a ↔ HasRankRaw (next P) a := by
  have s := quiet_step h
  rcases (decide_eq_true_eq.mp h) with c|c
  · have m : M P = some (next P) := by simpa [rawStep,c] using s
    constructor
    · intro r
      cases r with
      | trans _ m' r => exact Option.some.inj (m'.symm.trans m) ▸ r
      | zero c' | del c' _ | succ c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
    · exact .trans c m
  · have m : P.dropLast = next P := by simpa [rawStep,c] using s
    constructor
    · intro r
      cases r with
      | del _ r => exact m ▸ r
      | zero c' | trans c' _ _ | succ c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
    · intro r; exact .del c (m ▸ r)
theorem succ_rank (c : Raw.case P = .successor) (r : HasRankRaw P a) : ∃ b, HasRankRaw P.dropLast b ∧ a = b+1 := by
  cases r with
  | succ _ r => exact ⟨_,r,rfl⟩
  | zero c' | trans c' _ _ | del c' _ | lim _ _ c' _ _ => rw [c] at c'; cases c'
/-- **The certificate**: equal tapes; calls by rules 1 and 3 on either side; two successor tapes with certified predecessors. -/
def sameB : ℕ → Pat → Pat → Bool
  | 0,P,Q => decide (P = Q)
  | k+1,P,Q => if P = Q then true else if quiet P then sameB k (next P) Q else if quiet Q then sameB k P (next Q)
      else if Raw.case P = .successor ∧ Raw.case Q = .successor then sameB k P.dropLast Q.dropLast else false
theorem sameB_rank : ∀ (k : ℕ) {P Q : Pat} {a : O}, sameB k P Q = true → (HasRankRaw P a ↔ HasRankRaw Q a)
  | 0,P,Q,a,h => by rw [decide_eq_true_eq.mp h]
  | k+1,P,Q,a,h => by
    rw [sameB] at h
    split at h
    · rename_i e; rw [e]
    split at h
    · rename_i q; exact (quiet_rank q).trans (sameB_rank k h)
    split at h
    · rename_i q; exact (sameB_rank k h).trans (quiet_rank q).symm
    split at h
    · rename_i c
      constructor <;> intro r
      · obtain ⟨b,r',rfl⟩ := succ_rank c.1 r; exact .succ c.2 ((sameB_rank k h).mp r')
      · obtain ⟨b,r',rfl⟩ := succ_rank c.2 r; exact .succ c.1 ((sameB_rank k h).mpr r')
    · cases h
/-- The same name on the other side. -/
def carry : ℕ → Pat → Pat → List ℕ → List ℕ
  | 0,_,_,xs => xs
  | k+1,P,Q,xs => if P = Q then xs else if quiet P then carry k (next P) Q xs.tail else if quiet Q then 0::carry k P (next Q) xs
      else match xs with
        | [] => []
        | _::xs => 0::carry k P.dropLast Q.dropLast xs
theorem carry_names : ∀ (k : ℕ) {P Q : Pat} {xs : List ℕ} {a : O}, sameB k P Q = true → Names P xs a → Names Q (carry k P Q xs) a
  | 0,P,Q,xs,a,h,n => by obtain rfl := decide_eq_true_eq.mp h; exact n
  | k+1,P,Q,xs,a,h,n => by
    rw [sameB] at h
    unfold carry
    split
    · rename_i e; exact e ▸ n
    rename_i e
    rw [if_neg e] at h
    split
    · rename_i q
      rw [if_pos q] at h
      cases xs with
      | nil =>
        have c := n.nil.1
        rcases (decide_eq_true_eq.mp q) with d|d <;> · rw [c] at d; cases d
      | cons i xs =>
        obtain ⟨R,st,n⟩ := n.tail
        obtain ⟨_,rfl⟩ := quiet_only q st
        exact carry_names k h n
    rename_i q
    rw [if_neg q] at h
    split
    · rename_i q'
      rw [if_pos q'] at h
      exact (carry_names k h n).cons (quiet_step q')
    rename_i q'
    rw [if_neg q'] at h
    split at h
    · rename_i c
      cases xs with
      | nil =>
        obtain ⟨T,w,c',r⟩ := n
        obtain rfl := Option.some.inj w
        exact ⟨Q,rfl,c.2,(sameB_rank k h).mp r⟩
      | cons i xs =>
        obtain ⟨R,st,n⟩ := n.tail
        have : R = P.dropLast := by simp [rawStep,c.1] at st; exact st.2.symm
        subst this
        exact (carry_names k h n).cons (by simp [rawStep,c.2])
    · cases h

/-! ## The new comparison -/

/-- The number `z` holds the fuel and an address from `B` of a tape with the certified rank of `A`. -/
def hitB (A B : Pat) (z : ℕ) : Bool :=
  match pathOf z with
  | [] => false
  | f::ws => match RawCallOrder.walk rawStep B ws with
    | none => false
    | some W => sameB f A W
def shift (A B : Pat) (z : ℕ) (xs : List ℕ) : List ℕ :=
  match pathOf z with
  | [] => xs
  | f::ws => ws++carry f A ((RawCallOrder.walk rawStep B ws).getD []) xs
theorem shift_names (h : hitB A B z = true) (n : Names A xs a) : Names B (shift A B z xs) a := by
  unfold hitB at h
  unfold shift
  split at h
  · cases h
  rename_i f ws e
  try rw [e]
  try dsimp only
  split at h
  · cases h
  rename_i W w
  rw [w,Option.getD_some]
  obtain ⟨T,w',c,r⟩ := carry_names f h n
  refine ⟨T,?_,c,r⟩
  rw [walk_append,w]; exact w'
/-- **The new comparison** of two addresses from one root, with fuel; `none`: no answer yet. At a stable tape it is the old scan. At other tapes equal calls are made together;
where the addresses part, a tape with the certified rank of one child is looked for below the other child, the address is carried over, and the comparison goes on there. -/
def ncmp : ℕ → Pat → List ℕ → List ℕ → Option Bool
  | 0,_,_,_ => none
  | k+1,P,xs,ys => if stableOK P then some (scan₂ P P xs ys) else
    match xs,ys with
    | [],_ => some false
    | _::_,[] => some true
    | i::xs,j::ys =>
      if i = j then ncmp k ((rawStep P i).getD []) xs ys else
      let A := (rawStep P i).getD []
      let B := (rawStep P j).getD []
      match (List.range k).find? fun z => hitB A B z || hitB B A z with
      | none => none
      | some z => if hitB A B z then ncmp k B (shift A B z xs) ys else ncmp k A xs (shift B A z ys)
/-- **Every answer is right**, at every valid ranked root. -/
theorem ncmp_sound : ∀ (k : ℕ) {P : Pat} {xs ys : List ℕ} {a b : O} {t : Bool}, Valid P → Ranked P → Names P xs a → Names P ys b → ncmp k P xs ys = some t → (t = true ↔ a < b)
  | 0,P,xs,ys,a,b,t,v,r,n,m,h => by cases h
  | k+1,P,xs,ys,a,b,t,v,r,n,m,h => by
    unfold ncmp at h
    split at h
    · rename_i s
      obtain rfl := Option.some.inj h
      have q : Ready P := ⟨v,(stableOK_iff v).mp s,r⟩
      exact BOPath.Successor.earlier_iff q n m
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj h
      exact iff_of_false (by simp) (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    | cons i xs =>
      cases ys with
      | nil => obtain rfl := Option.some.inj h; exact iff_of_true rfl (after_step m n)
      | cons j ys =>
        obtain ⟨A,e,n'⟩ := n.tail
        obtain ⟨B,f,m'⟩ := m.tail
        have vA := raw_call_valid v e
        have vB := raw_call_valid v f
        have rA : Ranked A := (.call ⟨_,e⟩ : Reaches P A).ranked r
        have rB : Ranked B := (.call ⟨_,f⟩ : Reaches P B).ranked r
        dsimp only at h
        rw [e,f,Option.getD_some,Option.getD_some] at h
        split at h
        · rename_i ij
          subst ij
          obtain rfl := Option.some.inj (e.symm.trans f)
          exact ncmp_sound k vA rA n' m' h
        split at h
        · cases h
        rename_i z hz
        have hit := List.find?_some hz
        rw [Bool.or_eq_true] at hit
        split at h
        · rename_i q; exact ncmp_sound k vB rB (shift_names q n') m' h
        · rename_i q; exact ncmp_sound k vA rA n' (shift_names (hit.resolve_left q) m') h

/-! ## Where it always answers -/

/-- For any two children of an unstable limit tape below `P` a certificate exists in one of the two directions. -/
def Law (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i j A B, i ≠ j → rawStep Q i = some A → rawStep Q j = some B → ∃ z, hitB A B z = true ∨ hitB B A z = true
theorem Law.step (h : Law P) (w : Reaches P Q) : Law Q := fun _ u => h _ (w.trans u)
theorem ncmp_total (v : Valid P) (r : Ranked P) (h : Law P) : ∀ {xs ys : List ℕ} {a b : O}, Names P xs a → Names P ys b → ∃ N, ∀ k, N ≤ k → ∃ t, ncmp k P xs ys = some t := by
  have ac := (ranked_iff_acc v).mp r
  clear r
  induction ac with
  | intro P _ ih =>
    intro xs ys a b n m
    by_cases s : stableOK P = true
    · refine ⟨1,fun k hk => ?_⟩
      obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact ⟨_,by unfold ncmp; rw [if_pos s]⟩
    cases xs with
    | nil =>
      refine ⟨1,fun k hk => ?_⟩
      obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact ⟨false,by unfold ncmp; rw [if_neg s]⟩
    | cons i xs =>
      cases ys with
      | nil =>
        refine ⟨1,fun k hk => ?_⟩
        obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        exact ⟨true,by unfold ncmp; rw [if_neg s]⟩
      | cons j ys =>
        obtain ⟨A,e,n'⟩ := n.tail
        obtain ⟨B,f,m'⟩ := m.tail
        by_cases ij : i = j
        · subst ij
          obtain rfl := Option.some.inj (e.symm.trans f)
          obtain ⟨N,hN⟩ := ih A ⟨_,e⟩ (raw_call_valid v e) (h.step (.call ⟨_,e⟩)) n' m'
          refine ⟨N+1,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          exact ⟨t,by unfold ncmp; rw [if_neg s]; dsimp only; rw [if_pos rfl,e]; exact ht⟩
        have lim : Raw.case P = .limit := by
          cases c : Raw.case P with
          | limit => rfl
          | zero => simp [rawStep,c] at e
          | del | successor | M => simp [rawStep,c] at e f; omega
        have ex := h P (.refl _) lim (fun q => s ((stableOK_iff v).mpr q)) i j A B ij e f
        classical
        have ex' : ∃ z, (hitB A B z || hitB B A z) = true := by simpa only [Bool.or_eq_true] using ex
        have fnd : ∀ k, Nat.find ex' < k → (List.range k).find? (fun z => hitB A B z || hitB B A z) = some (Nat.find ex') := fun k hk => by
          rw [List.find?_range_eq_some]
          exact ⟨Nat.find_spec ex',List.mem_range.mpr hk,fun j hj => by simpa using Nat.find_min ex' hj⟩
        have sp := Nat.find_spec ex'
        rw [Bool.or_eq_true] at sp
        generalize Nat.find ex' = z at fnd sp
        by_cases q : hitB A B z = true
        · obtain ⟨N,hN⟩ := ih B ⟨_,f⟩ (raw_call_valid v f) (h.step (.call ⟨_,f⟩)) (shift_names q n') m'
          refine ⟨N+z+2,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          refine ⟨t,?_⟩
          unfold ncmp; rw [if_neg s]; dsimp only; rw [if_neg ij,e,f]
          simp only [Option.getD_some]
          rw [fnd k (by omega)]
          simp only [q,if_true]; exact ht
        · obtain ⟨N,hN⟩ := ih A ⟨_,e⟩ (raw_call_valid v e) (h.step (.call ⟨_,e⟩)) n' (shift_names (sp.resolve_left q) m')
          refine ⟨N+z+2,fun k hk => ?_⟩
          obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
          obtain ⟨t,ht⟩ := hN k (by omega)
          refine ⟨t,?_⟩
          unfold ncmp; rw [if_neg s]; dsimp only; rw [if_neg ij,e,f]
          simp only [Option.getD_some]
          rw [fnd k (by omega)]
          simp only [q]; exact ht

/-! ## Canonical names from any comparison that is right -/

/-- `cmp` orders the names of `P` as their ranks. -/
structure Right (P : Pat) (cmp : ℕ → ℕ → Bool) : Prop where
  ranked : Ranked P
  lt : ∀ {m n : ℕ} {a b : O}, names P m a → names P n b → (cmp m n = true ↔ a < b)
def matchBy (P : Pat) (cmp : ℕ → ℕ → Bool) (m n : ℕ) := live P m && !cmp m n && !cmp n m
/-- The least number of an address with the same rank. -/
def canonBy (P : Pat) (cmp : ℕ → ℕ → Bool) (n : ℕ) := (List.range (n+1)).findIdx fun m => matchBy P cmp m n
def goodBy (P : Pat) (cmp : ℕ → ℕ → Bool) (n : ℕ) := live P n && decide (canonBy P cmp n = n)
def CodeBy (P : Pat) (cmp : ℕ → ℕ → Bool) := {n // goodBy P cmp n = true}
def precBy (P : Pat) (cmp : ℕ → ℕ → Bool) (i j : CodeBy P cmp) : Prop := cmp i.val j.val = true
instance (P : Pat) (cmp : ℕ → ℕ → Bool) : DecidableRel (precBy P cmp) := fun i j => inferInstanceAs (Decidable (cmp i.val j.val = true))
/-- The earlier notion is the instance of the scan. -/
theorem fit_right : Fit P ↔ Right P (earlierAt P) := ⟨fun h => ⟨h.ranked,h.lt⟩,fun h => ⟨h.ranked,h.lt⟩⟩
namespace Right
variable {cmp : ℕ → ℕ → Bool}
theorem live_iff (h : Right P cmp) : live P n = true ↔ ∃ a, names P n a := live_of_ranked h.ranked
theorem match_iff (h : Right P cmp) (t : names P n a) : matchBy P cmp m n = true ↔ names P m a := by
  simp only [matchBy,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,l⟩,q⟩
    obtain ⟨b,r⟩ := h.live_iff.mp v
    have eq : b = a := le_antisymm (le_of_not_gt fun d => q ((h.lt t r).mpr d)) (le_of_not_gt fun d => l ((h.lt r t).mpr d))
    exact eq ▸ r
  intro r
  exact ⟨⟨h.live_iff.mpr ⟨_,r⟩,fun e => lt_irrefl a ((h.lt r t).mp e)⟩,fun e => lt_irrefl a ((h.lt t r).mp e)⟩
theorem least_canon (h : Right P cmp) (t : names P n a) : least P (canonBy P cmp n) a := by
  classical
  have e : ∃ m, names P m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canonBy P cmp n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l => Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩
theorem good_iff (h : Right P cmp) : goodBy P cmp n = true ↔ ∃ a, least P n a := by
  rw [goodBy,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩
theorem least_of_good (h : Right P cmp) (v : goodBy P cmp n = true) (t : names P n a) : least P n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact Names.unique u.1 t ▸ u
/-- Every ordinal below the rank has exactly one accepted name, and no other ordinal has one. -/
theorem exact (h : Right P cmp) (r : HasRankRaw P a) : (∃! n, goodBy P cmp n = true ∧ names P n b) ↔ b < a := by
  constructor
  · rintro ⟨n,⟨_,t⟩,_⟩
    exact Names.lt t r
  intro l
  obtain ⟨n,u⟩ := (named r).mpr l
  have t := h.least_canon u
  exact ⟨_,⟨h.good_iff.mpr ⟨_,t⟩,t.1⟩,fun _ v => least_unique (h.least_of_good v.1 v.2) t⟩
noncomputable def val (h : Right P cmp) (i : CodeBy P cmp) : O := (h.good_iff.mp i.property).choose
theorem rep (h : Right P cmp) (i : CodeBy P cmp) : least P i.val (h.val i) := (h.good_iff.mp i.property).choose_spec
/-- **The accepted names with the comparison are the ordinals below the rank.** -/
noncomputable def iso (h : Right P cmp) (r : HasRankRaw P a) : precBy P cmp ≃r ((· < ·) : Set.Iio a → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i => ⟨h.val i,Names.lt (h.rep i).1 r⟩) (by
    constructor
    · intro i j e
      have q : h.val i = h.val j := congrArg Subtype.val e
      exact Subtype.ext (least_unique (h.rep i) (by rw [q]; exact h.rep j))
    rintro ⟨b,l⟩
    obtain ⟨n,⟨g,t⟩,_⟩ := (h.exact r).mpr l
    exact ⟨⟨n,g⟩,Subtype.ext (Names.unique (h.rep _).1 t)⟩)
  map_rel_iff' := (h.lt (h.rep _).1 (h.rep _).1).symm
/-- The accepted names do not depend on the comparison, if it is right. -/
theorem same {cmp' : ℕ → ℕ → Bool} (h : Right P cmp) (h' : Right P cmp') : goodBy P cmp n = goodBy P cmp' n := Bool.eq_iff_iff.mpr (h.good_iff.trans h'.good_iff.symm)
end Right

/-! ## The new comparison as a program that stops -/

/-- The new comparison answers for all names of `P`. -/
def Answers (P : Pat) : Prop := ∀ m n, live P m = true → live P n = true → ∃ k, (ncmp k P (pathOf m) (pathOf n)).isSome = true
theorem Law.answers (h : Law P) (v : Valid P) (r : Ranked P) : Answers P := fun m n l l' => by
  obtain ⟨a,x⟩ := (live_of_ranked r).mp l
  obtain ⟨b,y⟩ := (live_of_ranked r).mp l'
  obtain ⟨N,hN⟩ := ncmp_total v r h x y
  obtain ⟨t,ht⟩ := hN N le_rfl
  exact ⟨N,by rw [ht]; rfl⟩
/-- Raise the fuel until there is an answer. -/
def cmpAt (P : Pat) (h : Answers P) (m n : ℕ) : Bool :=
  if l : live P m = true then if l' : live P n = true then (ncmp (Nat.find (h m n l l')) P (pathOf m) (pathOf n)).getD false else false else false
/-- **The new comparison is right at every valid ranked root where it always answers.** -/
theorem Answers.right (h : Answers P) (v : Valid P) (r : Ranked P) : Right P (cmpAt P h) := by
  refine ⟨r,fun {m n a b} x y => ?_⟩
  have l : live P m = true := (live_of_ranked r).mpr ⟨_,x⟩
  have l' : live P n = true := (live_of_ranked r).mpr ⟨_,y⟩
  rw [cmpAt,dif_pos l,dif_pos l']
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (h m n l l'))
  rw [ht,Option.getD_some]
  exact ncmp_sound _ v r x y ht
/-- **Canonical names under the law**: exactly one accepted name for each ordinal below the rank, and the comparison is the order. -/
theorem Law.exact (h : Law P) (v : Valid P) (r : HasRankRaw P a) : (∃! n, goodBy P (cmpAt P (h.answers v ⟨_,r⟩)) n = true ∧ names P n b) ↔ b < a := ((h.answers v ⟨_,r⟩).right v ⟨_,r⟩).exact r
theorem Law.order (h : Law P) (v : Valid P) (r : HasRankRaw P a) : Nonempty (precBy P (cmpAt P (h.answers v ⟨_,r⟩)) ≃r ((· < ·) : Set.Iio a → _ → Prop)) := ⟨((h.answers v ⟨_,r⟩).right v ⟨_,r⟩).iso r⟩

/-! ## Where the law holds -/

theorem hit_intro (w : Reaches B W) (h : sameB f A W = true) : ∃ z, hitB A B z = true := by
  obtain ⟨ws,hw⟩ := walk_of_reaches w
  refine ⟨Encodable.encode (f::ws),?_⟩
  have e : pathOf (Encodable.encode (f::ws)) = f::ws := path_number _
  unfold hitB
  rw [e]
  dsimp only
  rw [hw]; exact h
theorem hit_elim (h : hitB A B z = true) : ∃ f W, Reaches B W ∧ sameB f A W = true := by
  unfold hitB at h
  split at h
  · cases h
  rename_i f ws _
  split at h
  · cases h
  rename_i W w
  exact ⟨f,W,walk_reaches w,h⟩
theorem sameB_refl : ∀ k, sameB k A A = true
  | 0 => by simp [sameB]
  | k+1 => by simp [sameB]
theorem sameB_quiet (q : quiet A = true) (h : sameB k (next A) W = true) : ∃ f, sameB f A W = true := by
  by_cases e : A = W
  · exact ⟨0,e ▸ sameB_refl 0⟩
  · exact ⟨k+1,by rw [sameB,if_neg e,if_pos q]; exact h⟩
theorem law_tame (t : Tame P) : Law P := fun Q w c u => absurd (t Q w c) u
/-- One unstable limit tape: the law is asked for its children only. -/
theorem law_limit {K : ℕ → Pat} (kid : ∀ m, rawStep L m = some (K m)) (t : ∀ m, Tame (K m)) (h : ∀ m n, m < n → ∃ z, hitB (K m) (K n) z = true ∨ hitB (K n) (K m) z = true) : Law L := by
  intro Q w c u i j A B ij e f
  rcases Relation.ReflTransGen.cases_tail w with e'|⟨R,w',i',e'⟩
  · subst e'
    obtain rfl := Option.some.inj ((kid i).symm.trans e)
    obtain rfl := Option.some.inj ((kid j).symm.trans f)
    rcases lt_or_gt_of_ne ij with l|l
    · exact h i j l
    · exact (h j i l).imp fun _ => Or.symm
  · obtain rfl := Option.some.inj ((kid i').symm.trans e')
    exact absurd (t i' Q w' c) u
theorem harmR_law : Law harmR := law_limit harmR_call (fun _ => dT_tame _) fun m n l => by
  obtain ⟨z,h⟩ := hit_intro (f:=0) (dT_gate (2^(m+1)) (2^(n+1)) (Nat.pow_le_pow_right (by omega) (by omega))).reaches (sameB_refl 0)
  exact ⟨z,.inl h⟩
/-- The completed tape two successors above `comT k`. -/
def twoT (k : ℕ) : Pat := comT k++[sR (4*k+3),sR (4*k+4)]
theorem twoT_ready (k : ℕ) : Valid (twoT k) ∧ Stable (twoT k) ∧ Ranked (twoT k) := by
  have v := completed_valid (rawT_two k)
  have s := completed_stable (rawT_two k)
  rw [completed_blocks] at v s
  exact ⟨v,s,_,rank_two (comT_base k) (by rw [comT_len]) (comT_rank k)⟩
theorem next_M (c : Raw.case P = .M) (m : M P = some X) : next P = X := by simp [next,rawStep,c,m]
theorem call_M (c : Raw.case P = .M) (m : M P = some X) : rawStep P 0 = some X := by simp [rawStep,c,m]
theorem call_del (c : Raw.case P = .del) : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
theorem quiet_of (c : Raw.case P = .M ∨ Raw.case P = .del) : quiet P = true := decide_eq_true c
theorem rawT_two_steps (k : ℕ) : quiet (rawT (k+1)) = true ∧ quiet (next (rawT (k+1))) = true ∧ next (next (rawT (k+1))) = twoT k := by
  have l := rawT_len k
  have b := rawT_base k
  obtain ⟨c,q⟩ := case_kR (P:=rawT k) (n:=3*k+3) (by omega) (by omega)
  have m : M (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = some (twoT k) := by
    unfold M
    rw [q,Option.map_some,twoT,← completed_blocks]
    simp only [List.append_assoc]; rfl
  have sp : rawT (k+1) = rawT k++[sR (3*k+3)]++[kR (3*k+3)]++[rR (3*k+3)] := by simp [rawT]
  have d : Raw.case (rawT (k+1)) = .del := by
    rw [sp]
    exact case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
  have n1 : next (rawT (k+1)) = rawT k++[sR (3*k+3)]++[kR (3*k+3)] := by
    simp only [next,rawStep,d]; rw [sp,List.dropLast_concat]; rfl
  refine ⟨quiet_of (.inr d),?_,?_⟩
  · rw [n1]; exact quiet_of (.inl c)
  · rw [n1]; exact next_M c m
theorem comT_down (k : ℕ) : Reaches (comT (k+1)) (twoT k) := by
  have l := comT_len k
  have b := comT_base k
  have st := (twoT_ready k).2.1
  obtain ⟨c,q⟩ := case_kR (P:=comT k) (n:=4*k+3) (by omega) (by omega)
  have m : M (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = some (twoT k) := by
    unfold M
    rw [q,Option.map_some]
    rw [show comT k++[sR (4*k+3)]++[sR (4*k+3+1)] = twoT k by simp [twoT]]
    exact congrArg some (completed_id st)
  have a1 : Raw.case (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) = .del :=
    case_aR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
  have b1 : Raw.case (comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)]) = .del := case_bR (by omega) (by omega)
  have sp : comT (k+1) = comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)] := by simp [comT]
  have w1 : Reaches (comT (k+1)) (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) := .call ⟨0,by
    rw [sp,call_del b1,List.dropLast_concat]; simp⟩
  have w2 : Reaches (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) (comT k++[sR (4*k+3)]++[kR (4*k+3)]) := .call ⟨0,by rw [call_del a1,List.dropLast_concat]⟩
  have w3 : Reaches (comT k++[sR (4*k+3)]++[kR (4*k+3)]) (twoT k) := .call ⟨0,call_M c m⟩
  exact (w1.trans w2).trans w3
theorem comT_pre (j : ℕ) : ∀ k, j ≤ k → comT j <+: comT k
  | k,h => by
    rcases h.eq_or_lt with rfl|h
    · exact List.prefix_rfl
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    exact (comT_pre j k (by omega)).trans (List.prefix_append ..)
theorem quiet_reaches (q : quiet P = true) : Reaches P (next P) := .call ⟨0,quiet_step q⟩
theorem rawT_down (k : ℕ) : Reaches (rawT (k+1)) (twoT k) := by
  obtain ⟨q1,q2,e⟩ := rawT_two_steps k
  exact e ▸ (quiet_reaches q1).trans (quiet_reaches q2)
theorem rawT_tame (k : ℕ) : Tame (rawT (k+1)) := by
  obtain ⟨q1,q2,e⟩ := rawT_two_steps k
  have go : ∀ {P : Pat}, quiet P = true → Tame (next P) → Tame P := fun {P} q t => (tame_drop (quiet_step q) (fun i R h => (quiet_only q h).2) (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide)).mpr t
  exact go q1 (go q2 (e ▸ stable_tame (twoT_ready k).1 (twoT_ready k).2.1))
/-- **The law holds at the six-row root of known rank where the scan is wrong.** Two calls take the shorter child to `twoT j`, and that tape is below the longer child. -/
theorem limR_law : Law limR := law_limit limR_call (fun m => by
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ))); rw [hq]; exact rawT_tame q) fun m n l => by
  have lt : 2^(m+1) < 2^(n+1) := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ)))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (n+1) (two_ne_zero (α:=ℕ)))
  rw [hj,hk] at lt ⊢
  obtain ⟨q1,q2,e⟩ := rawT_two_steps j
  obtain ⟨f,h⟩ := sameB_quiet q2 (k:=0) (W:=twoT j) (by rw [e]; exact sameB_refl 0)
  obtain ⟨f,h⟩ := sameB_quiet q1 h
  obtain ⟨v,s,r⟩ := twoT_ready k
  have p : comT (j+1) <+: twoT k := (comT_pre (j+1) k (by omega)).trans (List.prefix_append ..)
  have w := reach_prefix v s r p (by rw [comT_len]; omega)
  obtain ⟨z,h⟩ := hit_intro (((rawT_down k).trans w).trans (comT_down j)) h
  exact ⟨z,.inl h⟩
/-- **Canonical names at that root**, for all ordinals below its rank `ω`, from the new comparison; the scan is not right there (`limR_not_fit`). -/
theorem limR_exact : ∃ cmp : ℕ → ℕ → Bool, Right limR cmp ∧ (∀ b : O, (∃! n, goodBy limR cmp n = true ∧ names limR n b) ↔ b < ω) ∧ ¬ Right limR (earlierAt limR) :=
  ⟨_,(limR_law.answers limR_valid ⟨_,limR_rank⟩).right limR_valid ⟨_,limR_rank⟩,fun _ => limR_law.exact limR_valid limR_rank,fun h => limR_not_fit (fit_right.mpr h)⟩

/-! ## Where the new comparison gives no answer -/

/-- The tapes reached with call number 0 up to the first limit tape. -/
def chainT : ℕ → Pat → List Pat
  | 0,P => [P]
  | k+1,P => if Raw.case P = .limit ∨ Raw.case P = .zero then [P] else P::chainT k (next P)
def endsT : ℕ → Pat → Bool
  | 0,P => decide (Raw.case P = .limit)
  | k+1,P => if Raw.case P = .limit then true else if Raw.case P = .zero then false else endsT k (next P)
theorem chainT_head : ∀ k, P ∈ chainT k P
  | 0 => by simp [chainT]
  | k+1 => by unfold chainT; split <;> simp
theorem next_drop (c : Raw.case P = .successor) : next P = P.dropLast := by simp [next,rawStep,c]
/-- A certificate leads to a tape of the forced calls of `P` that is below `Q`. -/
theorem sameB_meet : ∀ (k : ℕ) {P Q : Pat} (n : ℕ), endsT n P = true → sameB k P Q = true → ∃ T ∈ chainT n P, Reaches Q T
  | 0,P,Q,n,_,h => ⟨P,chainT_head n,by rw [decide_eq_true_eq.mp h]; exact .refl _⟩
  | k+1,P,Q,n,en,h => by
    rw [sameB] at h
    split at h
    · rename_i e; exact ⟨P,chainT_head n,by rw [e]; exact .refl _⟩
    have down (c : Raw.case P ≠ .limit) (c' : Raw.case P ≠ .zero) : ∃ m, n = m+1 ∧ endsT m (next P) = true ∧ ∀ T ∈ chainT m (next P), T ∈ chainT n P := by
      cases n with
      | zero => exact absurd (decide_eq_true_eq.mp en) c
      | succ m =>
        rw [endsT,if_neg c,if_neg c'] at en
        exact ⟨m,rfl,en,fun T h => by rw [chainT,if_neg (by simp [c,c'])]; exact List.mem_cons_of_mem _ h⟩
    split at h
    · rename_i q
      obtain ⟨m,rfl,en',sub⟩ := down (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide) (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide)
      obtain ⟨T,hT,w⟩ := sameB_meet k m en' h
      exact ⟨T,sub T hT,w⟩
    split at h
    · rename_i q
      obtain ⟨T,hT,w⟩ := sameB_meet k n en h
      exact ⟨T,hT,(quiet_reaches q).trans w⟩
    split at h
    · rename_i c
      obtain ⟨m,rfl,en',sub⟩ := down (by rw [c.1]; decide) (by rw [c.1]; decide)
      rw [← next_drop c.1] at h
      obtain ⟨T,hT,w⟩ := sameB_meet k m en' h
      exact ⟨T,sub T hT,(Reaches.call ⟨0,by simp [rawStep,c.2]⟩).trans w⟩
    · cases h
theorem acc_irrefl {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun e => ih x e e
/-- A ranked tape does not come back to itself. -/
theorem no_return (v : Valid P) (r : Ranked P) (e : rawStep P i = some Q) : ¬ Reaches Q P := fun w =>
  acc_irrefl ((ranked_iff_acc v).mp r).transGen (Relation.TransGen.tail' w ⟨i,e⟩)
/-- The rows that can stand at one place over a fixed beginning: the list `S` of tapes with one row more is closed under the calls. -/
def closedB (c : ℕ) (S : List Pat) : Bool := S.all fun U => match rawStep U 0 with
  | none => true
  | some Q => if Raw.case U = .limit then decide (c < Q.length ∧ Q.take (c+1) ∈ S) else decide (Q.length ≤ c ∨ Q.take (c+1) ∈ S)
theorem take_same {A B : Pat} (p : A <+: B) (h : n ≤ A.length) : B.take n = A.take n := by
  obtain ⟨t,rfl⟩ := p
  exact List.take_append_of_le_length h
theorem closedB_step {S : List Pat} (h : closedB c S = true) (m : U ∈ S) (v : Valid U) (e : rawStep U i = some Q) : Q.length ≤ c ∨ Q.take (c+1) ∈ S := by
  have h := List.all_eq_true.mp h U m
  by_cases l : Raw.case U = .limit
  · have ch : ∀ m, ∃ K, rawStep U m = some K := fun m => (required_valid_call v (i:=m) (by simp [CheckedRawCallOrder.needs,l])).imp fun _ h => h.1
    choose K kid using ch
    obtain rfl := Option.some.inj ((kid i).symm.trans e)
    simp only [kid 0,if_pos l,decide_eq_true_eq] at h
    refine .inr ?_
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact h.2
    · rw [take_same (child_prefix l kid p) (by omega)]; exact h.2
  · obtain rfl : i = 0 := by
      cases d : Raw.case U with
      | limit => exact absurd d l
      | zero => simp [rawStep,d] at e
      | del | successor | M => simp [rawStep,d] at e; exact e.1
    simp only [e,if_neg l,decide_eq_true_eq] at h
    exact h
/-- **The rows over a fixed beginning.** -/
theorem level {S : List Pat} (cl : closedB D.length S = true) (two : 2 ≤ D.length) (v : Valid F) (s : Stable F) (r : Ranked F) (d : D <+: F) (l : D.length < F.length) (m : F.take (D.length+1) ∈ S)
    (w : Reaches F T) (dT : D <+: T) (lT : D.length < T.length) : T.take (D.length+1) ∈ S := by
  have h := (ranked_iff_acc v).mp r
  induction h with
  | intro F _ ih =>
    rcases Relation.ReflTransGen.cases_tail w with e|⟨Q,w',i,e⟩
    · exact e ▸ m
    have vQ := raw_call_valid v e
    have sQ := raw_stable v s ⟨i,e⟩
    have wQ : Reaches F Q := .call ⟨i,e⟩
    have p := RawStablePrefixAccess.stable_step_prefix v s ⟨i,e⟩
    have dd : D <+: F.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)
    have dQ := dd.trans p
    have nQ : ¬ Q.length ≤ D.length := fun h => by
      have : D = Q := dQ.eq_of_length (le_antisymm dQ.length_le h)
      subst this
      have back := reach_prefix (reaches_valid vQ w') (stable_reaches vQ sQ w') ((wQ.trans w').ranked r) dT two
      rcases Relation.ReflTransGen.cases_tail w' with q|⟨R,w2,i2,e2⟩
      · rw [q] at lT; exact lt_irrefl _ lT
      · exact no_return vQ (wQ.ranked r) e2 (Relation.ReflTransGen.trans back w2)
    refine ih Q ⟨i,e⟩ vQ sQ (wQ.ranked r) dQ (by omega) ?_ w'
    by_cases q : F.length = D.length+1
    · rw [List.take_of_length_le (by omega)] at m
      exact (closedB_step cl m v e).resolve_left nQ
    · rw [take_same p (by rw [List.length_dropLast]; omega),← take_same (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)]
      exact m
/-- Two children without a certificate, with the data that a computation gives: all tapes of the forced calls of `A` have over the beginning `D` a row that never stands there below `B`. -/
theorem no_hit {S : List Pat} (en : endsT n A = true) (cB : Raw.case B = .M) (mB : M B = some F) (vB : Valid B) (r : Ranked B) (uA : ¬ Stable A) (cl : closedB D.length S = true) (two : 2 ≤ D.length) (d : D <+: F) (l : D.length < F.length)
    (m : F.take (D.length+1) ∈ S) (ch : ((chainT n A).all fun T => decide (T ≠ B ∧ (T = A ∨ D <+: T ∧ D.length < T.length ∧ T.take (D.length+1) ∉ S))) = true) : ∀ z, hitB A B z = false := by
  intro z
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨f,W,w,h⟩ := hit_elim h
  obtain ⟨T,hT,w'⟩ := sameB_meet f n en h
  obtain ⟨ne,q⟩ := decide_eq_true_eq.mp (List.all_eq_true.mp ch T hT)
  have e : rawStep B 0 = some F := call_M cB mB
  rcases Relation.ReflTransGen.cases_tail (w.trans w') with x|⟨Q,x,i,e'⟩
  · exact ne x.symm
  obtain rfl : F = Q := by simp [rawStep,cB,mB] at e'; exact e'.2
  have v := raw_call_valid vB e
  have s := RawStableSweep.M_stabilizes vB mB
  rcases q with rfl|⟨q1,q2,q3⟩
  · exact uA (stable_reaches v s x)
  · exact q3 (level cl two v s ((Reaches.call ⟨0,e⟩).ranked r) d l m x q1 q2)
theorem ncmp_none (u : ¬ stableOK P = true) (ij : i ≠ j) (e : rawStep P i = some A) (f : rawStep P j = some B) (h1 : ∀ z, hitB A B z = false) (h2 : ∀ z, hitB B A z = false) : ∀ k, ncmp k P (i::xs) (j::ys) = none
  | 0 => rfl
  | k+1 => by
    unfold ncmp; rw [if_neg u]; dsimp only; rw [if_neg ij,e,f]
    simp only [Option.getD_some]
    rw [List.find?_eq_none.mpr fun z _ => by simp [h1 z,h2 z]]

abbrev fA : Pat := (rawStep (rootF 4) 0).getD []
abbrev fB : Pat := (rawStep (rootF 4) 1).getD []
abbrev fD : Pat := base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3)]
abbrev fS (r : Row × ℕ) : List Pat := [fD++[([0,1,2,6,7],2)],fD++[r]]
theorem four_no_hit (r : Ranked (rootF 4)) : (∀ z, hitB fA fB z = false) ∧ ∀ z, hitB fB fA z = false := by
  have eA : rawStep (rootF 4) 0 = some fA := by decide +kernel
  have eB : rawStep (rootF 4) 1 = some fB := by decide +kernel
  have vA := raw_call_valid rootF_valid.2 eA
  have vB := raw_call_valid rootF_valid.2 eB
  have rA := (Reaches.call ⟨0,eA⟩).ranked r
  have rB := (Reaches.call ⟨1,eB⟩).ranked r
  have uA : ¬ Stable fA := fun s => absurd ((stableOK_iff vA).mpr s) (by decide +kernel)
  have uB : ¬ Stable fB := fun s => absurd ((stableOK_iff vB).mpr s) (by decide +kernel)
  exact ⟨no_hit (n:=15) (D:=fD) (S:=fS ([0,1,2,3,6,7],3)) (F:=(M fB).getD []) (by decide +kernel) (by decide +kernel) (by decide +kernel) vB rB uA (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    no_hit (n:=15) (D:=fD) (S:=fS ([3,6,7],1)) (F:=(M fA).getD []) (by decide +kernel) (by decide +kernel) (by decide +kernel) vA rA uB (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
/-- **The law fails at `rootF 4`, if that root has a rank**: there are names below its first two children, and the new comparison gives no answer for them, with any fuel. -/
theorem four_no_answer (r : Ranked (rootF 4)) : ¬ Law (rootF 4) ∧ ¬ Answers (rootF 4) ∧ ∃ xs ys, ∃ a b : O, Names (rootF 4) (0::xs) a ∧ Names (rootF 4) (1::ys) b ∧ ∀ k, ncmp k (rootF 4) (0::xs) (1::ys) = none := by
  obtain ⟨h1,h2⟩ := four_no_hit r
  have eA : rawStep (rootF 4) 0 = some fA := by decide +kernel
  have eB : rawStep (rootF 4) 1 = some fB := by decide +kernel
  have u : ¬ stableOK (rootF 4) = true := by decide +kernel
  have vA := raw_call_valid rootF_valid.2 eA
  have vB := raw_call_valid rootF_valid.2 eB
  have rA := (Reaches.call ⟨0,eA⟩).ranked r
  have rB := (Reaches.call ⟨1,eB⟩).ranked r
  have go : ∀ {A F G : Pat}, Valid A → Ranked A → rawStep A 0 = some F → Raw.case A = .M → 6 ≤ F.length → rawStep (F.take 6) 0 = some G → fD++[([0,1,2,6,7],2)] <+: G → ∃ xs a, Names A xs a := fun {A F G} v r e c l g p => by
    have m : M A = some F := by simpa [rawStep,c] using e
    have wF : Reaches A F := .call ⟨0,e⟩
    have vF := raw_call_valid v e
    have sF := RawStableSweep.M_stabilizes v m
    have w1 := reach_prefix vF sF (wF.ranked r) (List.take_prefix 6 F) (by rw [List.length_take]; omega)
    have w2 : Reaches F G := w1.trans (.call ⟨0,g⟩)
    have w3 := reach_prefix (reaches_valid vF w2) (stable_reaches vF sF w2) ((wF.trans w2).ranked r) p (by decide)
    obtain ⟨xs,a,n,_⟩ := names_of_reaches r (wF.trans (w2.trans w3)) (by decide +kernel)
    exact ⟨xs,a,n⟩
  obtain ⟨xs,a,n⟩ := go (F:=(M fA).getD []) (G:=(rawStep (((M fA).getD []).take 6) 0).getD []) vA rA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ys,b,m⟩ := go (F:=(M fB).getD []) (G:=(rawStep (((M fB).getD []).take 6) 0).getD []) vB rB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have none := ncmp_none (xs:=xs) (ys:=ys) u (by omega : 0 ≠ 1) eA eB h1 h2
  have na : ¬ Answers (rootF 4) := fun h => by
    have l1 : live (rootF 4) (number (0::xs)) = true := (live_of_ranked r).mpr ⟨a,by rw [names,path_number]; exact n.cons eA⟩
    have l2 : live (rootF 4) (number (1::ys)) = true := (live_of_ranked r).mpr ⟨b,by rw [names,path_number]; exact m.cons eB⟩
    obtain ⟨k,hk⟩ := h _ _ l1 l2
    rw [path_number,path_number,none k] at hk; cases hk
  exact ⟨fun h => na (h.answers rootF_valid.2 r),na,xs,ys,a,b,n.cons eA,m.cons eB,none⟩
/-- **With at most five rows** the new comparison answers for all valid ranked roots except possibly the two of `five_not_fit`. -/
theorem five_answers (v : Valid P) (r : Ranked P) (l : P.length ≤ 5) (h3 : P ≠ rootF 3) (h4 : P ≠ rootF 4) : Answers P := by
  by_cases t : tameB P.length P = true
  · exact (law_tame ((tameB_spec _ v (by omega)).mp t)).answers v r
  · intro m n l1 _
    obtain ⟨a,x⟩ := (live_of_ranked r).mp l1
    exact absurd (((five_iff v r l).mpr ⟨h3,h4⟩)) (least_harmless v l (by simpa using t) x)
/-- With at most four rows it answers always. -/
theorem four_answers (v : Valid P) (r : Ranked P) (l : P.length ≤ 4) : Answers P :=
  five_answers v r (by omega) (fun e => by rw [e] at l; exact absurd l (by decide)) (fun e => by rw [e] at l; exact absurd l (by decide))
/-- **Five is the least number of rows without an answer**, if every valid tape has a rank. -/
theorem least_no_answer (h : ∀ P, Valid P → Ranked P) : IsLeast {n | ∃ P, Valid P ∧ Ranked P ∧ P.length = n ∧ ¬ Answers P} 5 := by
  have r := h _ rootF_valid.2
  refine ⟨⟨_,rootF_valid.2,r,by decide,(four_no_answer r).2.1⟩,?_⟩
  rintro n ⟨P,v,r,rfl,na⟩
  by_contra l
  exact na (four_answers v r (by omega))

/-! ## Children without limit tapes: the law always holds -/

/-- No limit tape is reached. Such a tape has one cursor and, if ranked, a finite rank. -/
def NoLim (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q ≠ .limit
theorem NoLim.reach (h : NoLim P) (w : Reaches P Q) : NoLim Q := fun T u => h T (w.trans u)
theorem NoLim.tame (h : NoLim P) : Tame P := fun Q w c => absurd c (h Q w)
theorem zero_base (v : Valid P) (c : Raw.case P = .zero) : P = base := (v.starts.eq_of_length (by rw [zero_two c]; rfl)).symm
theorem zero_rank (c : Raw.case P = .zero) (r : HasRankRaw P a) : a = 0 := hasRankRaw_unique r (.zero c)
/-- **Equal ranks have a certificate** between tapes without limit tapes below them. -/
theorem same_cert (vP : Valid P) (rP : HasRankRaw P a) : ∀ {Q : Pat} {a : O}, NoLim P → HasRankRaw P a → Valid Q → NoLim Q → HasRankRaw Q a → ∃ f, sameB f P Q = true := by
  have h := (ranked_iff_acc vP).mp ⟨_,rP⟩
  clear rP
  induction h with
  | intro P _ ihP =>
    intro Q a nP rP vQ nQ rQ
    have h := (ranked_iff_acc vQ).mp ⟨_,rQ⟩
    induction h with
    | intro Q _ ihQ =>
      by_cases e : P = Q
      · exact ⟨0,e ▸ sameB_refl 0⟩
      by_cases q : quiet P = true
      · have w := quiet_step q
        obtain ⟨f,h⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) ((quiet_rank q).mp rP) vQ nQ rQ
        exact sameB_quiet q h
      by_cases q' : quiet Q = true
      · have w := quiet_step q'
        obtain ⟨f,h⟩ := ihQ _ ⟨0,w⟩ (raw_call_valid vQ w) (nQ.reach (.call ⟨0,w⟩)) ((quiet_rank q').mp rQ)
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_pos q']; exact h⟩
      have two : ∀ {T : Pat}, NoLim T → ¬ quiet T = true → Raw.case T = .zero ∨ Raw.case T = .successor := fun {T} n q => by
        cases c : Raw.case T with
        | zero => exact .inl rfl
        | successor => exact .inr rfl
        | limit => exact absurd c (n T (.refl _))
        | M => exact absurd (quiet_of (.inl c)) q
        | del => exact absurd (quiet_of (.inr c)) q
      rcases two nP q with c|c <;> rcases two nQ q' with c'|c'
      · exact absurd ((zero_base vP c).trans (zero_base vQ c').symm) e
      · obtain ⟨b,_,h⟩ := succ_rank c' rQ
        rw [zero_rank c rP] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,_,h⟩ := succ_rank c rP
        rw [zero_rank c' rQ] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,rb,h⟩ := succ_rank c rP
        obtain ⟨b',rb',h'⟩ := succ_rank c' rQ
        obtain rfl : b = b' := by simpa using h.symm.trans h'
        have w : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
        have w' : rawStep Q 0 = some Q.dropLast := by simp [rawStep,c']
        obtain ⟨f,hf⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) rb (raw_call_valid vQ w') (nQ.reach (.call ⟨0,w'⟩)) rb'
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_neg q',if_pos ⟨c,c'⟩]; exact hf⟩
/-- A ranked tape reaches the base. -/
theorem to_base (v : Valid P) (r : Ranked P) : Reaches P base := by
  have h := (ranked_iff_acc v).mp r
  clear r
  induction h with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [zero_base v c]; exact .refl _
    · obtain ⟨Q,e,_⟩ := required_valid_call v (i:=0) (by cases d : Raw.case P <;> simp_all [CheckedRawCallOrder.needs])
      exact (Reaches.call ⟨0,e⟩).trans (ih Q ⟨0,e⟩ (raw_call_valid v e))
/-- The tape with the smaller rank has a certificate below the other. -/
theorem noLim_hit (vA : Valid A) (vB : Valid B) (nA : NoLim A) (nB : NoLim B) (rA : HasRankRaw A a) (rB : HasRankRaw B b) (le : a ≤ b) : ∃ z, hitB A B z = true := by
  have key : ∃ W, Reaches B W ∧ HasRankRaw W a := by
    rcases le.eq_or_lt with rfl|l
    · exact ⟨B,.refl _,rB⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨c,rfl⟩|lim
    · exact ⟨base,to_base vB ⟨_,rB⟩,.zero rfl⟩
    · obtain ⟨xs,W,w,cW,rW⟩ := exists_name rB ((Order.lt_succ c).trans l)
      exact ⟨W,walk_reaches w,.succ cW rW⟩
    · exfalso
      have fin : ∀ {P : Pat} {a : O}, HasRankRaw P a → NoLim P → a < ω := fun {P a} r => by
        induction r with
        | zero _ => exact fun _ => omega0_pos
        | trans c m _ ih => exact fun n => ih (n.reach (.call ⟨0,call_M c m⟩))
        | del c _ ih => exact fun n => ih (n.reach (.call ⟨0,call_del c⟩))
        | succ c _ ih => exact fun n => isSuccLimit_omega0.succ_lt (ih (n.reach (.call ⟨0,by simp [rawStep,c]⟩)))
        | lim _ _ c _ _ _ => exact fun n => absurd c (n _ (.refl _))
      exact absurd (omega0_le_of_isSuccLimit lim) (fin rA nA).not_ge
  obtain ⟨W,w,rW⟩ := key
  obtain ⟨f,h⟩ := same_cert vA rA nA rA (reaches_valid vB w) (nB.reach w) rW
  exact hit_intro w h
/-- **The law holds at every ranked root in which no unstable limit tape has a further limit tape below it.** -/
theorem law_noLim (v : Valid P) (r : Ranked P) (h : ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i A, rawStep Q i = some A → NoLim A) : Law P := by
  intro Q w c u i j A B _ e f
  have vQ := reaches_valid v w
  have rQ := w.ranked r
  obtain ⟨a,ra⟩ := (Reaches.call ⟨i,e⟩).ranked rQ
  obtain ⟨b,rb⟩ := (Reaches.call ⟨j,f⟩).ranked rQ
  rcases le_total a b with l|l
  · exact (noLim_hit (raw_call_valid vQ e) (raw_call_valid vQ f) (h Q w c u i A e) (h Q w c u j B f) ra rb l).imp fun _ => .inl
  · exact (noLim_hit (raw_call_valid vQ f) (raw_call_valid vQ e) (h Q w c u j B f) (h Q w c u i A e) rb ra l).imp fun _ => .inr

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
