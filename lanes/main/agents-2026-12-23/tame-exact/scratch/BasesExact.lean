import LogicUnity.CrossRepo.RoadCrossRootWqoFit

/-!
# When the scan of A-R2022 is right: the exact condition at a root

* **`fit_iff`**: for a valid ranked root the scan is right if and only if it is right between any two children of each unstable limit tape that is reached (`Cross`).
* **`cross_iff`**: for a tape `E` with `c` rows and a longer tape `F` that always gets down to one tape `V` with `c` rows (`Gate c F V`): right between `E` and `F` if and only if one of the two ranks is at most that of `V`, and right between `E` and `V`.
* **`gate_two`**: two children of an unstable limit tape, no unstable limit tape below them: the longer one gets down to the shorter one, or to the first rows of its completed form (`cut`). `simple_limit`: the condition with these data; `limit_unfit`: how a wrong answer arises.
* **`harmless`**: a root with six rows and rank `ω` that fails `tameB`, and the scan is right for all its names. `least_harmless`: with five rows no root with names is so.
* **`sound_not_needed`**: the condition `Sound` of `RoadCrossRootWqoFit` is not necessary, for six explicit roots with a name, if ranked.

The conditions speak of ranks. No decision procedure for them is given.
-/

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
def checkG (r : Row × ℕ) (c : ℕ) : Bool :=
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
    have key : ∀ r ∈ threeF, ∀ c ∈ [3,4], checkG r c = true := by decide +kernel
    have := key r (by simpa [threeF] using hr) c (by simpa using hc)
    simp only [checkG,Bool.and_eq_true,decide_eq_true_eq] at this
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

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
