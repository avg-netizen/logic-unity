import LogicUnity.CrossRepo.RoadCrossRootBasesTameFive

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

variable {P Q R S U V W E F L D T : Pat} {a b x y z : O} {i j k l m n c : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## The scan and its fuel -/

/-- More fuel than the two addresses need changes nothing. -/
theorem scan_fuel : ∀ (k : ℕ) (P Q : Pat) (xs ys : List ℕ), xs.length+ys.length ≤ k → BOPath.scan (k+1) P Q xs ys = BOPath.scan k P Q xs ys
  | 0,P,Q,xs,ys,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    rw [BOPath.scan.eq_def,BOPath.scan.eq_def]
    dsimp only
    by_cases l : P.length < Q.length
    · simp [l]
    · simp [l]
  | k+1,P,Q,xs,ys,h => by
    rw [BOPath.scan.eq_def]
    conv_rhs => rw [BOPath.scan.eq_def]
    dsimp only
    split
    · cases ys with
      | nil => rfl
      | cons j ys => exact scan_fuel k _ _ _ _ (by simp only [List.length_cons] at h; omega)
    split
    · cases xs with
      | nil => rfl
      | cons i xs => exact scan_fuel k _ _ _ _ (by simp only [List.length_cons] at h; omega)
    · cases xs with
      | nil => rfl
      | cons i xs =>
        cases ys with
        | nil => rfl
        | cons j ys => exact scan_fuel k _ _ _ _ (by simp only [List.length_cons] at h; omega)
theorem scan_enough (h : xs.length+ys.length ≤ k) : BOPath.scan k P Q xs ys = BOPath.scan (xs.length+ys.length) P Q xs ys := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [scan_fuel k _ _ _ _ h,ih]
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
  rw [this,scan_fuel _ _ _ _ _ le_rfl]; rfl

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
theorem cross_iff (hE : E.length = c) (g : Gate c F V) (rE : HasRankRaw E x) (rF : HasRankRaw F y) (rV : HasRankRaw V z) : Cross E F ↔ (x ≤ z ∨ y ≤ z) ∧ Cross E V := by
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

/-- **The exact condition at a limit tape** with the children `K m`: the scan is right for `L` if and only if it is right for each child and, for `m < n`, between `K m` and the tape `V m n` with as many rows below `K n`,
and one of the ranks of `K m`, `K n` is at most that of `V m n`. -/
theorem limit_fit {K : ℕ → Pat} {V : ℕ → ℕ → Pat} {x : ℕ → O} {z : ℕ → ℕ → O} (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (rk : ∀ m, HasRankRaw (K m) (x m))
    (g : ∀ m n, m < n → Gate (K m).length (K n) (V m n)) (rv : ∀ m n, m < n → HasRankRaw (V m n) (z m n)) :
    Fit L ↔ (∀ m, Fit (K m)) ∧ ∀ m n, m < n → (x m ≤ z m n ∨ x n ≤ z m n) ∧ Cross (K m) (V m n) := by
  have all : Fit L ↔ ∀ m n, Cross (K m) (K n) := by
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
  rw [all]
  constructor
  · exact fun h => ⟨fun m => fit_cross.mpr ⟨⟨_,rk m⟩,h m m⟩,fun m n l => (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mp (h m n)⟩
  · rintro ⟨h1,h2⟩ m n
    rcases lt_trichotomy m n with l|rfl|l
    · exact (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mpr (h2 m n l)
    · exact (fit_cross.mp (h1 m)).2
    · exact ((cross_iff rfl (g n m l) (rk n) (rk m) (rv n m l)).mpr (h2 n m l)).symm

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
