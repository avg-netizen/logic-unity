import LogicUnity.CrossRepo.RealizeCompletionReversePins

/-!
# A shared prefix with exactly two varying source entries

The first 34 entries are 0 followed by the powers through 2^32.
Use five ordinary rows at zero, then one stride-four row. Its
second target is the future request. The two varying entries sit
between the first and second targets, off this row.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace ReverseExample
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (Scale minimum_position zero_gap)
open DyadicRows (scaling)

set_option maxRecDepth 4096

def old := beginTape 35
def copyRow : Row × ℕ := ([1,27,29,30,33,36,38,39],4)
def activeRow : Row × ℕ := ([34,35,38,39,40],2)
def prior := old ++ [copyRow]
def tape := prior ++ [activeRow]

/-- Keep the fixed prefix in address order instead of unfolding
thirty nested appends every time a concrete position is read. -/
def bottom := 0 :: (List.range 33).map (fun i => (2:ℕ)^i)

theorem bottom_eq : bottom = values 30 := by
  have len : bottom.length = 34 := by simp [bottom]
  apply ext_read (by rw [len,values_size,mark_eq])
  intro i t
  rw [len] at t
  cases i with
  | zero => exact (RealizeTapePointwise.pure_doubling 30).zero.symm
  | succ i =>
    rw [values_pow 30 (by rw [mark_eq];omega : i < DyadicTests.mark 30)]
    rw [read_pos (t.trans_eq len.symm)]
    simp [bottom]

def stem (p : ℕ) := bottom ++ [2^p,2^(p+1),2^58,2^59,2^60]
def levels (p : ℕ) := stem p ++ [2^61]
def input (p y : ℕ) := levels p ++ [y]

theorem old_size : old.length = 37 := begin_length 35
theorem prior_size : prior.length = 38 := by rw [prior,List.length_append,old_size];rfl
theorem tape_size : tape.length = 39 := by rw [tape,List.length_append,prior_size];rfl

def EndsAt (P : Pat) (xs : List ℕ) (n : ℕ) := Admitted P xs ∧ read xs 0 = 0 ∧ last xs = 2^n

theorem EndsAt.next (a : EndsAt P xs m) (l : m < n) :
    EndsAt (attach P 0) (xs ++ [2^n]) n := by
  have t := (jump_pow m).raise (Nat.two_pow_pos _) (pow_lt (Nat.lt_succ_self m)) (pow_le l)
  refine ⟨(attach_iff a.1.valid (Nat.zero_le _)).mpr ⟨a.1,a.2.2.trans_lt (pow_lt l),?_⟩,
    (read_attach (by rw [a.1.length];omega : 0 < xs.length) _).trans a.2.1,last_attach ..⟩
  rwa [a.2.1,a.2.2]

theorem stem_ok (l : 32 < p) (u : p ≤ 56) : EndsAt old (stem p) 60 := by
  have b : EndsAt (beginTape 30) (values 30) 32 :=
    ⟨(values_min 30).1,(RealizeTapePointwise.pure_doubling 30).zero,last_values 30⟩
  rw [←bottom_eq] at b
  exact ((((b.next l).next (Nat.lt_succ_self p)).next (show p+1 < 58 by omega)).next
    (show 58 < 59 by decide)).next (by decide : 59 < 60)

theorem bottom_len : bottom.length = 34 := by simp [bottom]

theorem first_read (xs : List ℕ) (l : i ≤ 32) : read (bottom ++ xs) (i+1) = 2^i := by
  rw [←read_prefix (List.prefix_append ..) (by rw [bottom_len];omega : i+1 < bottom.length)]
  rw [bottom_eq]
  exact values_pow _ (by rw [mark_eq];omega)

theorem end_read (xs : List ℕ) (n : ℕ) : read (bottom ++ xs) (34+n) = read xs n := by
  unfold RealizeTapeRecognition.read
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right
    (by rw [bottom_len];omega : bottom.length ≤ 34+n),bottom_len,Nat.add_sub_cancel_left]

theorem levels_split (p : ℕ) :
    levels p = bottom ++ [2^p,2^(p+1),2^58,2^59,2^60,2^61] := by
  rw [levels,stem,List.append_assoc];rfl

theorem input_split (p y : ℕ) :
    input p y = bottom ++ [2^p,2^(p+1),2^58,2^59,2^60,2^61,y] := by
  rw [input,levels_split,List.append_assoc];rfl

private theorem copy_table (θ : ℕ → ℕ)
    (a : θ 1 = 1) (b : θ 27 = 2^26) (c : θ 29 = 2^28) (d : θ 30 = 2^29)
    (e : θ 33 = 2^32) (f : θ 36 = 2^58) (g : θ 38 = 2^60) (h : θ 39 = 2^61) :
    copyRow.1.map θ = [1,2^26,2^28,2^29,2^32,2^58,2^60,2^61] := by
  simp only [copyRow,List.map_cons,List.map_nil,a,b,c,d,e,f,g,h]

private theorem tail6 (a b c d e f : ℕ) :
    let xs := bottom ++ [a,b,c,d,e,f]
    read xs 36 = c ∧ read xs 38 = e ∧ read xs 39 = f :=
  ⟨end_read _ 2,end_read _ 4,end_read _ 5⟩

theorem copy_values (p : ℕ) : copyRow.1.map (read (levels p)) =
    [1,2^26,2^28,2^29,2^32,2^58,2^60,2^61] := by
  rewrite [levels_split]
  have z := tail6 (2^p) (2^(p+1)) (2^58) (2^59) (2^60) (2^61)
  exact copy_table _ (first_read _ (by decide : 0 ≤ 32))
    (first_read _ (by decide : 26 ≤ 32)) (first_read _ (by decide : 28 ≤ 32))
    (first_read _ (by decide : 29 ≤ 32)) (first_read _ (by decide : 32 ≤ 32))
    z.1 z.2.1 z.2.2

theorem copy_test (p : ℕ) : (test (levels p) copyRow).isSome = true := by
  rewrite [test,copy_values,show copyRow.2 = 4 by rfl]
  obtain ⟨f,c,t⟩ := scaling (q:=32) (N:=cap) ⟨5,rfl⟩ (Nat.lt_succ_self _)
  have lt : ∀ x ∈ [1,2^26,2^28,2^29,2^32,2^58,2^60,2^61], x < cap := by
    intro x z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold cap <;> decide
  refine (witness_at lt 4).mpr ⟨f,⟨by decide,c⟩,?_⟩
  intro i v
  change i+4 < 8 at v
  have b : i ≤ 3 := by omega
  interval_cases i
  · exact t 0 (by decide)
  · exact t 26 (by decide)
  · exact t 28 (by decide)
  · exact t 29 (by decide)

theorem copy_ok : RowAt (old.length+1) copyRow := by
  rw [old_size]
  exact ⟨by change List.Pairwise (· < ·) [1,27,29,30,33,36,38,39];decide,
    (by decide : 3 ≤ 8),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 8 4)⟩

theorem prior_ok (l : 32 < p) (u : p ≤ 56) : Admitted prior (levels p) := by
  have a := stem_ok l u
  exact admitted_snoc a.1 copy_ok (a.2.2.trans_lt (pow_lt (by decide : 60 < 61))) (copy_test p)

theorem active_ok : RowAt (prior.length+1) activeRow := by
  rw [prior_size]
  exact ⟨by change List.Pairwise (· < ·) [34,35,38,39,40];decide,
    (by decide : 3 ≤ 5),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 5 2)⟩

structure Tail (xs : List ℕ) (a b c d e f g : ℕ) : Prop where
  at34 : read xs 34 = a
  at35 : read xs 35 = b
  at36 : read xs 36 = c
  at37 : read xs 37 = d
  at38 : read xs 38 = e
  at39 : read xs 39 = f
  at40 : read xs 40 = g

theorem tail7 (a b c d e f g : ℕ) :
    Tail (bottom ++ [a,b,c,d,e,f,g]) a b c d e f g :=
  ⟨end_read _ 0,end_read _ 1,end_read _ 2,end_read _ 3,end_read _ 4,end_read _ 5,end_read _ 6⟩

theorem data (p y : ℕ) : Tail (input p y) (2^p) (2^(p+1)) (2^58) (2^59) (2^60) (2^61) y := by
  rewrite [input_split]
  exact tail7 ..

theorem at_active (p y : ℕ) :
    activeRow.1.map (read (input p y)) = [2^p,2^(p+1),2^60,2^61,y] := by
  have a := data p y
  simp only [activeRow,List.map_cons,List.map_nil,a.at34,a.at35,a.at38,a.at39,a.at40]

theorem admitted (l : 32 < p) (u : p ≤ 56) (v : 2^61 < y) {f : (initial H).A}
    (r : Acts H p y f) : Admitted tape (input p y) := by
  apply admitted_snoc (prior_ok l u) active_ok (by rw [levels,last_attach];exact v)
  change (test (input p y) activeRow).isSome = true
  refine (allowed_change H (θ:=read (input p y)) activeRow).mpr ⟨f,?_⟩
  rewrite [at_active]
  exact r

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.admitted
