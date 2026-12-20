import LogicUnity.CrossRepo.RealizeTapePointwiseTight

/-!
# Arithmetic classification for all strings of the first two anchors

After the two required rows append any string of triples. Each
starts at position 0 (false) or 1 (true) and ends at the next
adjacent pair of positions. Start the exponent at 2. Anchor 0
adds 1. Anchor 1 doubles the exponent and requires the old exponent
to be a power of two.

Every such tape has an unconditional chart, with the same addresses
for all strings of the same length. At any successful cap the local
leastness test agrees with the simple arithmetic test. Success
gives an unconditional pointwise least chart, unique at minimum top.
Under totality of the critical action the arithmetic test is also
necessary for pointwise leastness.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Binary

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppDyadicCritical (Leveled)

variable {P : Pat} {xs : List ℕ} {s : List Bool} {b : Bool} {k n : ℕ}

def rows (P : Pat) : List Bool → Pat
  | [] => P
  | b::s => rows (attach P b.toNat) s

def next (n : ℕ) (b : Bool) := if b then n+n else n+1

def accepts (n : ℕ) : List Bool → Bool
  | [] => true
  | b::s => (!b || decide (n = 2^n.log2)) && accepts (next n b) s

def points (xs : List ℕ) (n : ℕ) : List Bool → List ℕ
  | [] => xs
  | b::s => points (xs ++ [2^(next n b)]) (next n b) s

def common (xs : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => xs
  | k+1 => common (xs ++ [tower (n+1)]) (n+1) k

abbrev tape := rows base
abbrev test := accepts 2
abbrev chart := points [0,1,2,4] 2
abbrev fallback := common [0,1,2,4] 1

theorem index (v : Valid P) (b : Bool) : b.toNat ≤ P.length :=
  (Bool.toNat_le b).trans ((show 1 ≤ 2 by decide).trans v.base_len)

theorem rows_valid (v : Valid P) (s : List Bool) : Valid (rows P s) := by
  induction s generalizing P with
  | nil => exact v
  | cons b s ih => exact ih (attach_valid v (index v b))

theorem valid (s : List Bool) : Valid (tape s) := rows_valid base_valid s

theorem rows_length (P : Pat) (s : List Bool) : (rows P s).length = P.length+s.length := by
  induction s generalizing P with
  | nil => rfl
  | cons b s ih => rw [rows,ih,attach_length,List.length_cons];omega

theorem common_last (d : last xs = tower n) (k : ℕ) :
    last (common xs n k) = tower (n+k) := by
  induction k generalizing xs n with
  | zero => exact d
  | succ k ih =>
    rw [common,ih (last_attach ..),show n+1+k = n+(k+1) by omega]

theorem common_admitted (h : Admitted P xs) (z : read xs 0 = 0) (o : read xs 1 = 1)
    (d : last xs = tower n) (s : List Bool) : Admitted (rows P s) (common xs n s.length) := by
  induction s generalizing xs P n with
  | nil => exact h
  | cons b s ih =>
    have l := h.length
    rw [rows,List.length_cons,common]
    refine ih ((attach_iff h.valid (index h.valid b)).mpr
      ⟨h,d.trans_lt (tower_lt _),?_⟩) ?_ ?_ (last_attach ..)
    · rw [d]
      cases b with
      | false =>
        change Triple (read xs 0) _ _
        rw [z]
        exact (returns_pow (2^n)).triple.raise (Nat.two_pow_pos _)
          (by have := (returns_tower n).lt;change tower n < 2*tower n;omega) (tower_double n)
      | true =>
        change Triple (read xs 1) _ _
        rw [o]
        exact jump_tower n
    · rw [read_attach (by omega : 0 < xs.length),z]
    rw [read_attach (by omega : 1 < xs.length),o]

theorem supply (s : List Bool) :
    Admitted (tape s) (fallback s.length) ∧ last (fallback s.length) = tower (1+s.length) :=
  ⟨common_admitted base_sharp.least.1 rfl rfl (n:=1) rfl s,common_last rfl _⟩

theorem pool_nonempty (s : List Bool) : pool (tape s) (tower (1+s.length)) ≠ [] :=
  List.ne_nil_of_mem (pool_iff.mpr ⟨(supply s).1,(supply s).2.le⟩)

theorem inherited (v : Valid P) (h : Obstructed P) (s : List Bool) :
    Obstructed (rows P s) := by
  induction s generalizing P with
  | nil => exact h
  | cons b s ih => exact ih (attach_valid v (index v b)) (h.attach v (index v b))

theorem classify (p : Tight P xs) (d : last xs = 2^n) (s : List Bool) :
    (accepts n s = true → Tight (rows P s) (points xs n s)) ∧
      (accepts n s = false → Obstructed (rows P s)) := by
  induction s generalizing P xs n with
  | nil => exact ⟨fun _ => p,fun h => Bool.noConfusion h⟩
  | cons b s ih =>
    cases b with
    | false =>
      simpa [accepts,rows,points,next] using ih (p.double d) (last_attach ..)
    | true =>
      by_cases h : n = 2^n.log2
      · simpa [accepts,rows,points,next,show decide (n = 2^n.log2) = true by exact decide_eq_true h] using ih (p.square d h) (last_attach ..)
      have v := p.least.1.valid
      have a : Obstructed (rows (attach P 1) s) := inherited (attach_valid v (index v true)) (p.unaligned d h) s
      exact ⟨fun e => by simp [accepts,h] at e,fun _ => a⟩

theorem success (h : test s = true) : Tight (tape s) (chart s) :=
  (classify base_tight (n:=2) rfl s).1 h

theorem failure (h : test s = false) : Obstructed (tape s) :=
  (classify base_tight (n:=2) rfl s).2 h

theorem exact_test (e : pool (tape s) k ≠ []) : simultaneous (tape s) k = test s := by
  cases h : test s with
  | false => exact failure h e
  | true =>
    have t := success h
    rw [simultaneous,t.exact_at e]
    exact (check_iff ..).mpr t.least.1

theorem least_iff (H : Leveled) (s : List Bool) :
    (∃ ys, Least (tape s) ys) ↔ test s = true := by
  rw [←simultaneous_iff H (pool_nonempty s),exact_test (pool_nonempty s)]

theorem selected (h : test s = true) (e : pool (tape s) k ≠ []) :
    select (tape s) k e = chart s := (success h).toSharp.selected e

end LogicUnity.CrossRepo.RealizeTapePointwise.Binary

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.supply
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.exact_test
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.least_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.selected
