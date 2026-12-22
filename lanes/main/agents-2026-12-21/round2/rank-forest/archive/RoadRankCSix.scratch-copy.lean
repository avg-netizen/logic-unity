import LogicUnity.CrossRepo.RoadRankCForest

/-!
# RANK (W) at row length 6: what the forest law yields

* `tower_on`, `second_on`: the finite diagonals of round 1 are the forests of `k` leaves and
  the second diagonal is the forest of value `ω`.  `tower_strict`, `tower_lt_second`: the
  hierarchy is strict there.
* `path k`: the forest of value `ω↑↑k`.  `below_path`: cofinal in all forests.
* `top G`: the enumeration of the ordinals fixed by `fn x G` for every forest `x`
  (`top_mem`).  `top_next`, `top_eq`, `forest_lt_top`: its first value above `z` is the
  strict supremum of the first values of all forests.
* `forest_tape`, `forest_lt_narrow`, `top_le_narrow`: over a thin supported base every forest
  is realised by a valid stable tape whose rows have length at most 6, so the first value of
  `top G` above `C` is at most `narrowSup 6`, the supremum of the ranks of such tapes.
* `six`: the epsilon instance, with `narrowSup 6 ≤ U`; `narrow_le_start`: `narrowSup 6 ≤ b₇`.
* `path_rows`: the tape of the forest of value `ω ^ ω` at the epsilon base, 19 rows.
-/

namespace LogicUnity.CrossRepo.RoadRankC
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.BOPath.Interval
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open RoadRankA RoadRankB
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O} {z : O} {n k m : ℕ} {x y : F}

/-! ### Round 1 as forests -/

theorem tower_on (k : ℕ) : (RoadRankA.tower k).on = fn (F.rep k .nil .nil) := by
  induction k with
  | zero => exact fn_nil.symm
  | succ k ih =>
    change (fun G => derivFamily fun i : ℕ => (RoadRankA.tower k).on^[i] G) =
      fn (.snoc (F.rep k .nil .nil) .nil)
    rw [fn_succ, ih]

theorem second_on : second.on = fn (.snoc .nil (.snoc .nil .nil)) := by
  rw [fn_lim]
  change (fun G => derivFamily fun i : ℕ => (RoadRankA.tower i).on G) =
    fun G => derivFamily fun n : ℕ => fn (F.rep n .nil .nil) G
  simp only [tower_on]

theorem leaves_o (k : ℕ) : (F.rep k .nil .nil).o = k := by
  rw [F.o_rep]; simp [F.o]

theorem omega_o : (F.snoc .nil (.snoc .nil .nil)).o = ω := by simp [F.o]

/-- **The finite tower is strict.** -/
theorem tower_strict (g : Jumps T G) (z : O) :
    StrictMono fun k : ℕ => nextOf ((RoadRankA.tower k).on G) z := by
  intro a b l
  simp only [tower_on]
  exact rank_strict (by rw [leaves_o, leaves_o]; exact_mod_cast l) g z

/-- **The second diagonal is strictly above every finite diagonal.** -/
theorem tower_lt_second (g : Jumps T G) (k : ℕ) (z : O) :
    nextOf ((RoadRankA.tower k).on G) z < nextOf (second.on G) z := by
  rw [tower_on, second_on]
  exact rank_strict (by rw [leaves_o, omega_o]; exact natCast_lt_omega0 k) g z

/-- The Mixed height is the first value of the forest with one leaf. -/
theorem height_forest (g : Jumps T G) :
    height G = nextOf (fn (.snoc .nil .nil) G) coreBound := by
  rw [height_eq g, fn_succ, fn_nil]
  rfl

/-! ### Paths -/

/-- The path of length `k`: the forest of value `ω↑↑k`. -/
def path : ℕ → F
  | 0 => .nil
  | k+1 => .snoc .nil (path k)

theorem path_o (k : ℕ) : (path (k+1)).o = ω ^ (path k).o := by simp [path]

theorem path_lt (k : ℕ) : (path k).o < (path (k+1)).o := by
  induction k with
  | zero => rw [path_o]; exact F.omega_opow_pos _
  | succ k ih =>
    have ih' : (path k).o < ω ^ (path k).o := by rw [← path_o]; exact ih
    rw [path_o (k+1), path_o k]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ih'

theorem path_mono : Monotone fun k : ℕ => (path k).o :=
  monotone_nat_of_le_succ fun k => (path_lt k).le

/-- Every forest is below a path. -/
theorem below_path : ∀ x : F, ∃ k, x.o < (path k).o
  | .nil => ⟨1, by rw [path_o]; exact F.omega_opow_pos _⟩
  | .snoc i c => by
    obtain ⟨a, ha⟩ := below_path i
    obtain ⟨b, hb⟩ := below_path c
    refine ⟨max a b+1, ?_⟩
    rw [path_o]
    have h1 : i.o < ω ^ (path (max a b)).o := by
      rw [← path_o]
      exact ha.trans_le ((path_mono (le_max_left a b)).trans (path_lt _).le)
    have h2 : ω ^ c.o < ω ^ (path (max a b)).o :=
      (opow_lt_opow_iff_right one_lt_omega0).2 (hb.trans_le (path_mono (le_max_right a b)))
    exact isPrincipal_add_omega0_opow _ h1 h2

/-! ### The limit of the law -/

/-- The enumeration of the ordinals fixed by the function of every forest. -/
noncomputable def top (G : O → O) : O → O := derivFamily fun k : ℕ => fn (path k) G

theorem top_mem (g : Jumps T G) {a : O} :
    a ∈ Set.range (top G) ↔ ∀ x : F, fn x G a = a := by
  rw [top, mem_range_derivFamily fun k => fn_normal (path k) g]
  refine ⟨fun h x => ?_, fun h k => h _⟩
  obtain ⟨k, hk⟩ := below_path x
  rw [← h k]
  exact fn_fixes hk g a

theorem top_next (g : Jumps T G) (z : O) :
    nextOf (top G) z = ⨆ k : ℕ, nextOf (fn (path k) G) z :=
  family_next (fun _ => fn_normal _ g) (fun k a => fn_fixes (path_lt k) g a) z

/-- Every forest is strictly below the limit. -/
theorem forest_lt_top (x : F) (g : Jumps T G) (z : O) :
    nextOf (fn x G) z < nextOf (top G) z := by
  obtain ⟨k, hk⟩ := below_path x
  rw [top_next g]
  exact (rank_strict hk g z).trans_le (Ordinal.le_iSup (fun k => nextOf (fn (path k) G) z) k)

/-- The first value of the limit is the supremum over all forests. -/
theorem top_eq (g : Jumps T G) (z : O) :
    nextOf (top G) z = ⨆ x : F, nextOf (fn x G) z := by
  apply le_antisymm
  · rw [top_next g]
    exact Ordinal.iSup_le fun k => Ordinal.le_iSup (fun x : F => nextOf (fn x G) z) (path k)
  · exact Ordinal.iSup_le fun x => (forest_lt_top x g z).le

/-! ### Row length 6 -/

theorem thin_enc : ∀ (x : F) (p i : ℕ), ∀ r ∈ enc x p i, r.1.length ≤ 6
  | .nil, _, _, r, m => by simp [enc] at m
  | .snoc a k, p, i, r, m => by
    change r ∈ enc a p i ++ nodeRow p (i+size a) :: enc k (i+size a) (i+size a+1) at m
    rcases List.mem_append.mp m with m | m
    · exact thin_enc a p i r m
    rcases List.mem_cons.mp m with rfl | m
    · exact node_len _ _
    · exact thin_enc k _ _ r m

theorem thin_forest (x : F) : ThinOp (forest x) := by
  intro j q r m
  rcases List.mem_append.mp m with m | m
  · exact thin_large j q r m
  · exact thin_enc x _ _ r m

/-- The ranks of the valid stable tapes whose rows have length at most `n`. -/
def narrowRanks (n : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ Stable P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a}

/-- Their supremum. -/
noncomputable def narrowSup (n : ℕ) : O := sSup (narrowRanks n)

theorem narrow_upper (n : ℕ) : stableSup ∈ upperBounds (narrowRanks n) :=
  fun _ ⟨_, v, k, _, r⟩ => BOPath.Projection.stable_le v k r

theorem narrow_le (n : ℕ) : narrowSup n ≤ stableSup := csSup_le' (narrow_upper n)

theorem narrow_le_start (t : Bare.Available) (hn : 2 ≤ n) :
    narrowSup n ≤ Bare.start t (n+1) :=
  csSup_le' fun _ ⟨_, v, _, nar, r⟩ => (narrow_rank t hn v nar r).le

/-- Over a thin supported base every forest is realised by a valid stable tape whose rows
have length at most 6. -/
theorem forest_tape (x : F) (g : Jumps T G) (k : Thin T) :
    nextOf (fn x G) coreBound ∈ narrowRanks 6 := by
  have b := forest_block x g
  refine ⟨_, b.root.valid, b.root.stable, ?_, b.rank⟩
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact stem_len r m
  rcases List.mem_append.mp m with m | m
  · exact factor_len r m
  · exact (thin_forest x).op k _ r m

theorem forest_lt_narrow (x : F) (g : Jumps T G) (k : Thin T) :
    nextOf (fn x G) coreBound < narrowSup 6 :=
  (rank_strict (y := .snoc x .nil) (by rw [o_succ]; exact lt_add_one _) g coreBound).trans_le
    (le_csSup ⟨_, narrow_upper 6⟩ (forest_tape (.snoc x .nil) g k))

/-- **The lower bound at row length 6.** -/
theorem top_le_narrow (g : Jumps T G) (k : Thin T) :
    nextOf (top G) coreBound ≤ narrowSup 6 := by
  rw [top_next g]
  exact Ordinal.iSup_le fun i => (forest_lt_narrow _ g k).le

/-- At the epsilon base the tape of the forest of value `ω ^ ω` (a path of three limit rows
under the first tail row): the sixteen rows of rank `H₀` and three more. -/
theorem path_rows : stem++(factorRows++(forest (path 3)).op epsStep (slot factorRows)) =
    [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
      ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),
      ([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),
      ([3,4,9,13,15,16],3),([0,1,2,9,16,17],3),([0,1,2,11,17,18],3),([0,1,2,17,18,19],3),
      ([0,1,2,18,19,20],3)] := by
  decide

/-- The epsilon base.  With `Λ` the least ordinal above `C` fixed by the function of every
forest: every forest rank is below `Λ`, they are strictly increasing in the ordinal of the
forest, and `Λ ≤ narrowSup 6 ≤ U`. -/
theorem six :
    (∀ x y : F, x.o < y.o →
      nextOf (fn x fun a : O => ε_ a) coreBound < nextOf (fn y fun a : O => ε_ a) coreBound) ∧
    (∀ x : F, nextOf (fn x fun a : O => ε_ a) coreBound ∈ narrowRanks 6) ∧
    (∀ x : F, nextOf (fn x fun a : O => ε_ a) coreBound <
      nextOf (top fun a : O => ε_ a) coreBound) ∧
    nextOf (top fun a : O => ε_ a) coreBound ≤ narrowSup 6 ∧ narrowSup 6 ≤ stableSup :=
  ⟨fun _ _ l => rank_strict l epsilon_jump _, fun x => forest_tape x epsilon_jump thin_eps,
    fun x => forest_lt_top x epsilon_jump _, top_le_narrow epsilon_jump thin_eps, narrow_le 6⟩

end LogicUnity.CrossRepo.RoadRankC

#print axioms LogicUnity.CrossRepo.RoadRankC.tower_strict
#print axioms LogicUnity.CrossRepo.RoadRankC.tower_lt_second
#print axioms LogicUnity.CrossRepo.RoadRankC.height_forest
#print axioms LogicUnity.CrossRepo.RoadRankC.below_path
#print axioms LogicUnity.CrossRepo.RoadRankC.top_mem
#print axioms LogicUnity.CrossRepo.RoadRankC.top_eq
#print axioms LogicUnity.CrossRepo.RoadRankC.forest_lt_top
#print axioms LogicUnity.CrossRepo.RoadRankC.narrow_le_start
#print axioms LogicUnity.CrossRepo.RoadRankC.forest_lt_narrow
#print axioms LogicUnity.CrossRepo.RoadRankC.top_le_narrow
#print axioms LogicUnity.CrossRepo.RoadRankC.path_rows
#print axioms LogicUnity.CrossRepo.RoadRankC.six
