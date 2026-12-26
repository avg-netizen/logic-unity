import LogicUnity.CrossRepo.GeminiMixedSeedPlaces

/-!
# Overlapping columns for Mixed tapes

The terminal four addresses of the seed also sit on a second column,
based three places later. One can feed a chain length of this column
to the first column before counting its addresses.
-/

namespace LogicUnity.CrossRepo.CodexMinimaNested

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open BOPath.Above.Product (stem Jumps factorRows)
open PointerCover.Stack

local notation "seed" => BOGainLimit.gainLimit
variable {a b c d e t s r u p q i j m n x y z v w : ℕ}

/-- How many links a chain produces three columns earlier. -/
def liftCount (n : ℕ) := tower (C2 (2 ^ n))

/-- Three applications of the column laws. The result is a chain
available for further use, before any estimate by a number. -/
theorem lift_chain (cd : c < d) (de : d < e) (et : e < t) (ts : t < s)
    (A : Triple c d e) (B : Quad d e t s) (P : Chain t s n z) :
    Chain c d (liftCount n) z := by
  have T := quad_triple B ts et de
  have Q := quad_chain B de et ts P
  exact double_chain A cd de (double_chain T de et (Q.column T de et))

/-- When the initial and the later quad overlap on a single address,
the two column functions compose. -/
theorem nested (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (et : e < t) (ts : t < s)
    (Z : Quad a b c d) (A : Triple c d e) (B : Quad d e t s) (P : Chain t s n z) :
    a + liftCount (liftCount n) ≤ z :=
  (lift_chain cd de et ts A B P).column_count (quad_triple Z cd bc ab) Z ab bc cd

/-- The last two quads and the final link furnish the three chain
lengths 1, 2, 4 over address 5. The stride-two row is not needed. -/
theorem tail_chains (ts : t < s) (sr : s < r) (ru : r < u) (up : u < p)
    (C : Quad t s r u) (D : Triple s u p) :
    Chain t s 1 r ∧ Chain t s 2 u ∧ Chain t s 4 p := by
  have T := quad_triple C ru sr ts
  have V : Triple s r u := by
    obtain ⟨f,sf,ft,fs,fr⟩ := C.level (K:=u+1) (by omega)
    refine (triple_iff (N:=u+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot f f,by rw [sigN_app,sf,ft],?_,?_⟩
    · have l := actN_app (u+1) f f t
      rwa [ft,fs] at l
    · have l := actN_app (u+1) f f s
      rwa [fs,fr] at l
  have P : Chain s r 1 u := .snoc (.nil sr) ru V
  have Q : Chain s r 2 p := .snoc P up D
  exact ⟨.snoc (.nil ts) sr T, double_chain T ts sr P, double_chain T ts sr Q⟩

/-- A simultaneous bound for places 7 to 10 of every seed chart. -/
theorem seed_nested (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) :
    a + liftCount (liftCount 0) ≤ s ∧
    a + liftCount (liftCount 1) ≤ r ∧
    a + liftCount (liftCount 2) ≤ u ∧
    a + liftCount (liftCount 4) ≤ p := by
  have ord := h.sorted
  simp at ord
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  have de : d < e := by omega
  have et : e < t := by omega
  have ts : t < s := by omega
  have sr : s < r := by omega
  have ru : r < u := by omega
  have up : u < p := by omega
  have top := Nat.lt_succ_self p
  obtain ⟨_,⟨f,sf,fa,fb,fc⟩,_,⟨g,sg,gd,ge,gt⟩,⟨y,sy,yt,ys,yr⟩,⟨q,_,qa,qb,qc⟩⟩ :=
    gain_words h top
  have Z : Quad a b c d := ⟨p+1,f,by omega,sf,fa,fb,fc⟩
  have B : Quad d e t s := ⟨p+1,g,by omega,sg,gd,ge,gt⟩
  have C : Quad t s r u := ⟨p+1,y,by omega,sy,yt,ys,yr⟩
  have A := (gain_level_four h top).1.triple cd de (by omega)
  have D : Triple s u p := by
    refine (triple_iff (N:=p+1) (by omega) (by omega) top).mpr
      ⟨.dot q f,by rw [sigN_app,sf,qa],?_,?_⟩
    · have l := actN_app (p+1) q f a
      rwa [qa,fa,qb] at l
    · have l := actN_app (p+1) q f b
      rwa [qb,fb,qc] at l
  obtain ⟨R,U,P⟩ := tail_chains ts sr ru up C D
  exact ⟨nested ab bc cd de et ts Z A B (.nil ts),nested ab bc cd de et ts Z A B R,
    nested ab bc cd de et ts Z A B U,nested ab bc cd de et ts Z A B P⟩

theorem lift_monotone : StrictMono liftCount := by
  have k : StrictMono C2 :=
    strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  have E : StrictMono (fun n : ℕ => (2:ℕ)^n) := fun _ _ l => Nat.pow_lt_pow_right (by decide) l
  exact E.comp (E.comp (k.comp E))

theorem lift_zero : liftCount 0 = 4 := by decide
theorem lift_one : liftCount 1 = 256 := by decide
theorem lift_two : liftCount 2 = tower 2059 := by
  unfold liftCount
  rw [show (2:ℕ)^2 = 4 by decide,C2_four]
theorem lift_four : liftCount 4 = tower (C2 16) := by
  unfold liftCount
  rw [show (2:ℕ)^4 = 16 by decide]

/-- These bounds hold on *all* Mixed copies. Only the front of the
grammar is needed, so the term and base may be arbitrary. -/
theorem mixed_nested {T : ℕ → Pat} {M : Mixed} {ys : List ℕ}
    (h : Admitted (M.tape T) ys) :
    read ys 0 + liftCount (liftCount 0) ≤ read ys 6 ∧
    read ys 0 + liftCount (liftCount 1) ≤ read ys 7 ∧
    read ys 0 + liftCount (liftCount 2) ≤ read ys 8 ∧
    read ys 0 + liftCount (liftCount 4) ≤ read ys 9 := by
  have pre : seed <+: M.tape T := by
    obtain ⟨U,k⟩ := Mixed.Parse.factor_front T M
    rw [Mixed.tape,k,←List.append_assoc,gain_limit_shape]
    exact List.prefix_append ..
  have st : Admitted seed (ys.take 10) :=
    take_admitted h (by rw [gain_limit_shape]; exact BOPath.Above.Product.factor_block.root.valid) pre
  have l : (ys.take 10).length = 10 := st.length
  have pref := List.take_prefix 10 ys
  rw [←read_prefix pref (by omega : 0 < (ys.take 10).length),
    ←read_prefix pref (by omega : 6 < (ys.take 10).length),
    ←read_prefix pref (by omega : 7 < (ys.take 10).length),
    ←read_prefix pref (by omega : 8 < (ys.take 10).length),
    ←read_prefix pref (by omega : 9 < (ys.take 10).length)]
  generalize ys.take 10 = xs at st l ⊢
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  exact seed_nested st

end LogicUnity.CrossRepo.CodexMinimaNested

#print axioms LogicUnity.CrossRepo.CodexMinimaNested.lift_chain
#print axioms LogicUnity.CrossRepo.CodexMinimaNested.nested
#print axioms LogicUnity.CrossRepo.CodexMinimaNested.seed_nested
#print axioms LogicUnity.CrossRepo.CodexMinimaNested.lift_monotone
#print axioms LogicUnity.CrossRepo.CodexMinimaNested.mixed_nested
