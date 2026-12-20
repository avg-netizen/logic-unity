import LogicUnity.CrossRepo.RealizeTapePointwiseTails

/-!
# Appending a triple

Each universal lower bound on the ratio of the last gap to an old
gap gives a multiplier when appending a triple from that old point.
The multiplier at the first position is two by ordinary doubling.
Thus the two earliest anchors propagate a lower bound by doubling
and squaring respectively.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open OmegaLinedSeeds
open AppFiniteCriticalAction RealizeFiniteOrbits AppMixedSuffix
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart

variable {P : Pat} {xs ys : List ℕ} {n k i a b q y N : ℕ} {f : LTerm}

def attach (P : Pat) (a : ℕ) := P ++ [expansionTag a P.length]

theorem attach_valid (v : Valid P) (h : a ≤ P.length) : Valid (attach P a) :=
  valid_snoc v (expansionTag_at h)

@[simp] theorem attach_length (P : Pat) (a : ℕ) : (attach P a).length = P.length+1 := by
  simp [attach]

@[simp] theorem last_attach (xs : List ℕ) (y : ℕ) : last (xs ++ [y]) = y := by
  simp [last]

theorem read_attach (h : i < xs.length) (y : ℕ) :
    read (xs ++ [y]) i = read xs i :=
  (read_prefix (List.prefix_append ..) h).symm

theorem read_end (xs : List ℕ) (y : ℕ) : read (xs ++ [y]) xs.length = y := by
  simp [RealizeTapeRecognition.read]

theorem read_image (h : i < xs.length) (f : ℕ → ℕ) :
    read (xs.map f) i = f (read xs i) := by
  rw [read_pos (by simpa using h : i < (xs.map f).length),read_pos h,List.getElem_map]

theorem first_lt (h : Admitted P xs) : read xs 0 < read xs 1 :=
  read_lt h.sorted (by decide) (by rw [h.length];omega)

theorem earlier (h : Admitted P xs) (l : i ≤ P.length) : read xs i < last xs := by
  rw [←read_last h]
  exact read_lt h.sorted (by omega) (by rw [h.length];omega)

/-- The image at a single level is an actual unlabelled chart as
long as its last point stays below that level. -/
theorem image_admitted (h : Admitted P xs) (v : actN N f (last xs) < N) :
    Admitted P (xs.map (actN N f)) := by
  have l : last xs < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  have b : ∀ i ∈ xs, actN N f i < N :=
    fun _ m => (actN_mono N f (le_last h m)).trans_lt v
  refine ⟨h.valid,by rw [List.length_map,h.length],?_,?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {_ _} m _ d => actN_strict_active d (b _ m)) h.sorted
  intro r m
  have u (j) (t : j ∈ r.1) : j < xs.length := by
    rw [h.length]
    exact Nat.lt_succ_of_le (valid_bounded h.valid _ m _ t)
  have s : r.1.map (read xs) ⊆ xs := by
    intro x t
    obtain ⟨i,k,rfl⟩ := List.mem_map.mp t
    rw [read_pos (u _ k)]
    exact List.getElem_mem _
  obtain ⟨w,p⟩ := (witness_at (N:=N)
    (fun _ a => (le_last h (s a)).trans_lt l) r.2).mp (h.rows r m)
  have e : r.1.map (read (xs.map (actN N f))) = (r.1.map (read xs)).map (actN N f) := by
    rw [List.map_map]
    exact List.map_congr_left (fun _ t => read_image (u _ t) _)
  unfold test
  rw [e]
  refine (witness_at (N:=N) ?_ _).mpr ⟨_,p.transport f⟩
  intro j t
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp t
  exact b _ (s k)

theorem attach_iff (v : Valid P) (l : a ≤ P.length) :
    Admitted (attach P a) (xs ++ [y]) ↔
      Admitted P xs ∧ last xs < y ∧ Triple (read xs a) (last xs) y := by
  have eq (h : Admitted P xs) :
      (test (xs ++ [y]) (expansionTag a P.length)).isSome = true ↔
        Triple (read xs a) (last xs) y := by
    have u := h.length
    show (RealizeRowSolver.witness [read (xs ++ [y]) a,
      read (xs ++ [y]) (P.length+1),read (xs ++ [y]) (P.length+2)] 1).isSome = true ↔ _
    rw [read_attach (by omega : a < xs.length),read_attach (by omega : P.length+1 < xs.length),
      read_last h,←u,read_end]
    rfl
  constructor
  · intro h
    have u : xs.length = P.length+2 := by
      have p := h.length
      rw [List.length_append,List.length_singleton,attach_length] at p
      omega
    have p : Admitted P xs := by
      have d := take_admitted h v (show P <+: attach P a from List.prefix_append ..)
      rw [←u,List.take_append_of_le_length le_rfl,List.take_length] at d
      exact d
    exact ⟨p,(List.pairwise_append.mp h.sorted).2.2 _ (last_mem p) _ (by simp),
      (eq p).mp (h.rows _ (List.mem_append_right _ (by simp)))⟩
  · rintro ⟨p,d,t⟩
    refine ⟨attach_valid v l,by simp [p.length],?_,?_⟩
    · refine List.pairwise_append.mpr ⟨p.sorted,by simp,?_⟩
      intro i m j k
      obtain rfl := List.mem_singleton.mp k
      exact (le_last p m).trans_lt d
    intro r m
    rcases List.mem_append.mp m with m|m
    · have e : r.1.map (read (xs ++ [y])) = r.1.map (read xs) :=
        List.map_congr_left (fun _ t => read_attach (by
          rw [p.length];exact Nat.lt_succ_of_le (valid_bounded v _ m _ t)) _)
      unfold test
      rw [e]
      exact p.rows _ m
    obtain rfl := List.mem_singleton.mp m
    exact (eq p).mpr t

theorem attach_cases (v : Valid P) (l : a ≤ P.length) (h : Admitted (attach P a) ys) :
    ∃ xs y, ys = xs ++ [y] ∧ Admitted P xs ∧ last xs < y ∧
      Triple (read xs a) (last xs) y := by
  cases ys using List.reverseRecOn with
  | nil => have := h.length; simp at this
  | append_singleton xs y => exact ⟨xs,y,rfl,(attach_iff v l).mp h⟩

/-- Uniform lower bound on the ratio of two gaps from the first position. -/
def Gain (P : Pat) (i q : ℕ) : Prop :=
  ∀ xs, Admitted P xs → q * (read xs i - read xs 0) ≤ last xs - read xs 0

/-- A lower bound fitted to the new triple, using only the old chart. -/
def Multiplier (P : Pat) (a q : ℕ) : Prop :=
  ∀ xs y, Admitted P xs → last xs < y → Triple (read xs a) (last xs) y →
    q * (last xs - read xs 0) ≤ y - read xs 0

theorem first_multiplier (P : Pat) : Multiplier P 0 2 := by
  intro xs y h d t
  have := RealizeTapeGaps.triple (earlier h (Nat.zero_le _)) t
  omega

theorem Gain.multiplier (l : 0 < a) (b : a ≤ P.length) (g : Gain P a q) :
    Multiplier P a q := by
  intro xs y h d t
  have u : a < xs.length := by rw [h.length];omega
  have z := read_lt h.sorted l u
  have v := earlier h b
  obtain ⟨f,c,e,r⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp t
  have a' := image_admitted h (r.trans_lt (Nat.lt_succ_self _))
  have i := g _ a'
  rw [←read_last a',read_image u,read_image (l.trans u),
    read_image (by rw [h.length];omega),read_last h,
    actN_fix (z.trans_eq c.symm),e,r] at i
  exact i

theorem Multiplier.gain (v : Valid P) (l : a ≤ P.length) (t : Multiplier P a b)
    (g : Gain P i q) (u : i ≤ P.length+1) : Gain (attach P a) i (b*q) := by
  intro ys h
  obtain ⟨xs,y,rfl,p,d,r⟩ := attach_cases v l h
  have len := p.length
  rw [read_attach (by omega : i < xs.length),read_attach (by omega : 0 < xs.length),
    last_attach,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left b (g _ p)).trans (t xs y p d r)

theorem Gain.double (v : Valid P) (g : Gain P 1 q) : Gain (attach P 0) 1 (2*q) :=
  (first_multiplier _).gain v (Nat.zero_le _) g (by omega)

theorem Gain.square (v : Valid P) (g : Gain P 1 q) : Gain (attach P 1) 1 (q*q) :=
  have l := v.base_len
  (g.multiplier (by decide) (by omega)).gain v (by omega) g (by omega)

theorem base_valid : Valid base := valid_iff_syntax.mpr (by decide)

theorem base_gain : Gain base 1 4 := by
  intro xs h
  have l : xs.length = 4 := h.length
  rcases xs with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨q,qs⟩⟩⟩⟩⟩ <;> simp at l
  have o := h.sorted
  simp at o
  have t : (RealizeRowSolver.witness [c,x,y,z] 1).isSome = true :=
    h.rows _ (show ([0,1,2,3],1) ∈ base by decide)
  obtain ⟨a,b⟩ := RealizeTapeGaps.four (by omega) (by omega) t
  change 4 * (x-c) ≤ z-c
  omega

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.image_admitted
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.attach_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Gain.multiplier
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Gain.double
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Gain.square
