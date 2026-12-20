import LogicUnity.CrossRepo.RealizeTapePointwiseBinary
import LogicUnity.CrossRepo.RealizeTapePointwiseCenter

/-!
# Gap bounds for arbitrary charts on a string of binary anchors

Record the lower bound 2^(b+e) on the final gap whenever the initial
gap is at least 2^b and every power of two smaller than e divides b.
The quantification over b permits reapplying the statement to a
transformed chart with a much larger initial gap.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Binary

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart

variable {P Q : Pat} {xs : List ℕ} {a b c i j x y k n e : ℕ}

def Divisible (e b : ℕ) := ∀ i : ℕ, 2^i < e → 2^i ∣ b

theorem Divisible.mono (h : Divisible e b) (l : n ≤ e) : Divisible n b :=
  fun _ d => h _ (d.trans_le l)

theorem divisible (d : 2^k ∣ b) (v : e ≤ 2^(k+1)) : Divisible e b := by
  intro i l
  exact (pow_dvd_pow 2 (Nat.le_of_lt_succ (exp_lt (l.trans_le v)))).trans d

def Lower (P : Pat) (e : ℕ) : Prop :=
  ∀ xs, Admitted P xs → ∀ {b}, Divisible e b → read xs 0 + 2^b ≤ read xs 1 →
    read xs 0 + 2^(b+e) ≤ last xs

structure Engine (P : Pat) (e : ℕ) : Prop where
  valid : Valid P
  size : 2 ≤ e
  lower : Lower P e
  previous : ∀ k : ℕ, 2^k < e → e < 2^(k+1) →
    ∃ Q, Valid Q ∧ P = attach Q 0 ∧ Lower Q (e-1)

theorem Lower.absolute (h : Lower P e) (v : Admitted P xs) : read xs 0 + 2^e ≤ last xs := by
  have t := h _ v (b:=0) (fun _ _ => dvd_zero _) (first_lt v)
  rwa [Nat.zero_add] at t

theorem base_engine : Engine base 2 := by
  refine ⟨base_valid,le_rfl,?_,?_⟩
  · intro xs h b _ l
    have t := base_gain _ h
    have m := earlier h (Nat.zero_le _)
    rw [pow_add,show 2^2 = 4 by decide]
    omega
  intro k l u
  have := exp_lt (j:=1) l
  obtain rfl : k = 0 := by omega
  exact u.false.elim

theorem Engine.double (s : Engine P e) : Engine (attach P 0) (e+1) := by
  refine ⟨attach_valid s.valid (Nat.zero_le _),s.size.trans (Nat.le_succ _),?_,
    fun _ _ _ => ⟨P,s.valid,rfl,s.lower⟩⟩
  intro ys h b d l
  obtain ⟨xs,y,rfl,w,u,p⟩ := attach_cases s.valid (Nat.zero_le _) h
  have z := w.length
  rw [read_attach (by omega : 0 < xs.length),read_attach (by omega : 1 < xs.length)] at l
  have a := s.lower xs w (d.mono (Nat.le_succ _)) l
  have g := RealizeTapeGaps.triple (earlier w (Nat.zero_le _)) p
  rw [read_attach (by omega : 0 < xs.length),last_attach,←Nat.add_assoc,pow_succ]
  omega

theorem first_triple (h : Admitted P xs) :
    ∃ z, read xs 1 < z ∧ Triple (read xs 0) (read xs 1) z ∧ 2*z ≤ read xs 0 + last xs := by
  have s := take_admitted h base_valid h.valid.starts
  generalize u : xs.take (base.length+2) = ys at s
  have t : ys <+: xs := u ▸ List.take_prefix _ _
  have m := (le_last h (t.subset (last_mem s)))
  have l : ys.length = 4 := s.length
  rcases ys with _|⟨c,_|⟨a,_|⟨x,_|⟨y,_|⟨q,qs⟩⟩⟩⟩⟩ <;> simp at l
  have r := s.sorted
  simp at r
  have j : (RealizeRowSolver.witness [c,a,x,y] 1).isSome = true :=
    s.rows _ (show ([0,1,2,3],1) ∈ base by decide)
  obtain ⟨_,k⟩ := RealizeTapeGaps.four (by omega) (by omega) j
  change y ≤ last xs at m
  rw [←read_prefix t (by simp : 0 < [c,a,x,y].length),
    ←read_prefix t (by simp : 1 < [c,a,x,y].length)]
  exact ⟨x,(by change a < x;omega),s.rows ([0,1,2],1) (by decide),
    (by change 2*x ≤ c+last xs;omega)⟩

theorem Engine.image_edge (s : Engine P e) (l : 2^k < e) (u : e < 2^(k+1))
    (h : Admitted P xs) (v : last xs < y) (a : Triple (read xs 1) (last xs) y)
    (d : 2^(k+1) ∣ b) (r : read xs 0 + 2^(b+e) ≤ last xs) :
    ∃ z, read xs 0 + 2^(b+2^(k+1)) ≤ z ∧ z < y ∧ Triple (read xs 0) z y := by
  obtain ⟨Q,t,rfl,g⟩ := s.previous k l u
  have z := first_lt h
  have w := earlier h (Nat.zero_le _)
  have m := earlier h (le_trans (show 1 ≤ 2 by decide) s.valid.base_len)
  obtain ⟨f,c,p,q⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp a
  have o := image_admitted h (q.trans_lt (Nat.lt_succ_self _))
  have x₀ : read (xs.map (actN (y+1) f)) 0 = read xs 0 := by
    rw [read_image (by rw [h.length];omega),actN_fix (z.trans_eq c.symm)]
  have x₁ : read (xs.map (actN (y+1) f)) 1 = last xs := by
    rw [read_image (by rw [h.length];omega),p]
  have x₂ : last (xs.map (actN (y+1) f)) = y := by
    rw [←read_last o,read_image (by rw [h.length];omega),read_last h,q]
  obtain ⟨ys,j,eq,k',r',a'⟩ := attach_cases t (Nat.zero_le _) o
  have len := k'.length
  rw [eq,read_attach (by omega : 0 < ys.length)] at x₀
  rw [eq,read_attach (by omega : 1 < ys.length)] at x₁
  rw [eq,last_attach] at x₂
  rw [x₀,x₂] at a'
  have dv : 2^k ∣ b+2^k := dvd_add ((pow_dvd_pow 2 (Nat.le_succ k)).trans d) (dvd_refl _)
  have gl : read ys 0 + 2^(b+2^k) ≤ read ys 1 := by
    rw [x₀,x₁]
    exact (Nat.add_le_add_left (pow_le (Nat.add_le_add_left l.le b)) _).trans r
  have j' := g ys k' (divisible dv (by omega)) gl
  rw [x₀] at j'
  exact ⟨_,(Nat.add_le_add_left (pow_le (by rw [pow_succ];omega)) _).trans j',
    r'.trans_eq x₂,a'⟩

end LogicUnity.CrossRepo.RealizeTapePointwise.Binary

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.base_engine
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Engine.double
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Engine.image_edge
