import LogicUnity.CrossRepo.RoadMixedLeastSeven
import LogicUnity.CrossRepo.RealizeTapePointwiseTails

/-!
# The seed: places 8 to 10, and when it has a least chart

Places are counted from 1; in `read xs i` the index i counts from 0.

* Any tape: `First P G`: G is an admitted chart that at each place is as small as the places before allow. **`least_iff_all`**: if P has a least chart, it is G; so there is one exactly if G is at every place at most every other chart.
  **`least_iff_step`**: exactly if at no place a chart that was at least G before, and somewhere larger, is below G. **`least_iff_meet`**: exactly if for every chart zs the list of the smaller numbers of G and zs, place by place, is again a chart.
* The seed behind [0,1,2,4,256,t,s]: **`eight_iff`**: place 8 asks for one word with critical index 4 that sends 4 to t, 256 to s, t to x (`Stride`); **`nine_iff`**: place 9 for `Quad t s x y`; **`ten_iff`**: place 10 for `Triple s y z`. **`chart_iff`**: all together. No hypothesis.
* **`place_raise`** (under `Leveled`, every tape): with a number every larger one is possible at the next place. For the words of places 7 to 10 also without hypothesis: `quad_up`, `stride_raise`, `Triple.raise`.
* **`greedy_exists`**: under `Leveled` the values v, w, x, y, z, each the least for the ones before, exist (`Greedy`); **`Greedy.first`**: [0,1,2,4,256,v,w,x,y,z] is an admitted chart and `First`.
* **`seed_criterion`**: the seed has a least chart exactly if five statements hold, one for each of the places 6 to 10. The places 1 to 5 need none, by `stem_least`.

Not decided: any of the five statements. No critical value is computed.
-/

namespace LogicUnity.CrossRepo.RoadMixedSeedCriterion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open AppDyadicCritical (Leveled)
open BOPath.Above.Product PointerCover.Stack

/-! ## Any tape -/

section
variable {P : Pat} {G ys zs : List ℕ}

/-- G is an admitted chart, and at each place the least number that occurs there in charts with the same numbers before. -/
def First (P : Pat) (G : List ℕ) : Prop :=
  Admitted P G ∧ ∀ m, Admitted P m → ∀ i < G.length, (∀ j < i, read m j = read G j) → read G i ≤ read m i

theorem First.least_eq (g : First P G) (l : Least P ys) : ys = G := by
  have len : ys.length = G.length := l.1.length.trans g.1.length.symm
  have le := (pointwise_iff len).mp (l.2 G g.1)
  have eq : ∀ i, i < G.length → read ys i = read G i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro b
      exact (le i (by omega)).antisymm (g.2 ys l.1 i b fun j k => ih j k (k.trans b))
  refine List.ext_getElem len fun i a b => ?_
  have := eq i b
  rwa [read_pos a,read_pos b] at this

/-- **If there is a least chart, it is G.** -/
theorem least_iff_first (g : First P G) : (∃ ys, Least P ys) ↔ Least P G :=
  ⟨fun ⟨_,l⟩ => g.least_eq l ▸ l,fun l => ⟨_,l⟩⟩

/-- **There is a least chart exactly if G is at every place at most every other chart.** -/
theorem least_iff_all (g : First P G) :
    (∃ ys, Least P ys) ↔ ∀ i < G.length, ∀ zs, Admitted P zs → read G i ≤ read zs i := by
  rw [least_iff_first g]
  constructor
  · intro l i b zs a
    exact (pointwise_iff (g.1.length.trans a.length.symm)).mp (l.2 zs a) i b
  · intro h
    exact ⟨g.1,fun zs a => (pointwise_iff (g.1.length.trans a.length.symm)).mpr fun i b => h i b zs a⟩

/-- At place i: a chart that is at least G before i, and larger somewhere before i, is not below G at i. In short: no larger number earlier allows a smaller one here. -/
def Step (P : Pat) (G : List ℕ) (i : ℕ) : Prop :=
  ∀ zs, Admitted P zs → (∀ j < i, read G j ≤ read zs j) → (∃ j < i, read G j < read zs j) → read G i ≤ read zs i

/-- **There is a least chart exactly if at no place a larger number earlier allows a smaller one.** -/
theorem least_iff_step (g : First P G) : (∃ ys, Least P ys) ↔ ∀ i < G.length, Step P G i := by
  rw [least_iff_all g]
  constructor
  · intro h i b zs a _ _
    exact h i b zs a
  · intro h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro b zs a
      have below : ∀ j < i, read G j ≤ read zs j := fun j k => ih j k (k.trans b) zs a
      by_cases e : ∃ j < i, read G j < read zs j
      · exact h i b zs a below e
      · refine g.2 zs a i b fun j k => ?_
        by_contra n
        exact e ⟨j,k,(below j k).lt_of_ne (Ne.symm n)⟩

/-- **There is a least chart exactly if with every chart zs also the list of the smaller numbers of G and zs is a chart.** -/
theorem least_iff_meet (g : First P G) :
    (∃ ys, Least P ys) ↔ ∀ zs, Admitted P zs → Admitted P (List.zipWith min G zs) := by
  have rd {zs : List ℕ} (a : Admitted P zs) (i : ℕ) (b : i < G.length) :
      read (List.zipWith min G zs) i = min (read G i) (read zs i) := by
    have l := g.1.length.trans a.length.symm
    rw [read_pos (by rw [List.length_zipWith]; omega),read_pos b,read_pos (b.trans_eq l),List.getElem_zipWith]
  constructor
  · intro h zs a
    have all := (least_iff_all g).mp h
    have l := g.1.length.trans a.length.symm
    have e : List.zipWith min G zs = G := by
      refine List.ext_getElem (by rw [List.length_zipWith]; omega) fun i b c => ?_
      have := rd a i c
      rw [min_eq_left (all i c zs a),read_pos b,read_pos c] at this
      exact this
    rw [e]
    exact g.1
  · intro h
    rw [least_iff_all g]
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro b zs a
      have := g.2 _ (h zs a) i b fun j k => by
        rw [rd a j (k.trans b),min_eq_left (ih j k (k.trans b) zs a)]
      rw [rd a i b] at this
      exact this.trans (min_le_right ..)
end

/-- **With a number every larger one is possible at the next place**, for every tape: so for given numbers before, the possible ones are all from a least one on. -/
theorem place_raise (H : Leveled) {P : Pat} {xs : List ℕ} {a b : ℕ} (p : Project P (xs++[a])) (l : a ≤ b) : Project P (xs++[b]) := by
  have srt := List.pairwise_append.mp p.sorted
  have top : ∀ i ∈ xs, i < a := fun i m => srt.2.2 i m a (by simp)
  refine ⟨p.valid,by simpa using p.length,?_,fun r m => ?_⟩
  · refine List.pairwise_append.mpr ⟨srt.1,by simp,fun i m j n => ?_⟩
    obtain rfl := List.mem_singleton.mp n
    exact (top i m).trans_le l
  · have old := p.rows r m
    obtain ⟨k,h,e⟩ := List.mem_iff_getElem.mp m
    have ord : r.1.Pairwise (· < ·) := e ▸ (p.valid.rows k h).increasing
    rw [pins_step ord] at old ⊢
    split at old
    · rename_i c
      rw [if_pos c]
      refine old.raise H (fun i n => ?_) l
      obtain ⟨j,q,rfl⟩ := List.mem_map.mp n
      have : j < xs.length := by simpa using (List.mem_filter.mp q).2
      rw [read_pos this]
      exact top _ (List.getElem_mem _)
    · rename_i c
      rwa [if_neg c]

/-! ## Words -/

variable {a b c d t s s' x x' y y' z v w : ℕ} {ys : List ℕ}

/-- The numbers of a word c ↦ b ↦ t ↦ s increase if c < b. -/
theorem quad_mono (h : Quad c b t s) (cb : c < b) : b < t ∧ t < s := by
  obtain ⟨N,g,l,_,g₀,g₁,g₂⟩ := h
  have bN : b < N := by
    by_contra q
    have := actN_mono N g (show N ≤ b by omega)
    rw [actN_cap,g₁] at this
    have := actN_mono N g this
    rw [actN_cap,g₂] at this
    omega
  have t₁ : b < t := by
    have := actN_strict_active (N:=N) (a:=g) cb (by rw [g₀]; exact bN)
    rwa [g₀,g₁] at this
  have t₂ : t < N := by
    by_contra q
    have := actN_mono N g (show N ≤ t by omega)
    rw [actN_cap,g₂] at this
    omega
  have := actN_strict_active (N:=N) (a:=g) t₁ (by rw [g₁]; exact t₂)
  rw [g₁,g₂] at this
  exact ⟨t₁,this⟩

theorem quad_up (h : Quad c b t s) (cb : c < b) (l : s ≤ s') : Quad c b t s' := by
  rcases l.eq_or_lt with rfl|l
  · exact h
  obtain ⟨u,o⟩ := quad_mono h cb
  obtain ⟨f,e,k⟩ := finite_pair l (show s' < s'+1 by omega)
  have q := (h.level (K:=s'+1) (by omega)).push (f:=f) (r:=t) (r':=s') (actN_fix (by omega)) (actN_fix (by omega)) (actN_fix (by omega)) k
  exact q.quad (Nat.lt_succ_self _)

theorem quad_row (cb : c < b) : Quad c b t s ↔ Pass [c,b,t,s] 1 := by
  constructor
  · intro h
    obtain ⟨u,o⟩ := quad_mono h cb
    obtain ⟨g,e,g₀,g₁,g₂⟩ := h.level (show s < s+1 by omega)
    refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨g,⟨by simp,e⟩,?_⟩)
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact g₀
    · exact g₁
    · exact g₂
  · intro h
    obtain ⟨N,hN⟩ : ∃ N, N = c+b+t+s+1 := ⟨_,rfl⟩
    obtain ⟨g,⟨_,e⟩,r⟩ := (witness_at (N:=N) (by simp; omega) _).mp (h.resolve_left (by simp))
    exact ⟨N,g,by omega,e,r 0 (by simp),r 1 (by simp),r 2 (by simp)⟩

/-- One word with critical index 4 that sends 4 to t, 256 to s and t to x. -/
def Stride (t s x : ℕ) : Prop := Pass [4,256,t,s,x] 2

/-- At every level above all its numbers. -/
theorem stride_at {N : ℕ} (n : 256 < N) (tN : t < N) (sN : s < N) (xN : x < N) :
    Stride t s x ↔ ∃ r, sigN N r = 4 ∧ actN N r 4 = t ∧ actN N r 256 = s ∧ actN N r t = x := by
  unfold Stride Pass
  rw [or_iff_right (by simp),witness_at (N:=N) (by simp; omega)]
  constructor
  · rintro ⟨r,⟨_,e⟩,k⟩
    exact ⟨r,e,k 0 (by simp),k 1 (by simp),k 2 (by simp)⟩
  · rintro ⟨r,e,r₀,r₁,r₂⟩
    refine ⟨r,⟨by simp,e⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact r₀
    · exact r₁
    · exact r₂

theorem stride_raise (h : Stride t s x) (u : 256 < t) (ts : t < s) (sx : s < x) (l : x ≤ x') : Stride t s x' := by
  rcases l.eq_or_lt with rfl|l
  · exact h
  obtain ⟨r,e,r₀,r₁,r₂⟩ := (stride_at (N:=x'+1) (by omega) (by omega) (by omega) (by omega)).mp h
  obtain ⟨f,c,k⟩ := finite_pair l (show x' < x'+1 by omega)
  have f₀ : actN (x'+1) f 4 = 4 := actN_fix (by omega)
  have f₁ : actN (x'+1) f 256 = 256 := actN_fix (by omega)
  have f₂ : actN (x'+1) f t = t := actN_fix (by omega)
  have f₃ : actN (x'+1) f s = s := actN_fix (by omega)
  refine (stride_at (N:=x'+1) (by omega) (by omega) (by omega) (by omega)).mpr ⟨.dot f r,by rw [sigN_app,e,f₀],?_,?_,?_⟩
  · have i := actN_app (x'+1) f r 4; rwa [f₀,r₀,f₂] at i
  · have i := actN_app (x'+1) f r 256; rwa [f₁,r₁,f₃] at i
  · have i := actN_app (x'+1) f r t; rwa [f₂,r₂,k] at i

/-- The second condition on place 8 follows from the first and the word of place 7: apply the one word to the other. -/
theorem stride_triple (q : Quad 4 256 t s) (h : Stride t s x) (sx : s < x) : Triple t s x := by
  obtain ⟨u,o⟩ := quad_lt q
  obtain ⟨r,_,r₀,r₁,r₂⟩ := (stride_at (N:=x+1) (by omega) (by omega) (by omega) (by omega)).mp h
  obtain ⟨g,e,g₀,g₁,_⟩ := q.level (show s < x+1 by omega)
  refine (triple_iff (N:=x+1) (by omega) (by omega) (by omega)).mpr ⟨.dot r g,by rw [sigN_app,e,r₀],?_,?_⟩
  · have i := actN_app (x+1) r g 4; rwa [r₀,g₀,r₁] at i
  · have i := actN_app (x+1) r g 256; rwa [r₁,g₁,r₂] at i

/-- A word c ↦ b ↦ … pulled back to 0, 1, 2. -/
theorem pull {N : ℕ} {g : LTerm} (n : 9 ≤ N) (c0 : 0 < c) (e : sigN N g = c) (g₀ : actN N g c = b) :
    ∃ W, sigN N W = 0 ∧ actN N W 0 = c ∧ actN N W 1 = b ∧ actN N W 2 = actN N g b := by
  obtain ⟨W,p⟩ := orbit_pull N g
  obtain ⟨o,h₀,h₁,_⟩ := generator_small n
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
  rw [o,e] at p₀
  rw [o,e,h₀,g₀] at p₁
  rw [o,e,h₀,h₁,g₀] at p₂
  refine ⟨W,?_,p₀.symm,p₁.symm,p₂.symm⟩
  by_contra q
  have f := actN_fix (N:=N) (a:=W) (Nat.pos_of_ne_zero q)
  omega

theorem link_two (s0 : 2 < s) (sy : s < y) : Pass [0,1,2,s,y] 3 := by
  obtain ⟨N,hN⟩ : ∃ N, N = y+9 := ⟨_,rfl⟩
  obtain ⟨g,e,k⟩ := finite_pair sy (show y < N by omega)
  obtain ⟨W,o,p₀,p₁,_⟩ := pull (by omega) (by omega) e k
  refine .inr ((witness_at (N:=N) (by simp; omega) _).mpr ⟨W,⟨by simp,o⟩,?_⟩)
  intro i l
  simp only [List.length_cons,List.length_nil] at l
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact p₀
  · exact p₁

theorem link_three (s0 : 2 < s) (sy : s < y) (yz : y < z) : Pass [0,1,2,s,y,z] 3 ↔ Triple s y z := by
  obtain ⟨N,hN⟩ : ∃ N, N = z+9 := ⟨_,rfl⟩
  rw [triple_iff (N:=N) (by omega) (by omega) (by omega),Pass,or_iff_right (by simp),witness_at (N:=N) (by simp; omega)]
  constructor
  · rintro ⟨W,_,r⟩
    have r₀ : actN N W 0 = s := r 0 (by simp)
    have r₁ : actN N W 1 = y := r 1 (by simp)
    have r₂ : actN N W 2 = z := r 2 (by simp)
    obtain ⟨o,h₀,h₁,_⟩ := generator_small (show 9 ≤ N by omega)
    refine ⟨.dot W .gen,by rw [sigN_app,o,r₀],?_,?_⟩
    · have i := actN_app N W .gen 0; rwa [r₀,h₀,r₁] at i
    · have i := actN_app N W .gen 1; rwa [r₁,h₁,r₂] at i
  · rintro ⟨g,e,g₀,g₁⟩
    obtain ⟨W,o,p₀,p₁,p₂⟩ := pull (by omega) (by omega) e g₀
    refine ⟨W,⟨by simp,o⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact p₀
    · exact p₁
    · exact p₂.trans g₁

/-! ## Places 8 to 10 -/

local notation "seed" => BOGainLimit.gainLimit

theorem mem_rows {r : List ℕ × ℕ} (m : r ∈ seed) : r = ([0,1,2],1) ∨ r = ([0,1,2,3],1) ∨ r = ([0,1,2,3,4],2) ∨ r = ([0,1,2,3,4,5],3) ∨
    r = ([3,4,5,6],1) ∨ r = ([3,4,5,6,7],2) ∨ r = ([5,6,7,8],1) ∨ r = ([0,1,2,6,8,9],3) := by
  rw [gain_rows] at m
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using m

/-- **Place 8.** -/
theorem eight_iff (q : Quad 4 256 t s) : Project seed [0,1,2,4,256,t,s,x] ↔ s < x ∧ Stride t s x := by
  obtain ⟨u,o⟩ := quad_lt q
  constructor
  · intro h
    refine ⟨?_,h.rows ([3,4,5,6,7],2) (by rw [gain_rows]; simp)⟩
    have := h.sorted
    simp at this
    omega
  · rintro ⟨sx,k⟩
    have old := seven_iff.mpr q
    refine ⟨old.valid,by rw [gain_rows]; simp,by simp; omega,?_⟩
    intro r m
    have before := old.rows r m
    rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · exact k
    · exact .inr (stride_triple q k sx)
    · exact before

/-- **Place 9.** -/
theorem nine_iff (p : Project seed [0,1,2,4,256,t,s,x]) :
    Project seed [0,1,2,4,256,t,s,x,y] ↔ Quad t s x y := by
  have q : Quad 4 256 t s := seven_iff.mp (p.restrict ⟨[x],rfl⟩)
  obtain ⟨u,o⟩ := quad_lt q
  have sx := ((eight_iff q).mp p).1
  constructor
  · intro h
    exact (quad_row o).mpr (h.rows ([5,6,7,8],1) (by rw [gain_rows]; simp))
  · intro k
    have xy := (quad_mono k o).2
    refine ⟨p.valid,by rw [gain_rows]; simp,by simp; omega,?_⟩
    intro r m
    have before := p.rows r m
    rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · exact (quad_row o).mp k
    · change Pass [0,1,2,s,y] 3
      exact link_two (by omega) (by omega)

/-- **Place 10.** -/
theorem ten_iff (p : Project seed [0,1,2,4,256,t,s,x,y]) :
    Project seed [0,1,2,4,256,t,s,x,y,z] ↔ y < z ∧ Triple s y z := by
  have srt := p.sorted
  simp at srt
  constructor
  · intro h
    have k := h.sorted
    simp at k
    exact ⟨by omega,(link_three (by omega) (by omega) (by omega)).mp (h.rows ([0,1,2,6,8,9],3) (by rw [gain_rows]; simp))⟩
  · rintro ⟨yz,k⟩
    refine ⟨p.valid,by rw [gain_rows]; simp,by simp; omega,?_⟩
    intro r m
    have before := p.rows r m
    rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · exact before
    · change Pass [0,1,2,s,y,z] 3
      exact (link_three (by omega) (by omega) yz).mpr k

/-- **The charts of the seed that begin 0, 1, 2, 4, 256.** -/
theorem chart_iff : Admitted seed [0,1,2,4,256,t,s,x,y,z] ↔
    Quad 4 256 t s ∧ (s < x ∧ Stride t s x) ∧ Quad t s x y ∧ y < z ∧ Triple s y z := by
  rw [← finished (by rw [gain_rows]; rfl)]
  constructor
  · intro h
    have h9 : Project seed [0,1,2,4,256,t,s,x,y] := h.restrict ⟨[z],rfl⟩
    have h8 : Project seed [0,1,2,4,256,t,s,x] := h.restrict ⟨[y,z],rfl⟩
    have h7 : Project seed [0,1,2,4,256,t,s] := h.restrict ⟨[x,y,z],rfl⟩
    have q := seven_iff.mp h7
    exact ⟨q,(eight_iff q).mp h8,(nine_iff h8).mp h9,(ten_iff h9).mp h⟩
  · rintro ⟨q,k,l,m⟩
    have h8 := (eight_iff q).mpr k
    exact (ten_iff ((nine_iff h8).mpr l)).mpr m

/-! ## The values, each the least for the ones before -/

structure Greedy (v w x y z : ℕ) : Prop where
  six : Triple 4 256 v
  six_le : ∀ t, Triple 4 256 t → v ≤ t
  seven : Quad 4 256 v w
  seven_le : ∀ s, Quad 4 256 v s → w ≤ s
  eight : w < x ∧ Stride v w x
  eight_le : ∀ t, w < t ∧ Stride v w t → x ≤ t
  nine : Quad v w x y
  nine_le : ∀ t, Quad v w x t → y ≤ t
  ten : y < z ∧ Triple w y z
  ten_le : ∀ t, y < t ∧ Triple w y t → z ≤ t

theorem Greedy.admitted (g : Greedy v w x y z) : Admitted seed [0,1,2,4,256,v,w,x,y,z] :=
  chart_iff.mpr ⟨g.seven,g.eight,g.nine,g.ten⟩

/-- **Under `Leveled` the values exist.** -/
theorem greedy_exists (H : Leveled) : ∃ v w x y z, Greedy v w x y z := by
  classical
  have next {xs : List ℕ} (p : Project seed xs) (l : xs.length < 10) : ∃ n, Project seed (xs++[n]) := by
    obtain ⟨N,k⟩ := p.next H (by rw [gain_rows]; exact l)
    exact ⟨N,k N le_rfl⟩
  have e6 := triple_exists H
  obtain ⟨v,v1,v2⟩ : ∃ v, Triple 4 256 v ∧ ∀ t, Triple 4 256 t → v ≤ t :=
    ⟨Nat.find e6,Nat.find_spec e6,fun t h => Nat.find_min' e6 h⟩
  obtain ⟨w,w1,w2⟩ := quad_least H v1
  have p7 := seven_iff.mpr w1
  have e8 : ∃ n, w < n ∧ Stride v w n := by obtain ⟨n,k⟩ := next p7 (by simp); exact ⟨n,(eight_iff w1).mp k⟩
  obtain ⟨x,x1,x2⟩ : ∃ x, (w < x ∧ Stride v w x) ∧ ∀ t, w < t ∧ Stride v w t → x ≤ t :=
    ⟨Nat.find e8,Nat.find_spec e8,fun t h => Nat.find_min' e8 h⟩
  have p8 := (eight_iff w1).mpr x1
  have e9 : ∃ n, Quad v w x n := by obtain ⟨n,k⟩ := next p8 (by simp); exact ⟨n,(nine_iff p8).mp k⟩
  obtain ⟨y,y1,y2⟩ : ∃ y, Quad v w x y ∧ ∀ t, Quad v w x t → y ≤ t :=
    ⟨Nat.find e9,Nat.find_spec e9,fun t h => Nat.find_min' e9 h⟩
  have p9 := (nine_iff p8).mpr y1
  have e10 : ∃ n, y < n ∧ Triple w y n := by obtain ⟨n,k⟩ := next p9 (by simp); exact ⟨n,(ten_iff p9).mp k⟩
  obtain ⟨z,z1,z2⟩ : ∃ z, (y < z ∧ Triple w y z) ∧ ∀ t, y < t ∧ Triple w y t → z ≤ t :=
    ⟨Nat.find e10,Nat.find_spec e10,fun t h => Nat.find_min' e10 h⟩
  exact ⟨v,w,x,y,z,v1,v2,w1,w2,x1,x2,y1,y2,z1,z2⟩

/-- The first five places of every chart of the seed are at least 0, 1, 2, 4, 256. -/
theorem stem_below {m : List ℕ} (h : Admitted seed m) (i : ℕ) (b : i < 5) : read [0,1,2,4,256] i ≤ read m i := by
  have len : m.length = 10 := h.length
  have p : Project seed (m.take 5) := restrict h (List.take_prefix _ _)
  have l5 : (m.take 5).length = 5 := by rw [List.length_take]; omega
  have a : Admitted stem (m.take 5) := by
    have p' := p
    rw [gain_limit_shape] at p'
    exact (prefix_iff factor_block.root.valid gain_linked l5).mp p'
  have k := (pointwise_iff (by rw [l5]; rfl)).mp (RoadStem256.stem_least.2 _ a) i (by simpa using b)
  rwa [read_prefix (List.take_prefix 5 m) (by omega)] at k

/-- **The values give a chart that at each place is as small as the places before allow.** -/
theorem Greedy.first (g : Greedy v w x y z) : First seed [0,1,2,4,256,v,w,x,y,z] := by
  refine ⟨g.admitted,fun m h i b eq => ?_⟩
  by_cases i5 : i < 5
  · have := stem_below h i i5
    rwa [read_prefix (ys:=[0,1,2,4,256,v,w,x,y,z]) ⟨[v,w,x,y,z],rfl⟩ (by simpa using i5)] at this
  have len : m.length = 10 := h.length
  rcases m with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|⟨m4,_|⟨m5,_|⟨m6,_|⟨m7,_|⟨m8,_|⟨m9,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  obtain rfl : m0 = 0 := eq 0 (by omega)
  obtain rfl : m1 = 1 := eq 1 (by omega)
  obtain rfl : m2 = 2 := eq 2 (by omega)
  obtain rfl : m3 = 4 := eq 3 (by omega)
  obtain rfl : m4 = 256 := eq 4 (by omega)
  obtain ⟨q,k,l,n⟩ := chart_iff.mp h
  simp only [List.length_cons,List.length_nil] at b
  rcases show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega with rfl|rfl|rfl|rfl|rfl
  · exact g.six_le _ (quad_six q)
  · obtain rfl : m5 = v := eq 5 (by omega)
    exact g.seven_le _ q
  · obtain rfl : m5 = v := eq 5 (by omega)
    obtain rfl : m6 = w := eq 6 (by omega)
    exact g.eight_le _ k
  · obtain rfl : m5 = v := eq 5 (by omega)
    obtain rfl : m6 = w := eq 6 (by omega)
    obtain rfl : m7 = x := eq 7 (by omega)
    exact g.nine_le _ l
  · obtain rfl : m5 = v := eq 5 (by omega)
    obtain rfl : m6 = w := eq 6 (by omega)
    obtain rfl : m7 = x := eq 7 (by omega)
    obtain rfl : m8 = y := eq 8 (by omega)
    exact g.ten_le _ n

/-! ## The criterion -/

/-- **The seed has a least chart exactly if five statements hold**, one for each of the places 6 to 10 (i = 5, …, 9): no chart that is at least [0,1,2,4,256,v,w,x,y,z] before this place, and larger somewhere, is below it here. -/
theorem seed_criterion (g : Greedy v w x y z) :
    (∃ ys, Least seed ys) ↔ ∀ i, 5 ≤ i → i < 10 → Step seed [0,1,2,4,256,v,w,x,y,z] i := by
  rw [least_iff_step g.first]
  constructor
  · intro h i _ b
    exact h i (by simpa using b)
  · intro h i b
    by_cases i5 : i < 5
    · intro zs a _ _
      have := stem_below a i i5
      rwa [read_prefix (ys:=[0,1,2,4,256,v,w,x,y,z]) ⟨[v,w,x,y,z],rfl⟩ (by simpa using i5)] at this
    · exact h i (by omega) (by simpa using b)

/-- One chart that is smaller at one place is enough for the negative. -/
theorem no_least (g : Greedy v w x y z) {zs : List ℕ} (a : Admitted seed zs) {i : ℕ} (b : i < 10)
    (l : read zs i < read [0,1,2,4,256,v,w,x,y,z] i) : ¬ ∃ ys, Least seed ys := fun h =>
  absurd ((least_iff_all g.first).mp h i (by simpa using b) zs a) (by omega)

/-- **The same with one statement**: with every chart also the list of the smaller numbers, place by place, is a chart. -/
theorem seed_meet (g : Greedy v w x y z) :
    (∃ ys, Least seed ys) ↔ ∀ zs, Admitted seed zs → Admitted seed (List.zipWith min [0,1,2,4,256,v,w,x,y,z] zs) :=
  least_iff_meet g.first

end LogicUnity.CrossRepo.RoadMixedSeedCriterion

#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.least_iff_first
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.least_iff_all
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.least_iff_step
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.least_iff_meet
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.place_raise
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.quad_up
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.stride_raise
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.stride_triple
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.eight_iff
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.nine_iff
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.ten_iff
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.chart_iff
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.greedy_exists
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.Greedy.first
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.seed_criterion
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.no_least
#print axioms LogicUnity.CrossRepo.RoadMixedSeedCriterion.seed_meet
