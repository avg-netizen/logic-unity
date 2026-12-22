import LogicUnity.CrossRepo.RealizeTapePointwiseFifth
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide
import LogicUnity.CrossRepo.BOPathProductRows

/-!
# The first five addresses of every tape built on the Mixed stem

The stem is the base followed by the row [0,1,2,3,4] of stride two.
The rows after it in a Mixed tape are links [0,1,2,p,q,s] of stride
three with p,q,s at least 3, or rows with all entries at least 3.

For every valid tape of that shape the prefixes of length five of
admitted charts are exactly the admitted charts of the stem. On the
base points 0,1,2 a chart of the stem is a triple from 2 through an
address at least 4. Hence a pointwise least chart of the whole tape
begins [0,1,2,4,t] with t the least end of a triple from 2 through 4
and no chart of the stem may have a smaller fifth address.

Two squarings give 256 ≤ t. The eighth left power gives a triple
from 2 through 4 strictly below the fourth generator iterate, so
the generator orbit is never the least chart.

Totality of the critical action is used only to extend a prefix to a
whole chart and to see the fourth generator iterate.
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open AppDyadicCritical (Leveled sig sig_zero dyadic shiftWord)
open BOPath.Above.Product (stem Form Upper Linked)
open RawFrozenSuffixCopy (High)

variable {a b c d e t z N k : ℕ} {xs ys : List ℕ} {P U : Pat}

theorem stem_valid : Valid stem := valid_iff_syntax.mpr (by decide)

/-- The three words read off an admitted chart of the stem, at one level. -/
theorem stem_words (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    a < b ∧ b < c ∧ c < d ∧ d < e ∧
    (∃ u, sigN N u = a ∧ actN N u a = b ∧ actN N u b = c ∧ actN N u c = d) ∧
    (∃ w, sigN N w = a ∧ actN N w a = c ∧ actN N w b = d ∧ actN N w c = e) := by
  have o := h.sorted
  simp at o
  have g₁ : ∀ i ∈ [a,b,c,d], i < N := by simp; omega
  have g₂ : ∀ i ∈ [a,b,c,d,e], i < N := by simp; omega
  obtain ⟨u,⟨_,su⟩,ru⟩ := (witness_at g₁ 1).mp (h.rows ([0,1,2,3],1) (by decide))
  obtain ⟨w,⟨_,sw⟩,rw⟩ := (witness_at g₂ 2).mp (h.rows ([0,1,2,3,4],2) (by decide))
  exact ⟨by omega,by omega,by omega,by omega,
    ⟨u,su,ru 0 (by simp),ru 1 (by simp),ru 2 (by simp)⟩,
    ⟨w,sw,rw 0 (by simp),rw 1 (by simp),rw 2 (by simp)⟩⟩

/-- Applying the stride-two word to the orbit word gives a triple on the last three points. -/
theorem stem_derived (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    ∃ v, sigN N v = c ∧ actN N v c = d ∧ actN N v d = e := by
  obtain ⟨_,_,_,_,⟨u,su,u₀,u₁,_⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words h eN
  refine ⟨.dot w u,by rw [sigN_app,su,w₀],?_,?_⟩
  · have i := actN_app N w u a
    rwa [w₀,u₀,w₁] at i
  · have i := actN_app N w u b
    rwa [w₁,u₁,w₂] at i

theorem stem_triple (h : Admitted stem [a,b,c,d,e]) : Triple c d e := by
  obtain ⟨_,_,cd,de,_,_⟩ := stem_words h (Nat.lt_succ_self e)
  exact (triple_iff (by omega) (by omega) (Nat.lt_succ_self e)).mpr
    (stem_derived h (Nat.lt_succ_self e))

/-- The truncated link row through positions 3 and 4 is realized on every chart of the stem. -/
theorem stem_link (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    ∃ v, sigN N v = a ∧ actN N v a = d ∧ actN N v b = e := by
  obtain ⟨ab,bc,_,_,_,⟨w,sw,w₀,w₁,_⟩⟩ := stem_words h eN
  obtain ⟨v,sv,v₀,v₁⟩ := stem_derived h eN
  have fa : actN N v a = a := actN_fix (by rw [sv]; omega)
  have fb : actN N v b = b := actN_fix (by rw [sv]; omega)
  refine ⟨.dot v w,by rw [sigN_app,sw,fa],?_,?_⟩
  · have i := actN_app N v w a
    rwa [fa,w₀,v₀] at i
  · have i := actN_app N v w b
    rwa [fb,w₁,v₁] at i


private theorem shape {m : List ℕ} (ord : m.Pairwise (· < ·)) (hb : ∀ i ∈ m, 3 ≤ i ∧ i < 5) :
    m = [] ∨ m = [3] ∨ m = [4] ∨ m = [3,4] := by
  rcases m with _|⟨x,_|⟨y,_|⟨z,m⟩⟩⟩
  · simp
  · have := hb x (by simp)
    have : x = 3 ∨ x = 4 := by omega
    rcases this with rfl|rfl <;> simp
  · have hx := hb x (by simp)
    have hy := hb y (by simp)
    simp at ord
    have : x = 3 ∧ y = 4 := by omega
    obtain ⟨rfl,rfl⟩ := this
    simp
  · have hx := hb x (by simp)
    have hy := hb y (by simp)
    have hz := hb z (by simp)
    simp at ord
    omega

private theorem cut_high {l : List ℕ} (ord : l.Pairwise (· < ·)) (hi : High l) :
    l.filter (fun i => i < 5) = [] ∨ l.filter (fun i => i < 5) = [3] ∨
      l.filter (fun i => i < 5) = [4] ∨ l.filter (fun i => i < 5) = [3,4] := by
  apply shape (ord.filter _)
  intro i m
  obtain ⟨m,q⟩ := List.mem_filter.mp m
  exact ⟨hi i m,of_decide_eq_true q⟩

private theorem row_sig {w : LTerm} {ys : List ℕ} (h : 0 < ys.length)
    (s : sigN N w = ys[0]) (l : ys.length ≤ k) : Row N w ys k :=
  ⟨⟨h,s⟩,fun i hi => by omega⟩

/-- Every row of the two shapes produced by the grammar passes on the first five positions
of any chart of the stem. -/
theorem form_pass (h : Admitted stem [a,b,c,d,e]) {r : Raw.Row × ℕ} (f : Form r)
    (ord : r.1.Pairwise (· < ·)) (pos : 0 < r.2) :
    Pass (pins [a,b,c,d,e] r.1) r.2 := by
  obtain ⟨ab,bc,cd,de,⟨u,su,_⟩,_⟩ := stem_words h (Nat.lt_succ_self e)
  cases f with
  | upper t =>
    obtain ⟨hi,_⟩ := t
    rcases cut_high ord hi with q|q|q|q
    · have z : pins [a,b,c,d,e] r.1 = [] := by simp [pins,q]
      rw [z]; exact .inl rfl
    · have z : pins [a,b,c,d,e] r.1 = [d] := by simp [pins,q,RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨s,_⟩ := pair_actions de (Nat.lt_succ_self e)
      exact .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr
        ⟨_,row_sig (by simp) s (by simp; omega)⟩)
    · have z : pins [a,b,c,d,e] r.1 = [e] := by simp [pins,q,RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨s,_⟩ := pair_actions (Nat.lt_succ_self e) (Nat.lt_succ_self (e+1))
      exact .inr ((witness_at (N:=e+1+1) (by simp) _).mpr
        ⟨_,row_sig (by simp) s (by simp; omega)⟩)
    · have z : pins [a,b,c,d,e] r.1 = [d,e] := by simp [pins,q,RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨s,m⟩ := pair_actions de (Nat.lt_succ_self e)
      refine .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr ⟨_,⟨by simp,s⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      obtain e₁ : r.2 = 1 := by omega
      simpa [e₁] using m
  | @link w len hi =>
    have ow : w.Pairwise (· < ·) := (List.pairwise_append.mp ord).2.1
    have e₀ : ([0,1,2] ++ w).filter (fun i => i < 5) = [0,1,2] ++ w.filter (fun i => i < 5) := by
      rw [List.filter_append]; rfl
    rcases cut_high ow hi with q|q|q|q
    · have z : pins [a,b,c,d,e] ([0,1,2] ++ w) = [a,b,c] := by
        simp only [pins,List.length_cons,List.length_nil,Nat.reduceAdd,e₀,q]
        simp [RealizeTapeRecognition.read]
      rw [z]
      exact .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr
        ⟨u,row_sig (by simp) su (by simp)⟩)
    · have z : pins [a,b,c,d,e] ([0,1,2] ++ w) = [a,b,c,d] := by
        simp only [pins,List.length_cons,List.length_nil,Nat.reduceAdd,e₀,q]
        simp [RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨s,m⟩ := pair_actions (show a < d by omega) (show d < e+1 by omega)
      refine .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr ⟨_,⟨by simp,s⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      simpa using m
    · have z : pins [a,b,c,d,e] ([0,1,2] ++ w) = [a,b,c,e] := by
        simp only [pins,List.length_cons,List.length_nil,Nat.reduceAdd,e₀,q]
        simp [RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨s,m⟩ := pair_actions (show a < e by omega) (Nat.lt_succ_self e)
      refine .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr ⟨_,⟨by simp,s⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      simpa using m
    · have z : pins [a,b,c,d,e] ([0,1,2] ++ w) = [a,b,c,d,e] := by
        simp only [pins,List.length_cons,List.length_nil,Nat.reduceAdd,e₀,q]
        simp [RealizeTapeRecognition.read]
      rw [z]
      obtain ⟨v,s,v₀,v₁⟩ := stem_link h (Nat.lt_succ_self e)
      refine .inr ((witness_at (N:=e+1) (by simp; omega) _).mpr ⟨v,⟨by simp,s⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl
      · simpa using v₀
      · simpa using v₁

/-- On a tape made of the stem and rows of the two grammar shapes, the prefixes of length five
of admitted charts are exactly the admitted charts of the stem. -/
theorem prefix_iff (v : Valid (stem ++ U)) (f : Linked U) (l : xs.length = 5) :
    Project (stem ++ U) xs ↔ Admitted stem xs := by
  constructor
  · intro p
    exact (finished (P:=stem) l).mp ⟨stem_valid,l.le,p.sorted,
      fun r m => p.rows r (List.mem_append_left _ m)⟩
  · intro h
    refine ⟨v,by rw [l,List.length_append]; change 5 ≤ 3 + _ + 2; omega,h.sorted,fun r m => ?_⟩
    rcases List.mem_append.mp m with m'|m'
    · exact ((finished (P:=stem) l).mpr h).rows r m'
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
      rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at l
      exact form_pass h (f _ m') (v.rows i hi).increasing (v.rows i hi).step_pos


/-! ## Lower coordinates and the least chart of the stem -/

theorem stem_lower (h : Admitted stem [a,b,c,d,e]) : 1 ≤ b ∧ 2 ≤ c ∧ 4 ≤ d ∧ 5 ≤ e := by
  have o := h.sorted
  simp at o
  have w : (witness [a,b,c,d] 1).isSome = true := h.rows ([0,1,2,3],1) (by decide)
  have f := RealizeTapeGaps.four (by omega) (by omega) w
  omega

private theorem sig_of_move {w : LTerm} {x : ℕ} (m : actN N w 0 = x) (p : 0 < x) :
    sigN N w = 0 := by
  by_contra! q
  have f := actN_fix (Nat.pos_of_ne_zero q)
  omega

private theorem ident (N : ℕ) : ∃ W, ∀ i ≤ N, actN N W i = i := by
  have e : evalL N (shiftWord (2^N-1)) = 2^N := numeral_at (Nat.two_pow_pos N) le_rfl
  have s : sigN N (shiftWord (2^N-1)) = N :=
    (sigN_le N _).antisymm ((sigN_zero _ le_rfl).mp e)
  exact ⟨_,fun i l => top_identity s l⟩

/-- The orbit of any word is the image of the generator orbit under one word. -/
theorem orbit_pull (N : ℕ) (v : LTerm) :
    ∃ W, ∀ k, RealizeFiniteOrbits.orbit N v k = actN N W (RealizeFiniteOrbits.orbit N .gen k) := by
  induction v with
  | gen =>
    obtain ⟨W,h⟩ := ident N
    exact ⟨W,fun k => (h _ (orbit_le _ _ _)).symm⟩
  | dot x y _ ih =>
    obtain ⟨V,h⟩ := ih
    obtain ⟨W,c⟩ := exact_composite N x V
    exact ⟨W,fun k => by rw [orbit_app,h,c _ (orbit_le _ _ _)]⟩

private theorem gen_rows (b : 9 ≤ N) :
    Row N .gen [0,1,2] 1 ∧ Row N .gen [0,1,2,4] 1 := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small b
  constructor
  · refine ⟨⟨by simp,c⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact g₀
    · exact g₁
  · refine ⟨⟨by simp,c⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact g₀
    · exact g₁
    · exact g₂

/-- A chart of the stem on the base points from one word moving 0, 1, 2 to 2, 4, t. -/
theorem stem_of_word {W : LTerm} (b : 9 ≤ N) (tN : t < N) (lt : 4 < t)
    (w₀ : actN N W 0 = 2) (w₁ : actN N W 1 = 4) (w₂ : actN N W 2 = t) :
    Admitted stem [0,1,2,4,t] := by
  obtain ⟨r₀,r₁⟩ := gen_rows b
  refine ⟨stem_valid,rfl,by simp; omega,?_⟩
  intro r m
  simp [stem,base,BOPath.Above.leaf,nodeRow] at m
  rcases m with rfl|rfl|rfl
  · change (witness [0,1,2] 1).isSome = true
    exact (witness_at (N:=N) (by simp; omega) _).mpr ⟨_,r₀⟩
  · change (witness [0,1,2,4] 1).isSome = true
    exact (witness_at (N:=N) (by simp; omega) _).mpr ⟨_,r₁⟩
  · change (witness [0,1,2,4,t] 2).isSome = true
    refine (witness_at (N:=N) (by simp; omega) _).mpr ⟨W,⟨by simp,sig_of_move w₀ (by decide)⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact w₀
    · exact w₁
    · exact w₂

/-- On the base points the stem asks exactly for a triple from 2 through 4. -/
theorem stem_iff_triple : Admitted stem [0,1,2,4,t] ↔ Triple 2 4 t := by
  refine ⟨stem_triple,fun h => ?_⟩
  have lt : 6 ≤ t := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  let N := t+9
  obtain ⟨v,s,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp h
  obtain ⟨W,p⟩ := orbit_pull N v
  obtain ⟨c,g₀,g₁,_⟩ := generator_small (show 9 ≤ N by omega)
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
  rw [c,s] at p₀
  rw [c,s,g₀,v₀] at p₁
  rw [c,s,g₀,g₁,v₀,v₁] at p₂
  exact stem_of_word (show 9 ≤ N by omega) (by omega) (by omega) p₀.symm p₁.symm p₂.symm

/-- Two squarings: a triple from 2 through 4 ends at or above 256. -/
theorem triple_256 (h : Triple 2 4 t) : 256 ≤ t := by
  have lt : 6 ≤ t := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  let N := t+9
  have tN : t < N := by omega
  obtain ⟨v,s,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) tN).mp h
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (show 9 ≤ N by omega)
  have f₀ : actN N v 0 = 0 := actN_fix (by rw [s]; decide)
  have f₁ : actN N v 1 = 1 := actN_fix (by rw [s]; decide)
  let F := LTerm.dot v .gen
  have F₀ : actN N F 0 = 1 := by have i := actN_app N v .gen 0; rwa [f₀,g₀,f₁] at i
  have F₁ : actN N F 1 = 4 := by have i := actN_app N v .gen 1; rwa [f₁,g₁,v₀] at i
  have F₄ : actN N F 4 = t := by have i := actN_app N v .gen 2; rwa [v₀,g₂,v₁] at i
  have Fs : sigN N F = 0 := by change sigN N (.dot v .gen) = 0; rw [sigN_app,c,f₀]
  let G := LTerm.dot F .gen
  have Gs : sigN N G = 1 := by change sigN N (.dot F .gen) = 1; rw [sigN_app,c,F₀]
  have G₀ : actN N G 0 = 0 := actN_fix (by rw [Gs]; decide)
  have G₄ : actN N G 4 = actN N F 2 := by have i := actN_app N F .gen 1; rwa [F₁,g₁] at i
  have Gt : actN N G (actN N F 2) = t := by have i := actN_app N F .gen 2; rwa [g₂,F₄] at i
  have F₂ : actN N F 2 ≤ t := (actN_mono N F (by decide : 2 ≤ 4)).trans_eq F₄
  have q₁ := Slide.square (p:=0) (n:=2) (N:=N) (Slide.zero _) returns_four G
    (by rw [Gs]; decide) (by rw [G₀]; decide) (by rw [Nat.zero_add]; change actN N G 4 < N; omega)
  rw [Nat.zero_add] at q₁
  change 0 + 4*4 ≤ actN N G 4 at q₁
  have m : actN N G 16 ≤ t := (actN_mono N G (by omega : 16 ≤ actN N F 2)).trans_eq Gt
  have q₂ := Slide.square (p:=0) (n:=4) (N:=N) (Slide.zero _) (returns_sixteen Four.jump) G
    (by rw [Gs]; decide) (by rw [G₀]; decide) (by rw [Nat.zero_add]; change actN N G 16 < N; omega)
  rw [Nat.zero_add] at q₂
  change 0 + 16*16 ≤ actN N G 16 at q₂
  omega


private theorem orbit_row (b : 9 ≤ N) (hz : 4 ≤ z) (zN : z < N) :
    ∃ u, Row N u [0,1,2,z] 1 := by
  rcases hz.eq_or_lt with rfl|lt
  · exact ⟨_,(gen_rows b).2⟩
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small b
  obtain ⟨s,m⟩ := pair_actions lt zN
  have x₀ : actN N (pairWord 4 z) 0 = 0 := actN_fix (by rw [s]; decide)
  have x₁ : actN N (pairWord 4 z) 1 = 1 := actN_fix (by rw [s]; decide)
  have x₂ : actN N (pairWord 4 z) 2 = 2 := actN_fix (by rw [s]; decide)
  have u₀ := actN_app N (pairWord 4 z) .gen 0
  have u₁ := actN_app N (pairWord 4 z) .gen 1
  have u₂ := actN_app N (pairWord 4 z) .gen 2
  rw [x₀,g₀,x₁] at u₀
  rw [x₁,g₁,x₂] at u₁
  rw [x₂,g₂,m] at u₂
  refine ⟨.dot (pairWord 4 z) .gen,⟨by simp,by rw [sigN_app,c,x₀]; rfl⟩,?_⟩
  intro i l
  simp only [List.length_cons,List.length_nil] at l
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact u₀
  · exact u₁
  · exact u₂

/-- All charts of the stem on the base points 0, 1, 2. -/
theorem stem_base_iff : Admitted stem [0,1,2,z,t] ↔ 4 ≤ z ∧ Triple 2 z t := by
  refine ⟨fun h => ⟨(stem_lower h).2.2.1,stem_triple h⟩,?_⟩
  rintro ⟨hz,h⟩
  have lt : 2*z ≤ 2+t := RealizeTapeGaps.triple (by omega : 2 < z) h
  let N := t+9
  have b : 9 ≤ N := by omega
  obtain ⟨v,s,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp h
  obtain ⟨W,p⟩ := orbit_pull N v
  obtain ⟨c,g₀,g₁,_⟩ := generator_small b
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
  rw [c,s] at p₀
  rw [c,s,g₀,v₀] at p₁
  rw [c,s,g₀,g₁,v₀,v₁] at p₂
  obtain ⟨u,⟨_,su⟩,ru⟩ := orbit_row b hz (show z < N by omega)
  refine ⟨stem_valid,rfl,by simp; omega,?_⟩
  intro r m
  simp [stem,base,BOPath.Above.leaf,nodeRow] at m
  rcases m with rfl|rfl|rfl
  · change (witness [0,1,2] 1).isSome = true
    refine (witness_at (N:=N) (by simp; omega) _).mpr ⟨u,⟨by simp,su⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact ru 0 (by simp)
    · exact ru 1 (by simp)
  · change (witness [0,1,2,z] 1).isSome = true
    exact (witness_at (N:=N) (by simp; omega) _).mpr ⟨u,⟨by simp,su⟩,ru⟩
  · change (witness [0,1,2,z,t] 2).isSome = true
    refine (witness_at (N:=N) (by simp; omega) _).mpr
      ⟨W,⟨by simp,sig_of_move p₀.symm (by decide)⟩,?_⟩
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact p₀.symm
    · exact p₁.symm
    · exact p₂.symm


/-! ## A chart strictly below the generator orbit -/

private theorem next {x y z : ℕ} (k : ℕ)
    (u : actN N (shiftWord k) x = y) (v : actN N .gen x = z) :
    actN N (shiftWord (k+1)) y = actN N (shiftWord k) z := by
  rw [←u,shiftWord,actN_app,v]

private theorem large (h : evalL N (uL 4) ≠ 2^N) : 9 ≤ N := by
  by_contra! a
  have l := (sigN_zero _ le_rfl).mp RealizeOrbitSeparation.fourth_hidden
  exact h ((sigN_zero _ le_rfl).mpr (by rw [sigN_project a.le];omega))

/-- The eighth left power has critical index 3, sends 3 to 4, and sends 4 strictly below the
fourth generator iterate. -/
theorem eighth (h : evalL N (uL 4) ≠ 2^N) :
    sigN N (shiftWord 7) = 3 ∧ actN N (shiftWord 7) 3 = 4 ∧
      actN N (shiftWord 7) 4 < sigN N (uL 4) := by
  have b := large h
  have e := (finite_generator_rail h).1 4 le_rfl
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small b
  have g₄ : actN N .gen 4 = sigN N (uL 4) := by
    change sigN N (uL 0) = 0 at c
    rw [uL_finite_succ N 3,uL_finite_succ N 2,uL_finite_succ N 1,
      uL_finite_succ N 0,c,g₀,g₁,g₂]
  have a₁ := next 0 g₀ g₀ |>.trans g₁
  have a₂ := next 0 g₁ g₁ |>.trans g₂
  have a₄ := next 0 g₂ g₂ |>.trans g₄
  have d₂ := next 1 a₁ g₁ |>.trans a₂
  have d₄ := next 1 a₂ g₂ |>.trans a₄
  have f₂ : actN N (shiftWord 3) 2 = 3 :=
    (pair_actions (by decide : 2 < 3) (by omega : 3 < N)).2
  have f₄ := next 2 d₂ g₂ |>.trans d₄
  have p₃ := next 3 f₂ g₂ |>.trans f₄
  have p₂ : actN N (shiftWord 4) 2 < sigN N (uL 4) :=
    (actN_strict_active (by decide : 2 < 3)
      ((actN_mono N _ (by decide : 2 ≤ 3)).trans_lt (p₃.trans_lt e))).trans_eq p₃
  have q₁ : actN N (shiftWord 5) 1 = 3 :=
    (pair_actions (by decide : 1 < 3) (by omega : 3 < N)).2
  have p₁ : actN N (shiftWord 4) 1 = 3 := by
    have p₀ : actN N (shiftWord 4) 0 = 1 := by
      have u := (pair_actions (by decide : 2 < 3) (by omega : 3 < N)).1
      change sigN N (shiftWord 3) = 2 at u
      rw [← show actN N (shiftWord 3) 0 = 0 from actN_fix (by rw [u];decide),shiftWord,
        actN_app,g₀,actN_fix (by rw [u];decide)]
    exact (next 4 p₀ g₀).symm.trans q₁
  have q₃ := (next 4 p₁ g₁).trans_lt p₂
  have q₂ : actN N (shiftWord 5) 2 < sigN N (uL 4) :=
    (actN_strict_active (by decide : 2 < 3)
      ((actN_mono N _ (by decide : 2 ≤ 3)).trans_lt (q₃.trans e))).trans q₃
  have r₃ := (next 5 q₁ g₁).trans_lt q₂
  have m := pair_actions (by decide : 0 < 3) (by omega : 3 < N)
  change sigN N (shiftWord 6) = 0 ∧ actN N (shiftWord 6) 0 = 3 at m
  have r₂ : actN N (shiftWord 6) 2 < sigN N (uL 4) :=
    (actN_strict_active (by decide : 2 < 3)
      ((actN_mono N _ (by decide : 2 ≤ 3)).trans_lt (r₃.trans e))).trans r₃
  have y : 4 ≤ actN N (shiftWord 6) 1 := by
    have := actN_strict_active (a:=shiftWord 6) (by decide : 0 < 1) (m.2.trans_lt (by omega))
    omega
  have s := next 6 (rfl : actN N (shiftWord 6) 1 = _) g₁
  have n := pair_actions (by decide : 3 < 4) (by omega : 4 < N)
  change sigN N (shiftWord 7) = 3 ∧ actN N (shiftWord 7) 3 = 4 at n
  exact ⟨n.1,n.2,((actN_mono N _ y).trans_eq s).trans_lt r₂⟩

theorem stem_below (h : evalL N (uL 4) ≠ 2^N) :
    ∃ t, t < sigN N (uL 4) ∧ Admitted stem [0,1,2,4,t] := by
  have b := large h
  have e := (finite_generator_rail h).1 4 le_rfl
  obtain ⟨s,g₃,lt⟩ := eighth h
  obtain ⟨f,hf⟩ := Slide.pow 1 N (by change 2 + 2 < N; omega)
  have h₀ : actN N f 0 = 2 := hf 0 (by decide)
  have h₁ : actN N f 1 = 3 := hf 1 (by decide)
  have h₂ : actN N f 2 = 4 := hf 2 (by decide)
  have x₀ : actN N (shiftWord 7) 0 = 0 := actN_fix (by rw [s]; decide)
  have x₁ : actN N (shiftWord 7) 1 = 1 := actN_fix (by rw [s]; decide)
  have x₂ : actN N (shiftWord 7) 2 = 2 := actN_fix (by rw [s]; decide)
  have w₀ := actN_app N (shiftWord 7) f 0
  have w₁ := actN_app N (shiftWord 7) f 1
  have w₂ := actN_app N (shiftWord 7) f 2
  rw [x₀,h₀,x₂] at w₀
  rw [x₁,h₁,g₃] at w₁
  rw [x₂,h₂] at w₂
  have up := actN_strict_active (a:=shiftWord 7) (by decide : 3 < 4) (g₃.trans_lt (by omega))
  rw [g₃] at up
  exact ⟨_,lt,stem_of_word b (lt.trans e) up w₀ w₁ w₂⟩

variable (H : Leveled)

theorem stem_below_orbit : ∃ t, t < cap H stem ∧ Admitted stem [0,1,2,4,t] := by
  let N := sig H (uL 4) + 1
  have e : evalL N (uL 4) ≠ 2^N := mt (sig_zero H (uL 4) N).mp (Nat.not_succ_le_self _)
  obtain ⟨t,l,a⟩ := stem_below e
  rw [sigN_agrees H,min_eq_right (Nat.le_succ _)] at l
  exact ⟨t,by rw [cap_spec]; exact l,a⟩

/-- The shape of a least chart of the stem. -/
theorem stem_least_form (l : Least stem xs) :
    ∃ t, xs = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      ∀ ys, Admitted stem ys → t ≤ RealizeTapeRecognition.read ys 4 := by
  obtain ⟨t₀,lt,a₀⟩ := stem_below_orbit H
  have len : xs.length = 5 := l.1.length
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  have p := l.2 _ a₀
  simp only [List.forall₂_cons,List.forall₂_nil_right_iff,and_true] at p
  obtain ⟨hb,hc,hd,_⟩ := stem_lower l.1
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : c = 2 := by omega
  obtain rfl : d = 4 := by omega
  refine ⟨e,rfl,stem_triple l.1,triple_256 (stem_triple l.1),by omega,fun ys y => ?_⟩
  exact (pointwise_iff (l.1.length.trans y.length.symm)).mp (l.2 ys y) 4 (by simp)

include H in
/-- The exact criterion for the stem. The reverse direction needs no hypothesis. -/
theorem stem_least_iff :
    (∃ xs, Least stem xs) ↔
      ∃ t, Triple 2 4 t ∧ ∀ ys, Admitted stem ys → t ≤ RealizeTapeRecognition.read ys 4 := by
  constructor
  · rintro ⟨xs,l⟩
    obtain ⟨t,_,h,_,_,m⟩ := stem_least_form H l
    exact ⟨t,h,m⟩
  · rintro ⟨t,h,m⟩
    refine ⟨[0,1,2,4,t],stem_iff_triple.mpr h,fun ys y => ?_⟩
    have len : ys.length = 5 := y.length
    rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
    obtain ⟨hb,hc,hd,_⟩ := stem_lower y
    have := m _ y
    exact .cons (Nat.zero_le _) (.cons hb (.cons hc (.cons hd (.cons this .nil))))

/-! ## Every tape of the grammar shapes -/

include H in
/-- A least chart of a tape made of the stem and linked rows restricts to a least chart of
the stem. -/
theorem least_prefix (v : Valid (stem ++ U)) (f : Linked U) (l : Least (stem ++ U) ys) :
    Least stem (ys.take 5) := by
  have len : ys.length = (stem ++ U).length + 2 := l.1.length
  have five : (ys.take 5).length = 5 := by
    rw [List.length_take,len,List.length_append]
    change min 5 (3 + _ + 2) = 5
    omega
  refine ⟨(prefix_iff v f five).mp (restrict l.1 (List.take_prefix 5 ys)),fun zs a => ?_⟩
  have zl : zs.length = 5 := a.length
  obtain ⟨ws,b,s⟩ := ((prefix_iff v f zl).mpr a).extend H
  have t := List.forall₂_take 5 (l.2 ws b)
  have e := List.prefix_iff_eq_take.mp s
  rw [zl] at e
  rw [e]
  exact t

theorem linked_least (v : Valid (stem ++ U)) (f : Linked U) (l : Least (stem ++ U) ys) :
    ∃ t, ys.take 5 = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      ∀ zs, Admitted stem zs → t ≤ RealizeTapeRecognition.read zs 4 :=
  stem_least_form H (least_prefix H v f l)

/-- The generator orbit is never the least chart. -/
theorem linked_not_orbit (v : Valid (stem ++ U)) (f : Linked U) :
    ¬ Least (stem ++ U) (initialChart H (stem ++ U)) := by
  intro l
  obtain ⟨t,e,_,_,lt,_⟩ := linked_least H v f l
  have len : (initialChart H (stem ++ U)).length = (stem ++ U).length + 2 := l.1.length
  have u : 4 < (initialChart H (stem ++ U)).length := by
    rw [len,List.length_append]; change 4 < 3 + _ + 2; omega
  have r := take_read u
  rw [e,read_initial H _ 4 (by rw [List.length_append]; change 4 ≤ 3 + _ + 1; omega)] at r
  have c : cap H stem = _ := congrFun (RealizeTapeRecognition.orbit H stem) 4
  rw [c,← r] at lt
  exact lt.false


include H in
/-- The coordinates of a least chart after the fourth are bounded below by every triple from 2. -/
theorem linked_least_base (v : Valid (stem ++ U)) (f : Linked U) (l : Least (stem ++ U) ys)
    (hz : 4 ≤ z) (h : Triple 2 z t) : RealizeTapeRecognition.read ys 4 ≤ t := by
  obtain ⟨s,e,_,_,_,m⟩ := linked_least H v f l
  have len : ys.length = (stem ++ U).length + 2 := l.1.length
  have u : 4 < ys.length := by
    rw [len,List.length_append]; change 4 < 3 + _ + 2; omega
  have r := take_read u
  rw [e] at r
  rw [← r]
  exact m _ (stem_base_iff.mpr ⟨hz,h⟩)

end LogicUnity.CrossRepo.RoadMixedMinima

#print axioms LogicUnity.CrossRepo.RoadMixedMinima.prefix_iff
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_base_iff
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.triple_256
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_below
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_least_form
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.stem_least_iff
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.least_prefix
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.linked_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.linked_not_orbit
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.linked_least_base
