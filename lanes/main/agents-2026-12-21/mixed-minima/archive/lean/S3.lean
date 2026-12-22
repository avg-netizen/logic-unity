import LogicUnity.CrossRepo.RealizeTapePointwiseFifth
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide
import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathArityDerivative

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open AppDyadicCritical (Leveled sig sig_zero dyadic shiftWord)
open BOPath.Above.Product (stem Form Upper Linked factorRows)
open RawFrozenSuffixCopy (High)

variable {a b c d e t N k : ℕ} {xs ys : List ℕ} {P U : Pat}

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

end LogicUnity.CrossRepo.RoadMixedMinima
