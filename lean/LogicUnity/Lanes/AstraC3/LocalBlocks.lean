import LogicUnity.Lanes.AstraC3.RankRanges
namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private def identityRows (L : Fin 4 → Prop) [DecidablePred L] (M : Block) : Block :=
  fun i j => if L i then (1 : Block) i j else M i j

private theorem rank_identityRows (L : Fin 4 → Prop) [DecidablePred L] (M : Block)
    (hz : ∀ i j, ¬ L i → L j → M i j = 0) : M.rank ≤ (identityRows L M).rank := by
  let N : Block := fun i j => if L i then M i j else (1 : Block) i j
  have e : identityRows L M * N = M := by
    ext i j
    by_cases h : L i
    · have row (k) : identityRows L M i k = (1 : Block) i k := by simp [identityRows,h]
      rw [Matrix.mul_apply]
      simp only [row]
      rw [← Matrix.mul_apply,Matrix.one_mul]
      simp [N,h]
    · rw [Matrix.mul_apply]
      calc ∑ k, identityRows L M i k * N k j = ∑ k, M i k * (1 : Block) k j := by
             apply Finset.sum_congr rfl;intro k _
             by_cases hk : L k <;> simp [identityRows,N,h,hk,hz i k h]
           _ = M i j := by rw [← Matrix.mul_apply,Matrix.mul_one]
  exact (congrArg Matrix.rank e).symm.le.trans (Matrix.rank_mul_le_left _ _)

def InClass (I : MatrixInterp 4) (o i : Fin 4) := returnsTo I i o ∧ returnsTo I o i

def localBlock (I : MatrixInterp 4) (o : Fin 4) (M : Block) : Block := by
  classical exact fun i j => if InClass I o i ∧ InClass I o j then M i j else (1 : Block) i j

/-- Replacing the complement of one support component by an identity matrix can
only raise rank. This compares the original matrix with one padded component. -/
theorem rank_localBlock (I : MatrixInterp 4) (o : Fin 4) (M : Block) (supp : Supported (returnsTo I) M) :
    M.rank ≤ (localBlock I o M).rank := by
  classical
  let L := fun i => returnsTo I i o ∧ ¬ returnsTo I o i
  let H := fun i => ¬ returnsTo I i o
  have hL (i j) (hi : ¬ L i) (hj : L j) : M i j = 0 := by
    by_contra h
    have ij := supp i j h
    have io := returns_trans I ij hj.1
    exact hi ⟨io,fun oi => hj.2 (returns_trans I oi ij)⟩
  have hH (i j) (hi : H i) (hj : ¬ H j) : M i j = 0 := by
    by_contra h
    exact hi (returns_trans I (supp i j h) (not_not.mp hj))
  let N := identityRows L M
  have hN (i j) (hi : ¬ H i) (hj : H j) : Nᵀ i j = 0 := by
    have nj : ¬ L j := fun p => hj p.1
    simp [N,identityRows,Matrix.transpose_apply,nj,hH j i hj hi]
  have h1 := rank_identityRows L M hL
  have h2 := rank_identityRows H Nᵀ hN
  rw [Matrix.rank_transpose] at h2
  have e : (identityRows H Nᵀ)ᵀ = localBlock I o M := by
    ext i j
    by_cases same : i = j
    · subst j
      by_cases hi : returnsTo I i o <;> by_cases oi : returnsTo I o i <;>
        simp [Matrix.transpose_apply,identityRows,H,N,L,localBlock,InClass,hi,oi]
    · by_cases hi : returnsTo I i o <;> by_cases oi : returnsTo I o i <;>
        by_cases hj : returnsTo I j o <;> by_cases oj : returnsTo I o j <;>
        simp [Matrix.transpose_apply,identityRows,H,N,L,localBlock,InClass,hi,oi,hj,oj,
          Matrix.one_apply_ne same,Matrix.one_apply_ne (Ne.symm same)] <;>
        (by_contra hn; have ij := supp i j hn
         have pre (h : returnsTo I j o) := returns_trans I ij h
         have post (h : returnsTo I o i) := returns_trans I h ij
         tauto)
  exact h1.trans (h2.trans_eq ((Matrix.rank_transpose _).symm.trans (congrArg Matrix.rank e)))

def localDigit (I : MatrixInterp 4) (o : Fin 4) (s : Sym) := localBlock I o (leading I s)

private theorem local_mul (I : MatrixInterp 4) (o : Fin 4) (M N : Block)
    (sm : Supported (returnsTo I) M) (sn : Supported (returnsTo I) N) :
    localBlock I o M * localBlock I o N = localBlock I o (M*N) := by
  classical
  ext i j
  by_cases hi : InClass I o i
  · by_cases hj : InClass I o j
    · simp only [Matrix.mul_apply,localBlock,hi,hj,and_true,true_and,if_true]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : InClass I o k
      · simp [hk]
      · have hik : i ≠ k := fun e => hk (e ▸ hi)
        have hkj : k ≠ j := fun e => hk (e ▸ hj)
        have zero : M i k * N k j = 0 := by
          by_contra h
          obtain ⟨xm,xn⟩ := mul_ne_zero_iff.mp h
          exact hk ⟨returns_trans I (sn k j xn) hj.1,returns_trans I hi.2 (sm i k xm)⟩
        simp [hk,Matrix.one_apply_ne hik,Matrix.one_apply_ne hkj,zero]
    · have c (k) : localBlock I o N k j = (1 : Block) k j := by simp [localBlock,hj]
      simp only [Matrix.mul_apply,c]
      rw [← Matrix.mul_apply,Matrix.mul_one]
      simp [localBlock,hj]
  · have row (k) : localBlock I o M i k = (1 : Block) i k := by simp [localBlock,hi]
    simp only [Matrix.mul_apply,row]
    rw [← Matrix.mul_apply,Matrix.one_mul]
    simp [localBlock,hi]

theorem local_relations (I : MatrixInterp 4) (hw : I.WeaklyOrients) (o : Fin 4) :
    let G := localDigit I o
    RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2) := by
  have toComp (M : Block) : localBlock I o M = localBlock I o (componentPart (returnsTo I) M) := by
    classical
    ext i j
    by_cases h : InClass I o i ∧ InClass I o j
    · simp [localBlock,h,componentPart,returns_trans I h.2.1 h.1.2]
    · simp [localBlock,h]
  have mul {s t : Sym} (hs : IsDigit s) (ht : IsDigit t) :
      localDigit I o s * localDigit I o t = localBlock I o (componentDigit I s * componentDigit I t) := by
    rw [localDigit,localDigit,local_mul I o _ _ (leading_supported I hs) (leading_supported I ht),toComp,
      component_mul (returnsTo I) (@returns_trans _ I) (leading_supported I hs) (leading_supported I ht)]
    rfl
  obtain ⟨a,b,c,d,e,f⟩ := radix_components I hw
  constructor <;> (rw [mul (by trivial) (by trivial),mul (by trivial) (by trivial)];first | rw [a] | rw [b] | rw [c] | rw [d] | rw [e] | rw [f])

theorem local_trace_pos (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0) (o : Fin 4) (s : Sym) :
    0 < (localDigit I o s).trace := by
  classical
  have nn (i : Fin 4) : 0 ≤ localDigit I o s i i := by
    by_cases h : InClass I o i <;> simp [localDigit,localBlock,h,leading,I.nonneg]
  have p : 1 ≤ localDigit I o s 0 0 := by
    by_cases h : InClass I o 0 <;> simp [localDigit,localBlock,h,leading,h00]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_four]
  linarith [nn 1,nn 2,nn 3]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.rank_localBlock
#print axioms LogicUnity.Lanes.AstraC3.local_relations
#print axioms LogicUnity.Lanes.AstraC3.local_trace_pos
