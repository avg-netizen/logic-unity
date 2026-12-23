import LogicUnity.CrossRepo.DotCrossRootMJunkBlock
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem rowsFrom_append {j : ℕ} {R S : Pat} (r : RowsFrom j R) (s : RowsFrom (j+R.length) S) :
    RowsFrom j (R++S) := by
  intro k fit
  by_cases old : k < R.length
  · rw [List.getElem_append_left old]
    exact r k old
  · rw [List.getElem_append_right (by omega)]
    have q : k-R.length < S.length := by simp only [List.length_append] at fit;omega
    have z := s (k-R.length) q
    rw [show j+R.length+(k-R.length)=j+k by omega] at z
    exact z

theorem rowsFrom_tail {j : ℕ} {r : Row×ℕ} {R : Pat} (h : RowsFrom j (r::R)) :
    RowsFrom (j+1) R := by
  intro k fit
  have q := h (k+1) (by simp;omega)
  simpa [Nat.add_assoc,Nat.add_comm 1 k] using q

theorem rowsFrom_head {j : ℕ} {r : Row×ℕ} {R : Pat} (h : RowsFrom j (r::R)) :
    RowAt j r := by
  have z := h 0 (by simp)
  change RowAt (j+0) r at z
  simpa using z

theorem junkRow_valid {i : ℕ} (pos : 0 < i) : RowAt i (junkRow i) := by
  refine ⟨?_,by simp [junkRow],rfl,rfl,by simp [junkRow,StepAllowed]⟩
  simp [junkRow,Increasing,List.pairwise_cons,pos,show 0 < i+1 by omega]

theorem junkChunk_rows (f : ℕ → ℕ) (j : ℕ) : RowsFrom (f j+1) (junkChunk f j) := by
  intro k fit
  unfold junkChunk
  rw [List.getElem_map,List.getElem_range']
  simp only [Nat.one_mul]
  change RowAt (f j+1+k) (junkRow (f j+1+k))
  exact junkRow_valid (by omega)

theorem liveChunk_rows {f : ℕ → ℕ} (inc : StrictMono f) {j : ℕ} {r : Row×ℕ} (v : RowAt j r) :
    RowsFrom (f j) (liveChunk f j r) :=
  rowsFrom_append (R:=[padRow f j r]) (S:=junkChunk f j)
    (by
      intro k kf
      have e : k=0 := by simpa using kf
      subst k
      change RowAt (f j) (padRow f j r)
      exact padRow_valid inc v)
    (by simpa using junkChunk_rows f j)

theorem padFrom_rows {f : ℕ → ℕ} (inc : StrictMono f) {j : ℕ} {R : Pat}
    (v : RowsFrom j R) : RowsFrom (f j) (padFrom f j R) := by
  induction R generalizing j with
  | nil=>intro k fit;contradiction
  | cons r R ih=>
    rw [padFrom]
    apply rowsFrom_append (liveChunk_rows inc (rowsFrom_head v))
    rw [liveChunk_len inc,show f j+(f (j+1)-f j)=f (j+1) by have :=inc (show j < j+1 by omega);omega]
    exact ih (rowsFrom_tail v)

theorem pad_base {f : ℕ → ℕ} (z : f 0=0) (a : f 1=1) (b : f 2=2) (c : f 3=3) :
    padFrom f 1 base=base := by
  simp [base,padFrom,liveChunk,junkChunk,padRow,padEntries,z,a,b,c]

theorem pad_valid {f : ℕ → ℕ} (inc : StrictMono f) (z : f 0=0) (a : f 1=1) (b : f 2=2)
    (c : f 3=3) {R : Pat} (v : Valid R) : Valid (padFrom f 1 R) := by
  obtain ⟨D,e⟩ := v.starts
  refine ⟨?_,?_⟩
  · rw [←e,padFrom_append,pad_base z a b c]
    exact List.prefix_append ..
  · have rv : RowsFrom 1 R := by intro j h;simpa [Nat.add_comm] using v.rows j h
    have r := padFrom_rows inc rv
    rw [a] at r
    intro j h
    simpa [Nat.add_comm] using r j h

theorem copyEmbedding_strict {f : ℕ → ℕ} (inc : StrictMono f) {a i : ℕ} :
    StrictMono (copyEmbedding f a i) := by
  intro x y lt
  unfold copyEmbedding
  by_cases h : y < i
  · rw [if_pos (by omega),if_pos h];exact inc lt
  · rw [if_neg h]
    by_cases hx : x < i
    · rw [if_pos hx]
      have q := inc hx
      have v := inc.monotone (show a ≤ a+(y-i) by omega)
      omega
    · rw [if_neg hx]
      have q := inc (show a+(x-i) < a+(y-i) by omega)
      have v := inc.monotone (show a ≤ a+(x-i) by omega)
      omega

theorem copyEmbedding_old {f : ℕ → ℕ} {a i x : ℕ} (lo : x ≤ i) :
    copyEmbedding f a i x=f x := by
  rcases eq_or_lt_of_le lo with rfl|lt
  · simp [copyEmbedding]
  · simp [copyEmbedding,lt]

theorem padFrom_congr {f g : ℕ → ℕ} {j : ℕ} {R : Pat} (v : RowsFrom j R)
    (same : ∀ x ≤ j+R.length,f x=g x) :
    padFrom f j R=padFrom g j R := by
  induction R generalizing j with
  | nil=>rfl
  | cons r R ih=>
    have rv := rowsFrom_head v
    have own : f j=g j := same j (by simp)
    have nxt : f (j+1)=g (j+1) := same _ (by simp)
    have m : r.1.dropLast.map f=r.1.dropLast.map g := by
      apply List.map_congr_left
      intro x hx
      exact same x ((dropLast_le_own rv hx).trans (by simp))
    have eq : liveChunk f j r=liveChunk g j r := by
      simp only [liveChunk,padRow,padEntries,junkChunk,m,own,nxt]
    rw [padFrom,padFrom,eq,ih (rowsFrom_tail v)]
    intro x hx
    apply same
    simp;omega

theorem cutHi_le_own {t : Row×ℕ} {i : ℕ} (v : RowAt i t) : cutHi t ≤ i := by
  have q := fromEnd_antitone v.increasing (show 0 < 2 by decide) (by have:=v.step_pos;omega : 2 ≤ t.2+1)
    (by have:=v.step_fits;omega : t.2+1 ≤ t.1.length)
  rwa [v.own] at q

theorem cutLo_ltHi {t : Row×ℕ} {i : ℕ} (v : RowAt i t) : cutLo t < cutHi t :=
  fromEnd_strict v.increasing (by have:=v.step_pos;omega) (by omega) v.step_fits

theorem rows_span {U : Pat} {t : Row×ℕ} (v : Valid U) (lo : 0 < cutLo t)
    (hi : cutHi t ≤ U.length+1) :
    RowsFrom (cutLo t) (spanRows U t) := by
  intro k fit
  unfold spanRows at fit ⊢
  rw [List.getElem_take,List.getElem_drop]
  have q : cutLo t-1+k < U.length := by simp [List.length_take,List.length_drop] at fit;omega
  have r := v.rows (cutLo t-1+k) q
  rw [show cutLo t-1+k+1=cutLo t+k by omega] at r
  exact r

theorem pad_span {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {U : Pat} {t : Row×ℕ} (v : RowAt (U.length+1) t) (lo : 0 < cutLo t) :
    spanRows (padFrom f 1 U) (padRow f (U.length+1) t)=padFrom f (cutLo t) (spanRows U t) := by
  let a := cutLo t
  let b := cutHi t
  have hi : b ≤ U.length+1 := cutHi_le_own v
  have ab : a ≤ b := (cutLo_ltHi v).le
  have af : a-1 ≤ U.length := by omega
  have bf : b-a ≤ (U.drop (a-1)).length := by simp only [List.length_drop];omega
  unfold spanRows
  rw [pad_cutLo v,pad_cutHi v]
  have e : f a-1=f (1+(a-1))-f 1 := by rw [one,show 1+(a-1)=a by omega]
  change ((padFrom f 1 U).drop (f a-1)).take (f b-f a)=padFrom f a ((U.drop (a-1)).take (b-a))
  rw [e,padFrom_drop inc 1 U af,show 1+(a-1)=a by omega]
  rw [show f b-f a=f (a+(b-a))-f a by rw [show a+(b-a)=b by omega],
    padFrom_take inc a _ bf]

/-- Whole actual Copied commutes with deletion padding.
The compact result is padded with a NEW embedding, duplicating exactly
the holes in the source interval. No assumption about stability. -/
theorem pad_copied {f : ℕ → ℕ} (inc : StrictMono f) (z : f 0=0) (a : f 1=1)
    (b : f 2=2) (c : f 3=3) {U : Pat} {t : Row×ℕ} (u : Valid U) (v : Valid (U++[t]))
    (head : 0 < t.1.headD 0) :
    copied (padFrom f 1 U++[padRow f (U.length+1) t])=
      (copied (U++[t])).map (padFrom (copyEmbedding f (cutLo t) (U.length+1)) 1) := by
  let i := U.length+1
  let g := copyEmbedding f (cutLo t) i
  let U' := padFrom f 1 U
  have vt := rowAt_last v
  have lo : 0<cutLo t := lt_of_lt_of_le head (head_le_cut vt.increasing vt.step_fits)
  have hi : cutHi t ≤ i := cutHi_le_own vt
  have vu' := pad_valid inc z a b c u
  have len : U'.length+1=f i := by
    unfold U' i
    rw [padFrom_len inc,a,show 1+U.length=U.length+1 by omega]
    have q := inc.monotone (show 1 ≤ U.length+1 by omega)
    rw [a] at q
    omega
  have vt' : RowAt (U'.length+1) (padRow f i t) := len.symm ▸ padRow_valid inc vt
  have vv' := valid_snoc vu' vt'
  have lo' : 0 < cutLo (padRow f i t) := by
    rw [pad_cutLo vt]
    have q : f 0<f (cutLo t) := inc lo
    rwa [z] at q
  rw [copy_span v lo u.base_len,copy_span vv' lo' vu'.base_len]
  rw [pad_span inc a vt lo]
  have ss : cutLo t+(spanRows U t).length ≤ cutHi t := by
    unfold spanRows
    have q := cutLo_ltHi vt
    simp only [List.length_take,List.length_drop];omega
  rw [padFrom_copy inc z vt head (spanRows U t) (rows_span u lo hi) le_rfl ss hi]
  have preEq : padFrom g 1 U=U' := by
    apply padFrom_congr (by intro k fit;simpa [Nat.add_comm] using u.rows k fit)
    intro x hx
    exact copyEmbedding_old (by dsimp [i];omega)
  cases e : optMap (remap t) (spanRows U t) with
  | none=>rfl
  | some R=>
    simp only [Option.map_some]
    change some (U'++padFrom g (i+cutLo t-cutLo t) R)=some (padFrom g 1 (U++R))
    rw [padFrom_append,preEq,show i+cutLo t-cutLo t=1+U.length by dsimp [i];omega]

#print axioms pad_valid
#print axioms pad_copied
end LogicUnity.CrossRepo.DotCrossRootMJunk
