import LogicUnity.CrossRepo.BOErasedGain

/-! A single literal limit of the compact BO gains.
Its fundamental expansions repeat exactly the isolated
donor pairs. It distinguishes a cofinal sequence of
gains from the ordinal sum of those gains. -/
namespace LogicUnity.CrossRepo.BOGainLimit
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawLiteralReach RawRankCutCertificates RawStablePrefixAccess RawAncestrySignatures
open scoped Ordinal
private abbrev O := Ordinal.{0}

def seed : Pat := base++[rt 3,pt 3 4,([3,4,5,6],1)]

def rooted (j : ℕ) : Row×ℕ := ([3,4,5,j,j+1],2)

def pair (j : ℕ) : Pat := [rooted j,([5,j,j+1,j+2],1)]

def pairs (j : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => pairs j n ++ pair (j+2*n)

def compact (n : ℕ) : Pat := seed++pairs 6 n

def gainLimit : Pat := compact 1 ++ [nodeRow 6 8]

private theorem pairs_length (j n : ℕ) : (pairs j n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,pair,ih];omega

private theorem pairs_append (j a b : ℕ) :
    pairs j a++pairs (j+2*a) b=pairs j (a+b) := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    change pairs j a++(pairs (j+2*a) b++pair (j+2*a+2*b))=pairs j (a+b)++pair (j+2*(a+b))
    rw [←List.append_assoc,ih,show j+2*a+2*b=j+2*(a+b) by omega]

private theorem pairs_shift (j n d : ℕ) (h : 6  ≤  j) :
    (pairs j n).map (mapRow (sh 6 d))=pairs (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs,List.map_append,ih]
    congr 1
    have q : 6  ≤  j+2*n := by omega
    simp [pair,rooted,mapRow,sh,show ¬j+2*n<6 by omega,
      show ¬j+2*n+1<6 by omega,show ¬j+2*n+2<6 by omega] <;> omega

private theorem body_pairs (n : ℕ) :
    tr (rename 3 4 5) (Named.pairs 3 n)=pairs 6 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Named.pairs,pairs,tr_add,ih]
    congr 1
    simp [Named.pair,pair,rooted,nodeRow,tr,mapRow,rename,
      show 3+2*n≠0 by omega,show 3+2*n≠1 by omega,
      show 3+2*n+1≠0 by omega,show 3+2*n+1≠1 by omega,
      show 3+2*n+2≠0 by omega,show 3+2*n+2≠1 by omega] <;> omega

theorem compact_eq (n : ℕ) :
    base++BOErasedGain.transplanted (Floor.bare n)=compact n := by
  rw [BOErasedGain.transplanted,Floor.bare,List.drop_append_of_le_length (by decide : 1  ≤  base.length),
    tr_add,body_pairs]
  rfl

theorem compact_rank (n : ℕ) : HasRankRaw (compact (n+1)) (BOCutSeries.gain (n+1)) := by
  rw [←compact_eq]
  exact BOErasedGain.gain_at_standard_base n

private theorem append_valid {P : Pat} {r : Row×ℕ} (v : Valid P) (a : RowAt (P.length+1) r) :
    Valid (P++[r]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro j e
  by_cases before : j<P.length
  · simpa only [List.getElem_append_left before] using v.rows j before
  have eq : j=P.length := by simp only [List.length_append,List.length_singleton] at e;omega
  subst j
  simpa using a

private theorem compact_len (n : ℕ) : (compact n).length=5+2*n := by
  simp [compact,pairs_length,seed,base]
  omega

private theorem compact_step (n : ℕ) :
    compact (n+1)=compact n++pair (6+2*n) := by
  simp [compact,pairs,List.append_assoc]

theorem compact_valid (n : ℕ) : Valid (compact n) := by
  induction n with
  | zero => exact valid_iff_syntax.mpr (by decide)
  | succ n ih =>
    rw [compact_step]
    change Valid ((compact n)++[rooted (6+2*n),([5,6+2*n,6+2*n+1,6+2*n+2],1)])
    have top : RowAt (6+2*n) (rooted (6+2*n)) := by
      refine ⟨?_,(show 3  ≤  5 by decide),rfl,rfl,by simp [rooted,StepAllowed]⟩
      simp [rooted,Increasing,List.pairwise_cons]
      omega
    have a := append_valid ih (by rw [compact_len,show 5+2*n+1=6+2*n by omega];exact top)
    have q : RowAt (6+2*n+1) ([5,6+2*n,6+2*n+1,6+2*n+2],1) := by
      refine ⟨?_,(show 3  ≤  4 by decide),rfl,rfl,(show StepAllowed 4 1 by simp [StepAllowed])⟩
      simp [Increasing,List.pairwise_cons]
      omega
    have b := append_valid a (by
      simp only [List.length_append,List.length_singleton,compact_len]
      convert q using 2 <;> omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using b

private theorem stable_pairs_kind (n : ℕ) :
    ∀ r∈pairs 6 n,suitable r.1=true → ∃ j,r=rooted j := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    intro r m s
    rw [pairs,List.mem_append] at m
    rcases m with x|y
    · exact ih _ x s
    · simp only [pair,List.mem_cons,List.mem_nil_iff,or_false] at y
      rcases y with rfl|rfl
      · exact ⟨_,rfl⟩
      · simp [suitable] at s

private theorem stable_seed : Stable seed := stable_of_local (by decide)

theorem compact_stable (n : ℕ) : Stable (compact n) := by
  intro D r m h
  change r∈seed++pairs 6 n at m
  rcases List.mem_append.mp m with inside|outside
  · simpa only [compact,List.append_assoc] using stable_seed (pairs 6 n++D) r inside h
  · obtain ⟨j,rfl⟩ := stable_pairs_kind n _ outside h
    have pre : seed<+:(compact n++D) := by
      exact (List.prefix_append seed (pairs 6 n)).trans (List.prefix_append ..)
    have e := pre.getElem (i:=4) (show 4<seed.length by decide)
    have prior : predecessor (compact n++D) 5=4 := by
      unfold predecessor
      rw [show 5-1=4 by decide,List.getD_eq_getElem _ _ (by have := pre.length_le;change 5  ≤  _ at this;omega)]
      exact congrArg (fun t : Row×ℕ=>fromEnd t.1 3) e.symm
    exact triv_of_predecessor (show 4<5 by decide) (show predecessor (compact n++D) 5 ≤ 4 by omega)

theorem positive_gains_mono : Monotone (fun n=>BOCutSeries.gain (n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  have p : compact (n+1)<+:compact (n+1+1) := by rw [compact_step];exact List.prefix_append ..
  have h := (complete_prefix_reached (compact_valid (n+1+1)) (compact_stable (n+1+1))
    ⟨_,compact_rank (n+1)⟩ (by rw [compact_len];omega) p.length_le)
  obtain ⟨D,e⟩ := p
  rw [←e,List.take_left] at h
  exact (literal_rank_spectrum (compact_rank (n+1))).mp ⟨_,e ▸ h,compact_rank n⟩

private theorem spread_step (n : ℕ) (pos : 0<n) :
    Estep 6 (compact n)=some (compact (n+n)) := by
  have fit : 6 ≤ (compact n).length := by rw [compact_len];omega
  have r := affine_Estep (compact_valid n) (show 0<6 by decide) fit
  have dd : (compact n).drop (6-1)=pairs 6 n := by rw [compact,show 6-1=seed.length by decide,List.drop_left]
  rw [dd] at r
  dsimp only at r
  rw [pairs_length,pairs_shift 6 n (2*n) le_rfl] at r
  simpa only [compact,List.append_assoc,pairs_append] using r

private theorem grow (m n : ℕ) (pos : 0<n) :
    Eiter 6 m (compact n)=some (compact (n*2^m)) := by
  induction m generalizing n with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [Eiter,spread_step n pos,Option.bind_some,ih (n+n) (by omega),
      show (n+n)*2^m=n*2^(m+1) by ring]

theorem expand_gain_limit (m : ℕ) : E gainLimit m=some (compact (2^m)) := by
  simpa [gainLimit,E,nodeRow,fromEnd,List.getD] using grow m 1 (by decide)

theorem gain_limit_rank : HasRankRaw gainLimit (⨆ n,BOCutSeries.gain (n+1)) := by
  let f (m : ℕ) := BOCutSeries.gain (2^(m+1))
  have hear (m : ℕ) : HasRankRaw (compact (2^(m+1))) (f m) := by
    have pos : 0<(2:ℕ)^(m+1) := Nat.two_pow_pos _
    have e : 2^(m+1)-1+1=(2:ℕ)^(m+1) := by omega
    simpa only [e,f] using (compact_rank (2^(m+1)-1))
  have e : (⨆ m,f m)=(⨆ n,BOCutSeries.gain (n+1)) := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro m
      have pos : 0<(2:ℕ)^(m+1) := Nat.two_pow_pos _
      have en : 2^(m+1)-1+1=(2:ℕ)^(m+1) := by omega
      change BOCutSeries.gain (2^(m+1)) ≤ _
      rw [←en]
      exact Ordinal.le_iSup (fun n=>BOCutSeries.gain (n+1)) (2^(m+1)-1)
    · apply Ordinal.iSup_le
      intro n
      have ls := Nat.lt_two_pow_self (n:=n+1)
      have e : 2^(n+1)-1+1=(2:ℕ)^(n+1) := by omega
      have b := positive_gains_mono (show n ≤ 2^(n+1)-1 by omega)
      change BOCutSeries.gain (n+1) ≤ BOCutSeries.gain ((2^(n+1)-1)+1) at b
      rw [e] at b
      exact b.trans (Ordinal.le_iSup f n)
  exact e ▸ HasRankRaw.lim f (fun m=>compact (2^(m+1))) (by decide) (fun m=>expand_gain_limit (m+1)) hear

#print axioms gain_limit_rank
end LogicUnity.CrossRepo.BOGainLimit
