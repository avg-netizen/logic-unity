import LogicUnity.Lanes.AstraA6.OlderBlockRank

/-! Every presentation of an actual outer branch has a positive
number of final older-owner stems, not only the canonical presentation. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

private theorem two_pow_pred_pos (m : ℕ) : 0<(2:ℕ)^(m+1)-1 := by
  rw [pow_succ]
  have : 0<(2:ℕ)^m := by positivity
  omega

theorem EscapeSite.pairLinkReturns_positive_word {d n : ℕ} (s : EscapeSite d n) (r : ℕ)
    {p : Pat} (mem : p∈s.pairLinkReturns r) :
    ∃ (w : List ℕ) (k : ℕ), w≠[] ∧ 0<k ∧ (∀ x∈w,x≤r) ∧
      p=(s.walkPairWord w).olderStemCut k := by
  induction r generalizing s p with
  | zero =>
    obtain ⟨i,j,rfl⟩ := mem
    refine ⟨List.replicate (2^(i+1)-1) 0,2^(j+1)-1,?_,two_pow_pred_pos j,?_ ,?_⟩
    · intro e
      have L := congrArg List.length e
      simp only [List.length_replicate,List.length_nil] at L
      have := two_pow_pred_pos i
      omega
    · intro x hx
      simp only [List.mem_replicate] at hx
      exact hx.2.le
    · rw [s.walkPairWord_replicate,EscapeSite.linkReturn_eq_stemCut]
  | succ r ih =>
    obtain ⟨i,hi⟩ := mem
    obtain ⟨w,k,ne,kp,small,e⟩ := ih _ hi
    refine ⟨List.replicate (2^(i+1)-1) (r+1)++w,k,by simp [ne],kp,?_ ,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with a|b
      · simp only [List.mem_replicate] at a
        exact a.2.le
      · exact (small x b).trans (Nat.le_succ _)
    · rw [s.walkPairWord_append,s.walkPairWord_replicate]
      exact e

theorem EscapeSite.walkPairWord_v_ge {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) :
    s.v≤(s.walkPairWord w).v := by
  induction w generalizing s with
  | nil=>rfl
  | cons r w ih =>
    rw [s.walkPairWord_cons]
    exact (show s.v≤(s.pairLinkAdvance r 1).v from by
      simp [EscapeSite.pairLinkAdvance]).trans (ih _)

private theorem pairLast_of_positive {d n : ℕ} (s : EscapeSite d n) (p : List ℕ) (r : ℕ) :
    ∃ U z, (s.walkPairWord (p++[r])).pre=U++[z] ∧
      ∀ j, z≠escapeLink d s.h j := by
  rw [s.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil]
  let t := s.walkPairWord p
  have a : s.v≤t.v := s.walkPairWord_v_ge p
  have hv := s.hv
  cases r with
  | zero=>
    refine ⟨t.pre++[escapeLink d t.h t.v],escapeAnchor t.h t.v (t.v+1),?_,?_⟩
    · simp [t,EscapeSite.single_pairLinkAdvance_pre,pairLinkRows,fixedStemRows,List.append_assoc]
    · intro j E
      have L := congrArg (fun x : Row × ℕ=>x.1.length) E
      simp [escapeAnchor,escapeLink] at L
  | succ r=>
    refine ⟨t.pre++pairLinkRows d t.h t.v r,escapeLink d t.v (t.v+2+r),?_,?_⟩
    · simp only [EscapeSite.single_pairLinkAdvance_pre,pairLinkRows,fixedStemRows,List.append_assoc]
      rfl
    · intro j E
      have O := congrArg (fun x : Row × ℕ=>x.1[3]?) E
      simp [escapeLink] at O
      omega

theorem EscapeSite.pairLinkReturns_olderStemCut_pos {d n : ℕ} (s : EscapeSite d n)
    {r : ℕ} {w : List ℕ} {k : ℕ}
    (mem : (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r) : 0<k := by
  by_contra bad
  have : k=0 := by omega
  subst k
  obtain ⟨w',k,_,pos,_,e⟩ := s.pairLinkReturns_positive_word r mem
  have E := e
  have L := congrArg List.length E
  dsimp only [EscapeSite.olderStemCut] at E L
  simp only [List.length_append,List.length_singleton] at L
  rw [show (s.walkPairWord w).h=(s.walkPairWord w').h by simp,L] at E
  have eq := List.append_cancel_right E
  rw [show (s.walkPairWord w).olderStems 0=(s.walkPairWord w).pre by simp [EscapeSite.olderStems,fixedStemRows]] at eq
  obtain ⟨k,rfl⟩ : ∃ t, k=t+1 := ⟨k-1,by omega⟩
  rw [EscapeSite.olderStems_succ,s.walkPairWord_owner] at eq
  change (s.walkPairWord w).pre=(s.walkPairWord w').olderStems k++
    [escapeLink d s.h ((s.walkPairWord w').v+k)] at eq
  rcases List.eq_nil_or_concat' w with rfl|⟨a,r,rfl⟩
  · have size := congrArg List.length eq
    have B := (s.walkPairWord w').olderStems_len k
    have G := s.walkPairWord_v_ge w'
    have A := s.size
    simp only [EscapeSite.walkPairWord_nil,List.length_append,List.length_singleton] at size
    omega
  · obtain ⟨U,z,form,diff⟩ := pairLast_of_positive s a r
    rw [form] at eq
    have last := congrArg List.getLast? eq
    simpa using diff _ (Option.some.inj (by simpa using last))

theorem EscapeSite.outerBranches_stems_pos {d n : ℕ} {s : EscapeSite d n}
    {r : ℕ} {w : List ℕ} {k : ℕ} {p : Pat} (b : s.outerBranches r w k p) : 0<k := by
  cases r with
  | zero=>
    obtain ⟨_,i,rfl,_⟩ := b
    exact two_pow_pred_pos i
  | succ r=> exact s.pairLinkReturns_olderStemCut_pos (b.2.2 ▸ b.2.1)


end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.outerBranches_stems_pos
