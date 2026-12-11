import LogicUnity.Lanes.AstraA6.OlderMixedBlock

/-! A finite word of mixed pair/link blocks at one external pivot.
The actual older returns build such words in descending internal
stem counts. Translation across the external pivot preserves every
internal count. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.walkPairWord {d n : ℕ} (s : EscapeSite d n) (word : List ℕ) : EscapeSite d n :=
  word.foldl (fun t r=>t.pairLinkAdvance r 1) s

theorem EscapeSite.walkPairWord_append {d n : ℕ} (s : EscapeSite d n) (a b : List ℕ) :
    s.walkPairWord (a++b)=(s.walkPairWord a).walkPairWord b := by
  simp only [EscapeSite.walkPairWord,List.foldl_append]

@[simp] theorem EscapeSite.walkPairWord_nil {d n : ℕ} (s : EscapeSite d n) :
    s.walkPairWord []=s := rfl

@[simp] theorem EscapeSite.walkPairWord_cons {d n : ℕ} (s : EscapeSite d n) (r : ℕ) (a : List ℕ) :
    s.walkPairWord (r::a)=(s.pairLinkAdvance r 1).walkPairWord a := rfl

@[simp] theorem EscapeSite.walkPairWord_owner {d n : ℕ} (s : EscapeSite d n) (a : List ℕ) :
    (s.walkPairWord a).h=s.h := by
  induction a generalizing s with
  | nil=>rfl
  | cons r a ih=>rw [s.walkPairWord_cons,ih]; rfl

theorem EscapeSite.walkPairWord_bound {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (a : List ℕ) : EntriesBounded (s.walkPairWord a).pre := by
  induction a generalizing s with
  | nil=>exact B
  | cons r a ih=>exact ih _ (s.pairLinkAdvance_entry_ceiling r 1 B)

theorem EscapeSite.pairLinkAdvance_snoc {d n : ℕ} (s : EscapeSite d n) (r j : ℕ) :
    s.pairLinkAdvance r (j+1)=(s.pairLinkAdvance r j).pairLinkAdvance r 1 := by
  apply EscapeSite.ext_pre_h _ _
  · rw [(s.pairLinkAdvance r j).single_pairLinkAdvance_pre r]
    simp only [EscapeSite.pairLinkAdvance,Layout.blocks,List.append_assoc]
    rfl
  · rfl

theorem EscapeSite.walkPairWord_replicate {d n : ℕ} (s : EscapeSite d n) (r k : ℕ) :
    s.walkPairWord (List.replicate k r)=s.pairLinkAdvance r k := by
  induction k with
  | zero=>
    apply EscapeSite.ext_pre_h _ _
    · simp [EscapeSite.pairLinkAdvance,Layout.blocks]
    · rfl
  | succ k ih =>
    rw [List.replicate_succ',s.walkPairWord_append,ih,s.pairLinkAdvance_snoc]
    rfl

def mixedPairRows (d h v : ℕ) : List ℕ→Pat
  | []=>[]
  | r::w=>pairLinkRows d h v r++mixedPairRows d h (v+(2+r)) w

theorem EscapeSite.walkPairWord_rows {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) :
    (s.walkPairWord w).pre=s.pre++mixedPairRows d s.h s.v w := by
  induction w generalizing s with
  | nil=>simp [mixedPairRows]
  | cons r w ih=>
    rw [s.walkPairWord_cons,ih,s.single_pairLinkAdvance_pre,mixedPairRows]
    simp only [EscapeSite.pairLinkAdvance,Nat.mul_one,List.append_assoc]

theorem mixedPairRows_shift_at_owner {d n : ℕ} (s : EscapeSite d n) (off : ℕ) (w : List ℕ) :
    (mixedPairRows d s.h s.v w).map (mapRow (sh s.h off))=
      mixedPairRows d (s.h+off) (s.v+off) w := by
  induction w generalizing s with
  | nil=>rfl
  | cons r w ih=>
    rw [mixedPairRows,mixedPairRows,List.map_append,pairLinkRows_shift_at_older_owner]
    congr 1
    have H := ih (s.pairLinkAdvance r 1)
    simpa only [EscapeSite.pairLinkAdvance,Nat.mul_one,
      show s.v+(2+r)+off=s.v+off+(2+r) by omega] using H

theorem EscapeSite.pairLinkReturns_word {d n : ℕ} (s : EscapeSite d n) (r : ℕ)
    {p : Pat} (mem : p∈s.pairLinkReturns r) :
    ∃ (w : List ℕ) (k : ℕ), (∀ x∈w,x≤r) ∧ p=(s.walkPairWord w).olderStemCut k := by
  induction r generalizing s p with
  | zero =>
    obtain ⟨i,j,rfl⟩ := mem
    refine ⟨List.replicate (2^(i+1)-1) 0,2^(j+1)-1,?_ ,?_⟩
    · intro x hx
      simp only [List.mem_replicate] at hx
      exact hx.2.le
    · rw [s.walkPairWord_replicate,EscapeSite.linkReturn_eq_stemCut]
  | succ r ih =>
    obtain ⟨i,hi⟩ := mem
    obtain ⟨w,k,small,e⟩ := ih _ hi
    refine ⟨List.replicate (2^(i+1)-1) (r+1)++w,k,?_ ,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with a|b
      · simp only [List.mem_replicate] at a
        exact a.2.le
      · exact (small x b).trans (Nat.le_succ _)
    · rw [s.walkPairWord_append,s.walkPairWord_replicate]
      exact e

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturns_word
