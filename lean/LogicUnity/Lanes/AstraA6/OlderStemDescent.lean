import LogicUnity.Lanes.AstraA6.OlderReturnNormalize

/-! A finite decreasing counter consumes all final older-link stems.
The base obligation is the literal carried core, not a new generic
ordinal assumption on the older-return family. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

def EscapeSite.olderStemCut {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : Pat :=
  let P := s.olderStems k
  P++[nodeRow s.h (P.length+1)]

theorem EscapeSite.olderStemCut_case {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    Raw.case (s.olderStemCut k)=.limit := by
  let P := s.olderStems k
  have h := s.dh
  have hv := s.hv
  have q := s.olderStems_len k
  change P.length+1=s.v+k at q
  obtain ⟨R,e⟩ := s.starts
  let tail := R++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k
  have E : P=([0,1,2],1)::tail := by simp only [P,EscapeSite.olderStems,e,List.cons_append,tail]
  have N : 0<tail.length := by
    have L := congrArg List.length E
    simp only [List.length_cons] at L
    omega
  have C := shifted_successor_output_case (c:=s.h-2) (j:=P.length+1) N
  change Raw.case (([([0,1,2],1)] : Pat)++tail++
    [([0,1,2,s.h-2+2,P.length+1,P.length+1+1],3)])=.limit at C
  have eq : s.h-2+2=s.h := by omega
  change Raw.case (P++[nodeRow s.h (P.length+1)])=.limit
  simpa only [eq,List.singleton_append,←E,nodeRow,if_neg (by omega : s.h≠0)] using C

def EscapeSite.OlderStemStep {d n : ℕ} (s : EscapeSite d n) (k m : ℕ) (t : EscapeSite d n) : Prop :=
  EntriesBounded t.pre ∧ ∃ q, E (s.olderStemCut (k+1)) (m+1)=some q ∧
    moves n q=some (t.olderStemCut k)

theorem EscapeSite.olderStemStep_exists {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k m : ℕ) : ∃ t, s.OlderStemStep k m t := by
  obtain ⟨Q,_,_,_,⟨t,BT,H,_,eq⟩,q,E,M,_⟩ := s.normalized_older_stem_child_recursive B k m
  refine ⟨t,BT,q,E,?_⟩
  change moves n q=some (t.olderStems k++[nodeRow t.h ((t.olderStems k).length+1)])
  rw [H,←eq]
  exact M

def EscapeSite.olderStemLeaves {d n : ℕ} (s : EscapeSite d n) : ℕ→Set (EscapeSite d n)
  | 0 => {s}
  | k+1 => {z | ∃ m t, s.OlderStemStep k m t ∧ z∈t.olderStemLeaves k}

theorem EscapeSite.olderStemCut_rank_iff_leaves {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    (∃ α, HasRankRaw (s.olderStemCut k) α) ↔
      ∀ t∈s.olderStemLeaves k, ∃ α, HasRankRaw (t.olderStemCut 0) α := by
  classical
  induction k generalizing s with
  | zero=>simp [EscapeSite.olderStemLeaves]
  | succ k ih =>
    have sc := s.olderStemCut_case (k+1)
    constructor
    · intro R z hz
      obtain ⟨m,t,⟨BT,q,E,M⟩,h⟩ := hz
      obtain ⟨a,rank⟩ := R
      obtain ⟨β,_,r⟩ := below_E m sc E rank
      exact (ih t BT).mp ⟨β,(moves_rank_iff M).mp r⟩ z h
    · intro R
      have H (m : ℕ) : ∃ q a, E (s.olderStemCut (k+1)) (m+1)=some q ∧ HasRankRaw q a := by
        obtain ⟨t,BT,q,E,M⟩ := s.olderStemStep_exists B k m
        have Z := (ih t BT).mpr (fun z h=>R z ⟨m,t,⟨BT,q,E,M⟩,h⟩)
        obtain ⟨a,r⟩ := Z
        exact ⟨q,a,E,(moves_rank_iff M).mpr r⟩
      choose q a H using H
      exact ⟨_,HasRankRaw.lim a q sc (fun m=>(H m).1) (fun m=>(H m).2)⟩

theorem EscapeSite.pairLinkReturn_rank_iff_older_stem_leaves {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (z : ℕ) {p : Pat} (mem : p∈s.pairLinkReturns z) :
    ∃ (t : EscapeSite d n) (k : ℕ), EntriesBounded t.pre ∧ t.h=s.h ∧
      p=t.olderStemCut (k+1) ∧ ((∃ α, HasRankRaw p α) ↔
        ∀ u∈t.olderStemLeaves (k+1), ∃ α, HasRankRaw (u.olderStemCut 0) α) := by
  induction z generalizing s p with
  | zero=>
    obtain ⟨i,j,rfl⟩ := mem
    let t := s.pairLinkAdvance 0 (2^(i+1)-1)
    let k := (2:ℕ)^(j+1)-2
    have pow : 2≤(2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^j := by positivity
      omega
    have K : k+1=2^(j+1)-1 := by dsimp [k]; omega
    have E : t.linkReturn (j+1)=t.olderStemCut (k+1) := by
      rw [EscapeSite.olderStemCut,t.olderStems_len,K]
      rfl
    have bt := s.pairLinkAdvance_entry_ceiling 0 (2^(i+1)-1) B
    exact ⟨t,k,bt,rfl,E,by rw [E]; exact t.olderStemCut_rank_iff_leaves bt (k+1)⟩
  | succ z ih=>
    obtain ⟨i,hi⟩ := mem
    exact ih _ (s.pairLinkAdvance_entry_ceiling _ _ B) hi

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.olderStemCut_rank_iff_leaves
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_rank_iff_older_stem_leaves
