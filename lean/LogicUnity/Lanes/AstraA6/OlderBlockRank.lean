import LogicUnity.Lanes.AstraA6.OlderBlockMeasure

/-! A ranking reduction for any transported mixed terminal word. The
external block word decreases in a finite ordinal measure, even
though each fundamental choice can replicate the underlying chart
and generate another independently finite tree of final stems. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def EscapeSite.outerPost {d n : ℕ} (s : EscapeSite d n) : ℕ→Pat
  | 0=>s.anchorTerminal
  | r+1=>s.pairLinkCut r

def olderWordFuel (n : ℕ) : ℕ→ℕ
  | 0=>n+1
  | _+1=>n

def EscapeSite.outerBranches {d n : ℕ} (s : EscapeSite d n) :
    ℕ→List ℕ→ℕ→Pat→Prop
  | 0,w,k,p=>w=[] ∧ ∃ i : ℕ, k=2^(i+1)-1 ∧ p=s.linkReturn (i+1)
  | r+1,w,k,p=>(∀ j∈w,j≤r) ∧ p∈s.pairLinkReturns r ∧ p=(s.walkPairWord w).olderStemCut k

theorem EscapeSite.outerBranches_small {d n : ℕ} {s : EscapeSite d n}
    {r : ℕ} {w : List ℕ} {k : ℕ} {p : Pat} (b : s.outerBranches r w k p) :
    ∀ j∈w,j<r := by
  cases r with
  | zero=>
    have h : w=[] := b.1
    simp [h]
  | succ r=>exact fun j z=>Nat.lt_succ_of_le (b.1 j z)

theorem EscapeSite.outerBranches_cut {d n : ℕ} {s : EscapeSite d n}
    {r : ℕ} {w : List ℕ} {k : ℕ} {p : Pat} (b : s.outerBranches r w k p) :
    p=(s.walkPairWord w).olderStemCut k := by
  cases r with
  | zero=>
    obtain ⟨rfl,i,rfl,rfl⟩ := b
    exact s.linkReturn_eq_stemCut _
  | succ r=>exact b.2.2

theorem EscapeSite.outerPost_rank_iff_branches {d n : ℕ} (s : EscapeSite d n) (r : ℕ) :
    (∃ α, HasRankRaw (s.outerPost r) α) ↔
      ∀ w k p, s.outerBranches r w k p → ∃ α, HasRankRaw p α := by
  classical
  cases r with
  | zero=>
    change (∃ α, HasRankRaw s.anchorTerminal α) ↔ _
    constructor
    · rintro ⟨a,ra⟩ w k p ⟨rfl,i,rfl,rfl⟩
      obtain ⟨f,rf,_⟩ := s.linkReturn_rank.mp ra
      exact ⟨f i,rf i⟩
    · intro all
      have H (i : ℕ) := all [] (2^(i+1)-1) (s.linkReturn (i+1)) ⟨rfl,i,rfl,rfl⟩
      choose f rf using H
      exact ⟨_,s.linkReturn_rank.mpr ⟨f,rf,rfl⟩⟩
  | succ r=>
    change (∃ α, HasRankRaw (s.pairLinkCut r) α) ↔ _
    rw [s.pairLink_rank_iff_older_returns r]
    constructor
    · intro all w k p h
      exact all p h.2.1
    · intro all p hp
      obtain ⟨w,k,small,E⟩ := s.pairLinkReturns_word r hp
      exact all w k p ⟨small,hp,E⟩

theorem EscapeSite.walkPairWord_outer_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) (r m : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧
      ∃ q, E ((s.walkPairWord (w++[r])).olderStemCut 0) (m+1)=some q ∧
        moves (olderWordFuel n r) q=some ((v.walkPairWord w).outerPost r) := by
  cases r with
  | zero=>
    obtain ⟨v,bv,cp⟩ := s.walkPairWord_older_copy B (w++[0]) m
    let t := v.walkPairWord w
    have e : (v.walkPairWord (w++[0])).pre=t.anchorInput 0 := by
      rw [v.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil]
      have Z : (t.pairLinkAdvance 0 1).pre=t.anchorInput 0 := by
        rw [t.pairLinkAdvance_snoc_zero]
        congr 1
        apply EscapeSite.ext_pre_h (s:=t.pairLinkAdvance 0 0) (t:=t) _ rfl
        simp [EscapeSite.pairLinkAdvance,Layout.blocks]
      exact Z
    rw [e] at cp
    refine ⟨v,bv,_,cp,?_⟩
    change moves (n+1) (t.anchorInput 0)=some t.anchorTerminal
    simpa only [Nat.zero_add,EscapeSite.afterAnchor] using t.moves_anchor_normalized 0
  | succ r=>exact s.walkPairWord_older_mixed_child B w r m

/-- One complete return from the last block, including all final stems
of the new branch. The prefix word remains intact in the last copy,
while the final block is replaced by strictly smaller internal counts. -/
def EscapeSite.MixedCoreStep {d n : ℕ} (s : EscapeSite d n) (w : List ℕ) (r : ℕ)
    (x : EscapeSite d n) (next : List ℕ) : Prop :=
  ∃ (m : ℕ) (v : EscapeSite d n) (q : Pat) (tail : List ℕ) (k : ℕ) (p : Pat),
    EntriesBounded v.pre ∧ EntriesBounded x.pre ∧
    E ((s.walkPairWord (w++[r])).olderStemCut 0) (m+1)=some q ∧
    moves (olderWordFuel n r) q=some ((v.walkPairWord w).outerPost r) ∧
    (v.walkPairWord w).outerBranches r tail k p ∧
    next=w++tail ∧
    x.walkPairWord next∈(v.walkPairWord next).olderStemLeaves k

theorem EscapeSite.mixedCoreStep_measure {d n : ℕ} {s x : EscapeSite d n}
    {w next : List ℕ} {r : ℕ} (h : s.MixedCoreStep w r x next) :
    pairWordMeasure next<pairWordMeasure (w++[r]) := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,move,step,rfl,mem⟩ := h
  exact pairWordMeasure_replacement_lt w tail r (EscapeSite.outerBranches_small step)

theorem EscapeSite.mixedCoreStep_bounded {d n : ℕ} {s x : EscapeSite d n}
    {w next : List ℕ} {r : ℕ} (h : s.MixedCoreStep w r x next) :
    EntriesBounded x.pre := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,_⟩ := h
  exact bx

theorem EscapeSite.walkPairWord_rank_iff_step {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) (r : ℕ) :
    (∃ α, HasRankRaw ((s.walkPairWord (w++[r])).olderStemCut 0) α) ↔
      ∀ x next, s.MixedCoreStep w r x next →
        ∃ α, HasRankRaw ((x.walkPairWord next).olderStemCut 0) α := by
  classical
  let cut := (s.walkPairWord (w++[r])).olderStemCut 0
  have C := (s.walkPairWord (w++[r])).olderStemCut_case 0
  constructor
  · rintro ⟨a,hr⟩ x next ⟨m,v,q,tail,k,p,bv,bx,e,move,step,rfl,mem⟩
    obtain ⟨b,_,rb⟩ := below_E m C e hr
    let t := v.walkPairWord w
    have pRank := (t.outerPost_rank_iff_branches r).mp ⟨b,(moves_rank_iff move).mp rb⟩ tail k p step
    have shape := EscapeSite.outerBranches_cut step
    rw [←v.walkPairWord_append] at shape
    rw [shape] at pRank
    exact ((v.walkPairWord (w++tail)).olderStemCut_rank_iff_leaves
      (v.walkPairWord_bound bv _) k).mp pRank _ mem
  · intro all
    have H (m : ℕ) : ∃ q a, E cut (m+1)=some q ∧ HasRankRaw q a := by
      obtain ⟨v,bv,q,e,move⟩ := s.walkPairWord_outer_child B w r m
      let t := v.walkPairWord w
      have P : ∃ α, HasRankRaw (t.outerPost r) α := by
        apply (t.outerPost_rank_iff_branches r).mpr
        intro tail k p step
        have shape := EscapeSite.outerBranches_cut step
        rw [←v.walkPairWord_append] at shape
        rw [shape]
        let next := w++tail
        let T := v.walkPairWord next
        have bt := v.walkPairWord_bound bv next
        apply (T.olderStemCut_rank_iff_leaves bt k).mpr
        intro y mem
        have mixed := T.olderStemLeaves_mixed_word bt (v.walkPairWord_mixed bv next) mem
        obtain ⟨x,bx,eq⟩ := y.mixedWord_eq_walk mixed
        rw [eq] at mem ⊢
        exact all x next ⟨m,v,q,tail,k,p,bv,bx,e,move,step,rfl,mem⟩
      obtain ⟨a,pa⟩ := P
      exact ⟨q,a,e,(moves_rank_iff move).mpr pa⟩
    choose q a H using H
    exact ⟨_,HasRankRaw.lim a q C (fun m=>(H m).1) (fun m=>(H m).2)⟩

def EscapeSite.MixedNext {d n : ℕ} (s : EscapeSite d n) (w : List ℕ)
    (x : EscapeSite d n) (next : List ℕ) : Prop :=
  match w.reverse with
  | []=>False
  | r::rest=>s.MixedCoreStep rest.reverse r x next

@[simp] theorem EscapeSite.mixedNext_snoc {d n : ℕ} (s x : EscapeSite d n)
    (w next : List ℕ) (r : ℕ) :
    s.MixedNext (w++[r]) x next ↔ s.MixedCoreStep w r x next := by
  simp [EscapeSite.MixedNext,List.reverse_append]

inductive MixedBareReach {d n : ℕ} : EscapeSite d n→List ℕ→EscapeSite d n→Prop
  | stop {s w} (empty : w=[]) : MixedBareReach s w s
  | step {s w x next z} (h : s.MixedNext w x next) (rest : MixedBareReach x next z) :
      MixedBareReach s w z

private theorem mixedBareReach_first {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ}
    (nonempty : w≠[]) (h : MixedBareReach s w z) :
    ∃ x next, s.MixedNext w x next ∧ MixedBareReach x next z := by
  cases h with
  | stop e=>exact (nonempty e).elim
  | step h rest=>exact ⟨_,_,h,rest⟩

theorem EscapeSite.walkPairWord_rank_iff_bare {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (w : List ℕ) :
    (∃ α, HasRankRaw ((s.walkPairWord w).olderStemCut 0) α) ↔
    ∀ z, MixedBareReach s w z → ∃ α, HasRankRaw (z.olderStemCut 0) α := by
  have run : ∀ a : Ordinal.{0}, ∀ (w : List ℕ), pairWordMeasure w=a →
      ∀ (s : EscapeSite d n) (_B : EntriesBounded s.pre),
        (∃ α, HasRankRaw ((s.walkPairWord w).olderStemCut 0) α) ↔
        ∀ z, MixedBareReach s w z → ∃ α, HasRankRaw (z.olderStemCut 0) α := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih=>
      intro w measure s B
      rcases List.eq_nil_or_concat' w with rfl|⟨p,r,rfl⟩
      · rw [EscapeSite.walkPairWord_nil]
        constructor
        · intro R z h
          cases h with
          | stop _=>exact R
          | step h _=>exact False.elim h
        · intro H
          exact H s (.stop rfl)
      · rw [s.walkPairWord_rank_iff_step B p r]
        constructor
        · intro all z h
          obtain ⟨x,next,h,rest⟩ := mixedBareReach_first (by simp) h
          have step := (s.mixedNext_snoc x p next r).mp h
          have lt := EscapeSite.mixedCoreStep_measure step
          rw [measure] at lt
          exact (ih _ lt next rfl x (EscapeSite.mixedCoreStep_bounded step)).mp
            (all x next step) z rest
        · intro all x next step
          have lt := EscapeSite.mixedCoreStep_measure step
          rw [measure] at lt
          exact (ih _ lt next rfl x (EscapeSite.mixedCoreStep_bounded step)).mpr
            (fun z rest=>all z (.step ((s.mixedNext_snoc x p next r).mpr step) rest))
  exact run _ w rfl s B

theorem EscapeSite.pairLinkReturn_rank_iff_bare_mixed_cores {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (r : ℕ) {p : Pat} (mem : p∈s.pairLinkReturns r) :
    ∃ (w : List ℕ) (k : ℕ), (∀ x∈w,x≤r) ∧ p=(s.walkPairWord w).olderStemCut k ∧
      ((∃ α, HasRankRaw p α) ↔
        ∀ y∈(s.walkPairWord w).olderStemLeaves k,
          ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ y=v.walkPairWord w ∧
            ∀ z, MixedBareReach v w z → ∃ α, HasRankRaw (z.olderStemCut 0) α) := by
  obtain ⟨w,k,small,eq⟩ := s.pairLinkReturns_word r mem
  refine ⟨w,k,small,eq,?_⟩
  let t := s.walkPairWord w
  have Bt := s.walkPairWord_bound B w
  rw [eq,t.olderStemCut_rank_iff_leaves Bt k]
  constructor
  · intro all y hy
    obtain ⟨v,bv,e⟩ := y.mixedWord_eq_walk
      (t.olderStemLeaves_mixed_word Bt (s.walkPairWord_mixed B w) hy)
    refine ⟨v,bv,e,(v.walkPairWord_rank_iff_bare bv w).mp ?_⟩
    simpa only [←e] using all y hy
  · intro all y hy
    obtain ⟨v,bv,e,h⟩ := all y hy
    exact e.symm ▸ (v.walkPairWord_rank_iff_bare bv w).mpr h

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.walkPairWord_rank_iff_step
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.walkPairWord_rank_iff_bare
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_rank_iff_bare_mixed_cores
