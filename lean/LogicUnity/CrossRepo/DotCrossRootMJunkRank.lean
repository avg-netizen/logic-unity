import LogicUnity.CrossRepo.DotCrossRootMJunkMoves
set_option maxHeartbeats 2500000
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
private abbrev O := Ordinal.{0}

/-- The precise hypothesis on the compact source cone: true M tags
have positive heads. No restriction on branching or on completion.
This is weaker than being an isolated high-M/native grammar. -/
def PositiveCone (P : Pat) : Prop :=
  ∀ U t,Reaches P (U++[t]) → Raw.case (U++[t])=.M → 0 < t.1.headD 0

theorem PositiveCone.down {P Q : Pat} (h : PositiveCone P) (r : Reaches P Q) : PositiveCone Q :=
  fun U t q c=>h U t (r.trans q) c

theorem zero_length_here {P : Pat} (c : Raw.case P=.zero) : P.length=2 := by
  by_contra ne
  simp only [Raw.case,if_neg ne] at c
  split at c
  · contradiction
  unfold Raw.kind at c
  rw [if_neg ne] at c
  split at c
  · contradiction
  · split at c <;> try contradiction
    split at c <;> contradiction

theorem zero_base {P : Pat} (v : Valid P) (c : Raw.case P=.zero) : P=base := by
  obtain ⟨D,e⟩ := v.starts
  have n := zero_length_here c
  rw [←e] at n
  have q : D=[] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append,show base.length=2 by decide] at n
    omega
  rw [←e,q,List.append_nil]

theorem nonzero_decompose {P : Pat} (v : Valid P) (c : Raw.case P≠.zero) :
    ∃ U t,P=U++[t] ∧ Valid U := by
  obtain ⟨D,e⟩ := v.starts
  have ne : D≠[] := by intro eq;rw [←e,eq,List.append_nil] at c;exact c (by decide)
  obtain ⟨R,t,rfl⟩ := (nil_or_last D).resolve_left ne
  have eq : P=(base++R)++[t] := by rw [←e,List.append_assoc]
  refine ⟨base++R,t,eq,?_⟩
  rw [eq] at v
  exact v.prefix (List.prefix_append ..) (List.prefix_append ..)

theorem native_limit_pos {U : Pat} {t : Row×ℕ} (u : Valid U) (v : Valid (U++[t]))
    (cl : Raw.case (U++[t])=.limit) : 0 < fromEnd t.1 3 := by
  have k : Raw.kind (U++[t])=.limit := by
    rw [Raw.case,if_neg (by have:=u.base_len;simp;omega)] at cl
    split at cl
    · contradiction
    · exact cl
  have rv := rowAt_last v
  obtain ⟨s,l⟩ := t
  rw [kind_concat (by have:=u.base_len;omega)] at k
  split at k
  · rename_i a
    have sz := a.2.1
    have q := fromEnd_strict rv.increasing (by decide : 0 < 3) (by decide : 3 < 4) (by simpa [sz])
    omega
  · split at k <;> contradiction

theorem rank_reaches_del {P : Pat} (c : Raw.case P=.del) : Reaches P P.dropLast :=
  .call ⟨0,by simp [rawStep,c]⟩
theorem rank_reaches_succ {P : Pat} (c : Raw.case P=.successor) : Reaches P P.dropLast :=
  .call ⟨0,by simp [rawStep,c]⟩
theorem rank_reaches_M {P Q : Pat} (c : Raw.case P=.M) (e : M P=some Q) : Reaches P Q :=
  .call ⟨0,by simp [rawStep,c,e]⟩

/-- Actual rank transport on the full promised domain, not only
one-step transport. Arbitrary inserted inert rows are harmless
when every true M reached by the compact source has positive head. -/
theorem pad_rank_forward {P : Pat} {x : O} (r : HasRankRaw P x) :
    ∀ {f : ℕ → ℕ},PadMap f → Valid P → PositiveCone P → HasRankRaw (padFrom f 1 P) x := by
  induction r with
  | @zero P cl=>
    intro f h v pc
    have ep := zero_base v cl
    subst P
    have eq := pad_base (padMap_zero h) (padMap_one h) (padMap_two h) (padMap_three h)
    rw [eq];exact .zero (by decide)
  | @del P x cl rr ih=>
    intro f h v pc
    obtain ⟨U,t,e,u⟩ := nonzero_decompose v (by rw [cl];decide)
    subst P
    have du : (U++[t]).dropLast=U := by simp
    have pc' := pc.down (rank_reaches_del cl)
    have r' := ih h (by simpa only [du] using u) pc'
    apply (pad_snoc_rank h u t x).mpr
    refine .del ((pad_case h u v).trans cl) ?_
    simpa only [List.dropLast_concat,du] using r'
  | @succ P x cl rr ih=>
    intro f h v pc
    obtain ⟨U,t,e,u⟩ := nonzero_decompose v (by rw [cl];decide)
    subst P
    have du : (U++[t]).dropLast=U := by simp
    have pc' := pc.down (rank_reaches_succ cl)
    have r' := ih h (by simpa only [du] using u) pc'
    apply (pad_snoc_rank h u t (x+1)).mpr
    refine .succ ((pad_case h u v).trans cl) ?_
    simpa only [List.dropLast_concat,du] using r'
  | @trans P Q x cl m rr ih=>
    intro f h v pc
    obtain ⟨U,t,e,u⟩ := nonzero_decompose v (by rw [cl];decide)
    subst P
    have pos := pc U t (.refl _) cl
    obtain ⟨g,hg,eg⟩ := pad_M h u v pos m
    have r' := ih hg (M_valid v m) (pc.down (rank_reaches_M cl m))
    exact (pad_snoc_rank h u t x).mpr (.trans ((pad_case h u v).trans cl) eg r')
  | @lim P a q cl e rs ih=>
    intro f h v pc
    obtain ⟨U,t,eq,u⟩ := nonzero_decompose v (by rw [cl];decide)
    subst P
    have pos := native_limit_pos u v cl
    have every (n : ℕ) : ∃ g,PadMap g ∧
        E (padFrom f 1 U++[padRow f (U.length+1) t]) (n+1)=some (padFrom g 1 (q n)) :=
      pad_E h u v pos (n+1) (e n)
    choose G hg eg using every
    apply (pad_snoc_rank h u t (⨆ n,a n)).mpr
    refine .lim a (fun n=>padFrom (G n) 1 (q n)) ((pad_case h u v).trans cl) eg ?_
    intro n
    have vq := raw_call_valid v (show rawStep (U++[t]) n=some (q n) by rw [rawStep,cl];exact e n)
    exact ih n (hg n) vq (pc.down (Reaches.openAt cl (e n)))

theorem junk_suffix_reaches {P J : Pat} (len : 2 ≤ P.length)
    (g : ∀r ∈ J,∃ i,r=junkRow i) : Reaches (P++J) P := by
  induction J using List.reverseRecOn with
  | nil=>simpa using Reaches.refl P
  | append_singleton D t ih=>
    obtain ⟨i,e⟩ := g t (by simp)
    subst t
    rw [←List.append_assoc]
    have cl := junk_del_case (P:=P++D) (by simp;omega) i
    have a := rank_reaches_del cl
    rw [List.dropLast_concat] at a
    exact a.trans (ih (fun r m=>g r (List.mem_append_left _ m)))

theorem pad_core_reaches {f : ℕ → ℕ} (h : PadMap f) {U : Pat} (u : Valid U) (t : Row×ℕ) :
    Reaches (padFrom f 1 (U++[t])) (padFrom f 1 U++[padRow f (U.length+1) t]) := by
  rw [padFrom_append,show 1+U.length=U.length+1 by omega]
  simp only [padFrom,List.append_nil,liveChunk]
  rw [show padRow f (U.length+1) t::junkChunk f (U.length+1)=[padRow f (U.length+1) t]++junkChunk f (U.length+1) from rfl,←List.append_assoc]
  have q := padMap_valid h u
  exact junk_suffix_reaches (by have:=q.base_len;simp;omega)
    (fun r m=>by obtain ⟨i,_,e⟩ := List.mem_map.mp m;exact ⟨i,e.symm⟩)

theorem trans_of_step_reaches {A B C : Pat} (e : StepR rawStep A B) (h : Reaches C B) :
    TransGen (StepR rawStep) A C := by
  induction h with
  | refl=>exact .single e
  | tail _ step ih=>exact .tail ih step

/-- Every actual compact call is simulated by a NONEMPTY sequence:
strip the trailing inert padding, then carry out the actual call. -/
theorem pad_step {P Q : Pat} {f : ℕ → ℕ} (h : PadMap f) (v : Valid P) (pc : PositiveCone P)
    (n : ℕ) (e : rawStep P n=some Q) :
    ∃ g,PadMap g ∧ TransGen (StepR rawStep) (padFrom g 1 Q) (padFrom f 1 P) := by
  have nz : Raw.case P≠.zero := by intro k;simp [rawStep,k] at e
  obtain ⟨U,t,q,u⟩ := nonzero_decompose v nz
  subst P
  let C := padFrom f 1 U++[padRow f (U.length+1) t]
  have reach : Reaches (padFrom f 1 (U++[t])) C := pad_core_reaches h u t
  have caseEq : Raw.case C=Raw.case (U++[t]) := pad_case h u v
  cases k : Raw.case (U++[t]) with
  | zero=>contradiction
  | del=>
    have ne : n=0 := by by_contra q;simp [rawStep,k,q] at e
    subst n
    have qu : Q=U := by simpa [rawStep,k] using e.symm
    subst Q
    exact ⟨f,h,trans_of_step_reaches ⟨0,by rw [rawStep,caseEq,k,if_pos rfl];simp [C]⟩ reach⟩
  | successor=>
    have ne : n=0 := by by_contra q;simp [rawStep,k,q] at e
    subst n
    have qu : Q=U := by simpa [rawStep,k] using e.symm
    subst Q
    exact ⟨f,h,trans_of_step_reaches ⟨0,by rw [rawStep,caseEq,k,if_pos rfl];simp [C]⟩ reach⟩
  | M=>
    have ne : n=0 := by by_contra q;simp [rawStep,k,q] at e
    subst n
    have m : M (U++[t])=some Q := by simpa [rawStep,k] using e
    obtain ⟨g,hg,eg⟩ := pad_M h u v (pc U t (.refl _) k) m
    exact ⟨g,hg,trans_of_step_reaches ⟨0,by rw [rawStep,caseEq,k,if_pos rfl];exact eg⟩ reach⟩
  | limit=>
    have p : E (U++[t]) (n+1)=some Q := by simpa [rawStep,k] using e
    obtain ⟨g,hg,eg⟩ := pad_E h u v (native_limit_pos u v k) (n+1) p
    exact ⟨g,hg,trans_of_step_reaches ⟨n,by rw [rawStep,caseEq,k];exact eg⟩ reach⟩

theorem acc_transgen_here {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) :
    Acc (TransGen r) a := by
  induction h with
  | intro a h ih=>
    refine .intro a ?_
    intro b path
    cases path with
    | single e=>exact ih b e
    | tail xy yz=>exact (ih _ yz).inv xy

theorem acc_pad_reflect {Q : Pat} (acc : Acc (TransGen (StepR rawStep)) Q) :
    ∀ {P : Pat} {f : ℕ → ℕ},Q=padFrom f 1 P → PadMap f → Valid P → PositiveCone P → 
      Acc (StepR rawStep) P := by
  induction acc with
  | intro Q prev ih=>
    intro P f eq h v pc
    subst Q
    refine .intro P ?_
    rintro R ⟨n,e⟩
    obtain ⟨g,hg,path⟩ := pad_step h v pc n e
    exact ih _ path rfl hg (raw_call_valid v e) (pc.down (Reaches.call ⟨n,e⟩))

/-- Main equivalence. Even rank existence reflects along insertion of
arbitrarily many inert internal rows. No global rank-existence axiom
and no finite bound on the number of padding rows or completion moves. -/
theorem pad_rank_iff {P : Pat} {f : ℕ → ℕ} (h : PadMap f) (v : Valid P) (pc : PositiveCone P)
    (x : O) : HasRankRaw (padFrom f 1 P) x↔HasRankRaw P x := by
  constructor
  · intro r
    have acc := raw_calls_accessible r
    have core := acc_pad_reflect (acc_transgen_here acc) rfl h v pc
    obtain ⟨y,ry⟩ := (ranked_iff_acc v).mpr core
    have eq := hasRankRaw_unique r (pad_rank_forward ry h v pc)
    exact eq.symm ▸ ry
  · intro r
    exact pad_rank_forward r h v pc

#print axioms pad_rank_forward
#print axioms pad_step
#print axioms pad_rank_iff
end LogicUnity.CrossRepo.DotCrossRootMJunk
