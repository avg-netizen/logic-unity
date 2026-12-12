import LogicUnity.CrossRepo.WideNextLimit

/-! The first row of the retained caller is itself a local
rank-reduction gate: it reopens an older paired limit rather
than requiring a rank of its whole archived tape. -/
namespace LogicUnity.CrossRepo.WideCallerRank

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionRibbon WideCleanupMiddle WideCleanupLocal
open LogicUnity.CrossRepo.WideNormalizationTrace WideLimitPair WideRetainedCaller
open LogicUnity.CrossRepo.WideAlternatingSeam WideAlternatingRun WideArchive WideCleanupPop
open LogicUnity.CrossRepo.WideCleanupLong WideArchiveEven

def retainedHead (u v j : ℕ) : Row×ℕ :=
  transferRequest u v 2 (v+3) j

theorem retainedHead_shift (floor d u v j : ℕ)
    (lo : v+3<floor) (uv : u<v) (jp : floor≤j) :
    mapRow (sh floor d) (retainedHead u v j)=retainedHead u v (j+d) := by
  simp [retainedHead,transferRequest,mapRow,sh,show u<floor by omega,
    show v<floor by omega,show v+2<floor by omega,lo,not_lt.mpr jp,
    show ¬j+1<floor by omega]
  omega

theorem hook_replay (P D : Pat) (u v b j : ℕ)
    (begin : P.length+1=v) (lo : 3<u) (uv : u<v) (bl : 2<b) (bj : b<j)
    (basePre : base<+:P)
    (currentAddress : (P++evenRows [3] u v++D).length+1=j)
    (stable : Stable (P++evenRows [3] u v++D)) :
    let Q := P++evenRows [3] u v++D
    Replay 3 (Q++[transferRequest u v 2 b j]) (WideLimitPair.paired Q b j) := by
  let Q := P++evenRows [3] u v++D
  have copy := copy_middle P D [3] u v b j begin (by omega) uv
    (by simp; omega)
  have mv := cleanup_middle_M P D [3] u v b j begin (by omega) uv
    (by simp; omega) stable
  have baseQ : base<+:Q :=
    (basePre.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have len : (Q++[transferRequest u v 2 b j]).length≠2 := by
    simp only [List.length_append,List.length_singleton]
    have E : Q.length+1=j := currentAddress
    rw [E]
    omega
  have hc : case (Q++[transferRequest u v 2 b j])=.M := by
    change copied (Q++[transferRequest u v 2 b j])=some _ at copy
    rw [case,if_neg len,copy,if_neg (Option.some_ne_none _),kind,if_neg len,
      List.getLast?_append,List.getLast?_singleton]
    simp [transferRequest,show u≠0 by omega]
  have eq : Q++evenRows [3] b j=shortInput Q b j := by
    simp [evenRows,List.range_succ,evenRow,head,shortInput,short,nodeRow,List.range',show b≠0 by omega,
      List.append_assoc]
  change M (Q++[transferRequest u v 2 b j])=some (Q++evenRows [3] b j) at mv
  rw [eq] at mv
  exact .transient hc mv (short_cleanup currentAddress bl bj baseQ stable).1

theorem retainedHead_replay (P D : Pat) (u v j : ℕ)
    (begin : P.length+1=v) (lo : 3<u) (uv : u<v) (vj : v+3<j)
    (basePre : base<+:P)
    (currentAddress : (P++evenRows [3] u v++D).length+1=j)
    (stable : Stable (P++evenRows [3] u v++D)) :
    let Q := P++evenRows [3] u v++D
    Replay 3 (Q++[retainedHead u v j]) (WideLimitPair.paired Q (v+3) j) :=
  hook_replay P D u v (v+3) j begin lo uv (by omega) vj basePre currentAddress stable

theorem retainedHead_rank_iff (P D : Pat) (u v j : ℕ)
    (begin : P.length+1=v) (lo : 3<u) (uv : u<v) (vj : v+3<j)
    (basePre : base<+:P)
    (currentAddress : (P++evenRows [3] u v++D).length+1=j)
    (stable : Stable (P++evenRows [3] u v++D)) {α : Ordinal.{0}} :
    let Q := P++evenRows [3] u v++D
    HasRankRaw (Q++[retainedHead u v j]) α ↔
      HasRankRaw (WideLimitPair.paired Q (v+3) j) α :=
  (retainedHead_replay P D u v j begin lo uv vj basePre currentAddress stable).rank_iff

theorem caller_first {p₀ p₁ p₂ : ℕ} (u v a k : ℕ)
    (lo : 2<p₀) (step₀ : p₀<p₁) (step₁ : p₁<p₂) :
    (caller p₀ p₁ p₂ u v a k).head?=some (retainedHead u v a) := by
  have x : mapRow (redirect p₀ p₁ p₂ u v a) (X p₀ p₁ p₂)=retainedHead u v a := by
    simp [redirect,X,mapRow,retainedHead,transferRequest,
      show p₀≠0 by omega,show p₀≠1 by omega,show p₀≠2 by omega,
      show p₁≠0 by omega,show p₁≠1 by omega,show p₁≠2 by omega,show p₁≠p₀ by omega,
      show p₂≠0 by omega,show p₂≠1 by omega,show p₂≠2 by omega,
      show p₂≠p₀ by omega,show p₂≠p₁ by omega,
      show p₂+1≠2 by omega,show p₂+1≠p₀ by omega,show p₂+1≠p₁ by omega]
    omega
  simp [caller,archived,List.append_assoc,x]

private theorem shifted_fromEnd (t : Row) (floor d l : ℕ) (pos : 0<floor) :
    fromEnd (t.map (sh floor d)) l=sh floor d (fromEnd t l) := by
  simp only [fromEnd,List.length_map]
  conv_lhs => enter [3]; rw [show (0:ℕ)=sh floor d 0 by simp [sh,pos]]
  rw [List.getD_map]

/-- The older anchor's archived odd slice still forces deletion
after any right shift whose floor lies beyond that slice. -/
theorem shifted_tall_odd_neutral {k : ℕ} (C : Site (k+1)) (Q : Pat) (u v floor d : ℕ)
    (anc : C.middleSeam≤u) (uv : u<v)
    (late : C.middleSeam<floor)
    (carry : (oddSlice C).Present Q) :
    let w := selectedSpine C false
    let r := ((tall w u v 1).map (sh floor d),step w)
    case (Q++[r])=.del ∧ ∀ α : Ordinal.{0}, HasRankRaw (Q++[r]) α ↔ HasRankRaw Q α := by
  let w := selectedSpine C false
  let t := tall w u v 1
  let s := t.map (sh floor d)
  have wEq : w=(C.spine++[C.parent])++[C.start,C.middleSeam] := by
    simp [w,selectedSpine,List.append_assoc]
  have cuts : fromEnd t (step w+2)=C.start ∧ fromEnd t (step w+1)=C.middleSeam := by
    simpa only [t,wEq] using
      even_read_cuts (C.spine++[C.parent]) C.start C.middleSeam u v
  have lower : C.start<floor := C.parent_before'.trans late
  have pos : 0<floor := Nat.zero_lt_of_lt late
  have l : fromEnd s (step w+2)=C.start := by
    rw [shifted_fromEnd _ _ _ _ pos,cuts.1]; simp [sh,lower]
  have h : fromEnd s (step w+1)=C.middleSeam := by
    rw [shifted_fromEnd _ _ _ _ pos,cuts.2]; simp [sh,late]
  have absent : C.seam∉t := by
    intro mem
    have par := C.parent_before
    have st := C.seam_before
    have own := C.parent_before'
    have large := C.parent_large
    simp only [t,tall,head,w,selectedSpine,Bool.false_eq_true,if_false,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at mem
    rcases mem with ((((hh|hh|hh)|(old|hh|hh|hh))|hh))|⟨i,_,hi⟩
    all_goals try omega
    · have := C.older _ old
      omega
  have absent' : C.seam∉s := by
    intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    by_cases lx : x<floor
    · simp [sh,lx] at eq
      exact absent (eq ▸ hx)
    · have cs := C.seam_before
      simp [sh,lx] at eq
      omega
  have head0 : s.headD 0=0 := by simp [s,t,tall,head,sh,pos]
  have len : step w+2≤s.length := by
    dsimp only [s]
    rw [List.length_map]
    change step w+2≤(tall w u v 1).length
    rw [tall_length]
    have : 3≤step w := by simp [step]
    omega
  have delCase : case (Q++[(s,step w)])=.del := by
    obtain ⟨H,T,st,rfl⟩ := carry
    have sz : H.length+(oddSlice C).rows.length+T.length≠1 := by rw [odd_width]; omega
    exact odd_slice_delete C len st l (h.trans (odd_stop C).symm)
      (by rw [head0]; exact Nat.zero_le _) absent' sz
  refine ⟨delCase,fun α=>?_⟩
  have replay : Replay 1 (Q++[(s,step w)]) Q :=
    .remove delCase (by simpa using Replay.done Q)
  exact replay.rank_iff

theorem hook_shift (u v b j d : ℕ) (uv : u<v) (lo : v+2<b) (bj : b≤j) :
    mapRow (sh b d) (transferRequest u v 2 b j)=transferRequest u v 2 (b+d) (j+d) := by
  simp [mapRow,transferRequest,sh,show u<b by omega,show v<b by omega,lo,
    not_lt.mpr bj,show ¬j+1<b by omega]
  omega

/-- A copied hook returns to the same shape at its new owner,
but its old owner-to-hook width is a proper prefix of the
expansion window in which that hook was found. -/
theorem copied_hook_returns_shorter (P D : Pat) (u v b j d stop : ℕ)
    (begin : P.length+1=v) (lo : 3<u) (uv : u<v)
    (name : v+2<b) (interval : b<j ∧ j<stop)
    (basePre : base<+:P)
    (currentAddress : (P++evenRows [3] u v++D).length+1=j+d)
    (stable : Stable (P++evenRows [3] u v++D)) :
    let Q := P++evenRows [3] u v++D
    Replay 3 (Q++[mapRow (sh b d) (transferRequest u v 2 b j)])
      (WideLimitPair.paired Q (b+d) (j+d)) ∧
      (j+d)-(b+d)<stop-b := by
  rw [hook_shift u v b j d uv name interval.1.le]
  exact ⟨hook_replay P D u v (b+d) (j+d) begin lo uv (by omega) (by omega)
    basePre currentAddress stable,by omega⟩

end LogicUnity.CrossRepo.WideCallerRank

#print axioms LogicUnity.CrossRepo.WideCallerRank.copied_hook_returns_shorter

#print axioms LogicUnity.CrossRepo.WideCallerRank.caller_first
#print axioms LogicUnity.CrossRepo.WideCallerRank.shifted_tall_odd_neutral

#print axioms LogicUnity.CrossRepo.WideCallerRank.retainedHead_replay
#print axioms LogicUnity.CrossRepo.WideCallerRank.retainedHead_rank_iff
