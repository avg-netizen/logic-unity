import LogicUnity.Lanes.AstraA6.FirstLimitBoundary

/-! At the successor boundary, restoring a relocated terminal row does
not preserve its type. The same header that restores a six-entry
limit changes a five-entry successor into a six-entry limit. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

private def boundaryHeader (c : ℕ) : Row × ℕ := ([0,1,2,c,c+1,c+2],3)
private def liftedSucc (c j : ℕ) : Row × ℕ := ([c,c+1,c+2,j,j+1],2)
private def boundaryLimit (c j : ℕ) : Row × ℕ := ([0,1,2,c+2,j,j+1],3)

/-- There is one copied row, from the header at index `c+1`.
Its new fourth entry is the header's last original address. -/
theorem copied_lifted_successor {c j : ℕ} (hc : 3 ≤ c)
    {pre mid : Pat} (hlen : pre.length = c) :
    copied (pre ++ [boundaryHeader c] ++ mid ++ [liftedSucc c j]) =
      some (pre ++ [boundaryHeader c] ++ mid ++ [boundaryLimit c j]) := by
  unfold liftedSucc boundaryLimit
  apply copied_block (by simp) (by simp [hlen,fromEnd]) (by simp [fromEnd])
    (by simp [hlen]; omega)
  have ap_eq : ap [0,1,2,c,c+1,c+2] [c,c+1,c+2,j,j+1] 2 =
      some [0,1,2,c+2,j,j+1] := by
    simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      List.getElem?_cons_zero, show 0<c by omega, show 1<c by omega, show 2<c by omega,
      show j+(c+2)-(c+1) = j+1 by omega]
  simp [boundaryHeader,optMap,ap_eq]

/-- If the carried prefix has trivial completion, the boundary is one
true transient move to a literal limit, rather than a successor move. -/
theorem shifted_successor_boundary {c j : ℕ} (hc : 3 ≤ c)
    {pre mid : Pat} (hlen : pre.length = c)
    (hs : Stable (pre ++ [boundaryHeader c] ++ mid)) :
    let p := pre ++ [boundaryHeader c] ++ mid ++ [liftedSucc c j]
    let q := pre ++ [boundaryHeader c] ++ mid ++ [boundaryLimit c j]
    Raw.case p = .M ∧ M p = some q ∧ kind q = .limit := by
  dsimp only
  have hcopy := copied_lifted_successor (j := j) (mid := mid) hc hlen
  refine ⟨?_, M_of_triv hcopy ?_, ?_⟩
  · unfold liftedSucc at hcopy ⊢
    rw [Raw.case,if_neg (by simp [hlen]; omega),hcopy,if_neg (by simp),
      kind_concat (by simp [hlen]; omega)]
    simp [show c ≠ 0 by omega]
  · intro r hr hsu
    rcases List.mem_append.mp hr with hr | hr
    · exact hs _ r hr hsu
    · have hr' : r = boundaryLimit c j := by simpa using hr
      subst r
      simp [boundaryLimit,suitable] at hsu
  · unfold boundaryLimit
    rw [kind_concat (by simp [hlen]; omega)]
    rfl

/-- With the original first row the new literal limit is copyable, so
its actual rank clause is the limit clause, not deletion. -/
theorem shifted_successor_output_case {c j : ℕ} {xs : Pat} (hn : 0 < xs.length) :
    Raw.case (([([0,1,2],1)] : Pat) ++ xs ++ [boundaryLimit c j]) = .limit := by
  let q : Pat := ([([0,1,2],1)] : Pat) ++ xs
  have hq : q.length ≠ 1 := by
    change xs.length + 1 ≠ 1
    omega
  have ap_eq : ap [0,1,2] [0,1,2,c+2,j,j+1] 3 = some [c+2,j,j+1] := by
    simp [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      show j+2-1 = j+1 by omega]
  have hcopy : copied (q ++ [boundaryLimit c j]) = some (q ++ [([c+2,j,j+1],1)]) := by
    unfold q boundaryLimit
    simpa [optMap, ap_eq] using
      (copied_block (pre := []) (blk := [([0,1,2],1)]) (mid := xs)
        (t := [0,1,2,c+2,j,j+1]) (l := 3) (blk' := [([c+2,j,j+1],1)])
        (by simp) (by simp [fromEnd]) (by simp [fromEnd])
        (by change 0+1+xs.length ≠ 1; omega) (by simp [optMap,ap_eq]))
  change Raw.case (q ++ [boundaryLimit c j]) = .limit
  unfold Raw.case
  rw [if_neg (by rw [List.length_append]; change q.length+1 ≠ 2; omega), hcopy, if_neg (by simp)]
  unfold boundaryLimit
  rw [kind_concat hq]
  rfl

/-- A six-entry transient terminal row climbs exactly one link of its
owner chain. All rows before the terminal row stay literally fixed. -/
theorem copied_shifted_owner_step {c u v w a j : ℕ}
    (hu : u < c) (hv : v < c) (hw : w < c)
    {pre mid : Pat} (hlen : pre.length = c) :
    copied (pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid ++ [([c,c+1,c+2,a,j,j+1],3)]) =
      some (pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid ++ [([u,v,w,a,j,j+1],3)]) := by
  apply copied_block (by simp) (by simp [hlen,fromEnd]) (by simp [fromEnd])
    (by simp [hlen]; omega)
  have e : ap [u,v,w,c,c+1,c+2] [c,c+1,c+2,a,j,j+1] 3 = some [u,v,w,a,j,j+1] := by
    simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      List.getElem?_cons_zero, hu, hv, hw, show ¬ c+2<u by omega,
      show ¬ c+2<v by omega, show ¬ c+2<w by omega, show j+(c+2)-(c+1) = j+1 by omega]
  simp [optMap,e]

theorem shifted_owner_transient {c u v w a j : ℕ}
    (hc : 0 < c) (hu : u < c) (hv : v < c) (hw : w < c)
    {pre mid : Pat} (hlen : pre.length = c)
    (hs : Stable (pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid)) :
    let p := pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid ++ [([c,c+1,c+2,a,j,j+1],3)]
    let q := pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid ++ [([u,v,w,a,j,j+1],3)]
    Raw.case p = .M ∧ M p = some q := by
  dsimp only
  have cp := copied_shifted_owner_step (a := a) (j := j) (mid := mid) hu hv hw hlen
  have neq : (pre ++ [([u,v,w,c,c+1,c+2],3)] ++ mid).length ≠ 1 := by
    simp [List.length_append, hlen]; omega
  refine ⟨?_, M_of_triv cp ?_⟩
  · rw [Raw.case, if_neg (by simp [List.length_append, hlen]; omega), cp, if_neg (by simp),
      kind_concat neq]
    simp [hc.ne']
  · intro r hr hsu
    rcases List.mem_append.mp hr with hr | hr
    · exact hs _ r hr hsu
    · obtain rfl := List.mem_singleton.mp hr
      simp [suitable] at hsu

/-- A chain of consecutive owner triples in the carried prefix. Each
nonzero triple is read at the corresponding header, one row after its root. -/
inductive TerminalOwnerChain (P : Pat) : ℕ → ℕ → Prop
  | root : TerminalOwnerChain P 0 0
  | link {c d k : ℕ} (lt : d+2 < c)
      (row : ∃ pre mid : Pat, pre.length = c ∧
        P = pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid)
      (rest : TerminalOwnerChain P d k) : TerminalOwnerChain P c (k+1)

theorem TerminalOwnerChain.append {P : Pat} {c k : ℕ}
    (ch : TerminalOwnerChain P c k) (tail : Pat) :
    TerminalOwnerChain (P ++ tail) c k := by
  induction ch with
  | root => exact .root
  | link lt row _ ih =>
    obtain ⟨pre,mid,hlen,rfl⟩ := row
    exact .link lt ⟨pre,mid ++ tail,hlen,by simp [List.append_assoc]⟩ ih

/-- Along a stable owner chain every step is a true transient move, and
the fourth terminal address never changes. -/
theorem TerminalOwnerChain.normalize {P : Pat} {c k a j : ℕ}
    (ch : TerminalOwnerChain P c k) (hs : Stable P) :
    moves k (P ++ [([c,c+1,c+2,a,j,j+1],3)]) =
      some (P ++ [([0,1,2,a,j,j+1],3)]) := by
  induction ch with
  | root => rfl
  | @link c d k lt hrow _ ih =>
    obtain ⟨pre,mid,hlen,row⟩ := hrow
    have hm := shifted_owner_transient (a := a) (j := j) (mid := mid)
      (by omega : 0 < c) (by omega : d<c) (by omega : d+1<c) lt hlen (row ▸ hs)
    dsimp only at hm
    rw [← row] at hm
    simp only [moves, hm.1, if_true, hm.2, Option.bind_some, ih]

/-- Adding a full shifted header adds one owner link at the bottom,
and translates every old link by the header address. -/
theorem TerminalOwnerChain.headerShift {P : Pat} {d k c : ℕ}
    (ch : TerminalOwnerChain P d k) (hc : 3 ≤ c) {pre : Pat} (hlen : pre.length = c) :
    TerminalOwnerChain
      (AstraA6.headerShift c (pre ++ [boundaryHeader c]) P) (c+d) (k+1) := by
  induction ch with
  | root =>
    simp only [Nat.add_zero]
    exact .link (by omega : 0+2<c)
      ⟨pre, (P.drop 1).map (relRow c false), hlen, rfl⟩ .root
  | @link a b k lt hrow _ ih =>
    obtain ⟨front,tail,lengthFront,row⟩ := hrow
    have nonempty : front ≠ [] := by
      intro z
      simp [z] at lengthFront
      omega
    let h := pre ++ [boundaryHeader c]
    let mappedFront := h ++ (front.drop 1).map (relRow c false)
    let mappedTail := tail.map (relRow c false)
    have moveDrop (r : Row × ℕ) :
        (front ++ [r] ++ tail).drop 1 = front.drop 1 ++ [r] ++ tail := by
      cases front with
      | nil => exact (nonempty rfl).elim
      | cons _ _ => simp
    refine .link (show c+b+2<c+a by omega)
      ⟨mappedFront,mappedTail,?_,?_⟩ ih
    · simp [mappedFront,h,hlen,lengthFront,List.length_append]
      omega
    · rw [row, AstraA6.headerShift, moveDrop]
      simp [h,mappedFront,mappedTail,boundaryHeader,relRow_false,List.append_assoc,
        Nat.add_comm,Nat.add_assoc]

private theorem L_dropLast_header (n : ℕ) :
    (L (n+2)).dropLast = AstraA6.headerShift (2*(n+1)+5) (head (n+1)) (L (n+1)).dropLast := by
  let a := (n+1)*(n+1+4)
  obtain ⟨xs,hxs⟩ := L_base_tail n
  rw [lastTwo_eq_tailPair] at hxs
  let inner : Pat := (([0,1,2,3],1) :: xs) ++ [([a,a+1,a+2,a+3,a+4,a+5],3)]
  let last : Row × ℕ := ([0,1,2,a+4,a+5,a+6],3)
  have decomp : L (n+1) = (([0,1,2],1) :: inner) ++ [last] := by
    simpa [inner,last,a,base,tailPair,List.append_assoc] using hxs
  rw [L_next,decomp,rel_cons_append]
  simp [AstraA6.headerShift, List.dropLast_cons_of_ne_nil]

/-- The literal BO first-limit prefix has precisely the displayed chain
of length n starting at its penultimate row's base triple. -/
theorem L_prefix_owner_chain (n : ℕ) :
    TerminalOwnerChain (L (n+1)).dropLast ((n+1)*(n+1+4)) (n+1) := by
  induction n with
  | zero =>
    refine .link (by decide : 0+2<5) ⟨?_, ?_, ?_, ?_⟩ .root
    · exact (L 1).take 5
    · exact (L 1).dropLast.drop 6
    · decide
    · decide
  | succ n ih =>
    let c := 2*(n+1)+5
    let pre := paired (n+1) ++ [nodeRow 0 c]
    have hpre : pre.length = c := by simp [pre,c,paired_length]
    have hh : head (n+1) = pre ++ [boundaryHeader c] := by
      simp [head,pre,c,boundaryHeader,nodeRow,List.append_assoc,Nat.add_assoc]
    have M := ih.headerShift (c := c) (by dsimp [c]; omega) hpre
    have hc : c + (n+1)*(n+1+4) = (n+2)*(n+2+4) := by dsimp [c]; ring
    rw [← hh, ← L_dropLast_header n, hc] at M
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using M

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.shifted_successor_boundary

#print axioms LogicUnity.Lanes.AstraA6.shifted_successor_output_case

#print axioms LogicUnity.Lanes.AstraA6.shifted_owner_transient

#print axioms LogicUnity.Lanes.AstraA6.TerminalOwnerChain.normalize

#print axioms LogicUnity.Lanes.AstraA6.L_prefix_owner_chain
