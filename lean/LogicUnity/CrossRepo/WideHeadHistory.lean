import LogicUnity.CrossRepo.WideMixedLimit

/-! A translated head reads an actual earlier head. The
location of each pair and its lower-address gap determine an
exact stopping time independent of the warm-window size. -/
namespace LogicUnity.CrossRepo.WideHeadHistory

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideCompletionWord
open LogicUnity.CrossRepo.WideCleanupLocal WideNormalizationTrace WideAlternatingSeam
open LogicUnity.CrossRepo.WideMixedLimit WideHeadCompletion
open LogicUnity.CrossRepo.WideArchive (Slice)

inductive History (P : Pat) : ℕ → ℕ → ℕ → Prop
  | native {u v : ℕ} (lo : 3<u) (uv : u<v)
      (first : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present P)
      (last : (⟨v+1,[([0,1,2,3,u,v,v+1,v+2],4)]⟩ : Slice).Present P) :
      History P u v 0
  | shifted {u v a c d : ℕ} (prev : History P u v d)
      (lo : v+2<a) (hi : a<c)
      (pair : (⟨c,[firstRow u v a c,lastRow u v a c]⟩ : Slice).Present P) :
      History P a c (d+1)

theorem History.addresses {P : Pat} {u v d : ℕ} (h : History P u v d) :
    3<u ∧ u<v := by
  induction h with
  | native lo uv _ _ => exact ⟨lo,uv⟩
  | shifted _ lo hi _ ih => exact ⟨by omega,hi⟩

theorem History.extend {P Q : Pat} {u v d : ℕ} (h : History P u v d) (p : P<+:Q) :
    History Q u v d := by
  induction h with
  | native lo uv h0 h1 => exact .native lo uv (h0.extend p) (h1.extend p)
  | shifted _ lo hi pair ih => exact .shifted ih lo hi (pair.extend p)

theorem split_pair {P : Pat} {i : ℕ} {f g : Row×ℕ}
    (read : (⟨i,[f,g]⟩ : Slice).Present P) :
    (⟨i,[f]⟩ : Slice).Present P ∧ (⟨i+1,[g]⟩ : Slice).Present P := by
  obtain ⟨H,T,atH,shape⟩ := read
  constructor
  · exact ⟨H,[g]++T,atH,by rw [shape]; simp [List.append_assoc]⟩
  · exact ⟨H++[f],T,by simp [atH],by rw [shape]; simp [List.append_assoc]⟩

theorem pair_at (P : Pat) (u v a c p : ℕ) (len : P.length+1=c) :
    (⟨c,[firstRow u v a c,lastRow u v a c]⟩ : Slice).Present
      (P++evens [u,v,v+1] [v+2,p] a c) := by
  refine ⟨P,[evenHead [u,v,v+1] [v+2,p] a c 2],len,?_⟩
  simp [evens,evenHead,List.range_succ,List.range',firstRow,lastRow,X_head,List.append_assoc]

theorem first_access {u v a c : ℕ} (uv : u<v) :
    (∀ x<u,apEntry (firstRow u v a c).1 3 x=some x) ∧
      apEntry (firstRow u v a c).1 3 u=some a ∧
      apEntry (firstRow u v a c).1 3 v=some c ∧
      apEntry (firstRow u v a c).1 3 (v+1)=some (c+1) := by
  constructor
  · intro x hx
    simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<x by omega,hx]
  · refine ⟨?_,?_,?_⟩
    · simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<u by omega,uv]
    · simp [apEntry,firstRow,X_head,fromEnd,show ¬v<u by omega]
    · simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<u by omega,show ¬v+1<v by omega]
      omega

theorem last_access {u v a c : ℕ} (uv : u<v) :
    (∀ x<u,apEntry (lastRow u v a c).1 4 x=some x) ∧
      apEntry (lastRow u v a c).1 4 u=some a ∧
      apEntry (lastRow u v a c).1 4 v=some c ∧
      apEntry (lastRow u v a c).1 4 (v+1)=some (c+1) ∧
      apEntry (lastRow u v a c).1 4 (v+2)=some (c+2) := by
  constructor
  · intro x hx
    simp [apEntry,lastRow,fromEnd,show ¬v+2<x by omega,hx]
  · refine ⟨?_,?_,?_,?_⟩
    · simp [apEntry,lastRow,fromEnd,show ¬v+2<u by omega,show u<v+1 by omega]
    · simp [apEntry,lastRow,fromEnd,show ¬v+2<v by omega,show ¬v<u by omega,
        show v<v+1 by omega,show v≠u by omega,show u≠v by omega]
    · simp [apEntry,lastRow,fromEnd,show ¬v+1<u by omega]
    · simp [apEntry,lastRow,fromEnd,show ¬v+2<u by omega,show ¬v+2<v+1 by omega]
      omega

theorem first_peel {s t u v a c : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v) :
    ap (firstRow s t u v).1 (firstRow u v a c).1 3=some (firstRow s t a c).1 := by
  obtain ⟨fixed,hu,hv,h1⟩ := first_access (a:=a) (c:=c) uv
  rw [ap,if_neg (by simp [firstRow,X_head,fromEnd,show v≠0 by omega])]
  change optMap (apEntry (firstRow u v a c).1 3) [s,t,t+1,u,v,v+1]=some [s,t,t+1,a,c,c+1]
  simp only [optMap,fixed s (by omega),fixed t (by omega),fixed (t+1) (by omega),hu,hv,h1]

theorem last_peel {s t u v a c : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v) :
    ap (lastRow s t u v).1 (lastRow u v a c).1 4=some (lastRow s t a c).1 := by
  obtain ⟨fixed,hu,hv,h1,h2⟩ := last_access (a:=a) (c:=c) uv
  rw [ap,if_neg (by simp [lastRow,fromEnd,show v≠0 by omega])]
  change optMap (apEntry (lastRow u v a c).1 4) [s,t,t+1,t+2,u,v,v+1,v+2]=
      some [s,t,t+1,t+2,a,c,c+1,c+2]
  simp only [optMap,fixed s (by omega),fixed t (by omega),fixed (t+1) (by omega),
    fixed (t+2) (by omega),hu,hv,h1,h2]

theorem first_native_copy {u v a c : ℕ} (lo : 3<u) (uv : u<v) (ap : 0<a) :
    LogicUnity.TrackA.Raw.ap ([0,1,2,u,v,v+1] : Row) (firstRow u v a c).1 3=
      some (nodeRow a c).1 :=
  firstRow_map lo uv ap

theorem last_native_copy {u v a c : ℕ} (lo : 3<u) (uv : u<v) :
    ap ([0,1,2,3,u,v,v+1,v+2] : Row) (lastRow u v a c).1 4=some (short a c).1 := by
  obtain ⟨fixed,hu,hv,h1,h2⟩ := last_access (a:=a) (c:=c) uv
  rw [ap,if_neg (by simp [lastRow,fromEnd])]
  change optMap (apEntry (lastRow u v a c).1 4) [0,1,2,3,u,v,v+1,v+2]=some [0,1,2,3,a,c,c+1,c+2]
  simp only [optMap,fixed 0 (by omega),fixed 1 (by omega),fixed 2 (by omega),
    fixed 3 lo,hu,hv,h1,h2]

theorem step_from_copy {Q : Pat} {s t : Row×ℕ} (qs : Q.length≠1) (st : Stable Q)
    (cp : copied (Q++[t])=some (Q++[s])) (even : suitable s.1=false)
    (nl : ¬(t.1.take 3=[0,1,2] ∧ t.1.length=6 ∧ t.2=3)) (ns : t.1.length≠5) :
    Replay 1 (Q++[t]) (Q++[s]) :=
  .transient (case_of_copy qs cp nl ns) (unchanged_completion st (by simpa using even) cp) (.done _)

theorem History.first_return {P : Pat} {u v d : ℕ} (h : History P u v d)
    (a c : ℕ) (ap : 0<a) (qs : P.length≠1) (st : Stable P) :
    Replay (d+1) (P++[firstRow u v a c]) (P++[nodeRow a c]) := by
  induction h with
  | @native u v lo uv first _ =>
    have cp := one_copy (i:=v) rfl rfl (by change 5≤6; decide) qs first
      (first_native_copy (a:=a) (c:=c) lo uv ap) (by simp [nodeRow,ap.ne'])
    exact step_from_copy qs st cp (by simp [nodeRow,ap.ne',suitable])
      (by simp [firstRow,X_head,show u≠0 by omega]) (by simp [firstRow,X_head])
  | @shifted s t u v n prev lo uv pair ih =>
    obtain ⟨read,_⟩ := split_pair pair
    have cp := one_copy (i:=v) rfl rfl (by change 5≤6; decide) qs read
      (first_peel (a:=a) (c:=c) prev.addresses.2 lo uv) rfl
    have one := step_from_copy qs st cp (by simp [firstRow,X_head,suitable])
      (by simp [firstRow,X_head,show u≠0 by omega]) (by simp [firstRow,X_head])
    simpa only [Nat.add_comm] using one.append ih

theorem History.last_return {P : Pat} {u v d : ℕ} (h : History P u v d)
    (a c : ℕ) (qs : P.length≠1) (st : Stable P) :
    Replay (d+1) (P++[lastRow u v a c]) (P++[short a c]) := by
  induction h with
  | @native u v lo uv _ last =>
    have cp := one_copy (i:=v+1) rfl rfl (by change 6≤8; decide) qs last
      (last_native_copy (a:=a) (c:=c) lo uv) rfl
    exact step_from_copy qs st cp (by simp [short,suitable])
      (by simp [lastRow]) (by simp [lastRow])
  | @shifted s t u v n prev lo uv pair ih =>
    obtain ⟨_,read⟩ := split_pair pair
    have cp := one_copy (i:=v+1) rfl rfl (by change 6≤8; decide) qs read
      (last_peel (a:=a) (c:=c) prev.addresses.2 lo uv) rfl
    have one := step_from_copy qs st cp (by simp [lastRow,suitable])
      (by simp [lastRow]) (by simp [lastRow])
    simpa only [Nat.add_comm] using one.append ih

/-- The two head returns use the same history, but the
middle successor reads the current, not a historical, row. -/
theorem History.bottom_exit {P : Pat} {u v d : ℕ} (h : History P u v d)
    (a c : ℕ) (pre : P.length+1=c) (va : v+2<a) (ac : a<c)
    (basePre : base<+:P) (st : Stable P) :
    Replay (2*d+4) (P++evens [u,v,v+1] [v+2] a c) (mixedLimit P u v a c) ∧
      case (mixedLimit P u v a c)=.limit := by
  let F := firstRow u v a c
  let Q := P++[F]
  let Z' := Z a c (c+1)
  let X' := firstRow u v c (c+1)
  obtain ⟨ulo,uv⟩ := h.addresses
  have incl : P<+:Q := List.prefix_append ..
  have hist := h.extend incl
  have sz : Q.length≠1 := by
    have L : 2≤P.length := basePre.length_le
    simp only [Q,List.length_append,List.length_singleton]
    omega
  have stQ : Stable Q := stable_even_suffix st (by simp [F,firstRow,X_head,suitable])
  have first := hist.last_return a c sz stQ
  have baseSlice : (⟨2,[([0,1,2,3],1)]⟩ : Slice).Present Q := by
    obtain ⟨D,eq⟩ := basePre.trans incl
    exact ⟨[([0,1,2],1)],D,rfl,by
      simpa only [base,List.append_assoc,List.cons_append,List.nil_append] using eq.symm⟩
  have cp2 : copied (Q++[short a c])=some (Q++[Z']) :=
    one_copy (i:=2) rfl rfl (by simp [short]) sz baseSlice rfl rfl
  have step2 := step_from_copy sz stQ cp2 (by simp [Z',Z,suitable])
    (by simp [short]) (by simp [short])
  have readF : (⟨c,[F]⟩ : Slice).Present Q := ⟨P,[],pre,by simp [Q]⟩
  have cp3 : copied (Q++[Z'])=some (Q++[X']) :=
    one_copy (i:=c) rfl rfl (by change 3≤4; decide) sz readF
      (stepZ_map uv (by omega) ac) rfl
  have step3 := step_from_copy sz stQ cp3 (by simp [X',firstRow,X_head,suitable])
    (by simp [Z',Z]) (by simp [Z',Z])
  have last := hist.first_return c (c+1) (by omega) sz stQ
  refine ⟨?_,?_⟩
  · rw [bottom_shape,show P++[firstRow u v a c,lastRow u v a c]=Q++[lastRow u v a c] by
      simp [Q,F,List.append_assoc]]
    have run := ((first.append step2).append step3).append last
    rw [show d+1+1+1+(d+1)=2*d+4 by omega] at run
    exact run
  · obtain ⟨D,e⟩ := basePre.trans incl
    change case (Q++[nodeRow c (c+1)])=.limit
    rw [←e,case_node]
    simp [show c≠0 by omega]

theorem History.mixed_child {P : Pat} {u v d : ℕ} (h : History P u v d)
    (a c n : ℕ) (ap : 0<a) (basePre : base<+:P) (st : Stable P) :
    Replay (d+1) (P++xRows u v a c (n+1))
      (P++xRows u v a c n++[nodeRow a (c+n)]) := by
  let Q := P++xRows u v a c n
  have incl : P<+:Q := List.prefix_append ..
  have sz : Q.length≠1 := by
    have : 2≤Q.length := (basePre.trans incl).length_le
    omega
  have stQ := stable_even_suffix st (xRows_even u v a c n)
  simpa only [xRows,List.append_assoc,Q] using
    (h.extend incl).first_return a (c+n) ap sz stQ

end LogicUnity.CrossRepo.WideHeadHistory

#print axioms LogicUnity.CrossRepo.WideHeadHistory.History.first_return
#print axioms LogicUnity.CrossRepo.WideHeadHistory.History.last_return
#print axioms LogicUnity.CrossRepo.WideHeadHistory.History.bottom_exit
#print axioms LogicUnity.CrossRepo.WideHeadHistory.History.mixed_child
