import LogicUnity.Lanes.AstraA7.ActivationReturn

/-! The earlier history can be selected uniformly. It suffices to
consider the last jump on the two-root word. A two-root word reached
by a pointer instead is covered by its next cofinal child. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}
open Plan
variable {t u x y : Plan}

abbrev twin : Word := [.root,.root]
def Twin (U : Pat) (h b : ℕ) := Seen ⟨U,h,b,twin,1⟩
def TwinTest := ∀ U h b, Twin U h b → Ranked (run U h b twin 1)

theorem Twin.path (a : Twin U h b) : Calls (run U h b twin 1) (Stages.startTape 2) :=
  (from_start a).resolve_left (by simp [start])

theorem long_twin (t : TwinTest) (e : Seen ⟨U,h,b,twin,n+1⟩) :
    Ranked (run U h b twin (n+1)) := by
  induction n generalizing U h b with
  | zero => exact t _ _ _ e
  | succ n ih =>
    have f : Frames.Ready U h b ([.root]++[.root]) (n+1+1) := e.ready
    exact (jump_branch f).iff_rank.mpr fun _=>ih (.head (.jump (w:=[.root])) e)

theorem triple_rank (t : TwinTest) (e : Seen ⟨U,h,b,twin++[.root],n⟩) :
    Ranked (run U h b (twin++[.root]) n) := by
  induction n generalizing U h b with
  | zero =>
    apply (root_pop (w:=twin) e.ready).iff_rank.mpr
    intro m
    have r : Seen ⟨U,h,b,twin,count m⟩ := .head (.pop m) e
    have l : 0<count m := by
      have := count_eq m
      have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
      omega
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    rw [eq] at r ⊢
    exact long_twin t r
  | succ n ih =>
    exact (jump_branch (w:=twin) (l:=.root) e.ready).iff_rank.mpr fun _=>
      ih (.head (.jump (w:=twin)) e)

theorem four_rank (t : TwinTest) (e : Seen ⟨U,h,b,[.root,.root,.root,.root],0⟩) :
    Ranked (run U h b [.root,.root,.root,.root] 0) :=
  (root_pop (w:=twin++[L.root]) e.ready).iff_rank.mpr fun m=>
    triple_rank t (.head (.pop (w:=twin++[L.root]) m) e)

theorem turn_length_two (f : Frames.Ready U h b (w++[.ptr p]) 0)
    (z : (turn w p m).length=2) : p=3 ∧ m=0 ∧ ∃ l,w=[l] := by
  have ph : 3≤p := by
    rcases f.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with r|⟨_,u,r⟩
    · contradiction
    cases r;exact u
  have := f.low
  have := f.lt
  have le := (node_run (p:=b+1+(p-2)) (by omega) (tip_basic f).1 m).1
  have ad := f.addr
  simp only [run,List.length_append,blen,List.length_singleton] at le
  rw [turn,List.length_append,List.length_take,RawPairWords.blocks_len,List.length_drop] at z
  have k : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
  have lb := Nat.mul_le_mul (show 1≤w.length-(p-3) by omega) k
  have ub := Nat.mul_le_mul_right (2^(m+1)) (show 1≤w.length-(p-3) by omega)
  have wb := Nat.mul_le_mul_left (w.length-(p-3)) k
  have pe : p=3 := by omega
  have wl : w.length=1 := by omega
  have me : m=0 := by
    by_contra ne
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤m+1 by omega)
    omega
  exact ⟨pe,me,List.length_eq_one_iff.mp wl⟩

theorem point_twin (f : Frames.Ready U h b (w++[.ptr p]) 0) (e : turn w p m=twin) :
    turn w p (m+1)=[.root,.root,.root,.root] := by
  obtain ⟨rfl,rfl,l,rfl⟩ := turn_length_two f (m:=m) (by rw [e];rfl)
  cases l <;> simp [turn,blocks,ren] at e ⊢

theorem twin_rank (t : TwinTest) (e : Seen ⟨U,h,b,twin,0⟩) :
    Ranked (run U h b twin 0) := by
  have prev : ∃ x, Frames.Down ⟨U,h,b,twin,0⟩ x ∧ Seen x := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp e with u|r
    · simp [start] at u
    exact Relation.TransGen.head'_iff.mp r
  obtain ⟨X,r,g⟩ := prev
  change Ranked (Frames.tape ⟨U,h,b,twin,0⟩)
  generalize q : Frames.State.mk U h b twin 0=Y at r ⊢
  have eq := congrArg Frames.State.w q
  have k := congrArg Frames.State.k q
  cases r with
  | @jump A a c w l n =>
    have ew : w++[l]=twin := eq.symm
    have en : n=0 := k.symm
    exact Frames.forward (Seen.ready g) (.jump (w:=w) (l:=l))
      (by change Ranked (run A a c (w++[l]) (n+1));rw [ew,en] at g ⊢;exact t _ _ _ g)
  | close => simp [closeTo,twin] at eq
  | pop m =>
    have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    change 0=count m at k;omega
  | @point A a c w p m =>
    have f : Frames.Ready A a c (w++[.ptr p]) 0 := g.ready
    have z := point_twin f (m:=m) eq.symm
    have pth : Seen ⟨A,a,c,turn w p (m+1),0⟩ := .head (.point (m+1)) g
    have y : Ranked (run A a c (turn w p (m+1)) 0) := by
      rw [z] at pth ⊢;exact four_rank t pth
    have ph : 3≤p := by
      rcases f.plain _ (List.mem_append_right _ (List.mem_singleton_self _)) with r|⟨_,u,r⟩
      · contradiction
      cases r;exact u
    obtain ⟨v,s,ca⟩ := tip_basic f
    exact RawLimitCofinal.child_mono v s ca (Nat.le_succ m)
      (point f ph m).1 (point f ph (m+1)).1 y

theorem twin_iff : FourTest ↔ TwinTest := by
  rw [←four_iff]
  constructor
  · exact fun a _ _ _ e=>RawLiteralReach.Reaches.ranked (Twin.path e) a
  intro t
  apply cut_iff.mpr
  intro U h b a
  suffices ∀ x : Frames.State, Seen x → x.w=[.root] → Ranked (Frames.tape x) from
    this _ a rfl
  intro x e
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => simp [start]
  | head d r ih =>
    intro z
    apply Frames.forward (Seen.ready r) d
    cases d with
    | jump => exact ih z
    | close => contradiction
    | pop =>
      simp only at z
      subst_vars
      exact twin_rank t r
    | point m =>
      have l := turn_two (Seen.ready r) m
      simp only at z
      simp [z] at l

#print axioms Twin.path
#print axioms long_twin
#print axioms triple_rank
#print axioms four_rank
#print axioms turn_length_two
#print axioms point_twin
#print axioms twin_rank
#print axioms twin_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
