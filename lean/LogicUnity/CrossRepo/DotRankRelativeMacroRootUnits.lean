import LogicUnity.CrossRepo.DotRankRelativeMacroRootFace
/-! Flexible-root unit repetition, preserving genuine rank semantics. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)
variable {K:DotMacroClass} {L:List ℕ} {S E U V:Pat} {J:DotPairClass} {f g:ℕ→ℕ} {x:DotRootLoc} {y z:Loc} {i a k n:ℕ} {T W w:Pat} {r:Row×ℕ}
def DotRootOnUnit (K:DotMacroClass) : Check dotRootWorld := fun (x:DotRootLoc) a n E =>
  ∀ (k:ℕ) (w T:Pat) (L:List ℕ) (S R:Pat), DotFlexRoot K (.up x.loc.d) L x.root R →
    k=x.root+R.length → k+w.length=a → a+T.length=n → 0<T.length →
    DotFlexRep K x.loc x.root a T → DotFlexGood K x.loc x.root k w →
    x.loc.base=L.headD x.loc.d.c → rooted L.length (.up x.loc.d) L S →
    x.loc.d.c+S.length=x.root → Ready (.up x.loc.d) (S++(R++(w++(T++E))))

theorem dot_root_entries {A:Check dotRootWorld} (u:Moves dotRootWorld A x a n E)
    (hi:x.root < a) (lt:a < n) :
    ∀ r∈E, ∀ v∈r.1, v≤x.loc.base ∨ v=x.root ∨ v=a ∨ n≤v := by
  intro r hr v hv
  by_contra! bad
  let f:=fun u=>if u=v then n else if u < n then u else u+1
  have fa:f a=a:=by simp [f,bad.2.2.1.symm,lt]
  have fup:∀ u,n≤u → f u=u+1:=by intro u h; simp only [f];split_ifs <;> omega
  have le:=x.loc.le
  have o:=x.loc.ord
  have ra:=x.above
  have mv:Map dotRootWorld x x a n f:=by
    refine ⟨⟨by rw [fup _ le_rfl];omega,fun u h=>by rw [fup _ h,fup _ le_rfl];omega⟩,
      ⟨Loc.Mor.fixed x.loc fun u h=>?_,?_⟩,by rw [fa];exact hi,by rw [fa,fup _ le_rfl];omega⟩
    · simp only [f];split_ifs <;> omega
    · simp only [f];split_ifs <;> omega
  have c:=((u.2 x f mv).1 (mapRow f r) (List.mem_map_of_mem hr)).1 (f v) (List.mem_map_of_mem hv)
  rw [fa,fup _ le_rfl,show f v=n by simp [f]] at c
  omega

theorem dot_root_free (x:DotRootLoc) :
    ∀ u,x.loc.d.h < u → u < x.loc.d.b → 2 < u ∧
      ∀ f:ℕ→ℕ,(∀ v,v≠u → f v=v)→dotRootWorld.mor x x f := by
  intro u h b
  have o:=x.loc.ord
  have le:=x.loc.le
  have top:=x.above
  exact ⟨by omega,fun f e=>⟨Loc.Mor.fixed x.loc fun v h=>e v (by omega),e _ (by omega)⟩⟩

theorem dot_root_rep_extend (q : DotFlexRep K x.loc x.root a T) (u : Moves dotRootWorld (DotRootOnUnit K) x a n E) (ad : a+T.length = n) (pos : 0 < T.length) : DotFlexRep K x.loc x.root a (T ++ E) := by
  intro y f m t lty k w ik e gw
  have g1 := q y f m t lty k w ik e gw
  rw [tr_add,← List.append_assoc]
  apply dot_flex_good_intro
  intro z L g R b ltz mz tk root at'
  have G1 := g1 z L g R b ltz mz tk root at'
  have ga : g (f a) = g k+w.length := by rw [← e,tk.add]
  have tz : Tail a (g ∘ f) := t.comp (tk.after (by omega))
  have tn : Tail n (g ∘ f) := tz.after (by omega)
  have gn : (g ∘ f) n = (g ∘ f) a+T.length := by rw [← ad,tz.add]
  let zz:DotRootLoc:=⟨z,g (f x.root),ltz⟩
  have hi : zz.root < (g ∘ f) a := by change g (f x.root) < g (f a);have :=root.pos;omega
  have aln : (g ∘ f) a < (g ∘ f) n := by omega
  have r := u.map (show Map dotRootWorld x zz a n (g ∘ f) from ⟨tn,⟨m.comp mz,rfl⟩,hi,aln⟩)
  have cl := (r.get hi aln).1
  rw [tr_add (D := w ++ tr f T),tr_comp (D := E)]
  have ga' : (g ∘ f) a = g k+w.length := ga
  refine ⟨G1.1.append fun p hp => ⟨fun v hv => ?_,fun su => ?_⟩,fun S rs sz => ?_⟩
  · rcases dot_root_entries r hi aln p hp v hv with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
  · have := (cl p hp).2 su; omega
  have w0 := (G1.2.apply (S := S) (by change z.d.c < _; have := z.le; omega) (by
      intro v hv
      have := (rooted_order rs).2.1
      cases L with
      | nil => simp at hv
      | cons p L =>
        rw [List.headD_cons] at b
        rcases List.mem_cons.mp hv with rfl | h
        · omega
        · have := (List.pairwise_cons.mp this).1 v h; omega) sz rs)
  have o := z.ord
  have le := z.le
  have re : S ++ (R ++ (tr g (w ++ tr f T) ++ tr (g ∘ f) E)) = S ++ (R ++ tr g (w ++ tr f T)) ++ tr (g ∘ f) E := by
    simp only [List.append_assoc]
  rw [re]
  refine ⟨w0.anchor.append _,r.avoid hi aln w0.safe (by change z.d.b ≤ _;have :=z.ord;have :=z.le;omega) (dot_root_free zz),?_,?_⟩
  · intro p hp su
    rcases List.mem_append.mp hp with h | h
    · exact w0.high _ h su
    · have := (cl p h).2 su; change z.d.c ≤ _; omega
  have rd := (r.get hi aln).2 (g k) (tr g w) (tr (g ∘ f) T) L S R root at' (by rw [tr_len]; omega) (by rw [tr_len]; omega) (by simpa using pos)
    (q.map (m.comp mz) tz) (gw.map mz tk) b rs sz
  rw [tr_add,tr_comp (D := T)]
  simpa only [List.append_assoc] using rd

theorem dot_root_rep_many (q : DotFlexRep K x.loc x.root a T) (u : Moves dotRootWorld (DotRootOnUnit K) x a n E) (ad : a+T.length = n) (pos : 0 < T.length) (ia : x.root < a) (m : ℕ) :
    DotFlexRep K x.loc x.root a (T ++ RawTransientClosure.copies n E m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact dot_root_rep_extend ih (u.slide ia (by omega) _) (by rw [List.length_append,copies_len]; omega) (by simp; omega)

theorem dot_root_unit_rules (K:DotMacroClass) : Rules dotRootWorld (DotRootOnUnit K) := by
  constructor
  · intro x a n k w T L S R root kk ka an _ q gw b rs sz
    change DotRootLoc at x
    change k=x.root+R.length at kk
    have rootpos:=root.pos
    have lt:=x.above
    change k+w.length=a at ka
    change a+T.length=n at an
    change x.loc.d.c+S.length=x.root at sz
    have le := x.loc.le
    have o := x.loc.ord
    apply ready_step
    intro V _ loc v _
    change V.length+1 = x.loc.d.c at loc
    have re : V ++ (S ++ (R ++ (w ++ (T ++ [pt a n])))) = (V ++ (S ++ (R ++ w))) ++ (T ++ [pt a n]) := by simp only [List.append_assoc]
    rw [re] at v ⊢
    have br := read (D := T) (U := V ++ (S ++ (R ++ w))) (b := a) (i := n) (by omega)
      (by simp only [List.length_append]; omega) v
    exact ⟨_,br,fun m => ⟨S ++ (R ++ (w ++ RawTransientClosure.copies a T (2^(m+1)))),by simp only [List.append_assoc],
      (rooted_usable _).rich ((rooted_usable _).close ((q.copies lt (by omega) ka gw _).here b lt root kk).2 sz rs)⟩⟩
  intro x a n E e k w T L S R root kk ka an pos q gw b rs sz
  change DotRootLoc at x
  change k=x.root+R.length at kk
  have rootpos:=root.pos
  have lt:=x.above
  change k+w.length=a at ka
  change a+T.length=n at an
  change x.loc.d.c+S.length=x.root at sz
  have le := x.loc.le
  have o := x.loc.ord
  apply ready_step
  intro V ctx loc v s
  change V.length+1 = x.loc.d.c at loc
  have re : V ++ (S ++ (R ++ (w ++ (T ++ E)))) = (V ++ (S ++ (R ++ (w ++ T)))) ++ E := by simp only [List.append_assoc]
  rw [re] at v s ⊢
  have rl : dotRootWorld.real x (V ++ (S ++ (R ++ (w ++ T)))) := by
    exact ⟨L,V,S,b,rs,ctx,loc,sz,(List.prefix_append_right_inj V).mpr (List.prefix_append ..)⟩
  obtain ⟨p,r,h⟩ := e _ rl (by simp only [List.length_append]; omega) v s
  refine ⟨p,r,fun m => ?_⟩
  obtain ⟨F,c,eq,mv⟩ := h m
  exact ⟨S ++ (R ++ (w ++ (T ++ RawTransientClosure.copies n F (c+1)))),by rw [eq]; simp only [List.append_assoc],
    (rooted_usable _).rich ((rooted_usable _).close (((dot_root_rep_many q mv an pos (by omega) (c+1)).here lt (by omega) ka gw).here b lt root kk).2 sz rs)⟩


theorem dot_root_rep_block (q : DotFlexRep K x.loc x.root a T) (u : Block dotRootWorld x a n E) (ad : a+T.length = n) (pos : 0 < T.length) :
    DotFlexRep K x.loc x.root a (T ++ E) :=
  dot_root_rep_extend q ⟨u.1,fun _ _ r => ⟨(u.2 _ _ r).1,(u.2 _ _ r).2 _ (dot_root_unit_rules K)⟩⟩ ad pos
#print axioms dot_root_rep_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
