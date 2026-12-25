import LogicUnity.CrossRepo.DotRankRelativeMacroRep
/-! Flexible-root unit repetition, preserving genuine rank semantics. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)
variable {K:DotMacroClass} {L:List ℕ} {S E U V:Pat} {J:DotPairClass} {f g:ℕ→ℕ} {x y z:Loc} {i a k n:ℕ} {T W w:Pat} {r:Row×ℕ}
def DotFlexOnUnit (K:DotMacroClass) : Check locWorld := fun (x : Loc) a n E =>
  ∀ (i k : ℕ) (w T : Pat) (L : List ℕ) (S R : Pat), DotFlexRoot K (.up x.d) L i R → x.base < i → k = i+R.length → k+w.length = a → a+T.length = n → 0 < T.length → DotFlexRep K x i a T → DotFlexGood K x i k w →
    x.base = L.headD x.d.c → rooted L.length (.up x.d) L S → x.d.c+S.length = i → Ready (.up x.d) (S ++ (R ++ (w ++ (T ++ E))))

theorem dot_flex_rep_extend (q : DotFlexRep K x i a T) (u : Moves locWorld (DotFlexOnUnit K) x a n E) (ad : a+T.length = n) (pos : 0 < T.length) : DotFlexRep K x i a (T ++ E) := by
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
  have hi : z.base < (g ∘ f) a := by change _ < g (f a); omega
  have aln : (g ∘ f) a < (g ∘ f) n := by omega
  have r := u.map (show Map locWorld x z a n (g ∘ f) from ⟨tn,m.comp mz,hi,aln⟩)
  have cl := (r.get hi aln).1
  rw [tr_add (D := w ++ tr f T),tr_comp (D := E)]
  have ga' : (g ∘ f) a = g k+w.length := ga
  refine ⟨G1.1.append fun p hp => ⟨fun v hv => ?_,fun su => ?_⟩,fun S rs sz => ?_⟩
  · rcases entries r hi aln p hp v hv with h | h | h
    · exact .inl h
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
  refine ⟨w0.anchor.append _,r.avoid hi aln w0.safe (by change z.d.b ≤ _; omega) (loc_free z),?_,?_⟩
  · intro p hp su
    rcases List.mem_append.mp hp with h | h
    · exact w0.high _ h su
    · have := (cl p h).2 su; change z.d.c ≤ _; omega
  have rd := (r.get hi aln).2 (g (f i)) (g k) (tr g w) (tr (g ∘ f) T) L S R root ltz at' (by rw [tr_len]; omega) (by rw [tr_len]; omega) (by simpa using pos)
    (q.map (m.comp mz) tz) (gw.map mz tk) b rs sz
  rw [tr_add,tr_comp (D := T)]
  simpa only [List.append_assoc] using rd

theorem dot_flex_rep_many (q : DotFlexRep K x i a T) (u : Moves locWorld (DotFlexOnUnit K) x a n E) (ad : a+T.length = n) (pos : 0 < T.length) (lt : x.base < i) (ia : i < a) (m : ℕ) :
    DotFlexRep K x i a (T ++ RawTransientClosure.copies n E m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact dot_flex_rep_extend ih (u.slide (lt.trans ia) (by omega) _) (by rw [List.length_append,copies_len]; omega) (by simp; omega)

theorem dot_flex_unit_rules (K:DotMacroClass) : Rules locWorld (DotFlexOnUnit K) := by
  constructor
  · intro x a n i k w T L S R root lt kk ka an _ q gw b rs sz
    change Loc at x
    change k=i+R.length at kk
    have rootpos:=root.pos
    change k+w.length=a at ka
    change a+T.length=n at an
    change x.d.c+S.length=i at sz
    have le := x.le
    have o := x.ord
    apply ready_step
    intro V _ loc v _
    change V.length+1 = x.d.c at loc
    have re : V ++ (S ++ (R ++ (w ++ (T ++ [pt a n])))) = (V ++ (S ++ (R ++ w))) ++ (T ++ [pt a n]) := by simp only [List.append_assoc]
    rw [re] at v ⊢
    have br := read (D := T) (U := V ++ (S ++ (R ++ w))) (b := a) (i := n) (by omega)
      (by simp only [List.length_append]; omega) v
    exact ⟨_,br,fun m => ⟨S ++ (R ++ (w ++ RawTransientClosure.copies a T (2^(m+1)))),by simp only [List.append_assoc],
      (rooted_usable _).rich ((rooted_usable _).close ((q.copies lt (by omega) ka gw _).here b lt root kk).2 sz rs)⟩⟩
  intro x a n E e i k w T L S R root lt kk ka an pos q gw b rs sz
  change Loc at x
  change k=i+R.length at kk
  have rootpos:=root.pos
  change k+w.length=a at ka
  change a+T.length=n at an
  change x.d.c+S.length=i at sz
  have le := x.le
  have o := x.ord
  apply ready_step
  intro V ctx loc v s
  change V.length+1 = x.d.c at loc
  have re : V ++ (S ++ (R ++ (w ++ (T ++ E)))) = (V ++ (S ++ (R ++ (w ++ T)))) ++ E := by simp only [List.append_assoc]
  rw [re] at v s ⊢
  have rl : locWorld.real x (V ++ (S ++ (R ++ (w ++ T)))) := by
    cases L with
    | nil =>
      exact ⟨V,[],ctx,loc,by simpa using b.symm,fun h => absurd b.le (not_le.mpr h),by simp⟩
    | cons p L =>
      obtain ⟨_,A,pre,al,rich⟩ := rooted_source rs (List.mem_cons_self ..)
      rw [List.headD_cons] at b
      exact ⟨V,A,ctx,loc,by rw [b]; exact al,fun _ => rich,(List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))⟩
  obtain ⟨p,r,h⟩ := e _ rl (by simp only [List.length_append]; omega) v s
  refine ⟨p,r,fun m => ?_⟩
  obtain ⟨F,c,eq,mv⟩ := h m
  exact ⟨S ++ (R ++ (w ++ (T ++ RawTransientClosure.copies n F (c+1)))),by rw [eq]; simp only [List.append_assoc],
    (rooted_usable _).rich ((rooted_usable _).close (((dot_flex_rep_many q mv an pos lt (by omega) (c+1)).here lt (by omega) ka gw).here b lt root kk).2 sz rs)⟩


theorem dot_flex_rep_block (q : DotFlexRep K x i a T) (u : Block locWorld x a n E) (ad : a+T.length = n) (pos : 0 < T.length) :
    DotFlexRep K x i a (T ++ E) :=
  dot_flex_rep_extend q ⟨u.1,fun _ _ r => ⟨(u.2 _ _ r).1,(u.2 _ _ r).2 _ (dot_flex_unit_rules K)⟩⟩ ad pos
#print axioms dot_flex_rep_extend
#print axioms dot_flex_unit_rules
#print axioms dot_flex_rep_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
