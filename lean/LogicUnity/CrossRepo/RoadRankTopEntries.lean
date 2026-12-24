import LogicUnity.CrossRepo.RoadRankTopEntriesPlace
import LogicUnity.CrossRepo.RoadRankLinkFrameStart
/-!
# S(2,3,4,5)(2,3,4,5,6) has a rank

The frame of `RoadRankLinkFrame` with units that contain chunks: a row (h,b₀,b,a,n,n+1)/3 and rows (h,b₀,b,i,a,n,m,m+1)/4 after it.

* `rep_tip_block`: every block of `tipWorld` that aims at the start of a unit may be added to the unit.
* `tall_units`, `tall_frame`: hence all lists of units made of a pair and chunks may follow a root block at a nested site.
* `entry_ranked`, `top_ranked`: the entries of the limit tape `AboveStarts.top`, and this tape, have a rank.
* `above_ranked`: **S(2,3,4,5)(2,3,4,5,6) has a rank.** `five_starts`: so `nativeStartSup + ω ≤ narrowSup 5`.
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank
open LogicUnity.CrossRepo.RoadRank.LinkFrame (RowsFit)

variable {f g : ℕ → ℕ} {L : List ℕ} {S T E U V W w : Pat} {i j k m n a : ℕ}

/-! ## Blocks that keep the tip may be added to a unit -/

theorem Tip.Mor.fixed (x : Tip) (e : ∀ u, u < x.d.h ∨ u = x.d.h ∨ u = x.d.b ∨ u = x.d.c ∨ u = x.base ∨ u = x.tip → f u = u) : Tip.Mor x x f :=
  ⟨.fixed _ fun u h => e u (by tauto),e _ (by simp)⟩

/-- The test on blocks that aim at the start a of a unit T, over the root block at the tip. -/
def OnTip : Check tipWorld := fun (x : Tip) a n E =>
  ∀ (k : ℕ) (w T : Pat) (L : List ℕ) (S : Pat), k = x.tip+(L.length+1) → k+w.length = a → a+T.length = n → 0 < T.length → Rep x.toLoc x.tip a T →
    Good x.toLoc x.tip k w → x.base = L.headD x.d.c → rooted L.length (.up x.d) L S → x.d.c+S.length = x.tip →
      Ready (.up x.d) (S ++ (rootAt x.d L x.tip ++ (w ++ (T ++ E))))

theorem tip_entries {x : Tip} {A : Check tipWorld} (u : Moves tipWorld A x a n E) (hi : x.tip < a) (lt : a < n) :
    ∀ r ∈ E, ∀ v ∈ r.1, v ≤ x.base ∨ v = x.tip ∨ v = a ∨ n ≤ v := by
  intro r hr v hv
  by_contra! bad
  let f := fun u => if u = v then n else if u < n then u else u+1
  have fa : f a = a := by simp [f,bad.2.2.1.symm,lt]
  have fup : ∀ u, n ≤ u → f u = u+1 := by intro u h; simp only [f]; split_ifs <;> omega
  have o := x.order
  have mv : Map tipWorld x x a n f := by
    refine ⟨⟨by rw [fup _ le_rfl]; omega,fun u h => by rw [fup _ h,fup _ le_rfl]; omega⟩,Tip.Mor.fixed x fun u h => ?_,by rw [fa]; exact hi,by rw [fa,fup _ le_rfl]; omega⟩
    simp only [f]; split_ifs <;> omega
  have c := ((u.2 x f mv).1 (mapRow f r) (List.mem_map_of_mem hr)).1 (f v) (List.mem_map_of_mem hv)
  rw [fa,fup _ le_rfl,show f v = n by simp [f]] at c
  omega

theorem tip_free (x : Tip) : ∀ u, x.d.h < u → u < x.d.b → 2 < u ∧ ∀ f : ℕ → ℕ, (∀ v, v ≠ u → f v = v) → tipWorld.mor x x f := by
  intro u h b
  have o := x.order
  exact ⟨by omega,fun f e => Tip.Mor.fixed x fun v h => e v (by omega)⟩

theorem rep_tip_extend {x : Tip} (q : Rep x.toLoc x.tip a T) (u : Moves tipWorld OnTip x a n E) (ad : a+T.length = n) (pos : 0 < T.length) :
    Rep x.toLoc x.tip a (T ++ E) := by
  intro y f m t lty k w ik e gw
  have g1 := q y f m t lty k w ik e gw
  rw [tr_add,← List.append_assoc]
  apply good_intro
  intro z L g b ltz mz tk at'
  have G1 := g1 z L g b ltz mz tk at'
  have ga : g (f a) = g k+w.length := by rw [← e,tk.add]
  have tz : Tail a (g ∘ f) := t.comp (tk.after (by omega))
  have tn : Tail n (g ∘ f) := tz.after (by omega)
  have gn : (g ∘ f) n = (g ∘ f) a+T.length := by rw [← ad,tz.add]
  let z' : Tip := ⟨z,g (f x.tip),ltz⟩
  have hi : z'.tip < (g ∘ f) a := by change g (f x.tip) < g (f a); omega
  have aln : (g ∘ f) a < (g ∘ f) n := by omega
  have r := u.map (show Map tipWorld x z' a n (g ∘ f) from ⟨tn,⟨m.comp mz,rfl⟩,hi,aln⟩)
  have cl := (r.get hi aln).1
  rw [tr_add (D := w ++ tr f T),tr_comp (D := E)]
  have ga' : (g ∘ f) a = g k+w.length := ga
  refine ⟨G1.1.append fun p hp => ⟨fun v hv => ?_,fun su => ?_⟩,fun S rs sz => ?_⟩
  · rcases tip_entries r hi aln p hp v hv with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
  · have := (cl p hp).2 su; omega
  have o := z.ord
  have le := z.le
  have w0 := G1.2.apply (S := S) (by change z.d.c < _; omega) (by
      intro v hv
      have := (rooted_order rs).2.1
      cases L with
      | nil => simp at hv
      | cons p L =>
        rw [List.headD_cons] at b
        rcases List.mem_cons.mp hv with rfl | h
        · omega
        · have := (List.pairwise_cons.mp this).1 v h; omega) sz rs
  have re : S ++ (rootAt z.d L (g (f x.tip)) ++ (tr g (w ++ tr f T) ++ tr (g ∘ f) E)) = S ++ (rootAt z.d L (g (f x.tip)) ++ tr g (w ++ tr f T)) ++ tr (g ∘ f) E := by
    simp only [List.append_assoc]
  rw [re]
  have zb : z.d.b ≤ (g ∘ f) a := by change g (f x.tip) < _ at hi; omega
  refine ⟨w0.anchor.append _,r.avoid hi aln w0.safe zb (tip_free z'),?_,?_⟩
  · intro p hp su
    rcases List.mem_append.mp hp with h | h
    · exact w0.high _ h su
    · have := (cl p h).2 su; change g (f x.tip) < _ at hi; change z.d.c ≤ _; omega
  have rd := (r.get hi aln).2 (g k) (tr g w) (tr (g ∘ f) T) L S at' (by rw [tr_len]; omega) (by rw [tr_len]; omega) (by simpa using pos)
    (q.map (m.comp mz) tz) (gw.map mz tk) b rs sz
  rw [tr_add,tr_comp (D := T)]
  simpa only [List.append_assoc] using rd

theorem rep_tip_many {x : Tip} (q : Rep x.toLoc x.tip a T) (u : Moves tipWorld OnTip x a n E) (ad : a+T.length = n) (pos : 0 < T.length) (ia : x.tip < a) (m : ℕ) :
    Rep x.toLoc x.tip a (T ++ RawTransientClosure.copies n E m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ m ih =>
    rw [RawTransientClosure.copies,← List.append_assoc]
    exact rep_tip_extend ih (u.slide ia (by omega) _) (by rw [List.length_append,copies_len]; omega) (by simp; omega)

theorem tip_rules : Rules tipWorld OnTip := by
  constructor
  · intro x a n k w T L S kk ka an _ q gw b rs sz
    change Tip at x
    have o := x.order
    apply ready_step
    intro V _ loc v _
    change V.length+1 = x.d.c at loc
    have re : V ++ (S ++ (rootAt x.d L x.tip ++ (w ++ (T ++ [pt a n])))) = (V ++ (S ++ (rootAt x.d L x.tip ++ w))) ++ (T ++ [pt a n]) := by simp only [List.append_assoc]
    rw [re] at v ⊢
    have br := read (D := T) (U := V ++ (S ++ (rootAt x.d L x.tip ++ w))) (b := a) (i := n) (by omega)
      (by simp only [List.length_append,rootAt_len]; omega) v
    exact ⟨_,br,fun m => ⟨S ++ (rootAt x.d L x.tip ++ (w ++ RawTransientClosure.copies a T (2^(m+1)))),by simp only [List.append_assoc],
      (rooted_usable _).rich ((rooted_usable _).close ((q.copies x.lt (by omega) ka gw _).here b x.lt kk).2 sz rs)⟩⟩
  intro x a n E e k w T L S kk ka an pos q gw b rs sz
  change Tip at x
  have o := x.order
  apply ready_step
  intro V ctx loc v s
  change V.length+1 = x.d.c at loc
  have re : V ++ (S ++ (rootAt x.d L x.tip ++ (w ++ (T ++ E)))) = (V ++ (S ++ (rootAt x.d L x.tip ++ (w ++ T)))) ++ E := by simp only [List.append_assoc]
  rw [re] at v s ⊢
  have rl : tipWorld.real x (V ++ (S ++ (rootAt x.d L x.tip ++ (w ++ T)))) := by
    refine ⟨?_,⟨V,S,ctx,loc,sz,(rooted_usable _).rich rs,(List.prefix_append_right_inj _).mpr (List.prefix_append ..)⟩,fun c => ?_⟩
    · cases L with
      | nil => exact ⟨V,[],ctx,loc,by simpa using b.symm,fun h => absurd b.le (not_le.mpr h),by simp⟩
      | cons p L =>
        obtain ⟨_,A,pre,al,rich⟩ := rooted_source rs (List.mem_cons_self ..)
        rw [List.headD_cons] at b
        exact ⟨V,A,ctx,loc,by rw [b]; exact al,fun _ => rich,(List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))⟩
    · cases L with
      | nil => exact absurd b.le (not_le.mpr c)
      | cons p L =>
        rw [List.headD_cons] at b
        obtain ⟨cp,low,A,B,rfl,al,ra,_,r,B',rfl,len,q⟩ := rs
        change x.d.c+A.length = p at al
        refine ⟨r,?_,fromEnd r.1 3,?_,?_,?_⟩
        · rw [List.getElem?_append_right (by omega),List.append_assoc,List.getElem?_append_right (by omega),show x.base-1-V.length-A.length = 0 by omega]
          rfl
        · simp only [fromEnd]
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        · rw [q]; exact (base_of_rooted ra).1
        · rw [q,b]
          cases L with
          | nil => exact cp
          | cons u L => exact low u (by simp)
  obtain ⟨p,r,h⟩ := e _ rl (by simp only [List.length_append,rootAt_len]; omega) v s
  refine ⟨p,r,fun m => ?_⟩
  obtain ⟨F,c,eq,mv⟩ := h m
  exact ⟨S ++ (rootAt x.d L x.tip ++ (w ++ (T ++ RawTransientClosure.copies n F (c+1)))),by rw [eq]; simp only [List.append_assoc],
    (rooted_usable _).rich ((rooted_usable _).close (((rep_tip_many q mv an pos (by omega) (c+1)).here x.lt (by omega) ka gw).here b x.lt kk).2 sz rs)⟩

/-- **A block that aims at the start of a unit, and may use the history up to the tip, may be added to the unit.** -/
theorem rep_tip_block {x : Tip} (q : Rep x.toLoc x.tip a T) (u : Block tipWorld x a n E) (ad : a+T.length = n) (pos : 0 < T.length) :
    Rep x.toLoc x.tip a (T ++ E) :=
  rep_tip_extend q ⟨u.1,fun _ _ r => ⟨(u.2 _ _ r).1,(u.2 _ _ r).2 _ tip_rules⟩⟩ ad pos

/-! ## Lists of units made of chunks -/

/-- Chunks from address n on, all aiming at a. -/
def chunks (x : Tip) (a : ℕ) : ℕ → List ℕ → Pat
  | _, [] => []
  | n, q::qs => chunk x a n q ++ chunks x a (n+(q+1)) qs

/-- The pair at a and chunks after it. -/
def tall (x : Tip) (a : ℕ) (qs : List ℕ) : Pat := [Stages.pair x.base x.tip a] ++ chunks x a (a+1) qs

theorem rep_tall (x : Tip) (a : ℕ) (qs : List ℕ) : Rep x.toLoc x.tip a (tall x a qs) := by
  suffices h : ∀ (qs : List ℕ) (T : Pat) (n : ℕ), a+T.length = n → 0 < T.length → Rep x.toLoc x.tip a T → Rep x.toLoc x.tip a (T ++ chunks x a n qs) from
    h qs _ _ (by simp) (by simp) (rep_pair x.toLoc x.tip a)
  intro qs
  induction qs with
  | nil => intro T n _ _ q; simpa [chunks] using q
  | cons c qs ih =>
    intro T n e p q
    rw [chunks,← List.append_assoc]
    exact ih _ _ (by rw [List.length_append,chunk_len]; omega) (by simp; omega) (rep_tip_block q (chunk_block x a n c) e p)

def talls (x : Tip) : ℕ → List (List ℕ) → Pat
  | _, [] => []
  | a, u::us => tall x a u ++ talls x (a+(tall x a u).length) us

theorem tall_units (x : Tip) (ik : x.tip < k) (us : List (List ℕ)) : Good x.toLoc x.tip k (talls x k us) := by
  suffices h : ∀ (us : List (List ℕ)) (w : Pat) (a : ℕ), k+w.length = a → Good x.toLoc x.tip k w → Good x.toLoc x.tip k (w ++ talls x a us) by
    simpa using h us [] k rfl (good_nil x.toLoc x.tip k)
  intro us
  induction us with
  | nil => intro w a _ g; simpa [talls] using g
  | cons u us ih =>
    intro w a e g
    rw [talls,← List.append_assoc]
    exact ih _ _ (by rw [List.length_append]; omega) ((rep_tall x a u).here x.lt ik e g)

/-- **All lists of units made of a pair and chunks may follow a root block at a nested site.** -/
theorem tall_frame (d : Deck) (L : List ℕ) (i : ℕ) (le : d.c ≤ L.headD d.c) (lt : L.headD d.c < i) (us : List (List ℕ)) :
    Allows (rooted L.length) (.up d) L i (rootAt d L i ++ talls ⟨⟨d,L.headD d.c,le⟩,i,lt⟩ (i+(L.length+1)) us) :=
  ((tall_units (k := i+(L.length+1)) ⟨⟨d,L.headD d.c,le⟩,i,lt⟩ (by change i < _; omega) us).here rfl lt rfl).2

/-! ## The start -/

/-- q rows (0,1,2,3,4,5,j,j+1)/4, j = 6, …, q+5. -/
def startFaces : ℕ → Pat
  | 0 => []
  | q+1 => startFaces q ++ [([0,1,2,3,4,5,5+(q+1),5+(q+1)+1],4)]

/-- S without its first row, then (2,3,4,5)(0,1,2,4,5,6)/3 and q rows (0,1,2,3,4,5,j,j+1)/4. -/
def entryTail (q : ℕ) : Pat := [([0,1,2,3],1),([0,1,2,3,4],2)] ++ ([Stages.pair 2 3 4, pt 4 5] ++ startFaces q)

theorem startFaces_map (d : Deck) (q : ℕ) :
    tr (toSite d) (startFaces q) = faces ⟨⟨d,d.c,le_rfl⟩,d.c+1,Nat.lt_succ_self _⟩ (d.c+2) (d.c+3) q := by
  have e0 : toSite d 0 = d.h := rfl
  have e1 : toSite d 1 = d.b := rfl
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [startFaces,tr_add,ih,faces]
    congr 1
    simp only [tr,List.map_cons,List.map_nil,face,mapRow,e0,e1,site_up d 2 le_rfl,site_up d 3 (by omega),site_up d 4 (by omega),site_up d 5 (by omega),
      site_up d (5+(q+1)) (by omega),site_up d (5+(q+1)+1) (by omega)]
    rw [show d.c+(5+(q+1)-2) = d.c+3+(q+1) by omega,show d.c+(5+(q+1)+1-2) = d.c+3+(q+1)+1 by omega]
    rfl

theorem entry_sound (q : ℕ) (d : Deck) : AnchorSound (.up d) (tr (toSite d) (entryTail q)) := by
  have fr := tall_frame d [] (d.c+1) le_rfl (Nat.lt_succ_self _) [[q]]
  have s : rooted 0 (.up d) [] [Stages.pair d.h d.b d.c] := ⟨rfl,(seed (.up d)).anchor⟩
  have r := ((rooted_usable 0).rich ((rooted_usable 0).close fr rfl s)).get
  have e : tr (toSite d) (entryTail q) = [Stages.pair d.h d.b d.c] ++ (rootAt d [] (d.c+1) ++ talls ⟨⟨d,d.c,le_rfl⟩,d.c+1,Nat.lt_succ_self _⟩ (d.c+1+(0+1)) [[q]]) := by
    rw [entryTail,tr_add,tr_add,startFaces_map d q]
    have e0 : toSite d 0 = d.h := rfl
    have e1 : toSite d 1 = d.b := rfl
    simp only [tr,List.map_cons,List.map_nil,mapRow,pt,Stages.pair,e0,e1,site_up d 2 le_rfl,site_up d 3 (by omega),site_up d 4 (by omega),site_up d 5 (by omega),site_up d 6 (by omega)]
    simp [talls,tall,chunks,chunk,node,proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,Site.h,Site.b,Site.c,List.range'_succ]
  rw [e]
  exact r

theorem startFaces_len (q : ℕ) : ∀ r ∈ startFaces q, r.1.length ≠ 3 := by
  induction q with
  | zero => intro r h; simp [startFaces] at h
  | succ q ih =>
    intro r h
    rcases List.mem_append.mp h with h | h
    · exact ih r h
    · obtain rfl := List.mem_singleton.mp h; simp

theorem entry_ranked (q : ℕ) (v : Valid (firstRow ++ entryTail q)) (s : Stable (firstRow ++ entryTail q)) : Ranked (firstRow ++ entryTail q) := by
  refine start_of_nested (fun d _ => entry_sound q d) (fun r h => ?_) v s
  rcases List.mem_append.mp h with h | h
  · fin_cases h <;> decide
  rcases List.mem_append.mp h with h | h
  · fin_cases h <;> decide
  · exact startFaces_len q r h

private theorem face_copies (r : ℕ) : startFaces r = RawTransientClosure.copies 6 [([0,1,2,3,4,5,6,7],4)] r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [startFaces,ih,RawTransientClosure.copies]
    congr 1
    simp [mapRow,sh]
    omega

/-- Call m of the limit tape has 2^(m+1) rows (0,1,2,3,4,5,j,j+1)/4. -/
theorem top_calls : Branch AboveStarts.top (fun m => firstRow ++ entryTail (2^(m+1))) := by
  have br := read (D := [([0,1,2,3,4,5,6,7],4)]) (U := AboveStarts.floor) (b := 6) (i := 7) (by decide) (by decide)
    (show Valid (AboveStarts.floor ++ ([([0,1,2,3,4,5,6,7],4)] ++ [pt 6 7])) from valid_iff_syntax.mpr (by decide))
  have e (r : ℕ) : firstRow ++ entryTail r = AboveStarts.floor ++ RawTransientClosure.copies 6 [([0,1,2,3,4,5,6,7],4)] r := by
    rw [entryTail,face_copies]; rfl
  simp only [e]
  exact br

/-- **The limit tape has a rank.** -/
theorem top_ranked : Ranked AboveStarts.top := by
  have v : Valid AboveStarts.top := valid_iff_syntax.mpr (by decide)
  have s : Stable AboveStarts.top := stable_of_local (by decide)
  refine top_calls.iff_rank.mpr fun m => ?_
  obtain ⟨a,b⟩ := top_calls.post v s m
  exact entry_ranked _ a b

/-- **S(2,3,4,5)(2,3,4,5,6) has a rank.** -/
theorem above_ranked : Ranked AboveStarts.above := by
  obtain ⟨α,r⟩ := top_ranked
  exact ⟨α,AboveStarts.above_iff.mpr r⟩

/-- The supremum of the ranks at width 5 is larger than that of the starters by at least ω. -/
theorem five_starts : GeminiRankWidthFiveCompression.nativeStartSup + Ordinal.omega0 ≤ RoadRankC.narrowSup 5 := by
  obtain ⟨_,r⟩ := above_ranked
  exact (AboveStarts.five_above r).2

#print axioms tall_frame
#print axioms top_ranked
#print axioms above_ranked
#print axioms five_starts
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
