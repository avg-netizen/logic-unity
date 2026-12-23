import LogicUnity.CrossRepo.RoadCrossRootWqoYcmp
/-!
# CROSS-ROOT: a reader for wide blocks that follows the rows, blocks

* `blB_snd`, **`blB_cmp`**: the readings of a block from right and complete readings of shorter rows are right and complete.
* **`rdF_iff`**: the reader gives the exponent of every block that has one, and nothing else. **`rdF_eq`**: it is `rdX`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel lay_parts)
namespace Wide
variable {a b : At} {Ks : List SK} {i j n m : ℕ} {S R U V X : Pat} {rb : Rb} {w : Ww} {k k' : SK} {t e c : Tm}

/-! ## The steps of a word -/

theorem stl_at : ∀ (w : Ww), w.wf = true → ∀ (j : ℕ), ∀ s ∈ w.stl, ∃ P Q, w.den j = P ++ (s.step (j+P.length) ++ Q)
  | .st s, _, j, t, m => by rw [List.mem_singleton.mp m]; exact ⟨[],[],by simp [Ww.den]⟩
  | .cat u v, h, j, t, m => by
    rw [Ww.wf,Bool.and_eq_true] at h
    rw [Ww.den,two]
    rcases List.mem_append.mp m with m|m
    · obtain ⟨P,Q,e⟩ := stl_at u h.1 j t m
      exact ⟨P,Q ++ v.den (j+(u.den j).length),by rw [e]; simp only [List.append_assoc]⟩
    · obtain ⟨P,Q,e⟩ := stl_at v h.2 (j+(u.den j).length) t m
      exact ⟨u.den j ++ P,Q,by rw [e,List.length_append,← Nat.add_assoc]; simp only [List.append_assoc]⟩
  | .cp u, h, j, t, m => by
    rw [Ww.wf] at h
    obtain ⟨P,Q,e⟩ := stl_at u h j t m
    exact ⟨P,Q ++ [nodeRow j (j+(u.den j).length)],by rw [Ww.den,capStep]; simp only [e,List.append_assoc]⟩
  | .ov u Y, h, j, t, m => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨P,Q,e⟩ := stl_at u h.1 j t m
    exact ⟨P,Q ++ relabel (j-3) (j-4+(u.den j).length) Y.rows,by rw [Ww.den,Product.placed]; simp only [e,List.append_assoc]⟩
  | .mk u p v, h, j, t, m => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨P,Q,e⟩ := stl_at u h.1 j t m
    obtain ⟨R,r,_⟩ := mkw_den u p v j
    exact ⟨P,Q ++ R,by rw [r,e]; simp only [List.append_assoc]⟩

theorem keys_mem (hj : 4 < j) (hc : ∀ X, X.length < S.length → CmpB X (rb X)) (h : w.wf = true) (d : w.den j = S) :
    ∀ s ∈ w.stl, ∀ k, s.key = some k → k ∈ keysF rb j S := fun s m k e => by
  obtain ⟨P,Q,q⟩ := stl_at w h j s m
  rw [d] at q
  have l : S.length = P.length + ((s.step (j+P.length)).length + Q.length) := by rw [q]; simp only [List.length_append]
  obtain ⟨L,m',_⟩ := stK_cmp (rb:=rb) (show 4 < j+P.length by omega) (fun X h => hc X (by omega)) e
  refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨P.length,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨(s.step (j+P.length)).length,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨(k,L),?_,rfl⟩⟩⟩)
  rw [show (S.drop P.length).take (s.step (j+P.length)).length = s.step (j+P.length) by rw [q,List.drop_left,List.take_left]]
  exact m'

/-! ## Rows -/

theorem rowF_snd {h : List It → Bool} (m : t ∈ rowF rb S j b h) : ∃ u ∈ wdT rb b (keysF rb j S) j S, h u.2 = true ∧
    ∀ w, WIs b (keysF rb j S) j S u.1 w → ∃ k, w.top = some k ∧ w.fin k = true ∧ (w.inc b k).bind (finT k b) = some t := by
  obtain ⟨u,mu,m⟩ := List.mem_filterMap.mp m
  obtain ⟨k,hk,m⟩ := Option.bind_eq_some_iff.mp m
  split at m
  swap
  · cases m
  next q =>
  refine ⟨u,mu,q.2,fun w hw => ?_⟩
  have e := hw.ke
  have t1 : w.top = some k := by rw [← hk,← e]; rfl
  have t2 : w.lst = some k := by rw [← q.1,← e]; rfl
  refine ⟨k,t1,by rw [w.fin_lst]; exact decide_eq_true t2,?_⟩
  rw [← e] at m
  unfold Ww.ke at m
  dsimp only at m
  rw [lkp_map (hw.mem k t1)] at m
  exact m
theorem rowF_cmp {h : List It → Bool} (hj : 4 < j) (hr : ∀ X, SndB X (rb X)) (hc : ∀ X, X.length < S.length → CmpB X (rb X)) (wf : w.wf = true) (d : w.den j = S)
    (t1 : w.top = some k) (t2 : w.fin k = true) (i : (w.inc b k).bind (finT k b) = some t) (hh : ∀ L, Full j w L → h L = true) : t ∈ rowF rb S j b h := by
  have ks := keys_mem hj hc wf d
  obtain ⟨L,m,f⟩ := (wdT_spec (a:=b) (Ks:=keysF rb j S) hr hc hj).2 w wf d ks
  refine List.mem_filterMap.mpr ⟨_,m,?_⟩
  rw [w.fin_lst] at t2
  unfold Ww.ke
  dsimp only
  rw [t1,Option.bind_some,if_pos ⟨of_decide_eq_true t2,hh L f⟩,lkp_map (Ww.top_ks ks k t1)]
  exact i
theorem hits_cmp (hj : 4 < j) (hr : ∀ X, SndB X (rb X)) (hc : ∀ X, X.length < S.length → CmpB X (rb X)) (wf : w.wf = true) (d : w.den j = S)
    (ne : X ≠ []) (y : AtB X) (h : w.hit X = true) : X ∈ hitsF rb S j b := by
  obtain ⟨L,m,f⟩ := (wdT_spec (a:=b) (Ks:=keysF rb j S) hr hc hj).2 w wf d (keys_mem hj hc wf d)
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨_,f.hit X ne y h,List.mem_singleton_self _⟩⟩)

/-! ## Answers are right -/

theorem mem_nte {L : List Pat} (h : X ∈ nte t U L) : X = U ∨ X ∈ L := by
  unfold nte at h; split at h
  · exact List.mem_cons.mp h
  · exact .inr h
theorem nte_mem {L : List Pat} (h : X ∈ L) : X ∈ nte t U L := by
  unfold nte; split
  · exact List.mem_cons_of_mem _ h
  · exact h
theorem nte_self {L : List Pat} {B : Bl} (h : B.ex = some t) (y : AtB B.rows) : B.rows ∈ nte t B.rows L := by
  obtain ⟨A,e,y⟩ := y
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp y
  have := ex_unique (atm_some hu) h e
  rw [nte,if_pos (by rw [← this]; rfl)]; exact List.mem_cons_self

theorem slot_four (U : Pat) : slot U = 4+U.length := slot_eq U

theorem ansM_snd (hr : ∀ X, SndB X (rb X)) : SndB U (ansM rb U V X) := fun z m => by
  unfold ansM at m
  split at m
  swap
  · cases m
  next e =>
  obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨A,rA,xA⟩,fA⟩ := hr _ x mx
  obtain ⟨⟨B,rB,xB⟩,fB⟩ := hr _ y my
  have g : ∀ {A B : Bl}, A.rows = V → A.ex = some x.1 → B.rows = X → B.ex = some y.1 → (Bl.mul A B).rows = U ∧ (Bl.mul A B).ex = some (add x.1 y.1) :=
    fun a b c d => ⟨by rw [Bl.rows,a,c,← e],by rw [Bl.ex,b,d]; rfl⟩
  refine ⟨⟨_,g rA xA rB xB⟩,fun Z m => ?_⟩
  rcases mem_nte m with rfl|m
  · obtain ⟨q,q'⟩ := g rA xA rB xB; exact ⟨_,q,q',Bl.has_self _ q⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨A',a,b,c⟩ := fA Z m
    obtain ⟨q,q'⟩ := g a b rB xB; exact ⟨_,q,q',by rw [Bl.has,c]; simp⟩
  · obtain ⟨B',a,b,c⟩ := fB Z m
    obtain ⟨q,q'⟩ := g rA xA a b; exact ⟨_,q,q',by rw [Bl.has,c]; simp⟩
theorem ansP_snd (hr : ∀ X, SndB X (rb X)) : SndB U (ansP rb U V X) := fun z m => by
  unfold ansP at m
  split at m
  swap
  · cases m
  next e =>
  obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
  obtain ⟨p,mp,m⟩ := List.mem_flatMap.mp m
  have hp := Option.mem_toList.mp mp
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨A,rA,xA⟩,fA⟩ := hr _ x mx
  obtain ⟨⟨B,rB,xB⟩,fB⟩ := hr _ y my
  have g : ∀ {A B : Bl}, A.rows = V → A.ex = some x.1 → B.rows = X → B.ex = some y.1 → (Bl.pow A B).rows = U ∧ (Bl.pow A B).ex = some (mulPow p y.1) :=
    fun a b c d => ⟨by rw [Bl.rows,a,c,← e],by rw [Bl.ex,b,d,hp]; rfl⟩
  refine ⟨⟨_,g rA xA rB xB⟩,fun Z m => ?_⟩
  rcases mem_nte m with rfl|m
  · obtain ⟨q,q'⟩ := g rA xA rB xB; exact ⟨_,q,q',Bl.has_self _ q⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨A',a,b,c⟩ := fA Z m
    obtain ⟨q,q'⟩ := g a b rB xB; exact ⟨_,q,q',by rw [Bl.has,c]; simp⟩
  · obtain ⟨B',a,b,c⟩ := fB Z m
    obtain ⟨q,q'⟩ := g rA xA a b; exact ⟨_,q,q',by rw [Bl.has,c]; simp⟩
theorem ansF_snd (hr : ∀ X, SndB X (rb X)) : SndB U (ansF rb U) := fun z m => by
  unfold ansF at m
  split at m
  swap
  · cases m
  next e =>
  obtain ⟨x,mx,m⟩ := List.mem_filterMap.mp m
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨⟨A,rA,xA⟩,fA⟩ := hr _ x mx
  have g : ∀ {A : Bl}, A.rows = U.dropLast → A.ex = some x.1 → (Bl.slf A).rows = U ∧ (Bl.slf A).ex = some (mulPow p p) :=
    fun a b => ⟨by rw [Bl.rows,a,← e.2],by rw [Bl.ex,b,hp]; rfl⟩
  refine ⟨⟨_,g rA xA⟩,fun Z m => ?_⟩
  rcases mem_nte m with rfl|m
  · obtain ⟨q,q'⟩ := g rA xA; exact ⟨_,q,q',Bl.has_self _ q⟩
  · obtain ⟨A',a,b,c⟩ := fA Z m
    obtain ⟨q,q'⟩ := g a b; exact ⟨_,q,q',by rw [Bl.has,c]; simp⟩
theorem one_snd (h : ∃ B : Bl, B.rows = U ∧ B.ex = some t) : SndB U [(t,[U])] := fun z m => by
  rw [List.mem_singleton.mp m]
  exact ⟨h,fun X m => by obtain ⟨B,q,q'⟩ := h; rw [List.mem_singleton.mp m]; exact ⟨B,q,q',B.has_self q⟩⟩
theorem ansU_snd (hr : ∀ X, SndB X (rb X)) : SndB U (ansU rb U V) := fun z m => by
  unfold ansU at m
  split at m
  swap
  · cases m
  next e =>
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨A,rA,xA⟩ := mem_atms (hr _) mu
  exact one_snd ⟨.stub A,by rw [Bl.rows,rA,← e],by rw [Bl.ex,xA]; rfl⟩ _ (List.mem_singleton_self _)
theorem ansB_snd (hr : ∀ X, SndB X (rb X)) (e : U = V ++ R) : SndB U (ansB rb U V R (4+V.length)) := fun z m => by
  unfold ansB at m
  split at m
  swap
  · cases m
  obtain ⟨u,mu,m⟩ := List.mem_flatMap.mp m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  refine one_snd ?_ _ (List.mem_singleton_self _)
  obtain ⟨A,rA,xA⟩ := mem_atms (hr _) mu
  have hV : V ≠ [] := by rw [← rA]; exact List.length_pos_iff.mp (len_pos (atm_some xA) (by simp))
  have hj : 4 < 4+V.length := by have := List.length_pos_iff.mpr hV; omega
  have sw : ∀ (b : At), SndW b (keysF rb (4+V.length) R) (4+V.length) R (wdT rb b (keysF rb (4+V.length) R) (4+V.length) R) := fun b => by
    unfold wdT wlk
    split
    next e q =>
      have m := List.mem_of_find?_eq_some q
      have k : e.1 = (4+V.length,R) := by simpa using List.find?_some q
      have := (wtab_ok (n:=0) hr (fun X l => absurd l (Nat.not_lt_zero _)) _ e m (by rw [k]; exact hj)).1
      rw [k] at this; exact this
    · exact wdF_snd hr _ hj
  rcases List.mem_append.mp mt with mt|mt
  · obtain ⟨v,mv,-,g⟩ := rowF_snd mt
    obtain ⟨w,hw⟩ := (sw u v mv).1
    obtain ⟨k,t1,t2,i⟩ := g w hw
    exact ⟨.row A w,by rw [Bl.rows,rA,slot_four,hw.den,e],by rw [Bl.ex,xA,Option.bind_some,t1,Option.bind_some,hw.wf,t2]; exact i⟩
  · obtain ⟨X,mX,mt⟩ := List.mem_flatMap.mp mt
    obtain ⟨x,mx,mt⟩ := List.mem_flatMap.mp mt
    split at mt
    swap
    · cases mt
    next le =>
    obtain ⟨Y,rY,xY⟩ := mem_atms (hr _) mx
    obtain ⟨v,mv,hh,g⟩ := rowF_snd mt
    obtain ⟨w,hw,o⟩ := (sw x v mv).2 _ (of_decide_eq_true hh)
    have o : w.hit X = true := o
    obtain ⟨k,t1,t2,i⟩ := g w hw
    exact ⟨.big A Y w,by rw [Bl.rows,rA,slot_four,hw.den,e],by
      rw [Bl.ex,xA,Option.bind_some,xY,Option.bind_some,t1,Option.bind_some,hw.wf,t2,rY,o,le]; exact i⟩

theorem SndB.app {A B : Ab} (h : SndB U A) (h' : SndB U B) : SndB U (A ++ B) := fun u m => (List.mem_append.mp m).elim (h u) (h' u)
theorem blB_snd (hr : ∀ X, SndB X (rb X)) : SndB U (blB rb U) := fun u m => by
  suffices q : SndB U _ from by
    obtain ⟨⟨N,m1⟩,f⟩ := grp_out m
    refine ⟨(q _ m1).1,fun t m => ?_⟩
    obtain ⟨N,m1,m2⟩ := f t m
    exact (q _ m1).2 t m2
  refine SndB.app (fun z m => ?_) ((ansF_snd hr).app fun z m => ?_)
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    have ht := Option.mem_toList.mp mt
    rw [expQF_eq] at ht
    have g : (Bl.leaf U).ex = some (ofT t) := by rw [Bl.ex,ht]; rfl
    refine ⟨⟨_,rfl,g⟩,fun X m => ?_⟩
    rcases mem_nte m with rfl|m
    · exact ⟨_,rfl,g,Bl.has_self _ rfl⟩
    · cases m
  · obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp m
    have hi := List.mem_range.mp hi
    split at m
    · cases m
    have l : (U.take i).length = i := by rw [List.length_take]; omega
    have q := ansB_snd hr (List.take_append_drop i U).symm
    rw [l] at q
    exact (ansM_snd hr).app ((ansP_snd hr).app ((ansU_snd hr).app q)) z m

/-! ## No reading is lost -/

theorem fin_in {l : Ab} {L : List Pat} {B : Bl} (m : (t,L) ∈ l) (f : ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ L) :
    ∃ L, (t,L) ∈ grp l ∧ ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ L := by
  obtain ⟨M,m,s⟩ := grp_in m; exact ⟨M,m,fun X n y h => s (f X n y h)⟩
theorem pick_in {z : Tm × List Pat} (e1 : U.take V.length = V) (e2 : U.drop V.length = R) (ne : V ≠ []) (lt : V.length < U.length)
    (m : z ∈ ansM rb U V (unlift V.length R) ++ (ansP rb U V (unlayer 1 V.length R) ++ (ansU rb U V ++ ansB rb U V R (4+V.length)))) :
    z ∈ ((expQF U).toList.map fun t => (ofT t,nte (ofT t) U [])) ++ (ansF rb U ++
        (List.range U.length).flatMap fun i => if i = 0 then [] else
          ansM rb U (U.take i) (unlift i (U.drop i)) ++ (ansP rb U (U.take i) (unlayer 1 i (U.drop i)) ++
            (ansU rb U (U.take i) ++ ansB rb U (U.take i) (U.drop i) (4+i)))) := by
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨V.length,List.mem_range.mpr lt,?_⟩))
  rw [if_neg (by have := List.length_pos_iff.mpr ne; omega),e1,e2]; exact m
theorem has_one {B : Bl} (h : ∀ X, B.has X = decide (B.rows = X)) : ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ [B.rows] :=
  fun X _ _ g => by rw [h] at g; exact List.mem_singleton.mpr (of_decide_eq_true g).symm
theorem ne_len (h : U ≠ []) : 0 < U.length := List.length_pos_iff.mpr h

/-- What a row needs of its base and its word. -/
theorem row_in {A B : Bl} {t : Tm} (e : B.rows = A.rows ++ w.den (slot A.rows)) (hA : atm A.ex = some a)
    (wf : w.wf = true) (hc : ∀ X, X.length < B.rows.length → CmpB X (rb X)) (h : ∀ X, B.has X = decide (B.rows = X))
    (m : t ∈ (rowF rb (w.den (4+A.rows.length)) (4+A.rows.length) a fun _ => true) ++
      (hitsF rb (w.den (4+A.rows.length)) (4+A.rows.length) a).flatMap fun X => (atms rb X).flatMap fun x =>
        if (cmpA a x != .gt) = true then rowF rb (w.den (4+A.rows.length)) (4+A.rows.length) x fun L => decide (It.hit X ∈ L) else []) :
    ∃ L, (t,L) ∈ blB rb B.rows ∧ ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ L := by
  have pA := len_pos (atm_some hA) (by simp)
  have pw := w.pos (4+A.rows.length)
  rw [slot_four] at e
  have l : B.rows.length = A.rows.length + (w.den (4+A.rows.length)).length := by rw [e,List.length_append]
  refine fin_in (pick_in (V:=A.rows) (R:=w.den (4+A.rows.length)) (by rw [e,List.take_left]) (by rw [e,List.drop_left]) (List.length_pos_iff.mp pA)
    (by omega) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_)))) (has_one h)
  unfold ansB
  rw [if_pos (by rw [wide_pw wf (by omega)]; rfl)]
  exact List.mem_flatMap.mpr ⟨a,atms_mem (hc _ (by omega)) hA,List.mem_map.mpr ⟨t,m,rfl⟩⟩

/-- **From complete readings of shorter rows, no block is lost.** -/
theorem blB_cmp (hr : ∀ X, SndB X (rb X)) : ∀ (B : Bl) (t : Tm), B.ex = some t → (∀ X, X.length < B.rows.length → CmpB X (rb X)) →
    ∃ L, (t,L) ∈ blB rb B.rows ∧ ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ L
  | .leaf U, t, h, hc => by
    have g := h
    rw [Bl.ex] at g
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp g
    refine fin_in (L:=nte (ofT s) (Bl.leaf U).rows []) (List.mem_append_left _ (List.mem_map.mpr ⟨s,Option.mem_toList.mpr (by rw [expQF_eq]; exact hs),rfl⟩)) fun X _ y q => ?_
    simp only [Bl.has] at q
    obtain rfl := of_decide_eq_true q
    exact nte_self h y
  | .mul A B, t, h, hc => by
    have g := h
    rw [Bl.ex] at g
    obtain ⟨a,ha,g⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp g
    by_cases ea : A.rows = []
    · have rr : (Bl.mul A B).rows = B.rows := by rw [Bl.rows,ea,nil_mul]
      rw [rr] at hc ⊢
      obtain ⟨L,m,f⟩ := blB_cmp hr B b hb hc
      refine ⟨L,by rw [empty_ex ha ea]; exact m,fun X n y q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true,rr] at q
      rcases q with q|q|q
      · exact f X n y (B.has_self (of_decide_eq_true q))
      · exact (no_has ea n q).elim
      · exact f X n y q
    by_cases eb : B.rows = []
    · have rr : (Bl.mul A B).rows = A.rows := by rw [Bl.rows,eb,mul_nil]
      rw [rr] at hc ⊢
      obtain ⟨L,m,f⟩ := blB_cmp hr A a ha hc
      refine ⟨L,by rw [empty_ex hb eb,add_z (Bl.reads A ha).1]; exact m,fun X n y q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true,rr] at q
      rcases q with q|q|q
      · exact f X n y (A.has_self (of_decide_eq_true q))
      · exact f X n y q
      · exact (no_has eb n q).elim
    have pa := ne_len ea
    have pb := ne_len eb
    have l : (Bl.mul A B).rows.length = A.rows.length + B.rows.length := by rw [Bl.rows,mul_len]
    obtain ⟨L,m,f⟩ := hc A.rows (by omega) A a rfl ha
    obtain ⟨M,m',f'⟩ := hc B.rows (by omega) B b rfl hb
    have e1 : (Bl.mul A B).rows.take A.rows.length = A.rows := by rw [Bl.rows,prod_take]
    refine fin_in (L:=nte (add a b) (Bl.mul A B).rows (L++M)) (pick_in (V:=A.rows) e1 rfl ea (by omega) (List.mem_append_left _ ?_)) fun X n y q => ?_
    · have e2 : unlift A.rows.length ((Bl.mul A B).rows.drop A.rows.length) = B.rows := by rw [Bl.rows,prod_drop]
      rw [e2,ansM,if_pos (by rw [Bl.rows])]
      exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,m',rfl⟩⟩
    · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · obtain rfl := of_decide_eq_true q; exact nte_self h y
      · exact nte_mem (List.mem_append_left _ (f X n y q))
      · exact nte_mem (List.mem_append_right _ (f' X n y q))
  | .pow A B, t, h, hc => by
    have g := h
    rw [Bl.ex] at g
    obtain ⟨a,ha0,g⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨ha,pa⟩ := nzT_some ha0
    have ea : A.rows ≠ [] := fun q => by rw [empty_ex ha q,vz] at pa; exact absurd pa (lt_irrefl _)
    by_cases eb : B.rows = []
    · have rr : (Bl.pow A B).rows = A.rows := by rw [Bl.rows,eb,pow_nil]
      rw [rr] at hc ⊢
      obtain ⟨L,m,f⟩ := blB_cmp hr A a ha hc
      refine ⟨L,by rw [empty_ex hb eb,mulPow_z]; exact m,fun X n y q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true,rr] at q
      rcases q with q|q|q
      · exact f X n y (A.has_self (of_decide_eq_true q))
      · exact f X n y q
      · exact (no_has eb n q).elim
    have qa := ne_len ea
    have pb := ne_len eb
    have l : (Bl.pow A B).rows.length = A.rows.length + B.rows.length := by rw [Bl.rows,pow_len]
    obtain ⟨L,m,f⟩ := hc A.rows (by omega) A a rfl ha
    obtain ⟨M,m',f'⟩ := hc B.rows (by omega) B b rfl hb
    obtain ⟨p1,p2⟩ := lay_parts 1 A.rows B.rows
    refine fin_in (L:=nte (mulPow a b) (Bl.pow A B).rows (L++M)) (pick_in (V:=A.rows) (by rw [Bl.rows]; exact p1) rfl ea (by omega)
      (List.mem_append_right _ (List.mem_append_left _ ?_))) fun X n y q => ?_
    · have e2 : unlayer 1 A.rows.length ((Bl.pow A B).rows.drop A.rows.length) = B.rows := by rw [Bl.rows]; exact p2
      rw [e2,ansP,if_pos (by rw [Bl.rows])]
      exact List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨a,Option.mem_toList.mpr (by rw [ha] at ha0; exact ha0),List.mem_map.mpr ⟨_,m',rfl⟩⟩⟩
    · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · obtain rfl := of_decide_eq_true q; exact nte_self h y
      · exact nte_mem (List.mem_append_left _ (f X n y q))
      · exact nte_mem (List.mem_append_right _ (f' X n y q))
  | .slf A, t, h, hc => by
    have g := h
    rw [Bl.ex] at g
    obtain ⟨a,ha0,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨ha,pa⟩ := nzT_some ha0
    have l : (Bl.slf A).rows.length = A.rows.length + 1 := by rw [Bl.rows,slf_len]
    obtain ⟨L,m,f⟩ := hc A.rows (by omega) A a rfl ha
    have e : (Bl.slf A).rows.dropLast = A.rows := by rw [Bl.rows,Calc.ready,List.dropLast_concat]
    refine fin_in (L:=nte (mulPow a a) (Bl.slf A).rows L) (List.mem_append_right _ (List.mem_append_left _ ?_)) fun X n y q => ?_
    · rw [ansF,e,if_pos ⟨List.length_pos_iff.mp (by omega),by rw [Bl.rows]⟩]
      exact List.mem_filterMap.mpr ⟨_,m,Option.map_eq_some_iff.mpr ⟨a,by rw [ha] at ha0; exact ha0,rfl⟩⟩
    · rw [Bl.has,Bool.or_eq_true] at q
      rcases q with q|q
      · obtain rfl := of_decide_eq_true q; exact nte_self h y
      · exact nte_mem (f X n y q)
  | .stub A, t, h, hc => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    have pA := len_pos (atm_some ha) (by simp)
    have l : A.rows.length < (Bl.stub A).rows.length := by rw [Bl.rows]; exact stub_len _
    have e : ∃ R, (Bl.stub A).rows = A.rows ++ R := by rw [Bl.rows,innRows,closeAt]; exact ⟨_,by simp only [List.append_assoc]; rfl⟩
    obtain ⟨R,e⟩ := e
    refine fin_in (pick_in (V:=A.rows) (R:=R) (by rw [e,List.take_left]) (by rw [e,List.drop_left]) (List.length_pos_iff.mp pA) l
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_)))) (has_one fun X => by rw [Bl.has]; all_goals simp)
    rw [ansU,if_pos (by rw [Bl.rows])]
    exact List.mem_map.mpr ⟨a,atms_mem (hc _ l) ha,rfl⟩
  | .row A w, t, h, hc => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next q =>
    obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
    have pA := len_pos (atm_some ha) (by simp)
    have l : (Bl.row A w).rows.length = A.rows.length + (w.den (4+A.rows.length)).length := by rw [Bl.rows,List.length_append,slot_four]
    refine row_in (by rw [Bl.rows]) ha q1 hc (fun X => by rw [Bl.has]; all_goals simp) (List.mem_append_left _ ?_)
    exact rowF_cmp (by omega) hr (fun X q => hc X (by omega)) q1 rfl hk q2 h fun _ _ => rfl
  | .big A Y w, t, h, hc => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next q =>
    obtain ⟨q,q4⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨q,q3⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
    have pA := len_pos (atm_some ha) (by simp)
    have pY : Y.rows ≠ [] := List.length_pos_iff.mp (len_pos (atm_some hx) (by simp))
    have l : (Bl.big A Y w).rows.length = A.rows.length + (w.den (4+A.rows.length)).length := by rw [Bl.rows,List.length_append,slot_four]
    have lY := (w.has_bel (Ww.hit_has q3) (4+A.rows.length)).1
    have y : AtB Y.rows := ⟨Y,rfl,by rw [hx]; rfl⟩
    have hc' : ∀ X, X.length < (w.den (4+A.rows.length)).length → CmpB X (rb X) := fun X q => hc X (by omega)
    refine row_in (by rw [Bl.rows]) ha q1 hc (fun X => by rw [Bl.has]; all_goals simp) (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨Y.rows,hits_cmp (by omega) hr hc' q1 rfl pY y q3,List.mem_flatMap.mpr ⟨x,atms_mem (hc _ (by omega)) hx,?_⟩⟩
    rw [if_pos q4]
    exact rowF_cmp (by omega) hr hc' q1 rfl hk q2 h fun L f => decide_eq_true (f.hit _ pY y q3)

/-! ## The reader -/

theorem blF_snd : ∀ (n : ℕ) (X : Pat), SndB X (blF n X)
  | 0, _ => fun u m => by cases m
  | n+1, X => blB_snd (blF_snd n)
theorem blF_cmp : ∀ (n : ℕ) (X : Pat), X.length < n → CmpB X (blF n X)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, X, h => fun B t e x => by
    subst e
    exact blB_cmp (blF_snd n) B t x fun Y l => blF_cmp n Y (by omega)
def BTabOk (tb : BTab) : Prop := ∀ e ∈ tb, SndB e.1 e.2.get ∧ CmpB e.1 e.2.get
theorem blk_spec {tb : BTab} (h : BTabOk tb) (X : Pat) : SndB X (blk tb X) ∧ CmpB X (blk tb X) := by
  unfold blk
  split
  next e q =>
    have m := List.mem_of_find?_eq_some q
    have k : e.1 = X := by simpa using List.find?_some q
    rw [← k]; exact h e m
  · exact ⟨blF_snd _ X,blF_cmp _ X (Nat.lt_succ_self _)⟩
theorem btab_ok : ∀ l, BTabOk (btab l)
  | [] => fun e m => by cases m
  | X::l => fun e m => by
    rcases List.mem_cons.mp m with rfl|m
    · have q := blk_spec (btab_ok l)
      exact ⟨blB_snd fun Y => (q Y).1,fun B t e x => by subst e; exact blB_cmp (fun Y => (q Y).1) B t x fun Y _ => (q Y).2⟩
    · exact btab_ok l e m

/-- **The reader that follows the rows**: it gives the exponent of every block that has one, and nothing else. -/
theorem rdF_iff : rdF U = some t ↔ ∃ B : Bl, B.rows = U ∧ B.ex = some t := by
  obtain ⟨p,q⟩ := blk_spec (btab_ok ((allS (2^(U.length+8)) [U] []).mergeSort fun V W => decide (W.length ≤ V.length))) U
  change ((blk (tbF U) U).head?.map (·.1)) = some t ↔ _
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (p u (List.mem_of_mem_head? hu)).1
  · rintro ⟨B,e,x⟩
    obtain ⟨L,m,_⟩ := q B t e x
    change (t,L) ∈ blk (tbF U) U at m
    change SndB U (blk (tbF U) U) at p
    cases hl : blk (tbF U) U with
    | nil => rw [hl] at m; cases m
    | cons u l =>
      obtain ⟨A,e',x'⟩ := (p u (by rw [hl]; exact List.mem_cons_self)).1
      rw [List.head?_cons,Option.map_some,ex_unique x x' (e.trans e'.symm)]
/-- **The two readers agree on every tape.** -/
theorem rdF_eq : rdF = rdX := by
  funext U
  refine Option.ext fun t => ?_
  rw [rdF_iff,rdX_iff]
theorem wideT_rdF : (rdF U).isSome = true ↔ WideT U := by rw [rdF_eq]; exact wideT_iff

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
