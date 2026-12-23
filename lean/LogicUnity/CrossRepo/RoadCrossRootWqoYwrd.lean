import LogicUnity.CrossRepo.RoadCrossRootWqoYprog
/-!
# CROSS-ROOT: a reader for wide blocks that follows the rows, words

* `SndW`: a list of answers is right for the rows `S`. `CmpW`: it is complete for them.
* **`wdB_snd`**: the readings of a word from right readings of shorter rows are right. (Complete: `wdB_cmp` in `WqoYcmp`.)
* The readings from a table: `wdT_spec` in `WqoYcmp`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel)
namespace Wide
variable {a : At} {Ks : List SK} {i j n m : ℕ} {S R U X : Pat} {rb : Rb} {w : Ww} {k k' : SK} {t e c : Tm}

/-! ## What is said of a word -/

def Ww.lst : Ww → Option SK
  | .st s => s.key
  | .cat _ b => b.lst
  | .cp a => a.top
  | .ov a _ => a.top
  | .mk a _ _ => a.top
theorem Ww.fin_lst : ∀ w : Ww, w.fin k = decide (w.lst = some k)
  | .st s => by rw [Ww.fin,Ww.lst]
  | .cat a b => by rw [Ww.fin,Ww.lst,b.fin_lst]
  | .cp a => by rw [Ww.fin,Ww.lst]
  | .ov a _ => by rw [Ww.fin,Ww.lst]
  | .mk a _ _ => by rw [Ww.fin,Ww.lst]
/-- The key of a word. -/
def Ww.ke (a : At) (Ks : List SK) (w : Ww) : Ke := (w.top,Ks.map (w.inc a),w.lst)
/-- Rows of a block of epsilon rank. -/
def AtB (X : Pat) : Prop := ∃ B : Bl, B.rows = X ∧ (atm B.ex).isSome = true
/-- The note is right for the word at the slot `j`. -/
def It.Ok (j : ℕ) (w : Ww) : It → Prop
  | .has X => w.has X = true
  | .hit X => w.hit X = true
  | .ent x d d' s o => ∃ p, w.mkpos p j = x ∧ w.dep p true = d ∧ w.dep p false = d' ∧ w.dS p = s ∧ ∀ X, o = some X → w.has X = true

/-- The word can be the value of an answer for the rows `S` with the key `k`. -/
structure WIs (a : At) (Ks : List SK) (j : ℕ) (S : Pat) (k : Ke) (w : Ww) : Prop where
  wf : w.wf = true
  den : w.den j = S
  ke : w.ke a Ks = k
  mem : ∀ k', w.top = some k' → k' ∈ Ks
/-- An answer is right: some word has the key, and for every note some such word has the note. -/
def SndW (a : At) (Ks : List SK) (j : ℕ) (S : Pat) (v : List (Ke × List It)) : Prop :=
  ∀ u ∈ v, (∃ w, WIs a Ks j S u.1 w) ∧ ∀ t ∈ u.2, ∃ w, WIs a Ks j S u.1 w ∧ t.Ok j w
/-- The notes contain everything that is to be said of the word. -/
structure Full (j : ℕ) (w : Ww) (L : List It) : Prop where
  has : ∀ X, X ≠ [] → AtB X → w.has X = true → .has X ∈ L
  hit : ∀ X, X ≠ [] → AtB X → w.hit X = true → .hit X ∈ L
  ent : ∀ p, ((w.dep p true).isSome = true ∨ (w.dep p false).isSome = true ∨ (w.dS p).isSome = true) → ∀ o : Option Pat,
    (∀ X, o = some X → X ≠ [] ∧ AtB X ∧ w.has X = true) → .ent (w.mkpos p j) (w.dep p true) (w.dep p false) (w.dS p) o ∈ L
def CmpW (a : At) (Ks : List SK) (j : ℕ) (S : Pat) (v : List (Ke × List It)) : Prop :=
  ∀ w : Ww, w.wf = true → w.den j = S → (∀ s ∈ w.stl, ∀ k, s.key = some k → k ∈ Ks) → ∃ L, (w.ke a Ks,L) ∈ v ∧ Full j w L

/-- A list of answers for the block `U` is right. -/
def SndB (U : Pat) (v : List (Tm × List Pat)) : Prop :=
  ∀ u ∈ v, (∃ B : Bl, B.rows = U ∧ B.ex = some u.1) ∧ ∀ X ∈ u.2, ∃ B : Bl, B.rows = U ∧ B.ex = some u.1 ∧ B.has X = true
def CmpB (U : Pat) (v : List (Tm × List Pat)) : Prop :=
  ∀ (B : Bl) (t : Tm), B.rows = U → B.ex = some t → ∃ L, (t,L) ∈ v ∧ ∀ X, X ≠ [] → AtB X → B.has X = true → X ∈ L

theorem Full.mono {L M : List It} (h : Full j w L) (s : L ⊆ M) : Full j w M :=
  ⟨fun X n y q => s (h.has X n y q),fun X n y q => s (h.hit X n y q),fun p q o g => s (h.ent p q o g)⟩

theorem lkp_map {f : SK → Option Tm} (h : k ∈ Ks) : lkp k Ks (Ks.map f) = f k := by
  induction Ks with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons,lkp]
    split
    next e => rw [e]
    next ne => exact ih ((List.mem_cons.mp h).resolve_left ne)

theorem maxS_or (k k' : SK) : maxS k k' = k ∨ maxS k k' = k' := by
  rcases k with _|⟨i,p,q⟩ <;> rcases k' with _|⟨j,p',q'⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · unfold maxS; dsimp only; split_ifs
    · exact .inr rfl
    · exact .inl rfl
theorem top_in {a b : Ww} (ha : ∀ k, a.top = some k → k ∈ Ks) (hb : ∀ k, b.top = some k → k ∈ Ks) : ∀ k, (Ww.cat a b).top = some k → k ∈ Ks := by
  intro k h
  rw [Ww.top] at h
  obtain ⟨k1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
  rcases maxS_or k1 k2 with e|e <;> rw [e]
  · exact ha _ h1
  · exact hb _ h2
theorem Ww.top_ks {w : Ww} (h : ∀ s ∈ w.stl, ∀ k, s.key = some k → k ∈ Ks) : ∀ k, w.top = some k → k ∈ Ks := fun k t => by
  obtain ⟨s,m,e⟩ := (w.top_spec t).1
  exact h s m k e

/-! ## The keys -/

theorem ke_cl {u w : Ww} (h : ∀ k, u.top = some k → k ∈ Ks) (t : w.top = u.top) (l : w.lst = u.top)
    (f : ∀ k, w.inc a k = u.top.bind fun k' => (nzT (u.inc a k')).bind fun c => absS a k k' (mulPow c e)) : w.ke a Ks = clK a Ks e (u.ke a Ks) := by
  unfold Ww.ke clK
  rw [t,l]
  refine Prod.ext rfl (Prod.ext (List.map_congr_left fun k _ => ?_) rfl)
  rw [f]
  cases q : u.top with
  | none => rfl
  | some k' => dsimp only [Option.bind_some]; rw [lkp_map (h k' q)]
theorem ke_cat (u v : Ww) : (Ww.cat u v).ke a Ks = catK (u.ke a Ks) (v.ke a Ks) := by
  unfold Ww.ke catK
  refine Prod.ext (by rw [Ww.top]) (Prod.ext ?_ (by rw [Ww.lst]))
  dsimp only
  rw [List.zipWith_map,List.zipWith_self]
  exact List.map_congr_left fun k _ => by rw [Ww.inc]
theorem ke_cp {u : Ww} (h : ∀ k, u.top = some k → k ∈ Ks) : (Ww.cp u).ke a Ks = clK a Ks oneT (u.ke a Ks) :=
  ke_cl h (by rw [Ww.top]) (by rw [Ww.lst]) fun k => by rw [Ww.inc]
theorem ke_ov {u : Ww} {X : Bl} (h : ∀ k, u.top = some k → k ∈ Ks) (x : X.ex = some e) : (Ww.ov u X).ke a Ks = clK a Ks e (u.ke a Ks) :=
  ke_cl h (by rw [Ww.top]) (by rw [Ww.lst]) fun k => by rw [Ww.inc,x]; rfl
theorem ke_mk {u : Ww} {p : List Dir} {v : ℕ} {s : ℕ × ℕ} (h : ∀ k, u.top = some k → k ∈ Ks) (x : u.dS p = some s) :
    (Ww.mk u p v).ke a Ks = clK a Ks (rpT (s.2+v) s.1) (u.ke a Ks) :=
  ke_cl h (by rw [Ww.top]) (by rw [Ww.lst]) fun k => by rw [Ww.inc,x]; rfl

/-! ## Steps -/

theorem mem_atmsL (h : SndB X (rb X)) {u : At} (m : u ∈ atmsL rb X) : ∃ B : Bl, B.rows = X ∧ atL B.ex = some u := by
  obtain ⟨t,m,e⟩ := List.mem_filterMap.mp m
  obtain ⟨B,b,x⟩ := (h t m).1
  exact ⟨B,b,by rw [x]; exact e⟩
theorem atmsL_mem {B : Bl} (h : CmpB B.rows (rb B.rows)) {u : At} (e : atL B.ex = some u) : u ∈ atmsL rb B.rows := by
  obtain ⟨L,m,_⟩ := h B _ rfl (atL_some e).1
  exact List.mem_filterMap.mpr ⟨_,m,by rw [← (atL_some e).1]; exact e⟩
theorem mem_atms (h : SndB X (rb X)) {u : At} (m : u ∈ atms rb X) : ∃ B : Bl, B.rows = X ∧ atm B.ex = some u := by
  obtain ⟨t,m,e⟩ := List.mem_filterMap.mp m
  obtain ⟨B,b,x⟩ := (h t m).1
  exact ⟨B,b,by rw [x]; exact e⟩
theorem atms_mem {B : Bl} (h : CmpB B.rows (rb B.rows)) {u : At} (e : atm B.ex = some u) : u ∈ atms rb B.rows := by
  obtain ⟨L,m,_⟩ := h B _ rfl (atm_some e)
  exact List.mem_filterMap.mpr ⟨_,m,by rw [← atm_some e]; exact e⟩

theorem stK_snd (hr : ∀ X, SndB X (rb X)) (hj : 4 < j) {p : SK × List It} (h : p ∈ stK rb j S) :
    ∃ s : St, s.key = some p.1 ∧ s.step j = S ∧ ∀ t ∈ p.2, t.Ok j (.st s) := by
  unfold stK at h
  split at h
  · cases h
  next e =>
    rw [List.mem_singleton] at h; subst h
    exact ⟨.eps,rfl,((stepOf_iff hj).mp e).2.symm,fun t m => by cases m⟩
  next i X Y e =>
    obtain ⟨u,mu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,rfl,hp⟩ := mem_atmsL (hr _) mu
    obtain ⟨q,rfl,hq⟩ := mem_atmsL (hr _) mv
    refine ⟨.ins i p q,by rw [St.key,hp,hq]; rfl,((stepOf_iff hj).mp e).2.symm,fun t m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · simp [It.Ok,Ww.has,St.has]
    · rw [List.mem_singleton.mp m]; simp [It.Ok,Ww.has,St.has]
theorem stK_cmp (hj : 4 < j) {s : St} (hr : ∀ X, X.length < (s.step j).length → CmpB X (rb X)) (h : s.key = some k) :
    ∃ L, (k,L) ∈ stK rb j (s.step j) ∧ ∀ X, s.has X = true → .has X ∈ L := by
  have e : stepOf j (s.step j) = some s.cd := (stepOf_iff hj).mpr ⟨St.cd_ok h,by rw [s.cd_step]⟩
  unfold stK
  rw [e]
  cases s with
  | eps => obtain rfl := Option.some.inj h; exact ⟨[],List.mem_singleton_self _,fun X m => by cases m⟩
  | ins i p q =>
    rw [St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    have l := (ins_all i p.rows q.rows j).2
    rw [St.step] at hr
    refine ⟨_,List.mem_flatMap.mpr ⟨u,atmsL_mem (hr _ (by omega)) hu,List.mem_map.mpr ⟨v,atmsL_mem (hr _ (by omega)) hv,rfl⟩⟩,fun X m => ?_⟩
    rw [St.has,Bool.or_eq_true] at m
    rcases m with m|m
    · rw [of_decide_eq_true m]; exact List.mem_cons_self
    · rw [of_decide_eq_true m]; exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## Answers are right -/

section snd
variable {A B : List (Ke × List It)} {S₁ : Pat}

theorem ansS_snd (hr : ∀ X, SndB X (rb X)) (hj : 4 < j) : SndW a Ks j S (ansS rb a Ks j S) := fun u hu => by
  obtain ⟨p,mp,h⟩ := List.mem_flatMap.mp hu
  split at h
  swap
  · cases h
  next ks =>
  rw [List.mem_singleton] at h; subst h
  obtain ⟨s,hs,d,o⟩ := stK_snd hr hj mp
  have y : WIs a Ks j S (some p.1,Ks.map (fun k => absS a k p.1 oneT),some p.1) (.st s) := by
    refine ⟨by rw [Ww.wf,hs]; rfl,by rw [Ww.den]; exact d,?_,fun k' h => ?_⟩
    · unfold Ww.ke
      refine Prod.ext (by rw [Ww.top]; exact hs) (Prod.ext (List.map_congr_left fun k _ => ?_) (by rw [Ww.lst]; exact hs))
      rw [Ww.inc,hs]; rfl
    · rw [Ww.top,hs] at h; rw [← Option.some.inj h]; exact ks
  exact ⟨⟨_,y⟩,fun t m => ⟨_,y,o t m⟩⟩

theorem cp_is {w : Ww} {k : Ke} (h : WIs a Ks j S₁ k w) : WIs a Ks j (S₁ ++ [nodeRow j (j+S₁.length)]) (clK a Ks oneT k) (.cp w) :=
  ⟨by rw [Ww.wf]; exact h.wf,by rw [Ww.den,capStep,h.den],by rw [ke_cp h.mem,h.ke],fun k' t => h.mem k' (by rw [Ww.top] at t; exact t)⟩
theorem itC_ok {w : Ww} {t u : It} (h : t.Ok j w) (m : u ∈ itC t) : u.Ok j (.cp w) := by
  cases t with
  | has X =>
    rcases List.mem_cons.mp m with rfl|m
    · change (Ww.cp w).has X = true; rw [Ww.has]; exact h
    · rw [List.mem_singleton.mp m]; change (Ww.cp w).hit X = true; rw [Ww.hit]; exact h
  | hit X => cases m
  | ent x d d' s o =>
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨p,rfl,rfl,rfl,rfl,q⟩ := h
    refine ⟨.c::p,by rw [Ww.mkpos],?_,?_,by rw [Ww.dS]; cases w.dep p true <;> rfl,fun X e => by rw [Ww.has]; exact q X e⟩
    · rw [Ww.dep]; cases w.dep p true <;> rfl
    · rw [Ww.dep]; cases w.dep p true <;> rfl
theorem ansC_snd (h : SndW a Ks j S₁ A) : SndW a Ks j (S₁ ++ R) (ansC a Ks j S₁.length R A) := fun u hu => by
  unfold ansC at hu
  split at hu
  swap
  · cases hu
  next e =>
  subst e
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨⟨w,hw⟩,o⟩ := h v mv
  refine ⟨⟨_,cp_is hw⟩,fun t m => ?_⟩
  obtain ⟨t',m',m⟩ := List.mem_flatMap.mp m
  obtain ⟨w',hw',o'⟩ := o t' m'
  exact ⟨_,cp_is hw',itC_ok o' m⟩

theorem ov_is {w : Ww} {k : Ke} {Y : Bl} (h : WIs a Ks j S₁ k w) (x : Y.ex = some e) (l : letB (some e) = true) :
    WIs a Ks j (S₁ ++ relabel (j-3) (j-4+S₁.length) Y.rows) (clK a Ks e k) (.ov w Y) :=
  ⟨by rw [Ww.wf,h.wf,x,l]; rfl,by rw [Ww.den,Product.placed,h.den],by rw [ke_ov h.mem x,h.ke],fun k' t => h.mem k' (by rw [Ww.top] at t; exact t)⟩
theorem ansL_snd (hr : ∀ X, SndB X (rb X)) (h : SndW a Ks j S₁ A) : SndW a Ks j (S₁ ++ R) (ansL rb a Ks j S₁.length R A) := fun u hu => by
  unfold ansL at hu
  dsimp only at hu
  split at hu
  swap
  · cases hu
  next e =>
  rw [e]
  obtain ⟨x,mx,hu⟩ := List.mem_flatMap.mp hu
  split at hu
  swap
  · cases hu
  next l =>
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨⟨w,hw⟩,o⟩ := h v mv
  obtain ⟨⟨Y,hY,xY⟩,oY⟩ := hr _ x mx
  refine ⟨⟨.ov w Y,by rw [← hY]; exact ov_is hw xY l⟩,fun t m => ?_⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨t',m',m⟩ := List.mem_flatMap.mp m
    obtain ⟨w',hw',o'⟩ := o t' m'
    refine ⟨.ov w' Y,by rw [← hY]; exact ov_is hw' xY l,?_⟩
    cases t' with
    | has X =>
      have o' : w'.has X = true := o'
      rcases List.mem_cons.mp m with rfl|m
      · change (Ww.ov w' Y).has X = true; rw [Ww.has,o']; rfl
      · rw [List.mem_singleton.mp m]; change (Ww.ov w' Y).hit X = true; rw [Ww.hit,o']; rfl
    | hit X => cases m
    | ent => cases m
  · obtain ⟨X,mX,m⟩ := List.mem_flatMap.mp m
    obtain ⟨Y',hY',xY',hs⟩ := oY X mX
    refine ⟨.ov w Y',by rw [← hY']; exact ov_is hw xY' l,?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · change (Ww.ov w Y').has X = true; rw [Ww.has,hs,Bool.or_true]
    · split at m
      next q => rw [List.mem_singleton.mp m]; change (Ww.ov w Y').hit X = true; rw [Ww.hit,hs,xY',q]; simp
      · cases m

theorem mk_is {w : Ww} {k : Ke} {p : List Dir} {s : ℕ × ℕ} (v : ℕ) (h : WIs a Ks j S₁ k w) (x : w.dS p = some s) :
    WIs a Ks j (S₁ ++ rowsTo (w.mkpos p j) (j+S₁.length) (v+1)) (clK a Ks (rpT (s.2+v) s.1) k) (.mk w p v) :=
  ⟨by rw [Ww.wf,h.wf,x]; rfl,by rw [Ww.mk_den x,h.den],by rw [ke_mk h.mem x,h.ke],fun k' t => h.mem k' (by rw [Ww.top] at t; exact t)⟩
theorem ansR_snd (h : SndW a Ks j S₁ A) : SndW a Ks j (S₁ ++ R) (A.flatMap fun u => u.2.flatMap (ansR a Ks j S₁.length R u)) := fun u hu => by
  obtain ⟨v,mv,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,mt,hu⟩ := List.mem_flatMap.mp hu
  unfold ansR at hu
  split at hu
  swap
  · cases hu
  next x d d' s =>
  split at hu
  swap
  · cases hu
  next e =>
  obtain ⟨ne,e⟩ := e
  rw [List.mem_singleton] at hu; subst hu
  obtain ⟨w,hw,p,hp,-,-,hs,-⟩ := (h v mv).2 _ mt
  have q : R.length-1+1 = R.length := Nat.sub_add_cancel (List.length_pos_iff.mpr ne)
  have g : ∀ {w' : Ww} {p' : List Dir}, WIs a Ks j S₁ v.1 w' → w'.dS p' = some s → w'.mkpos p' j = x →
      WIs a Ks j (S₁ ++ R) (clK a Ks (rpT (s.2+(R.length-1)) s.1) v.1) (.mk w' p' (R.length-1)) := fun hw' x y => by
    have := mk_is (R.length-1) hw' x
    rw [q,y,← e] at this
    exact this
  have n1 : ∀ {w' : Ww} {p' : List Dir} {o : Option Pat}, w'.dS p' = some s → w'.mkpos p' j = x → (∀ X, o = some X → w'.has X = true) →
      (It.ent x none none (some (s.1,s.2+(R.length-1)+1)) o).Ok j (.mk w' p' (R.length-1)) := fun x y z =>
    ⟨[.s],by rw [Ww.mkpos]; exact y,by simp [Ww.dep],by simp [Ww.dep],by rw [Ww.dS,x]; rfl,fun X e => by rw [Ww.has]; exact z X e⟩
  refine ⟨⟨_,g hw hs hp⟩,fun t m => ?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,g hw hs hp,n1 hs hp fun X e => by cases e⟩
  · obtain ⟨t',m',m⟩ := List.mem_flatMap.mp m
    split at m
    swap
    · cases m
    next y d1 d2 q X =>
    split at m
    swap
    · cases m
    next c =>
    obtain ⟨rfl,rfl⟩ := c
    obtain ⟨w',hw',p',hp',-,-,hs',z⟩ := (h v mv).2 _ m'
    refine ⟨_,g hw' hs' hp',?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · change (Ww.mk w' p' _).has X = true; rw [Ww.has]; exact z X rfl
    rcases List.mem_cons.mp m with rfl|m
    · change (Ww.mk w' p' _).hit X = true; rw [Ww.hit]; exact z X rfl
    · rw [List.mem_singleton.mp m]; exact n1 hs' hp' z

theorem cat_is {u v : Ww} {k k' : Ke} (h : WIs a Ks j S₁ k u) (h' : WIs a Ks (j+S₁.length) R k' v) : WIs a Ks j (S₁ ++ R) (catK k k') (.cat u v) :=
  ⟨by rw [Ww.wf,h.wf,h'.wf]; rfl,by rw [Ww.den,two,h.den,h'.den],by rw [ke_cat,h.ke,h'.ke],top_in h.mem h'.mem⟩
theorem itL_ok {u v : Ww} {t t' : It} (h : t.Ok j u) (m : t' ∈ itL t) : t'.Ok j (.cat u v) := by
  cases t with
  | has X => rw [List.mem_singleton.mp m]; change (Ww.cat u v).has X = true; rw [Ww.has,show u.has X = true from h]; rfl
  | hit X => cases m
  | ent x d d' s o =>
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨p,rfl,rfl,rfl,rfl,q⟩ := h
    exact ⟨.l::p,by rw [Ww.mkpos],by rw [Ww.dep],by rw [Ww.dep],by rw [Ww.dS],fun X e => by rw [Ww.has,q X e]; rfl⟩
theorem itR_ok {u v : Ww} {t t' : It} (h : t.Ok (j+(u.den j).length) v) (m : t' ∈ itR t) : t'.Ok j (.cat u v) := by
  cases t with
  | has X => rw [List.mem_singleton.mp m]; change (Ww.cat u v).has X = true; rw [Ww.has,show v.has X = true from h,Bool.or_true]
  | hit X => cases m
  | ent x d d' s o =>
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨p,rfl,rfl,rfl,rfl,q⟩ := h
    exact ⟨.r::p,by rw [Ww.mkpos],by rw [Ww.dep],by rw [Ww.dep],by simp [Ww.dS],fun X e => by rw [Ww.has,q X e,Bool.or_true]⟩
theorem mem_itX {L M : List It} {t : It} : t ∈ itX L M ↔ ∃ x d d' s X, t = .ent x d d' s (some X) ∧ .ent x d d' s none ∈ L ∧ .has X ∈ M := by
  constructor
  · intro h
    obtain ⟨u,m,h⟩ := List.mem_flatMap.mp h
    split at h
    swap
    · cases h
    next x d d' s =>
    obtain ⟨v,m',h⟩ := List.mem_flatMap.mp h
    split at h
    swap
    · cases h
    next X => exact ⟨x,d,d',s,X,List.mem_singleton.mp h,m,m'⟩
  · rintro ⟨x,d,d',s,X,rfl,m,m'⟩
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨_,m',List.mem_singleton_self _⟩⟩
theorem ansW_snd (h : SndW a Ks j S₁ A) (h' : SndW a Ks (j+S₁.length) R B) : SndW a Ks j (S₁ ++ R) (ansW j S₁.length A B) := fun x hx => by
  obtain ⟨v,mv,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨w,hw⟩,o⟩ := h u mu
  obtain ⟨⟨z,hz⟩,o'⟩ := h' v mv
  have L : ∀ t ∈ u.2.flatMap itL, ∃ w, WIs a Ks j S₁ u.1 w ∧ ∀ z, t.Ok j (.cat w z) := fun t m => by
    obtain ⟨t',m',m⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,g⟩ := o t' m'
    exact ⟨w,hw,fun z => itL_ok g m⟩
  have M : ∀ t ∈ v.2.flatMap itR, ∃ z, WIs a Ks (j+S₁.length) R v.1 z ∧ ∀ w, WIs a Ks j S₁ u.1 w → t.Ok j (.cat w z) := fun t m => by
    obtain ⟨t',m',m⟩ := List.mem_flatMap.mp m
    obtain ⟨z,hz,g⟩ := o' t' m'
    exact ⟨z,hz,fun w hw => itR_ok (by rw [hw.den]; exact g) m⟩
  have N : ∀ t ∈ [It.ent (j+S₁.length) (some 0) (some 0) none none], ∀ w z, WIs a Ks j S₁ u.1 w → t.Ok j (.cat w z) := fun t m w z hw => by
    rw [List.mem_singleton.mp m]
    exact ⟨[],by rw [Ww.mkpos,hw.den],by rw [Ww.dep],by rw [Ww.dep],by simp [Ww.dS],fun X e => by cases e⟩
  have glue : ∀ {x d d' s X} {w z : Ww}, (It.ent x d d' s none).Ok j (.cat w z) → (It.has X).Ok j (.cat w z) → (It.ent x d d' s (some X)).Ok j (.cat w z) :=
    fun ⟨p,a,b,c,d,_⟩ h => ⟨p,a,b,c,d,fun Y e => by rw [← Option.some.inj e]; exact h⟩
  refine ⟨⟨_,cat_is hw hz⟩,fun t m => ?_⟩
  dsimp only at m
  simp only [List.mem_append] at m
  rcases m with m|m|m|m|m|m|m
  · exact ⟨_,cat_is hw hz,N t m w z hw⟩
  · obtain ⟨w,hw,g⟩ := L t m; exact ⟨_,cat_is hw hz,g z⟩
  · obtain ⟨z,hz,g⟩ := M t m; exact ⟨_,cat_is hw hz,g w hw⟩
  · obtain ⟨x,d,d',s,X,rfl,m,m'⟩ := mem_itX.mp m
    obtain ⟨w,hw,g⟩ := L _ m
    obtain ⟨z,hz,g'⟩ := M _ m'
    exact ⟨_,cat_is hw hz,glue (g z) (g' w hw)⟩
  · obtain ⟨x,d,d',s,X,rfl,m,m'⟩ := mem_itX.mp m
    obtain ⟨w,hw,g⟩ := L _ m'
    obtain ⟨z,hz,g'⟩ := M _ m
    exact ⟨_,cat_is hw hz,glue (g' w hw) (g z)⟩
  · obtain ⟨x,d,d',s,X,rfl,m,m'⟩ := mem_itX.mp m
    obtain ⟨w,hw,g⟩ := L _ m'
    exact ⟨_,cat_is hw hz,glue (N _ m w z hw) (g z)⟩
  · obtain ⟨x,d,d',s,X,rfl,m,m'⟩ := mem_itX.mp m
    obtain ⟨z,hz,g'⟩ := M _ m'
    exact ⟨_,cat_is hw hz,glue (N _ m w z hw) (g' w hw)⟩
end snd

theorem SndW.app {A B : List (Ke × List It)} (h : SndW a Ks j S A) (h' : SndW a Ks j S B) : SndW a Ks j S (A ++ B) :=
  fun u m => (List.mem_append.mp m).elim (h u) (h' u)
theorem SndW.grp {A : List (Ke × List It)} (h : SndW a Ks j S A) : SndW a Ks j S (grp A) := fun u m => by
  obtain ⟨⟨N,m1⟩,f⟩ := grp_out m
  refine ⟨(h _ m1).1,fun t m => ?_⟩
  obtain ⟨N,m1,m2⟩ := f t m
  exact (h _ m1).2 t m2

/-- **Right answers for shorter rows give right answers.** -/
theorem wdB_snd {rec : ℕ → Pat → List (Ke × List It)} (hr : ∀ X, SndB X (rb X)) (h : ∀ j S, 4 < j → SndW a Ks j S (rec j S)) (hj : 4 < j) :
    SndW a Ks j S (wdB rb a Ks rec j S) := by
  unfold wdB
  split
  swap
  · exact fun u m => by cases m
  refine ((ansS_snd hr hj).app fun u m => ?_).grp
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp m
  have hi := List.mem_range.mp hi
  split at m
  · cases m
  split at m
  · cases m
  have l : (S.take i).length = i := by rw [List.length_take]; omega
  have g : ∀ v, SndW a Ks j (S.take i ++ S.drop i) v → SndW a Ks j S v := fun v => by rw [List.take_append_drop]; exact id
  have hA := h j (S.take i) hj
  have hB := h (j+i) (S.drop i) (by omega)
  rw [← l] at hB
  refine g _ ?_ u m
  have q1 := ansC_snd (R:=S.drop i) hA
  have q2 := ansL_snd (R:=S.drop i) hr hA
  have q3 := ansR_snd (R:=S.drop i) hA
  have q4 := ansW_snd hA hB
  rw [l] at q1 q2 q3 q4
  exact q1.app (q2.app (q3.app q4))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
