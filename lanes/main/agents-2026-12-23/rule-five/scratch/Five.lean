import LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed
import LogicUnity.CrossRepo.RoadCrossRootPlainBlocks
/-!
# CROSS-ROOT: the classes of tapes are closed under rule 5

* **`tree_five`** (from `Tr.five`): the call by rule 5 of a tape over a tree block is a tape over a tree block with the same description.
* `asm_five`, `gapB_five`, `cone_five`, `blkG_five`, `blkM_five`, `Bl.five`, `wide_five`: the same for assembled blocks, gap blocks, cone blocks, products and powers, and wide blocks.
  `gap_iff`: what the reader `gapT` accepts, as an inductive class.
* **`trans_in`**: all seven classes are closed under calls by rule 5. **`class_closed5`**: the table with this row; open are only the calls by rule 4 for `OrdK` and `OrdC`.
* `down_in`, **`first_limit`**: reading a tape down to its first limit tape never leaves the class. `safe_all4`: closed under all calls means closed under rule 4. `safe_step`.
* `completed_blo`, `five_prefix`, `comp_trans`: rule 5 against the completion of all suitable rows.

Membership only; that rule 5 keeps the rank is `rank_m` of the library.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q U : Pat} {k n : ℕ}
/-! ## A call by rule 5 over a placed block -/

/-- If rule 5 applies to the tape over `U`, it leads to the tape over `U'`. -/
def Goes (U U' : Pat) : Prop := Raw.case (stem++U) = .M → M (stem++U) = some (stem++U')
/-- The same for a step or a word in place, over every tape that is not empty. -/
def Mv (S S' : ℕ → Pat) : Prop := ∀ W : Pat, 0 < W.length → Valid (stem++(W++S (slot W))) → Stable (stem++(W++S (slot W))) →
  Raw.case (stem++(W++S (slot W))) = .M → M (stem++(W++S (slot W))) = some (stem++(W++S' (slot W)))

/-- The last row has the form `(0,1,2,p,i,i+1)/3`. -/
def LE (U : Pat) : Prop := ∃ D w, w.length = 3 ∧ U = D ++ [([0,1,2]++w,3)]

theorem LE.not_m (h : LE U) (A : Pat) : Raw.case (A++U) ≠ .M := by
  obtain ⟨D,w,l,rfl⟩ := h
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp l
  intro h
  unfold Raw.case at h
  split at h
  · cases h
  next n =>
  split at h
  · cases h
  unfold Raw.kind at h
  rw [if_neg n,← List.append_assoc,List.getLast?_concat] at h
  simp at h
theorem LE.app (h : LE U) (A : Pat) : LE (A++U) := by
  obtain ⟨D,w,l,rfl⟩ := h; exact ⟨A++D,w,l,(List.append_assoc ..).symm⟩
theorem LE.relabel (h : LE U) (p d : ℕ) : LE (relabel p d U) := by
  obtain ⟨D,w,l,rfl⟩ := h
  refine ⟨Product.relabel p d D,w.map (jump p d),by rw [List.length_map]; exact l,?_⟩
  rw [Product.relabel,List.map_append]
  simp [Product.relabel,mapRow,jump,sh]
theorem LE.lift (h : LE U) {c : ℕ} (l : 3 ≤ c) (d : ℕ) : LE (liftAt c d U) := by
  obtain ⟨D,w,k,rfl⟩ := h
  refine ⟨liftAt c d D,w.map (sh c d),by rw [List.length_map]; exact k,?_⟩
  rw [liftAt,List.map_append]
  simp [liftAt,mapRow,sh,show 0 < c by omega,show 1 < c by omega,show 2 < c by omega]
theorem le_node (D : Pat) {p i : ℕ} (h : p ≠ 0) : LE (D++[nodeRow p i]) := ⟨D,[p,i,i+1],rfl,by simp [nodeRow,h]⟩
theorem LE.goes (h : LE U) (V : Pat) : Goes U V := fun c => absurd c (h.not_m stem)
theorem mv_le {S : ℕ → Pat} (h : ∀ j, 0 < j → LE (S j)) (S' : ℕ → Pat) : Mv S S' := fun W _ _ _ c =>
  absurd c (((h (slot W) (by rw [slot_eq]; omega)).app W).not_m stem)

theorem valid_left {A B : Pat} (v : Valid (stem++(A++B))) : Valid (stem++A) :=
  v.prefix ((List.prefix_append base _).trans (by rw [Product.stem,List.append_assoc])) ((List.prefix_append_right_inj _).mpr (List.prefix_append ..))
theorem stable_left {A B : Pat} (v : Valid (stem++(A++B))) (s : Stable (stem++(A++B))) : Stable (stem++A) :=
  stable_prefix v s ((List.prefix_append_right_inj _).mpr (List.prefix_append ..))

/-- **Rule 5 acts on the placed block alone.** -/
theorem lay_goes {x : O} {p : ℕ} {W X X' : Pat} (k : Block X x) (ne : X ≠ []) (v : Valid (stem++W)) (s : Stable (stem++W)) (g : Goes X X')
    (c : Raw.case (lay p W X) = .M) : M (lay p W X) = some (lay p W X') := by
  obtain ⟨D,t,rfl⟩ := (RawTransientClosure.nil_or_last X).resolve_left ne
  have vx := k.root.valid
  rw [← List.append_assoc] at vx
  rcases Form.view (RawAffineTransient.rowAt_last vx) (k.linked t (by simp)) with hi|⟨q,lo,_,rfl⟩
  · obtain ⟨a,b⟩ := active_tags (pivot:=p) v vx hi
    rw [Goes,← List.append_assoc,a,← b] at g
    have g := g c
    obtain ⟨out,e1,e2,_⟩ := active_moves_at_cut (pivot:=p) v s vx (Linked.cat.mp k.linked).1 hi
    rw [e1] at g
    obtain ⟨Y,h,e⟩ := Option.map_eq_some_iff.mp g
    obtain rfl := List.append_cancel_left e
    rw [e2,h]; rfl
  · rw [(node_tags (pivot:=p) (U:=W) (D:=D) lo (i:=_) (by have : 3 ≤ (stem++D).length := (Nat.le_add_right 3 _).trans_eq (List.length_append (as:=stem) (bs:=D)).symm; omega)).2] at c
    cases c

/-- A letter in a word. -/
theorem placed_mv {x : O} {X X' : Pat} (S : ℕ → Pat) (k : Block X x) (ne : X ≠ []) (g : Goes X X') : Mv (Product.placed S X) (Product.placed S X') := by
  intro W _ v s c
  have e : ∀ X, W++Product.placed S X (slot W) = layer (slot W-3) (W++S (slot W)) X := place_at S W
  rw [e] at v s c ⊢
  rw [e,as_layer]
  rw [as_layer] at c
  exact lay_goes k ne (valid_left v) (stable_left v s) g c

/-- The coefficient of an inscribed step. -/
theorem stp_mv {x : O} {X X' : Pat} (i : ℕ) (P : Pat) (k : Block X x) (ne : X ≠ []) (g : Goes X X') : Mv (stp i P X) (stp i P X') := by
  intro W l v s c
  have e : ∀ X, W++stp i P X (slot W) = (W++lifted epsStep i (slot W)) ++ Product.placed (atBlock P (slot W)) X (slot (W++lifted epsStep i (slot W))) := fun X => by
    rw [slot_add,List.append_assoc]; rfl
  rw [e] at v s c ⊢
  rw [e]
  exact placed_mv _ k ne g _ (by simp only [List.length_append]; omega) v s c

theorem two_mv {S T T' : ℕ → Pat} (h : Mv T T') : Mv (Calc.two S T) (Calc.two S T') := by
  intro W l v s c
  have e : ∀ T : ℕ → Pat, W++Calc.two S T (slot W) = (W++S (slot W))++T (slot (W++S (slot W))) := fun T => by
    rw [slot_add,List.append_assoc]; rfl
  rw [e] at v s c ⊢
  rw [e]
  exact h _ (by simp only [List.length_append]; omega) v s c

/-- `K` is closed under rule 5. -/
def Cl5 (K : Pat → Prop) : Prop := ∀ U, K U → ∃ U', K U' ∧ Goes U U'

theorem goes_layer {x y : O} {p : ℕ} {U V V' : Pat} (h : Block U x) (k : Block V y) (ne : V ≠ []) (g : Goes V V') : Goes (layer p U V) (layer p U V') := by
  intro c
  rw [as_layer] at c ⊢
  rw [as_layer]
  exact lay_goes k ne h.root.valid h.root.stable g c
theorem goes_ready {x : O} {U : Pat} (h : Block U x) (l : U ≠ []) : Goes (Calc.ready U) (layer 1 U U) := by
  intro _
  have n := List.length_pos_iff.mpr l
  have cp := diagonal_copy h.root.valid n
  rw [List.append_assoc] at cp
  exact M_of_triv cp (fun r m z => by simpa using (h.opow h n).root.stable [] r m z)
/-- The result is a block of the same rank. -/
theorem Goes.block {x : O} {U U' : Pat} (h : Block U x) (c : Raw.case (stem++U) = .M) (g : Goes U U') : HasRankRaw (stem++U') x ∧ Root (stem++U') := by
  have e : rawStep (stem++U) 0 = some (stem++U') := by rw [rawStep,c]; exact g c
  have r : Reaches (stem++U) (stem++U') := Relation.ReflTransGen.single ⟨0,e⟩
  obtain ⟨z,q,w⟩ := rank_m c h.rank
  rw [g c] at q
  obtain rfl := Option.some.inj q
  exact ⟨w,h.root.reached r⟩

/-! ## Assembled blocks -/

theorem seed_le : LE factorRows := le_node [nodeRow 3 4,([3,4,5,6],1),BOGainLimit.rooted 6,([5,6,7,8],1)] (p:=6) (i:=8) (by decide)
theorem slot_ne (U : Pat) : slot U ≠ 0 := by rw [slot_eq]; omega

/-- **Assembled blocks are closed under rule 5**, with the same rank. -/
theorem asm_five {x : O} (h : Calc.Assembled U x) : ∃ U', Calc.Assembled U' x ∧ Goes U U' := by
  replace h := Compose.blk_eps.mpr h
  have ok : ∀ {U x}, Compose.Blk [epsStep] U x → Block U x := fun h => (Compose.blk_eps.mp h).block
  suffices ∃ U', Compose.Blk [epsStep] U' x ∧ Goes U U' by
    obtain ⟨V,a,b⟩ := this; exact ⟨V,Compose.blk_eps.mp a,b⟩
  induction h with
  | @pure U x l v q r =>
    refine ⟨U,.pure l v q r,?_⟩
    rcases RawTransientClosure.nil_or_last U with rfl|⟨D,t,rfl⟩
    · intro c; exact absurd c (by decide)
    · rw [← RoadCrossRoot.Plain.stem_eq] at v q
      obtain ⟨p,j,hp,rfl⟩ := (RoadCrossRoot.Plain.pointers_iff v).mpr ⟨l,q⟩ t (by simp)
      exact LE.goes ⟨D,[p,j,j+1],rfl,rfl⟩ _
  | @path S n U x m l v r b =>
    by_cases c : Raw.case (stem++U) = .M
    · obtain ⟨Q,e,w⟩ := rank_m c r
      have bl : Block U x := ⟨l,(rootAt epsilon_jump n).1.reached (by rwa [List.mem_singleton.mp m] at v),r⟩
      obtain ⟨V,rfl,lV⟩ : ∃ V, Q = stem++V ∧ Linked V := by
        rcases RawTransientClosure.nil_or_last U with rfl|⟨D,t,rfl⟩
        · exact absurd c (by decide)
        have vx := bl.root.valid
        rw [← List.append_assoc] at vx
        rcases Form.view (RawAffineTransient.rowAt_last vx) (l t (by simp)) with hi|⟨q,lo,_,rfl⟩
        · obtain ⟨_,_,s⟩ := upper_calls (pivot:=0) Product.unit bl hi
          obtain ⟨W,a,_,b⟩ := s Q e
          exact ⟨W,a,b⟩
        · exact absurd c ((le_node D (by omega)).not_m stem)
      exact ⟨V,.path m lV (v.trans (Relation.ReflTransGen.single ⟨0,by rw [rawStep,c]; exact e⟩)) w b,fun _ => e⟩
    · exact ⟨U,.path m l v r b,fun h => absurd h c⟩
  | @mul U V x y p q ip iq =>
    rcases eq_or_ne V [] with rfl|n
    · obtain ⟨U',a,g⟩ := ip
      have e : ∀ U, product U [] = U := fun U => by simp [product,liftAt]
      refine ⟨product U' [],a.mul q,?_⟩
      rw [e,e]; exact g
    · obtain ⟨V',a,g⟩ := iq
      refine ⟨product U V',p.mul a,?_⟩
      rw [← layer_mul,← layer_mul]
      exact goes_layer (ok p) (ok q) n g
  | @pow U V x y p q l ip iq =>
    rcases eq_or_ne V [] with rfl|n
    · obtain rfl := hasRankRaw_unique (ok q).rank Product.unit.rank
      obtain ⟨U',a,g⟩ := ip
      have e : ∀ U, layer 1 U [] = U := fun U => by simp [layer,relabel]
      by_cases c : Raw.case (stem++U) = .M
      · obtain ⟨r,_⟩ := g.block (ok p) c
        have ne : 0 < U'.length := by
          refine List.length_pos_iff.mpr fun e => ?_
          subst e
          have := hasRankRaw_unique r Product.unit.rank
          have := (ok p).large l
          simp_all
        refine ⟨layer 1 U' [],a.pow q ne,?_⟩
        rw [e,e]; exact g
      · exact ⟨layer 1 U [],p.pow q l,fun h => absurd (by rwa [e] at h) c⟩
    · obtain ⟨V',a,g⟩ := iq
      exact ⟨layer 1 U V',p.pow a l,goes_layer (ok p) (ok q) n g⟩
  | @diag U x p l ip => exact ⟨layer 1 U U,p.pow p l,goes_ready (ok p) (List.length_pos_iff.mp l)⟩
  | @next U x p l ip =>
    refine ⟨_,p.next l,LE.goes ?_ _⟩
    exact le_node _ (slot_ne U)
  | @index U V a y p q r ip iq =>
    rcases eq_or_ne V [] with rfl|n
    · refine ⟨_,p.index q r,LE.goes ?_ _⟩
      have e : Product.placed epsStep [] (slot U) = [BOGainMultiplication.stub (slot U)] ++ [nodeRow (slot U) (slot U+1)] := by simp [Product.placed,relabel,epsStep]
      rw [e]; exact (le_node _ (slot_ne U)).app U
    · obtain ⟨V',b,g⟩ := iq
      refine ⟨_,p.index b r,fun c => ?_⟩
      have l : 0 < U.length := List.length_pos_iff.mpr fun e => by
        subst e
        exact absurd (hasRankRaw_unique (ok p).rank Product.unit.rank) (one_lt_omega0.trans (omega0_lt_epsilon a)).ne'
      have bb := ok (p.index q r)
      exact placed_mv epsStep (ok q) n g U l bb.root.valid bb.root.stable c

/-! ## Described blocks end in a limit row -/

theorem write_le {D : ℕ → Pat} {d o : ℕ} (o3 : 3 ≤ o) (h : ∀ p < d, LE (D p)) : ∀ (w s : Word), w ≠ [] → LE (PointerCover.Stack.write o D d s w)
  | [], _, n => absurd rfl n
  | p::w, s, _ => by
    rw [PointerCover.Stack.write]
    rcases eq_or_ne w [] with rfl|n
    · rw [PointerCover.Stack.write,List.append_nil,PointerCover.Stack.emit]
      split
      next l => exact (h p l).lift o3 _
      · exact le_node [] (by unfold PointerCover.Stack.addr; omega)
    · exact (write_le o3 h w _ n).app _

theorem mixed_le (T : ℕ → Pat) (p : Mixed) : LE (p.rows T) := by
  induction p generalizing T with
  | seed => exact seed_le
  | raise t ih => exact ih _
  | move p q d kids w ip iq ik =>
    rw [Mixed.rows]
    set P := p.rows T
    set Q := q.rows T
    have step : ∀ j, LE (Diagram.baseStep T P Q j) := fun j => ((iq T).relabel _ _).app _ |>.app _
    rcases eq_or_ne w [] with rfl|n
    · have e : Diagram.following T P Q (Diagram.fill [] fun i => (kids i).rows T) d [] = P ++ Diagram.baseStep T P Q (slot P) := List.append_nil _
      rw [e]; exact (step _).app P
    · refine (write_le (by rw [slot_eq]; omega) (fun i l => ?_) w [] n).app _
      refine LE.app (LE.relabel ?_ _ _) _
      rw [Diagram.fill,dif_pos l]; exact ik _ T

/-! ## The leaves of the recursive class -/

theorem expo_five {n : ℕ} {X : Pat} {A : Compose.Tm} (h : Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (X.length+1) X = some A) :
    ∃ n' X', Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n') (X'.length+1) X' = some A ∧ Goes X X' := by
  have sd : ∀ n {U A}, Compose.Tm.pathLeaf epsStep n U = some A → Compose.Tm.Reads U A := fun n _ _ h => Compose.Tm.pathLeaf_sound epsilon_jump n h
  have rd := Compose.Tm.expo_reads (sd n) _ h
  obtain ⟨x,hx⟩ := expo_assembled (sd n) (fun h => path_assembled h) _ h
  obtain ⟨X',⟨ij,hb,hv⟩,g⟩ := asm_five hx
  obtain ⟨N,f⟩ := Compose.Tm.builds_ex hb
  obtain ⟨A',e,rd'⟩ := (f N le_rfl).get (sd N) (Nat.lt_succ_self _)
  have r : HasRankRaw (stem++X') x := (show Calc.Assembled X' x from ⟨ij,hb,hv⟩).block.rank
  have v : A'.val = A.val := (isNormal_opow one_lt_omega0).strictMono.injective
    ((hasRankRaw_unique rd'.2.rank r).trans (hasRankRaw_unique hx.block.rank rd.2.rank))
  obtain rfl := Compose.Tm.val_inj rd'.1 rd.1 v
  exact ⟨N,X',e,g⟩

theorem small_five {n : ℕ} {X : Pat} {f : NONote} (h : smallG n X = some f) : ∃ n' X', smallG n' X' = some f ∧ Goes X X' := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n',X',e,g⟩ := expo_five hA
  exact ⟨n',X',by rw [smallG,e]; exact h,g⟩

theorem described_le {w : Expr} (h : describe (epsStep 5) (stem ++ U) = some w) : LE U := by
  obtain ⟨p,hp,_⟩ := Option.map_eq_some_iff.mp h
  have e := (PointerCover.Stack.Mixed.Parse.decoded epsilon_jump.toSegment hp).2
  rw [← List.append_cancel_left (e : stem ++ p.rows epsStep = stem ++ U)]
  exact mixed_le _ p

theorem leaf_five {n : ℕ} {D : Desc} (h : leafG n U = some D) : ∃ n' U', leafG n' U' = some D ∧ Goes U U' := by
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w => exact ⟨n,U,h,(described_le e).goes U⟩
  | none =>
    have rd := leafG_sound h
    rw [leafG,e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    by_cases c : Raw.case (stem++U) = .M
    · obtain ⟨n',U',e',g⟩ := expo_five hA
      have s : ∃ E, leafG n' U' = some E := by
        cases q : describe (epsStep 5) (stem ++ U') with
        | some w => exact ⟨pureD w,by rw [leafG,q]; rfl⟩
        | none => exact ⟨D,by rw [leafG,q]; show (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n') (U'.length+1) U').bind _ = some D; rw [e']; exact h⟩
      obtain ⟨E,hE⟩ := s
      obtain rfl := Desc.unique (leafG_sound hE).ok rd.ok (hasRankRaw_unique (leafG_sound hE).block.rank (g.block rd.block c).1)
      exact ⟨n',U',hE,g⟩
    · exact ⟨n,U,by rw [leafG,e]; show (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D; rw [hA]; exact h,fun q => absurd q c⟩

theorem im4_le : ∀ p : Src, LE (Src.im4 epsStep p)
  | .seed => seed_le
  | .mv p q => by
    rw [Src.im4]
    exact (((im4_le q).relabel _ _).app _ |>.app _).app _

/-! ## The recursive class -/

theorem small_ne {n : ℕ} {f : NONote} (h : smallG n [] = some f) : f = 0 := by
  have e := hasRankRaw_unique (smallG_sound h).rank Product.unit.rank
  refine note_inj ?_
  rw [zero_repr]
  exact (isNormal_opow one_lt_omega0).strictMono.injective (e.trans (opow_zero _).symm)

theorem placed_nil (S : ℕ → Pat) : Product.placed S [] = S := by funext j; simp [Product.placed,relabel]
theorem Mv.none {S : ℕ → Pat} (h : ∀ j, 0 < j → LE (S j)) : Mv S S := mv_le h S
theorem le_cap (S : ℕ → Pat) (j : ℕ) (h : 0 < j) : LE (capStep S j) := le_node _ h.ne'

mutual
/-- **The recursive class is closed under rule 5**, with the same description. -/
theorem Tr.five : ∀ (s : Tr) {D : Desc}, s.desc = some D → ∃ s' : Tr, s'.desc = some D ∧ Goes s.rows s'.rows
  | .leaf U n, D, h => by
    rw [Tr.desc] at h
    obtain ⟨n',U',e,g⟩ := leaf_five h
    exact ⟨.leaf U' n',by rw [Tr.desc]; exact e,by rw [Tr.rows,Tr.rows]; exact g⟩
  | .src p, D, h => ⟨.src p,h,by rw [Tr.rows]; exact (im4_le p).goes _⟩
  | .stub U, D, h => ⟨.stub U,h,LE.goes (by rw [Tr.rows,innRows,closeAt]; exact le_node _ (slot_ne _)) _⟩
  | .row o U s w, D, h => by
    have rd := Tr.reads _ h
    cases o with
    | cls => exact ⟨_,h,LE.goes (by rw [Tr.rows,opRows,closeAt]; exact le_node _ (slot_ne _)) _⟩
    | inn => exact ⟨_,h,LE.goes (by rw [Tr.rows,opRows,closeAt]; exact le_node _ (slot_ne _)) _⟩
    | opn =>
      rw [Tr.desc] at h
      obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w',i,f,_,m⟩ := Wd.five w hc
      refine ⟨.row .opn U s w',by rw [Tr.desc,hE,Option.bind_some,hk,Option.bind_some,i,Option.bind_some,f]; exact h,?_⟩
      have r := rd.block.root
      rw [Tr.rows,opRows] at r ⊢
      rw [Tr.rows,opRows]
      exact fun c => m _ (Tr.reads U hE).len r.valid r.stable c
  | .big o U X s w, D, h => by
    have rd := Tr.reads _ h
    cases o with
    | cls => exact ⟨_,h,LE.goes (by rw [Tr.rows,opRows,closeAt]; exact le_node _ (slot_ne _)) _⟩
    | inn => exact ⟨_,h,LE.goes (by rw [Tr.rows,opRows,closeAt]; exact le_node _ (slot_ne _)) _⟩
    | opn =>
      rw [Tr.desc] at h
      obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w',i,f,sh,m⟩ := Wd.five w hc
      split at h
      next q =>
        obtain ⟨z,z'⟩ := q.1.resolve_left (fun h => h rfl)
        obtain ⟨sh,hs⟩ := sh z
        refine ⟨.big .opn U X s w',?_,?_⟩
        · rw [Tr.desc,hE,Option.bind_some,hx,Option.bind_some,hk,Option.bind_some,i,Option.bind_some,
            if_pos ⟨.inr ⟨sh,(f k).trans z'⟩,(hs _).trans q.2.1,q.2.2⟩]
          exact h
        · have r := rd.block.root
          rw [Tr.rows,opRows] at r ⊢
          rw [Tr.rows,opRows]
          exact fun c => m _ (Tr.reads U hE).len r.valid r.stable c
      · cases h
theorem Sp.five : ∀ (s : Sp) {k : SKey}, s.key = some k → ∃ s' : Sp, s'.key = some k ∧ Mv s.step s'.step
  | .eps, k, h => ⟨.eps,h,by rw [Sp.step]; exact Mv.none fun j l => le_node [BOGainMultiplication.stub j] l.ne'⟩
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨E,hE,hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨q',e,g⟩ := Tr.five q hE
    have r := Tr.reads q hE
    refine ⟨.ins i p q',by rw [Sp.key,hu,Option.bind_some,e,Option.bind_some,hv]; exact congrArg some h,?_⟩
    rw [Sp.step,Sp.step]
    exact stp_mv i _ r.block (List.length_pos_iff.mp r.len) g
theorem Wd.five : ∀ (w : Wd) {D : Desc} {k : SKey} {c : Cnf}, w.inc D k = some c → ∃ w' : Wd, w'.inc D k = some c ∧ (∀ k, w'.fin k = w.fin k) ∧
    (w.shut = true → w'.shut = true ∧ ∀ X, w'.has X = w.has X) ∧ Mv w.den w'.den
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s',e,m⟩ := Sp.five s hk
    exact ⟨.one s',by rw [Wd.inc,e]; exact h,fun k => by rw [Wd.fin,Wd.fin,e,hk],fun h => (by simp [Wd.shut] at h),by rw [Wd.den,Wd.den]; exact m⟩
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨X',e,g⟩ := Tr.five X hE
    have r := Tr.reads X hE
    exact ⟨.put s X',by rw [Wd.inc,hk,Option.bind_some,e,Option.bind_some,hx]; exact h,fun k => by rw [Wd.fin,Wd.fin],fun h => (by simp [Wd.shut] at h),
      by rw [Wd.den,Wd.den]; exact placed_mv _ r.block (List.length_pos_iff.mp r.len) g⟩
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    rcases eq_or_ne X [] with rfl|ne
    · obtain ⟨s',e,m⟩ := Sp.five s hk
      exact ⟨.sm s' [] n,by rw [Wd.inc,e]; exact h,fun k => by rw [Wd.fin,Wd.fin,e,hk],fun h => (by simp [Wd.shut] at h),
        by rw [Wd.den,Wd.den,placed_nil,placed_nil]; exact m⟩
    · obtain ⟨n',X',e,g⟩ := small_five hf
      exact ⟨.sm s X' n',by rw [Wd.inc,hk,Option.bind_some,e]; exact h,fun k => by rw [Wd.fin,Wd.fin],fun h => (by simp [Wd.shut] at h),
        by rw [Wd.den,Wd.den]; exact placed_mv _ (smallG_sound hf) ne g⟩
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b',e,f,_,m⟩ := Wd.five b hy
    exact ⟨.cat a b',by rw [Wd.inc,hx,Option.bind_some,e]; exact congrArg some h,fun k => by rw [Wd.fin,Wd.fin,f],fun h => (by simp [Wd.shut] at h),
      by rw [Wd.den,Wd.den]; exact two_mv m⟩
  | .cap s a, D, k, c, h => ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => by rw [Wd.den]; exact le_cap _ j l⟩
  | .inn s a, D, k, c, h => ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => by
      rw [Wd.den,innStep]; exact le_node _ (by omega)⟩
  | .ptr s a b, D, k, c, h => ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => by
      rw [Wd.den,ptrStep]; exact le_node _ (by omega)⟩
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    have ne : X ≠ [] := by
      rintro rfl
      rw [hf,Option.bind_some,if_pos (Or.inr (small_ne hf))] at h; cases h
    obtain ⟨n',X',e,g⟩ := small_five hf
    exact ⟨.ovr s a X' n',by rw [Wd.inc,hk,Option.bind_some,hx,Option.bind_some,e]; exact h,fun k => by rw [Wd.fin,Wd.fin],
      fun _ => ⟨rfl,fun _ => by rw [Wd.has,Wd.has]⟩,by rw [Wd.den,Wd.den]; exact placed_mv _ (smallG_sound hf) ne g⟩
  | .nst s a b d, D, k, c, h => ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => by
      rw [Wd.den,nestS]; exact le_node _ (by omega)⟩
  | .hi s w N, D, k, c, h => by
    refine ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => ?_⟩
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next q =>
      rw [Wd.hi_den (not_not.mp (not_or.mp q).2)]
      exact le_node _ (by have := stA_ge w.parts (N+2) j; omega)
  | .mk s w p v, D, k, c, h => by
    refine ⟨_,h,fun _ => rfl,fun h => ⟨h,fun _ => rfl⟩,Mv.none fun j l => ?_⟩
    rw [Wd.inc] at h
    obtain ⟨n,hn,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.mk_den hn,rowsTo_last,← List.append_assoc]
    exact le_node _ (by have := Wd.mkpos_ge w p j; omega)
end

/-- **1. The call by rule 5 of a tape over a tree block is a tape over a tree block**, with the same rank. -/
theorem tree_five : Cl5 TreeBase := fun _ ⟨s,e,h⟩ => by
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨s',h',g⟩ := Tr.five s h
  exact ⟨_,⟨s',rfl,by rw [h']; rfl⟩,e ▸ g⟩
theorem asm_cl : Cl5 (fun U => ∃ x, Calc.Assembled U x) := fun _ ⟨x,h⟩ => by
  obtain ⟨U',a,g⟩ := asm_five h; exact ⟨U',⟨x,a⟩,g⟩

/-! ## Assembled blocks with gaps -/

open LogicUnity.CrossRepo.DotCrossRootGapTermParse (expoG expoG_reads ExG cutAtG extraCut absorbedIndex fullIndex noteOf_sound noteOf_halts)

/-- The gap blocks, by the forms the reader `gapT` knows: `seg W` is one stub row and `W`; `idx` is the whole ε-step before `W`. -/
inductive GapB : Pat → Prop
  | leaf {U : Pat} (h : (lowTm U).isSome = true) : GapB U
  | nil : GapB []
  | zero : GapB rootZero
  | pure {U : Pat} (l : Linked U) (v : Valid (stem++U)) (p : RawNodeProjection.Pure (stem++U)) : GapB U
  | mul {V W : Pat} (v : GapB V) (w : GapB W) : GapB (product V W)
  | pow {V W : Pat} (v : GapB V) (w : GapB W) (n : V ≠ []) : GapB (layer 1 V W)
  | self {V : Pat} (v : GapB V) (n : V ≠ []) : GapB (Calc.ready V)
  | next {V : Pat} (v : GapB V) (n : V ≠ []) : GapB (Product.advance V)
  | abs {V W : Pat} {a b : O} (v : GapB V) (w : GapB W) (vb : Block V (ε_ a)) (wb : Block W b) (lo : 1 < b) (hi : b < ε₀) : GapB (V++DotCrossRootGapScalar.seg W (slot V))
  | idx {V W : Pat} {a b : O} (v : GapB V) (w : GapB W) (vb : Block V (ε_ a)) (wb : Block W b) (hi : b < ε₀) : GapB (V++Product.placed epsStep W (slot V))

theorem orr {α : Type} {a : Option α} {b : Unit → Option α} (h : (b ()).isSome = true) : (a.orElse b).isSome = true := by cases a <;> simp_all
theorem orl {α : Type} {a : Option α} {b : Unit → Option α} (h : a.isSome = true) : (a.orElse b).isSome = true := by cases a <;> simp_all

theorem exG_idx {L : Pat → Option Compose.Tm} (s : Compose.Tm.Sound L) {V W : Pat} (h : ExG L V) (j : ExG L W) {a b : O}
    (v : Block V (ε_ a)) (w : Block W b) (bu : b < ε₀) : ExG L (V++Product.placed epsStep W (slot V)) := by
  have vp : 0 < V.length := by
    by_contra! no
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
    exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne' (hasRankRaw_unique v.rank Product.unit.rank)
  have ps : Product.placed epsStep W (slot V) = [BOGainMultiplication.stub (slot V),nodeRow (slot V) (slot V+1)]++relabel (slot V-3) (V.length+2) W := by
    simp [Product.placed,epsStep,slot_eq]
  have ln : (V++Product.placed epsStep W (slot V)).length = V.length+(2+W.length) := by
    rw [ps]; simp [relabel]; omega
  have t : (V++Product.placed epsStep W (slot V)).take V.length = V := by simp
  have d : unlayer (slot V-3) (V.length+2) (((V++Product.placed epsStep W (slot V)).drop V.length).drop 2) = W := by
    rw [List.drop_left,ps,show (2:ℕ) = ([BOGainMultiplication.stub (slot V),nodeRow (slot V) (slot V+1)] : Pat).length from rfl,List.drop_left]
    exact Compose.Tm.unlayer_relabel _ _ _
  refine ExG.cut (i:=V.length) (by omega) fun k m => ?_
  unfold cutAtG
  apply orr
  unfold extraCut
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,t,d]
  apply orr
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  have ra := expoG_reads s k ha
  have rb := expoG_reads s k hb
  have av := ra.unique (x:=ε_ a) (by rw [Compose.Tm.eps_fix]; exact v)
  obtain ⟨f,rfl⟩ := Compose.Tm.eps_form ra.1 (by rw [av,Compose.Tm.eps_fix])
  have bv := hasRankRaw_unique rb.2.rank w.rank
  obtain ⟨f',hf'⟩ := Option.isSome_iff_exists.mp (noteOf_halts (((right_le_opow _ one_lt_omega0).trans_eq bv).trans_lt bu))
  rw [ha,hb,Option.bind_some,Option.bind_some,fullIndex,hf']; rfl

theorem GapB.ex (h : GapB U) : ExG lowTm U := by
  induction h with
  | leaf h => exact .old (.leaf h)
  | nil => exact .old .nil
  | zero => exact .old .zero
  | pure l v p => exact .old (.pure l v p)
  | mul _ _ a b => exact a.mul b
  | pow _ _ n a b => exact a.power b n
  | self _ n a => exact a.self n
  | next _ n a => exact a.next n
  | abs _ _ vb wb lo hi a b => exact ExG.absorb lowT_sound (fun k U A h => expoG_reads lowT_sound k h) a b vb wb lo hi
  | idx _ _ vb wb hi a b => exact exG_idx lowT_sound a b vb wb hi
theorem GapB.gap (h : GapB U) : (gapT U).isSome = true := h.ex _ (Nat.lt_succ_self _)

theorem small_note {B : Compose.Tm} {e : NONote} (h : DotCrossRootGapTermParse.noteOf B = some e) : (ω:O)^B.val < ε₀ := by
  rw [← noteOf_sound h,← PointerCover.Stack.repr_pow]; exact RnLowChains.note_repr_lt_epsilon _

open Compose.Tm (orElse_cases) in
theorem cut_gap {rec : Pat → Option Compose.Tm} (r : ∀ {U A}, rec U = some A → Compose.Tm.Reads U A) (g : ∀ {U A}, rec U = some A → GapB U) {i : ℕ} {A : Compose.Tm}
    (h : Compose.Tm.cutAt rec U i = some A) : GapB U := by
  unfold Compose.Tm.cutAt at h
  dsimp only at h
  split at h
  next lt =>
    have ne : U.take i ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [List.length_take,List.length_nil] at this
      omega
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · split at h
        next e =>
          obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,q,_⟩ := Option.map_eq_some_iff.mp h
          rw [e]; exact (g p).mul (g q)
        next => cases h
      · split at h
        next e =>
          obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,q,_⟩ := Option.map_eq_some_iff.mp h
          rw [e]; exact (g p).pow (g q) ne
        next => cases h
    · split at h
      next e =>
        obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,q,h⟩ := Option.bind_eq_some_iff.mp h
        unfold Compose.Tm.indexTm at h
        split at h
        next f m w _ =>
          rw [e]
          have rp := (r p).2
          rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at rp
          refine (g p).idx (g q) rp (r q).2 ?_
          rw [Compose.Tm.nat_val w]
          exact ((opow_lt_opow_iff_right one_lt_omega0).mpr ((natCast_lt_omega0 m).trans (omega0_lt_epsilon 0))).trans_eq (omega0_opow_epsilon 0)
        next => cases h
      next => cases h
  next => cases h

open Compose.Tm (orElse_cases) in
theorem self_gap {rec : Pat → Option Compose.Tm} (g : ∀ {U A}, rec U = some A → GapB U) {A : Compose.Tm} (h : Compose.Tm.selfAlt rec U = some A) : GapB U := by
  unfold Compose.Tm.selfAlt at h
  split at h
  next e =>
    obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
    rw [e.2]; exact (g p).self e.1
  next => cases h
theorem next_gap {rec : Pat → Option Compose.Tm} (g : ∀ {U A}, rec U = some A → GapB U) {A : Compose.Tm} (h : Compose.Tm.nextAlt rec U = some A) : GapB U := by
  unfold Compose.Tm.nextAlt at h
  split at h
  next e =>
    obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
    rw [e.2]; exact (g p).next e.1
  next => cases h

open Compose.Tm (orElse_cases) in
theorem expo_gap : ∀ k {U A}, Compose.Tm.expo lowTm k U = some A → GapB U
  | 0, _, _, h => by cases h
  | k+1, U, A, h => by
    have ih := @expo_gap k
    unfold Compose.Tm.expo at h
    split at h
    next e => subst e; exact .nil
    split at h
    next e => subst e; exact .zero
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold Compose.Tm.pureAlt at h
            split at h
            next e =>
              obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
              obtain ⟨v,p⟩ := pureOK_iff.mp b
              exact .pure (links_iff.mp a) v p
            next => cases h
          · exact self_gap (fun h => ih h) h
        · exact next_gap (fun h => ih h) h
      · obtain ⟨i,h⟩ := firstSome_some h
        exact cut_gap (fun h => Compose.Tm.expo_reads lowT_sound k h) (fun h => ih h) h
    · exact .leaf (by rw [h]; rfl)

open Compose.Tm (orElse_cases) in
theorem extra_gap {rec : Pat → Option Compose.Tm} (r : ∀ {U A}, rec U = some A → Compose.Tm.Reads U A) (g : ∀ {U A}, rec U = some A → GapB U) {i : ℕ} {A : Compose.Tm}
    (h : extraCut rec U i = some A) : GapB U := by
  unfold extraCut at h
  dsimp only at h
  split at h
  next lt =>
    rcases orElse_cases h with h|h
    · split at h
      next e =>
        obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,q,h⟩ := Option.bind_eq_some_iff.mp h
        unfold absorbedIndex at h
        split at h
        next f =>
          split at h
          next => cases h
          next bz =>
            obtain ⟨c,hc,_⟩ := Option.map_eq_some_iff.mp h
            rw [e]
            have rp := (r p).2
            rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at rp
            have pos : 0 < b.val := pos_iff_ne_zero.mpr fun z => bz (Compose.Tm.val_eq_zero z)
            obtain ⟨_,v⟩ := Compose.Tm.sub_spec (r q).1 DotCrossRootGapCompile.oneT_ok.1 (DotCrossRootGapCompile.oneT_ok.2.symm ▸ Order.one_le_iff_pos.mpr pos)
            rw [DotCrossRootGapCompile.oneT_ok.2] at v
            refine (g p).abs (g q) rp (r q).2 (one_lt_opow.mpr ⟨one_lt_omega0,pos.ne'⟩) ?_
            rw [← v,← noteOf_sound hc,← nOne_repr,← NONote.repr_add,← PointerCover.Stack.repr_pow]
            exact RnLowChains.note_repr_lt_epsilon _
        next => cases h
      next => cases h
    · split at h
      next e =>
        obtain ⟨a,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,q,h⟩ := Option.bind_eq_some_iff.mp h
        unfold fullIndex at h
        split at h
        next f =>
          obtain ⟨c,hc,_⟩ := Option.map_eq_some_iff.mp h
          rw [e]
          have rp := (r p).2
          rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at rp
          exact (g p).idx (g q) rp (r q).2 (small_note hc)
        next => cases h
      next => cases h
  next => cases h

open Compose.Tm (orElse_cases) in
theorem expoG_gap : ∀ k {U A}, expoG lowTm k U = some A → GapB U
  | 0, _, _, h => by cases h
  | k+1, U, A, h => by
    have ih := @expoG_gap k
    have rd : ∀ {U A}, expoG lowTm k U = some A → Compose.Tm.Reads U A := fun h => expoG_reads lowT_sound k h
    unfold expoG at h
    rcases orElse_cases h with h|h
    · exact expo_gap _ h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · exact self_gap (fun h => ih h) h
      · exact next_gap (fun h => ih h) h
    · obtain ⟨i,h⟩ := firstSome_some h
      unfold cutAtG at h
      rcases orElse_cases h with h|h
      · exact cut_gap rd (fun h => ih h) h
      · exact extra_gap rd (fun h => ih h) h

/-- **What the reader `gapT` accepts**, as an inductive class. -/
theorem gap_iff : (gapT U).isSome = true ↔ GapB U := by
  refine ⟨fun h => ?_,GapB.gap⟩
  obtain ⟨A,h⟩ := Option.isSome_iff_exists.mp h
  exact expoG_gap _ h
theorem GapB.block (h : GapB U) : ∃ x, Block U x := by
  obtain ⟨A,h⟩ := Option.isSome_iff_exists.mp h.gap
  exact ⟨_,(gapT_reads h).2⟩

/-! ## Closure of the block classes -/

theorem Goes.ne {x : O} {U' : Pat} (h : Block U x) (c : Raw.case (stem++U) = .M) (g : Goes U U') (l : U ≠ []) : U' ≠ [] := by
  rintro rfl
  have e := hasRankRaw_unique (g.block h c).1 Product.unit.rank
  have := h.large (List.length_pos_iff.mpr l)
  rw [e] at this
  exact lt_irrefl _ this

/-- The call of the first ε-block. -/
def zeroR : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3)]
theorem zeroR_call : M (stem++rootZero) = some (stem++zeroR) := by decide +kernel
theorem zeroR_low : (lowTm zeroR).isSome = true := by decide +kernel
/-- **Gap blocks are closed under rule 5.** -/
theorem gapB_five : Cl5 GapB := by
  intro U h
  induction h with
  | @leaf U h =>
    have : ∃ f, descT U = some (.low f) := by
      unfold lowTm at h
      split at h
      next f e => exact ⟨f,e⟩
      next => cases h
    obtain ⟨f,e⟩ := this
    obtain ⟨s,rfl,hs⟩ := (descT_iff _ _).mp e
    obtain ⟨s',h',g⟩ := Tr.five s hs
    exact ⟨s'.rows,.leaf (by rw [lowT_low ((descT_iff _ _).mpr ⟨s',rfl,h'⟩)]; rfl),g⟩
  | nil => exact ⟨[],.nil,fun c => absurd c (by decide)⟩
  | zero => exact ⟨zeroR,.leaf zeroR_low,fun _ => zeroR_call⟩
  | @pure U l v p =>
    refine ⟨U,.pure l v p,?_⟩
    rcases RawTransientClosure.nil_or_last U with rfl|⟨D,t,rfl⟩
    · intro c; exact absurd c (by decide)
    · rw [← RoadCrossRoot.Plain.stem_eq] at v p
      obtain ⟨q,j,hq,rfl⟩ := (RoadCrossRoot.Plain.pointers_iff v).mpr ⟨l,p⟩ t (by simp)
      exact LE.goes ⟨D,[q,j,j+1],rfl,rfl⟩ _
  | @mul V W v w iv iw =>
    obtain ⟨_,bv⟩ := v.block
    obtain ⟨_,bw⟩ := w.block
    rcases eq_or_ne W [] with rfl|n
    · obtain ⟨V',a,g⟩ := iv
      have e : ∀ U, product U [] = U := fun U => by simp [product,liftAt]
      exact ⟨product V' [],a.mul w,by rw [e,e]; exact g⟩
    · obtain ⟨W',a,g⟩ := iw
      exact ⟨product V W',v.mul a,by rw [← layer_mul,← layer_mul]; exact goes_layer bv bw n g⟩
  | @pow V W v w l iv iw =>
    obtain ⟨_,bv⟩ := v.block
    obtain ⟨_,bw⟩ := w.block
    rcases eq_or_ne W [] with rfl|n
    · obtain ⟨V',a,g⟩ := iv
      have e : ∀ U, layer 1 U [] = U := fun U => by simp [layer,relabel]
      by_cases c : Raw.case (stem++V) = .M
      · exact ⟨layer 1 V' [],a.pow w (g.ne bv c l),by rw [e,e]; exact g⟩
      · exact ⟨layer 1 V [],v.pow w l,fun h => absurd (by rwa [e] at h) c⟩
    · obtain ⟨W',a,g⟩ := iw
      exact ⟨layer 1 V W',v.pow a l,goes_layer bv bw n g⟩
  | @self V v l iv => obtain ⟨_,bv⟩ := v.block; exact ⟨layer 1 V V,v.pow v l,goes_ready bv l⟩
  | @next V v l iv => exact ⟨_,v.next l,LE.goes (le_node _ (slot_ne V)) _⟩
  | @abs V W a b v w vb wb lo hi iv iw =>
    have n : W ≠ [] := by rintro rfl; exact lo.ne' (hasRankRaw_unique wb.rank Product.unit.rank)
    have l : 0 < V.length := List.length_pos_iff.mpr fun e => by
      subst e; exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne' (hasRankRaw_unique vb.rank Product.unit.rank)
    obtain ⟨W',a',g⟩ := iw
    obtain ⟨_,bb⟩ := (v.abs w vb wb lo hi).block
    by_cases c : Raw.case (stem++W) = .M
    · obtain ⟨r,R⟩ := g.block wb c
      obtain ⟨_,b'⟩ := a'.block
      refine ⟨_,v.abs a' vb ⟨b'.linked,R,r⟩ lo hi,fun c => ?_⟩
      exact placed_mv DotCrossRootGapScalar.t0 wb n g V l bb.root.valid bb.root.stable c
    · refine ⟨_,v.abs w vb wb lo hi,fun c' => ?_⟩
      exact placed_mv DotCrossRootGapScalar.t0 wb n (fun h => absurd h c) V l bb.root.valid bb.root.stable c'
  | @idx V W a b v w vb wb hi iv iw =>
    rcases eq_or_ne W [] with rfl|n
    · refine ⟨_,v.idx w vb wb hi,LE.goes ?_ _⟩
      have e : Product.placed epsStep [] (slot V) = [BOGainMultiplication.stub (slot V)] ++ [nodeRow (slot V) (slot V+1)] := by simp [Product.placed,relabel,epsStep]
      rw [e]; exact (le_node _ (slot_ne V)).app V
    have l : 0 < V.length := List.length_pos_iff.mpr fun e => by
      subst e; exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne' (hasRankRaw_unique vb.rank Product.unit.rank)
    obtain ⟨W',a',g⟩ := iw
    obtain ⟨_,bb⟩ := (v.idx w vb wb hi).block
    by_cases c : Raw.case (stem++W) = .M
    · obtain ⟨r,R⟩ := g.block wb c
      obtain ⟨_,b'⟩ := a'.block
      refine ⟨_,v.idx a' vb ⟨b'.linked,R,r⟩ hi,fun c => ?_⟩
      exact placed_mv epsStep wb n g V l bb.root.valid bb.root.stable c
    · refine ⟨_,v.idx w vb wb hi,fun c' => ?_⟩
      exact placed_mv epsStep wb n (fun h => absurd h c) V l bb.root.valid bb.root.stable c'

/-- Rule 5 leads from a tape over a block to a tape over a linked block. -/
theorem block_call {x : O} (h : Block U x) : ∃ V, Linked V ∧ Goes U V := by
  by_cases c : Raw.case (stem++U) = .M
  · obtain ⟨Q,e,w⟩ := rank_m c h.rank
    rcases RawTransientClosure.nil_or_last U with rfl|⟨D,t,rfl⟩
    · exact absurd c (by decide)
    have vx := h.root.valid
    rw [← List.append_assoc] at vx
    rcases Form.view (RawAffineTransient.rowAt_last vx) (h.linked t (by simp)) with hi|⟨q,lo,_,rfl⟩
    · obtain ⟨_,_,s⟩ := upper_calls (pivot:=0) Product.unit h hi
      obtain ⟨W,a,_,b⟩ := s Q e
      exact ⟨W,b,fun _ => a ▸ e⟩
    · exact absurd c ((le_node D (by omega)).not_m stem)
  · exact ⟨U,h.linked,fun h => absurd h c⟩
theorem cone_five : Cl5 ConeB := by
  rintro U ⟨l,n,r⟩
  obtain ⟨x,b,_⟩ := ConeB.block ⟨l,n,r⟩
  obtain ⟨V,lV,g⟩ := block_call b
  by_cases c : Raw.case (stem++U) = .M
  · exact ⟨V,⟨lV,n,r.trans (Relation.ReflTransGen.single ⟨0,by rw [rawStep,c]; exact g c⟩)⟩,g⟩
  · exact ⟨U,⟨l,n,r⟩,fun h => absurd h c⟩
theorem leafC_five : Cl5 LeafC := by
  intro U h
  cases h with
  | tree h => obtain ⟨V,a,g⟩ := tree_five U h; exact ⟨V,.tree a,g⟩
  | asm h => obtain ⟨V,a,g⟩ := asm_five h; exact ⟨V,.asm a,g⟩
  | gap h => obtain ⟨V,a,g⟩ := gapB_five U (gap_iff.mp h); exact ⟨V,.gap a.gap,g⟩
  | cone h => obtain ⟨V,a,g⟩ := cone_five U h; exact ⟨V,.cone a,g⟩

/-- **Products, powers and self-powers** keep the closure under rule 5. -/
theorem blkG_five {L : Pat → Prop} (b : ∀ U, L U → ∃ x, Block U x) (h : Cl5 L) : Cl5 (BlkG L) := by
  have bl : ∀ {U}, BlkG L U → ∃ x, Block U x := fun h => by
    induction h with
    | leaf h => exact b _ h
    | mul _ _ u v => exact ⟨_,u.choose_spec.mul v.choose_spec⟩
    | pow _ _ l u v => exact ⟨_,u.choose_spec.opow v.choose_spec (List.length_pos_iff.mpr l)⟩
    | self _ l u => exact ⟨_,u.choose_spec.diagonal_rank (List.length_pos_iff.mpr l)⟩
  intro U h'
  induction h' with
  | leaf k => obtain ⟨V,a,g⟩ := h _ k; exact ⟨V,.leaf a,g⟩
  | @mul V W v w iv iw =>
    obtain ⟨_,bv⟩ := bl v
    obtain ⟨_,bw⟩ := bl w
    rcases eq_or_ne W [] with rfl|n
    · obtain ⟨V',a,g⟩ := iv
      have e : ∀ U, product U [] = U := fun U => by simp [product,liftAt]
      exact ⟨product V' [],a.mul w,by rw [e,e]; exact g⟩
    · obtain ⟨W',a,g⟩ := iw
      exact ⟨product V W',v.mul a,by rw [← layer_mul,← layer_mul]; exact goes_layer bv bw n g⟩
  | @pow V W v w l iv iw =>
    obtain ⟨_,bv⟩ := bl v
    obtain ⟨_,bw⟩ := bl w
    rcases eq_or_ne W [] with rfl|n
    · obtain ⟨V',a,g⟩ := iv
      have e : ∀ U, layer 1 U [] = U := fun U => by simp [layer,relabel]
      by_cases c : Raw.case (stem++V) = .M
      · exact ⟨layer 1 V' [],a.pow w (g.ne bv c l),by rw [e,e]; exact g⟩
      · exact ⟨layer 1 V [],v.pow w l,fun h => absurd (by rwa [e] at h) c⟩
    · obtain ⟨W',a,g⟩ := iw
      exact ⟨layer 1 V W',v.pow a l,goes_layer bv bw n g⟩
  | @self V v l iv => obtain ⟨_,bv⟩ := bl v; exact ⟨layer 1 V V,v.pow v l,goes_ready bv l⟩

def LeafM (U : Pat) : Prop := TreeBase U ∨ ∃ x, Calc.Assembled U x
theorem blkM_iff : BlkM U ↔ BlkG LeafM U := by
  constructor <;> intro h <;> induction h
  case mp.tree h => exact .leaf (.inl h)
  case mp.asm h => exact .leaf (.inr ⟨_,h⟩)
  case mp.mul _ _ u v => exact .mul u v
  case mp.pow l u v => exact .pow u v l
  case mp.self l u => exact .self u l
  case mpr.leaf h => rcases h with h|⟨x,h⟩; exacts [.tree h,.asm h]
  case mpr.mul _ _ u v => exact .mul u v
  case mpr.pow l u v => exact .pow u v l
  case mpr.self l u => exact .self u l
theorem leafC_block (U : Pat) (h : LeafC U) : ∃ x, Block U x := by obtain ⟨x,b,_⟩ := h.block; exact ⟨x,b⟩
theorem leafM_five : Cl5 LeafM := by
  rintro U (h|⟨x,h⟩)
  · obtain ⟨V,a,g⟩ := tree_five U h; exact ⟨V,.inl a,g⟩
  · obtain ⟨V,a,g⟩ := asm_five h; exact ⟨V,.inr ⟨x,a⟩,g⟩
theorem blkM_five : Cl5 BlkM := by
  intro U h
  obtain ⟨V,a,g⟩ := blkG_five (L := LeafM) (fun U h => by
    rcases h with h|⟨x,h⟩
    exacts [leafC_block U (.tree h),⟨x,h.block⟩]) leafM_five U (blkM_iff.mp h)
  exact ⟨V,blkM_iff.mpr a,g⟩
theorem blkC_five : Cl5 BlkC := blkG_five leafC_block leafC_five

/-! ## Wide blocks -/
section
open Wide

theorem ex_same {A B : Bl} {c d : Tm} (h : A.ex = some c) (k : B.ex = some d) (g : Goes A.rows B.rows) (m : Raw.case (stem++A.rows) = .M) : d = c := by
  obtain ⟨u,v⟩ := Bl.reads _ h
  obtain ⟨u',v'⟩ := Bl.reads _ k
  exact Tm.inj _ _ u' u ((isNormal_opow one_lt_omega0).strictMono.injective (hasRankRaw_unique v'.rank (g.block v m).1))

theorem atm_ne {B : Bl} {a : Wide.At} (h : atm B.ex = some a) : B.rows ≠ [] := by
  intro e
  cases q : B.ex with
  | none => rw [q] at h; cases h
  | some t =>
    obtain rfl := empty_ex q e
    rw [q] at h; cases h
theorem atm_some {t : Option Tm} {a : Wide.At} (h : atm t = some a) : ∃ e, t = some e := by
  cases t with
  | none => cases h
  | some e => exact ⟨e,rfl⟩

/-- The result for a block: same exponent, and every part of the old block has a counterpart in the new one with the same exponent. -/
def Bn (B B' : Bl) : Prop := B'.ex = B.ex ∧ Goes B.rows B'.rows ∧ ∀ (X : Bl) (c : Tm), X.ex = some c → B.has X.rows = true → ∃ X' : Bl, X'.ex = some c ∧ B'.has X'.rows = true
theorem Bn.same {B : Bl} (h : LE B.rows) : Bn B B := ⟨rfl,h.goes _,fun X _ h q => ⟨X,h,q⟩⟩
theorem has_self : ∀ B : Bl, B.has B.rows = true
  | .leaf _ | .stub _ | .row _ _ | .big _ _ _ => by simp [Bl.has]
  | .mul _ _ | .pow _ _ | .slf _ => by simp [Bl.has]
/-- For a block without parts. -/
theorem Bn.atom {B B' : Bl} {e : Tm} (he : B.ex = some e) (h : B'.ex = some e) (g : Goes B.rows B'.rows) (a : ∀ X, B.has X = true → B.rows = X) : Bn B B' :=
  ⟨h.trans he.symm,g,fun X _ hx q => ⟨B',h.trans (by rw [ex_unique he hx (a _ q)]),has_self B'⟩⟩

mutual
theorem Bl.five : ∀ (B : Bl) {e : Tm}, B.ex = some e → ∃ B', Bn B B'
  | .leaf U, e, h => by
    have a : ∀ X, (Bl.leaf U).has X = true → (Bl.leaf U).rows = X := fun X h => by simpa [Bl.has] using h
    by_cases c : Raw.case (stem++U) = .M
    · have h' := h
      rw [Bl.ex] at h'
      obtain ⟨A,hA,_⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨V,hV,g⟩ := blkM_five U (expQ_iff.mp (by rw [hA]; rfl))
      obtain ⟨A',hA'⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr hV)
      have k : (Bl.leaf V).ex = some (ofT A') := by rw [Bl.ex,hA']; rfl
      have g' : Goes (Bl.leaf U).rows (Bl.leaf V).rows := by rw [Bl.rows,Bl.rows]; exact g
      exact ⟨.leaf V,.atom h (by rw [k,ex_same h k g' (by rw [Bl.rows]; exact c)]) g' a⟩
    · exact ⟨.leaf U,.atom h h (fun h => absurd (by rw [Bl.rows] at h; exact h) c) a⟩
  | .mul A B, e, h => by
    have h0 := h
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    have ba := (Bl.reads A ha).2
    have bb := (Bl.reads B hb).2
    rcases eq_or_ne B.rows [] with r|n
    · obtain ⟨A',x,g,p⟩ := Bl.five A ha
      have ex : (Bl.mul A' B).ex = (Bl.mul A B).ex := by rw [Bl.ex,Bl.ex,x]
      refine ⟨.mul A' B,ex,by rw [Bl.rows,Bl.rows,r,mul_nil,mul_nil]; exact g,fun X c hx q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · exact ⟨.mul A' B,(ex.trans h0).trans (by rw [ex_unique h0 hx (of_decide_eq_true q)]),has_self _⟩
      · obtain ⟨X',u,v⟩ := p X c hx q
        exact ⟨X',u,by rw [Bl.has,v]; simp⟩
      · exact ⟨X,hx,by rw [Bl.has,q]; simp⟩
    · obtain ⟨B',x,g,p⟩ := Bl.five B hb
      have ex : (Bl.mul A B').ex = (Bl.mul A B).ex := by rw [Bl.ex,Bl.ex,x]
      refine ⟨.mul A B',ex,by rw [Bl.rows,Bl.rows,← layer_mul,← layer_mul]; exact goes_layer ba bb n g,fun X c hx q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · exact ⟨.mul A B',(ex.trans h0).trans (by rw [ex_unique h0 hx (of_decide_eq_true q)]),has_self _⟩
      · exact ⟨X,hx,by rw [Bl.has,q]; simp⟩
      · obtain ⟨X',u,v⟩ := p X c hx q
        exact ⟨X',u,by rw [Bl.has,v]; simp⟩
  | .pow A B, e, h => by
    have h0 := h
    rw [Bl.ex] at h
    obtain ⟨a,ha',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a0,ha,_⟩ := Option.bind_eq_some_iff.mp (show (A.ex.bind fun c => if c = .z then none else some c) = some a from ha')
    have ba := (Bl.reads A ha).2
    have bb := (Bl.reads B hb).2
    have ln : ∀ U, layer 1 U [] = U := fun U => by simp [layer,relabel]
    rcases eq_or_ne B.rows [] with r|n
    · obtain ⟨A',x,g,p⟩ := Bl.five A ha
      have ex : (Bl.pow A' B).ex = (Bl.pow A B).ex := by rw [Bl.ex,Bl.ex,x]
      refine ⟨.pow A' B,ex,by rw [Bl.rows,Bl.rows,r,ln,ln]; exact g,fun X c hx q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · exact ⟨.pow A' B,(ex.trans h0).trans (by rw [ex_unique h0 hx (of_decide_eq_true q)]),has_self _⟩
      · obtain ⟨X',u,v⟩ := p X c hx q
        exact ⟨X',u,by rw [Bl.has,v]; simp⟩
      · exact ⟨X,hx,by rw [Bl.has,q]; simp⟩
    · obtain ⟨B',x,g,p⟩ := Bl.five B hb
      have ex : (Bl.pow A B').ex = (Bl.pow A B).ex := by rw [Bl.ex,Bl.ex,x]
      refine ⟨.pow A B',ex,by rw [Bl.rows,Bl.rows]; exact goes_layer ba bb n g,fun X c hx q => ?_⟩
      rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at q
      rcases q with q|q|q
      · exact ⟨.pow A B',(ex.trans h0).trans (by rw [ex_unique h0 hx (of_decide_eq_true q)]),has_self _⟩
      · exact ⟨X,hx,by rw [Bl.has,q]; simp⟩
      · obtain ⟨X',u,v⟩ := p X c hx q
        exact ⟨X',u,by rw [Bl.has,v]; simp⟩
  | .slf A, e, h => by
    have h0 := h
    rw [Bl.ex] at h
    obtain ⟨a,ha',_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a0,ha,z⟩ := Option.bind_eq_some_iff.mp (show (A.ex.bind fun c => if c = .z then none else some c) = some a from ha')
    have ba := (Bl.reads A ha).2
    have nz : a0 ≠ .z := by rintro rfl; rw [if_pos rfl] at z; cases z
    have ex : (Bl.pow A A).ex = (Bl.slf A).ex := by
      rw [Bl.ex,Bl.ex,ha']; rw [if_neg nz] at z; obtain rfl := Option.some.inj z; rw [ha]; rfl
    refine ⟨.pow A A,ex,by rw [Bl.rows,Bl.rows]; exact goes_ready ba (List.length_pos_iff.mp (len_pos ha nz)),fun X c hx q => ?_⟩
    rw [Bl.has,Bool.or_eq_true] at q
    rcases q with q|q
    · exact ⟨.pow A A,(ex.trans h0).trans (by rw [ex_unique h0 hx (of_decide_eq_true q)]),has_self _⟩
    · exact ⟨X,hx,by rw [Bl.has,q]; simp⟩
  | .stub B, e, h => ⟨.stub B,.same (by rw [Bl.rows,innRows,closeAt]; exact le_node _ (slot_ne _))⟩
  | .row B w, e, h => by
    have h0 := h
    have rd := (Bl.reads _ h).2
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next q =>
      obtain ⟨w',wf,tp,fi,ic,_,m⟩ := Ww.five w (Bool.and_eq_true_iff.mp q).1
      refine ⟨.row B w',.atom h0 ?_ ?_ fun X h => by simpa [Bl.has] using h⟩
      · rw [← h0,Bl.ex,Bl.ex,tp,wf]
        simp only [fi,ic,(Bool.and_eq_true_iff.mp q).1]
      · have r := rd.root
        rw [Bl.rows] at r ⊢
        rw [Bl.rows]
        exact fun c => m _ (List.length_pos_iff.mpr (atm_ne ha)) r.valid r.stable c
  | .big B X w, e, h => by
    have h0 := h
    have rd := (Bl.reads _ h).2
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next q =>
      obtain ⟨q,q3⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨q,q2⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨q0,q1⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨w',wf,tp,fi,ic,ht,m⟩ := Ww.five w q0
      obtain ⟨t,ht'⟩ := atm_some hx
      obtain ⟨X',eX,hX⟩ := ht X t ht' q2
      refine ⟨.big B X' w',.atom h0 ?_ ?_ fun X h => by simpa [Bl.has] using h⟩
      · rw [Bl.ex,ha,Option.bind_some,eX,← ht',hx,Option.bind_some,tp,hk,Option.bind_some,wf,fi,q1,hX,ic]
        simp only [Bool.and_true,q3,if_true]
        exact h
      · have r := rd.root
        rw [Bl.rows] at r ⊢
        rw [Bl.rows]
        exact fun c => m _ (List.length_pos_iff.mpr (atm_ne ha)) r.valid r.stable c
theorem St.five : ∀ (s : Wide.St), s.key.isSome = true → ∃ s' : Wide.St, s'.key = s.key ∧ Mv s.step s'.step
  | .eps, _ => ⟨.eps,rfl,by rw [St.step]; exact Mv.none fun j l => le_node [BOGainMultiplication.stub j] l.ne'⟩
  | .ins i p q, h => by
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp h
    rw [St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp (show ((atm q.ex).bind _) = some v from hv)
    obtain ⟨e,he⟩ := atm_some hy
    obtain ⟨q',x,g,_⟩ := Bl.five q he
    exact ⟨.ins i p q',by rw [St.key,St.key,x],by rw [St.step,St.step]; exact stp_mv i _ (Bl.reads q he).2 (atm_ne hy) g⟩
theorem Ww.five : ∀ (w : Ww), w.wf = true → ∃ w' : Ww, w'.wf = true ∧ w'.top = w.top ∧ (∀ k, w'.fin k = w.fin k) ∧ (∀ a k, w'.inc a k = w.inc a k) ∧
    (∀ (X : Bl) (c : Tm), X.ex = some c → w.hit X.rows = true → ∃ X' : Bl, X'.ex = some c ∧ w'.hit X'.rows = true) ∧ Mv w.den w'.den
  | .st s, h => by
    rw [Ww.wf] at h
    obtain ⟨s',e,m⟩ := St.five s h
    exact ⟨.st s',by rw [Ww.wf,e]; exact h,by rw [Ww.top,Ww.top,e],fun k => by rw [Ww.fin,Ww.fin,e],fun a k => by rw [Ww.inc,Ww.inc,e],
      fun X c _ h => (by simp [Ww.hit] at h),by rw [Ww.den,Ww.den]; exact m⟩
  | .cat a b, h => by
    rw [Ww.wf] at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b',wf,tp,fi,ic,_,m⟩ := Ww.five b h2
    exact ⟨.cat a b',by rw [Ww.wf,h1,wf]; rfl,by rw [Ww.top,Ww.top,tp],fun k => by rw [Ww.fin,Ww.fin,fi],fun a k => by rw [Ww.inc,Ww.inc]; simp only [ic],
      fun X c _ h => (by simp [Ww.hit] at h),by rw [Ww.den,Ww.den]; exact two_mv m⟩
  | .cp a, h => ⟨.cp a,h,rfl,fun _ => rfl,fun _ _ => rfl,fun X c h q => ⟨X,h,q⟩,Mv.none fun j l => by rw [Ww.den]; exact le_cap _ j l⟩
  | .ov a Y, h => by
    rw [Ww.wf] at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,he,z⟩ : ∃ e, Y.ex = some e ∧ e ≠ .z := by
      cases q : Y.ex with
      | none => rw [q] at h2; cases h2
      | some e => rw [q] at h2; exact ⟨e,rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1⟩
    obtain ⟨Y',x,g,p⟩ := Bl.five Y he
    refine ⟨.ov a Y',by rw [Ww.wf,x]; exact h,by rw [Ww.top,Ww.top],fun k => by rw [Ww.fin,Ww.fin],fun a k => by rw [Ww.inc,Ww.inc,x],fun X c hx q => ?_,
      by rw [Ww.den,Ww.den]; exact placed_mv _ (Bl.reads Y he).2 (List.length_pos_iff.mp (len_pos he z)) g⟩
    rw [Ww.hit,Bool.or_eq_true] at q
    rcases q with q|q
    · exact ⟨X,hx,by rw [Ww.hit,q]; rfl⟩
    · obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨X',u,v⟩ := p X c hx q2
      exact ⟨X',u,by rw [Ww.hit,x,q1,v]; simp⟩
  | .mk a p v, h => by
    refine ⟨.mk a p v,h,rfl,fun _ => rfl,fun _ _ => rfl,fun X c h q => ⟨X,h,q⟩,Mv.none fun j l => ?_⟩
    rw [Ww.wf] at h
    rw [Ww.den,if_pos (Bool.and_eq_true_iff.mp h).2,rowsTo_last,← List.append_assoc]
    exact le_node _ (by have := Wd.mkpos_ge a.wd p j; rw [Ww.wd_mkpos] at this; omega)
end

theorem wide_five : Cl5 WideT := fun _ ⟨B,e,h⟩ => by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨B',x,g,_⟩ := Bl.five B h
  exact ⟨_,⟨B',rfl,by rw [x,h]; rfl⟩,e ▸ g⟩
theorem blkA_five : Cl5 Wide.BlkA := blkG_five (fun U h => by obtain ⟨x,b,_⟩ := Wide.BlkA.block (U:=U) (.leaf h); exact ⟨x,b⟩) (by
  rintro U (h|h)
  · obtain ⟨V,a,g⟩ := leafC_five U h; exact ⟨V,.inl a,g⟩
  · obtain ⟨V,a,g⟩ := wide_five U h; exact ⟨V,.inr a,g⟩)
end

/-! ## The table with the row "rule 5" -/

/-- **The blocks of every class are closed under rule 5.** -/
theorem blo_five (c : Cla) : Cl5 (Blo c) := by
  have u : ∀ {A B : Pat → Prop}, Cl5 A → Cl5 B → Cl5 fun U => A U ∨ B U := fun a b U h => by
    rcases h with h|h
    · obtain ⟨V,x,g⟩ := a U h; exact ⟨V,.inl x,g⟩
    · obtain ⟨V,x,g⟩ := b U h; exact ⟨V,.inr x,g⟩
  cases c with
  | tree => exact fun _ h => h.elim
  | ordZ => exact u tree_five asm_cl
  | ordP => exact blkM_five
  | ordW => exact wide_five
  | ordK => exact leafC_five
  | ordC => exact u leafC_five blkC_five
  | ordA => exact u leafC_five blkA_five

/-- **All seven classes are closed under calls by rule 5.** -/
theorem trans_in (c : Cla) : Op.Closed c.In .trans := by
  have go : ∀ {K : Pat → Prop}, Cl5 K → ∀ U Q m, K U → Raw.case (stem++U) = .M → rawStep (stem++U) m = some Q → ∃ V, K V ∧ Q = stem++V := by
    intro K f U Q m h k e
    obtain ⟨V,a,g⟩ := f U h
    have e' := g k
    unfold rawStep at e
    rw [k] at e
    dsimp only at e
    split at e
    · exact ⟨V,a,Option.some.inj (e.symm.trans e')⟩
    · cases e
  rcases eq_or_ne c .tree with rfl|t
  · rintro P Q m ⟨U,rfl,h⟩ k e
    obtain ⟨V,a,rfl⟩ := go tree_five U Q m h k e
    exact ⟨V,rfl,a⟩
  · refine (call_iff t .M).mpr fun U Q m b k e => ?_
    obtain ⟨V,a,rfl⟩ := go (blo_five c) U Q m b k e
    exact (gen_iff t).mpr (.leaf (raw_call_valid (blo_root b).valid e) (.inr (.inr ⟨V,rfl,a⟩)))

/-- The answers of `ans`, with yes for rule 5. Open (`none`): rule 4 for `OrdK` and `OrdC`. -/
def ans5 : Cla → Op → Option Bool
  | _, .trans => some true
  | c, o => ans c o
/-- **The table**: 54 of 56 answers, all proved. -/
theorem class_closed5 (c : Cla) (o : Op) (b : Bool) (h : ans5 c o = some b) : o.Closed c.In ↔ b = true := by
  cases o with
  | trans => cases c <;> (cases h; exact iff_of_true (trans_in _) rfl)
  | _ => exact class_closed c _ b h
theorem ans5_open (c : Cla) (o : Op) : ans5 c o = none ↔ o = .limit ∧ (c = .ordK ∨ c = .ordC) := by revert c o; decide

/-! ## Reading down to the first limit tape -/

/-- Every call by the rules 2, 3 and 5 stays in the class. -/
theorem unary_in {c : Cla} (h : c.In P) (w : Unary P Q) : c.In Q := by
  by_cases m : Raw.case P = .M
  · exact trans_in c P Q 0 h m (Joint.unary_step w)
  · exact call_low w m h
/-- **Reading a tape down without rule 4 never leaves the class.** -/
theorem down_in {c : Cla} (h : c.In P) (w : Relation.ReflTransGen Unary P Q) : c.In Q := by
  induction w with
  | refl => exact h
  | tail _ u ih => exact unary_in ih u
theorem unary_ex (r : Ranked P) (k : ¬ (Raw.case P = .limit ∨ Raw.case P = .zero)) : ∃ Q, Unary P Q := by
  obtain ⟨x,r⟩ := r
  cases c : Raw.case P with
  | zero => exact absurd (.inr c) k
  | limit => exact absurd (.inl c) k
  | del => exact ⟨_,.inl ⟨c,rfl⟩⟩
  | successor => exact ⟨_,.inr (.inr ⟨c,rfl⟩)⟩
  | M => obtain ⟨Q,e,_⟩ := rank_m c r; exact ⟨Q,.inr (.inl ⟨c,e⟩)⟩
/-- **Every tape of the class runs by calls with one result to a limit tape of the class or to a tape without calls in it.** -/
theorem first_limit {c : Cla} (h : c.In P) : ∃ Q, Relation.ReflTransGen Unary P Q ∧ c.In Q ∧ (Raw.case Q = .limit ∨ Raw.case Q = .zero) := by
  obtain ⟨x,r⟩ := ranked_in h
  have acc := raw_calls_accessible r
  clear r
  induction acc with
  | intro P _ ih =>
    by_cases k : Raw.case P = .limit ∨ Raw.case P = .zero
    · exact ⟨P,.refl,h,k⟩
    · obtain ⟨Q,w⟩ : ∃ Q, Unary P Q := unary_ex (ranked_in h) k
      obtain ⟨R,a,b,d⟩ := ih Q ⟨0,Joint.unary_step w⟩ (unary_in h w)
      exact ⟨R,Relation.ReflTransGen.head w a,b,d⟩
/-- **A class is closed under all calls exactly if it is closed under rule 4.** -/
theorem safe_all4 (c : Cla) : (∀ P, c.In P → Safe c P) ↔ Op.Closed c.In .limit := (safe_all c).trans (and_iff_left (trans_in c))
/-- Five classes are not closed under all calls; for `OrdK` and `OrdC` the question is rule 4 over blocks. -/
theorem not_safe {c : Cla} (h : c ≠ .ordK ∧ c ≠ .ordC) : ¬ ∀ P, c.In P → Safe c P := fun s =>
  absurd ((class_closed c .limit false (by cases c <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2)).mp ((safe_all4 c).mp s)) (by decide)
theorem unary_reach (w : Relation.ReflTransGen Unary P Q) : Reaches P Q := by
  unfold Reaches
  induction w with
  | refl => exact .refl
  | tail _ u ih => exact Relation.ReflTransGen.head ⟨0,Joint.unary_step u⟩ ih
/-- A walk is made of calls with one result, or it uses a limit call after such calls. -/
theorem reach_split {S : Pat} (r : Reaches P S) : Relation.ReflTransGen Unary P S ∨ ∃ Q R m, Relation.ReflTransGen Unary P Q ∧ Raw.case Q = .limit ∧ rawStep Q m = some R ∧ Reaches R S := by
  unfold Reaches at r
  induction r with
  | refl => exact .inl .refl
  | @tail A B _ st ih =>
    obtain ⟨m,e⟩ := st
    by_cases k : Raw.case B = .limit
    · exact .inr ⟨B,A,m,.refl,k,e,by assumption⟩
    · have z : m = 0 := by
        by_contra n
        unfold rawStep at e
        cases h : Raw.case B <;> rw [h] at e <;> simp only [if_neg n] at e <;> first | cases e | exact k h
      subst z
      rcases ih with u|⟨Q,R,j,u,k',e',r'⟩
      · exact .inl (.head (unary_of k e) u)
      · exact .inr ⟨Q,R,j,.head (unary_of k e) u,k',e',r'⟩
/-- A tape is safe exactly if the results of its limit calls after unary calls are. -/
theorem safe_step {c : Cla} (h : c.In P) : Safe c P ↔ ∀ Q R m, Relation.ReflTransGen Unary P Q → Raw.case Q = .limit → rawStep Q m = some R → Safe c R := by
  constructor
  · intro s Q R m w _ e S r
    have x : Reaches Q R := Relation.ReflTransGen.single ⟨m,e⟩
    exact s S ((unary_reach w).trans (x.trans r))
  · intro f S r
    rcases reach_split r with u|⟨Q,R,m,u,k,e,r'⟩
    · exact down_in h u
    · exact f Q R m u k e S r'

/-! ## Rule 5 and the completion -/

/-- **Over a block the completion changes nothing**: all changes of rule 5 are made in the copy. -/
theorem completed_blo {c : Cla} (h : Blo c U) : completed (stem++U) = stem++U := completed_eq (blo_root h).stable
/-- **Rule 5 keeps all rows of a tape over a block but the last one.** -/
theorem five_prefix {c : Cla} (h : Blo c U) (e : M (stem++U) = some Q) : (stem++U).dropLast <+: Q := RawStablePrefixAccess.M_keeps_stable_prefix (blo_root h).valid (blo_root h).stable e
/-- The call of `compP` by rule 5: the last row is replaced by a copy. -/
def compM : Pat := base ++ [([1,2,3,4],1),([0,1,2,3,4,5],2),([4,5,6],1),([4,5,6,7],1),([5,6,7,8],1)]
theorem compM_call : Raw.case compP = .M ∧ copied compP = some compM ∧ M compP = some compM := by decide +kernel
/-- **Rule 5 against the completion**, at the same tape `compP`: in every class but the recursive one, rule 5 leads to `compM` in the class, and the completion of `compP` itself is not even in `OrdA`. -/
theorem comp_trans {c : Cla} (t : c ≠ .tree) : c.In compP ∧ c.In compM ∧ ¬ c.In (completed compP) := by
  have h : c.In compP := sub_in .ordZ c (by cases c <;> first | rfl | exact absurd rfl t) compP_in
  exact ⟨h,trans_in c _ _ 0 h compM_call.1 (by rw [rawStep,compM_call.1]; exact compM_call.2.2),fun i => compP_out (sub_in c .ordA (by cases c <;> rfl) i)⟩
/-- Rule 5 completes the copy, not the tape. -/
theorem m_completed : M P = (copied P).map completed := rfl
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
