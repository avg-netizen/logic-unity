import LogicUnity.CrossRepo.BOReactivatedBridge
import LogicUnity.CrossRepo.BOStageMatchedRanks

/-!
The inner BO block uses AstraA3's ordinary word at address 8. Relabel only
the emitted suffix, replacing the three base names by 3,4,5. High requests and
expansion steps commute with this change. An exposed relabeled node
copies row four, producing an ordinary limit, even in the root case.
-/
namespace LogicUnity.CrossRepo.ParamChildBlock
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy
open RawFrozenSuffixCopy BOGainLimit BOGainMultiplication
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Applied only to the emitted suffix. No injectivity outside its support is assumed. -/
def renameBase (x : ℕ) := if x < 3 then x+3 else x
def relabel (D : Pat) := D.map (mapRow renameBase)
def original (D : Pat) := compact 1 ++ D
def relocated (D : Pat) := original (relabel D)

theorem original_length (D : Pat) : (original D).length = 7+D.length := List.length_append
theorem relocated_length (D : Pat) : (relocated D).length = 7+D.length := by
  rw [relocated,original_length,relabel,List.length_map]

def Above (r : Row × ℕ) := ∀ x ∈ r.1, 8 ≤ x

private theorem unchanged {r : Row × ℕ} (h : Above r) : mapRow renameBase r = r := by
  have e : r.1.map renameBase = r.1 := List.map_congr_left (g:=id) (by
    intro x hx
    have := h x hx
    simp [renameBase,show ¬x<3 by omega]) |>.trans (List.map_id _)
  exact Prod.ext e rfl

theorem snoc (D : Pat) (r : Row × ℕ) :
    relocated (D++[r]) = relocated D ++ [mapRow renameBase r] := by
  simp [relocated,original,relabel,List.append_assoc]

private theorem throughOpt {α β : Type} {f : α → Option β} {g : α → α} {h : β → β}
    (comm : ∀ x y, f x = some y → f (g x) = some (h y))
    {L : List α} {T : List β} (ok : optMap f L = some T) :
    optMap f (L.map g) = some (T.map h) := by
  induction L generalizing T with
  | nil => simp [optMap] at ok; subst T; rfl
  | cons x xs ih =>
    cases e : f x <;> cases d : optMap f xs <;> simp [optMap,e,d] at ok
    subst T
    simp [optMap,comm _ _ e,ih d]

private theorem throughEntry {r : Row × ℕ} {n : ℕ} (v : RowAt n r) (hi : Above r)
    (x y : ℕ) (e : apEntry r.1 r.2 x = some y) :
    apEntry r.1 r.2 (renameBase x) = some (renameBase y) := by
  have high : High r.1 := fun a ha => le_trans (by decide : 3≤8) (hi a ha)
  by_cases low : x < 3
  · have xy := Option.some.inj ((keep_low v high low).symm.trans e)
    subst y
    have head : 8 ≤ r.1.headD 0 := by
      rw [head_getD,List.getD_eq_getElem _ _ (by have := v.nontrivial; omega)]
      exact hi _ (List.getElem_mem _)
    have cut : 8 ≤ fromEnd r.1 (r.2+1) := by
      rw [fromEnd,List.getD_eq_getElem _ _ (by have := v.step_fits; omega)]
      exact hi _ (List.getElem_mem _)
    rw [renameBase,if_pos low,apEntry,if_neg (by omega),if_pos (by omega)]
  · have hy := sends_high v high (by omega) e
    simpa [renameBase,low,show ¬y<3 by omega] using e

private theorem throughRow {r : Row × ℕ} {n : ℕ} (v : RowAt n r) (hi : Above r)
    (x y : Row × ℕ) (e : remap r x = some y) :
    remap r (mapRow renameBase x) = some (mapRow renameBase y) := by
  unfold remap ap at e ⊢
  split at e
  · contradiction
  next no =>
    rw [if_neg no]
    cases m : optMap (apEntry r.1 r.2) x.1 <;> simp [m] at e
    subst y
    simp [mapRow,throughOpt (throughEntry v hi) m]

/-- Copy locally above the seam, retaining even the relabeled fields in
    the materialized source. This covers both M requests and Estep tags. -/
theorem throughCopy {D B : Pat} {r : Row × ℕ}
    (v : RowAt (7+D.length+1) r) (hi : Above r)
    (e : copied (original D ++ [r]) = some (original B)) :
    copied (relocated D ++ [r]) = some (relocated B) := by
  have lo : 8 ≤ cutLo r := by
    rw [cutLo,fromEnd,List.getD_eq_getElem _ _ (by have := v.step_fits; omega)]
    exact hi _ (List.getElem_mem _)
  have safe : ¬(r.1.length < r.2+2 ∨ cutLo r < 1) := by have := v.step_fits; omega
  have form (L : Pat) :
      copied (original L ++ [r]) =
        (optMap (remap r) (((L++[r]).drop (cutLo r-8)).take (cutHi r-cutLo r))).map
          (fun W => original (L++W)) := by
    rw [copied,if_neg (by rw [List.length_append,original_length];omega),List.getLast?_concat]
    change copiedWith _ _ _ = _
    unfold cutLo at safe
    rw [copiedWith,if_neg safe,List.dropLast_concat]
    have d : ((original L ++ [r]).drop (cutLo r-1)) = (L++[r]).drop (cutLo r-8) := by
      rw [original,List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by
        change 7 ≤ cutLo r-1; omega),List.nil_append]
      rw [show cutLo r-1-(compact 1).length=cutLo r-8 by change cutLo r-1-7=_;omega]
    simp only [cutLo] at d
    rw [d]
    simp only [original,List.append_assoc]
    rfl
  rw [form] at e
  obtain ⟨W,w,u⟩ := Option.map_eq_some_iff.mp e
  have eq : D++W=B := List.append_cancel_left u
  subst B
  rw [relocated,relocated,form]
  have k := throughOpt (throughRow v hi) w
  simp only [List.map_take,List.map_drop,List.map_append,List.map_singleton,unchanged hi] at k
  simp only [relabel,List.map_append,k,Option.map_some]

private theorem iterate {a : ℕ} (ha : 8 ≤ a) (m : ℕ) {D B : Pat}
    (le : a ≤ (original D).length) (e : Eiter a m (original D) = some (original B)) :
    Eiter a m (relocated D) = some (relocated B) := by
  induction m generalizing D with
  | zero =>
    have eq : D=B := List.append_cancel_left (Option.some.inj e)
    subst B; rfl
  | succ m ih =>
    obtain ⟨Q,step,rest⟩ := Option.bind_eq_some_iff.mp e
    have pre := RawPersistentPrefix.copied_preserves step
    rw [List.dropLast_concat] at pre
    obtain ⟨C,rfl⟩ := (List.prefix_append (compact 1) D).trans pre
    have next : Estep a (relocated D) = some (relocated C) := by
      unfold Estep at step ⊢
      rw [original_length] at step le
      rw [relocated_length]
      exact throughCopy (expansionTag_at le) (by
        intro x hx
        simp at hx
        omega) step
    rw [Eiter,next,Option.bind_some]
    exact ih (le.trans pre.length_le) rest

inductive Shape : Row × ℕ → Prop
  | high {r} : Above r → Shape r
  | node (p j : ℕ) : (p=0 ∨ 8≤p) → 8≤j → Shape (nodeRow p j)

def Ready (z : Zone) (e : Regs) : Prop :=
  match z with
  | .roots => e.p = 0
  | .kids => 8 ≤ e.p
  | .items => 8 ≤ e.p ∧ 8 ≤ e.q
  | .forest => 8 ≤ e.p ∧ 8 ≤ e.q ∧ 8 ≤ e.r
  | .body => 8 ≤ e.p ∧ 8 ≤ e.q ∧ 8 ≤ e.r ∧ 8 ≤ e.s

private theorem shaped (t : Term z) (e : Regs) (j : ℕ) (he : Ready z e) (hj : 8≤j) :
    ∀ r ∈ t.word.emit e j, Shape r := by
  induction t generalizing j e with
  | nil => simp [Term.word,Word.empty]
  | @node z i k hi hk =>
    simp only [Term.word,Word.join,Word.headed,Tag.down,Tag.row,List.mem_append,List.mem_cons]
    intro r hr
    rcases hr with m | rfl | m
    · exact hi _ _ he hj _ m
    · apply Shape.node _ _ _ (by omega)
      cases z <;> simp_all [Ready]
    · refine hk _ _ ?_ (by omega) _ m
      cases z <;> simp_all [Zone.under,Ready] <;> omega
  | unit i l hi hl | mark i l hi hl =>
    simp only [Term.word,Word.join,Word.headed,Tag.down,Tag.row,List.mem_append,List.mem_cons]
    intro r hr
    rcases hr with m | rfl | m
    · exact hi _ _ he hj _ m
    · apply Shape.high
      simp [Above]; simp [Ready] at he; omega
    · exact hl _ _ (by simp [Ready] at he ⊢; omega) (by omega) _ m
  | copy b hb =>
    simp only [Term.word,Word.join,Word.headed,Tag.row,Word.empty,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false]
    intro r hr
    rcases hr with m | rfl
    · exact hb _ _ he hj _ m
    · apply Shape.high
      simp [Above]; simp [Ready] at he; omega

def suffix (t : Roots) := t.word.emit emptyRegs 8
def read (t : Roots) := relocated (suffix t)
private def cursor : Cursor := ⟨(compact 1).drop 2,emptyRegs⟩
private theorem orig (t : Roots) : cursor.read t = original (suffix t) := by
  rw [Cursor.read_eq]; rfl
private theorem placed : Placed .roots .nil cursor :=
  ⟨by change 0<8 ∧ 0<8 ∧ 0<8 ∧ 0<8; decide, by simp, by simp, by simp, by simp⟩
private theorem stable (t : Roots) : Stable (original (suffix t)) := by
  rw [← orig]; exact t.stable placed (compact_stable 1)

private theorem old_stop {P : Pat} {r : Row × ℕ} (lt : gapLo r < gapHi r)
    (big : 8 ≤ gapLo r) (tr : Triv P r) : predecessor P (gapHi r) ≤ gapLo r := by
  change ((chainXs P (gapLo r) (gapHi r) (gapHi r)).drop 1).dropLast=[] at tr
  rw [chain_head _ lt] at tr
  change (chainXs P (gapLo r) (gapHi r-1) (predecessor P (gapHi r))).dropLast=[] at tr
  by_contra! go
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show gapHi r-1≠0 by omega)
  rw [hk,chainXs,if_pos go] at tr
  have ne := chain_nonempty P (gapLo r) k (predecessor P (predecessor P (gapHi r)))
  change ([predecessor P (gapHi r)] ++ chainXs P (gapLo r) k (predecessor P (predecessor P (gapHi r)))).dropLast = [] at tr
  rw [List.dropLast_append_of_ne_nil ne] at tr
  contradiction

private theorem pred {D : Pat} (v : Valid (relocated D)) (tail : Pat) {x : ℕ}
    (big : 8 ≤ x) (bound : x ≤ (relocated D).length) :
    predecessor (relocated D ++ tail) x = renameBase (predecessor (original D) x) := by
  have idx : x-1 < (relocated D).length := by omega
  have idx' : x-1 < (original D).length := by rw [relocated_length] at bound; rw [original_length]; omega
  have eq : (relocated D)[x-1] = mapRow renameBase (original D)[x-1] := by
    have h : (compact 1).length ≤ x-1 := by change 7≤_; omega
    simp only [relocated,original,relabel,List.getElem_append_right h,List.getElem_map]
  have len := (v.rows _ idx).nontrivial
  rw [eq] at len
  simp only [mapRow,List.length_map] at len
  rw [predecessor,predecessor,List.getD_eq_getElem _ _ (by simp;omega),
      List.getElem_append_left idx,eq,List.getD_eq_getElem _ _ idx']
  exact fromEnd_map _ _ (by decide) len

private theorem guarded (t : Roots) : ∀ r ∈ suffix t, Shape r :=
  shaped t _ _ rfl (by decide)

/-- Suitable high rows still stop after one predecessor. For a relocated
    root, the lookup is instead the literal stub at address 5. -/
theorem read_stable (t : Roots) (v : Valid (read t)) : Stable (read t) := by
  intro tail r mem ok
  rcases List.mem_append.mp mem with left|right
  · rw [read,relocated,original,List.append_assoc]
    exact compact_stable 1 _ _ left ok
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp right
  cases guarded t s m with
  | node p j hp hj =>
    rcases hp with rfl|hp
    · have eq : mapRow renameBase (nodeRow 0 j) = rooted j := by
        simp [mapRow,renameBase,nodeRow,rooted,show ¬j<3 by omega,show ¬j+1<3 by omega]
      rw [eq]
      apply triv_T _ (by decide)
      rw [read,relocated,original,List.append_assoc]; rfl
    · simp [suitable,mapRow,nodeRow,show p≠0 by omega] at ok
  | high h =>
    rw [unchanged h] at ok ⊢
    have ms : s ∈ read t := by rwa [unchanged h] at mem
    obtain ⟨i,il,eq⟩ := List.getElem_of_mem ms
    have row : RowAt (i+1) s := eq ▸ v.rows i il
    obtain ⟨lt,bound,_⟩ := gap_bounds row ok
    have big : 8 ≤ gapLo s := by
      rw [gapLo,List.getD_eq_getElem _ _ (by have := row.step_fits;omega)]
      exact h _ (List.getElem_mem _)
    have tr : Triv (original (suffix t)) s := by
      simpa using stable t [] s (List.mem_append_right _ m) ok
    have stop := old_stop lt big tr
    apply triv_of_predecessor lt
    rw [read,pred v tail (by omega) (by change gapHi s ≤ (read t).length;omega)]
    unfold renameBase; split <;> omega

def header (p j : ℕ) : Row × ℕ :=
  if p = 0 then rooted j else ([3,4,5,p,j,j+1],3)

theorem relabel_node {p j : ℕ} (hp : p=0 ∨ 8≤p) (hj : 8≤j) :
    mapRow renameBase (nodeRow p j) = header p j := by
  rcases hp with rfl|hp
  · simp [mapRow,nodeRow,header,rooted,renameBase,show ¬j<3 by omega,show ¬j+1<3 by omega]
  · simp [mapRow,nodeRow,header,renameBase,show p≠0 by omega,show ¬p<3 by omega,
      show ¬j<3 by omega,show ¬j+1<3 by omega]

/-- The two cases copy exactly row 4. In the root case the new pointer is 5. -/
theorem expose {P : Pat} (pre : stem4 <+: P) (st : Stable P)
    (p j : ℕ) :
    Raw.case (P ++ [header p j]) = .M ∧
    M (P ++ [header p j]) = some (P ++ [nodeRow (if p=0 then 5 else p) j]) := by
  obtain ⟨D,rfl⟩ := pre
  let A := base ++ [nodeRow 0 3]
  let b := nodeRow 3 4
  have cp : copied (stem4++D++[header p j]) =
      some (stem4++D++[nodeRow (if p=0 then 5 else p) j]) := by
    change copied (A++[b]++D++[header p j]) = some (A++[b]++D++[_])
    by_cases hp : p=0
    · rw [if_pos hp,header,if_pos hp]
      apply copied_block (pre:=A) (blk:=[b]) (mid:=D) (t:=(rooted j).1) (l:=2)
        (by change 4≤5;decide) rfl rfl (by simp [A,base];omega)
      simp [b,nodeRow,rooted,ap,apEntry,optMap,fromEnd,List.getD]
    · rw [if_neg hp,header,if_neg hp]
      apply copied_block (pre:=A) (blk:=[b]) (mid:=D) (t:=[3,4,5,p,j,j+1]) (l:=3)
        (by change 5≤6;decide) rfl rfl (by simp [A,base];omega)
      simp [b,nodeRow,hp,ap,apEntry,optMap,fromEnd,List.getD]
  have len : 2 ≤ (stem4++D).length := by rw [List.length_append]; change 2≤4+_; omega
  refine ⟨?_,M_of_triv cp ?_⟩
  · rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),cp,
        if_neg (by simp),kind_concat (by omega)]
    unfold header; split <;> simp [rooted]
  · have s := stable_append_unsuitable (r:=nodeRow (if p=0 then 5 else p) j) st
      (by by_cases hp : p=0 <;> simp [hp,nodeRow,suitable])
    simpa using s []

private theorem starts (D : Pat) : stem4 <+: relocated D :=
  (List.prefix_append stem4 ([stub 5]++pairs 6 1)).trans (List.prefix_append (compact 1) (relabel D))

private theorem ending {t : Roots} (ne : t ≠ .nil) :
    ∃ D r, suffix t = D++[r] ∧ Shape r := by
  rcases RawTransientClosure.nil_or_last (suffix t) with e|⟨D,r,e⟩
  · have z := congrArg List.length e
    rw [suffix,Word.len,Term.word_size] at z
    cases t <;> simp [Term.width] at ne z
  · exact ⟨D,r,e,guarded t r (by rw [e];simp)⟩

private theorem high_kind {P : Pat} (len : 2≤P.length) {r : Row × ℕ} (hi : Above r) :
    kind (P++[r]) = .M := by
  obtain ⟨s,l⟩ := r
  have ne : s.take 3 ≠ [0,1,2] := by
    intro eq
    have h := hi 0 (List.mem_of_mem_take (by rw [eq];simp : 0 ∈ s.take 3))
    omega
  rw [kind_concat (by omega),if_neg (by simp [ne]),if_neg (by simp [ne])]

theorem move {t u : Roots} (h : Term.Move .nil t u) (v : Valid (read t)) :
    Raw.case (read t) = .M ∧ M (read t) = some (read u) := by
  obtain ⟨k,cp⟩ := h.raw_copy placed
  obtain ⟨D,r,e,sh⟩ := ending (t:=t) (by rintro rfl;cases h)
  rw [orig,orig,e,original,← List.append_assoc] at cp
  rw [orig,e,original,← List.append_assoc] at k
  rw [read,e,snoc] at v ⊢
  cases sh with
  | node p j =>
    obtain ⟨X,eq⟩ := ((compact_valid 1).starts.trans (List.prefix_append (compact 1) D))
    rw [←eq,case_node] at k
    split at k <;> contradiction
  | high hi =>
    rw [unchanged hi] at v ⊢
    have row := RawAffineTransient.rowAt_last v
    rw [relocated_length] at row
    have cp' : copied (relocated D++[r]) = some (read u) := throughCopy row hi cp
    have st := read_stable u (copied_valid v cp')
    have len : 2≤(relocated D).length := by rw [relocated_length];omega
    rw [Raw.case,if_neg (by simp;omega),cp',if_neg (by simp),high_kind len hi]
    exact ⟨rfl,M_of_triv cp' (by simpa using st [])⟩

theorem limit {t : Roots} {f} (h : Term.Lim t f) (v : Valid (read t)) :
    ∃ Q, Raw.case (read t) = .M ∧ M (read t) = some Q ∧ Raw.case Q = .limit ∧
      ∀ m, E Q m = some (read (f m)) := by
  obtain ⟨k,ex⟩ := h.raw cursor placed.bound
  obtain ⟨D,r,e,sh⟩ := ending (t:=t) (by rintro rfl;cases h)
  have st := read_stable t v
  rw [orig,e,original,← List.append_assoc] at k
  rw [read,e,snoc] at v st ⊢
  cases sh with
  | high hi =>
    rw [Raw.case,high_kind (by change 2≤(original D).length;rw [original_length];omega) hi] at k
    split_ifs at k
  | node p j hp hj =>
    obtain ⟨X,eq⟩ := ((compact_valid 1).starts.trans (List.prefix_append (compact 1) D))
    rw [←eq,case_node] at k
    have nz : p≠0 := by rintro rfl; contradiction
    have big := hp.resolve_left nz
    rw [relabel_node hp hj] at v st ⊢
    obtain ⟨kind,mv⟩ := expose (starts D) (RawStableFrontier.stable_prefix v st
      (List.prefix_append ..)) p j
    rw [if_neg nz] at mv
    refine ⟨_,kind,mv,?_,?_⟩
    · obtain ⟨Y,ey⟩ := (compact_valid 1).starts.trans (List.prefix_append (compact 1) (relabel D))
      change Raw.case ((compact 1++relabel D)++_) = _
      rw [←ey,case_node,if_neg nz]
    · intro m
      have old := ex m
      rw [orig,orig,e,original,←List.append_assoc,nodeRow,if_neg nz,E_concat] at old
      rw [nodeRow,if_neg nz,E_concat]
      have atp := RawAffineTransient.rowAt_last v
      have bound : p ≤ (relocated D).length := by
        rw [header,if_neg nz] at atp
        have inc := atp.increasing
        have own : j=(relocated D).length+1 := atp.own
        simp [Increasing] at inc
        omega
      rw [relocated_length] at bound
      exact iterate big m (by rw [original_length];exact bound) old

/-- The prefix acted on at a root leaf includes all earlier siblings. -/
def body (i : Roots) := [stub 5] ++ (pairs 6 1 ++ relabel (suffix i))
theorem body_eq (i : Roots) : read i = stem4 ++ body i := by
  simp only [read,relocated,original,body,← List.append_assoc]
  rfl

theorem body_iso (i : Roots) : Isolated (body i) := by
  have start : Isolated ([stub 5]++pairs 6 1) := by
    intro r m
    apply Shell.high
    simp [pairs,BOGainLimit.pair] at m
    rcases m with rfl|rfl|rfl <;> simp [High,stub,rooted]
  rw [body,←List.append_assoc]
  apply isolated_append start
  intro r m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  apply Shell.high
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  unfold renameBase; split <;> omega

theorem leaf (i : Roots) (v : Valid (read i)) :
    Raw.case (read (.node i .nil)) = .M ∧
    M (read (.node i .nil)) = some (BOReactivatedBridge.p5 (body i)) := by
  have a : (read i).length+1 = 8+i.word.size := by
    rw [read,relocated_length,suffix,Word.len]; omega
  have eq : suffix (.node i .nil) = suffix i ++ [nodeRow 0 (8+i.word.size)] := rfl
  have w : read (.node i .nil) = read i ++ [header 0 (8+i.word.size)] := by
    rw [read,eq,snoc,relabel_node (.inl rfl) (by omega)];rfl
  rw [w,←a]
  have m := expose (starts (suffix i)) (read_stable i v) 0 ((read i).length+1)
  change _ ∧ _ = some (stem4++body i++[nodeRow 5 ((stem4++body i).length+1)])
  rw [←body_eq];exact m

/-- After the one M of 'leaf', E repeats all siblings, including their
    translated owner references. The rank convention uses m+1. -/
theorem leaf_expansion (i : Roots) (v : Valid (read i)) (m : ℕ) :
    E (BOReactivatedBridge.p5 (body i)) m =
      some (stem4 ++ RawTransientClosure.copies 5 (body i) (2^m)) := by
  have pos : 0 < (body i).length := by simp [body]
  have bd := RawReplicaSweep.valid_suffix_bounds v (body_eq i) (show stem4.length+1=5 from rfl)
  change E (stem4++body i++[nodeRow 5 ((stem4++body i).length+1)]) m = _
  simpa only [RawTransientClosure.layout_copies 5 (body i) pos bd] using
    (LogicUnity.Lanes.AstraA6.BlockAmplification.E_suffix (U:=stem4) (B:=body i)
      (h:=5) rfl (by decide) pos bd ((stem4++body i).length+1) m)

/-- This premise can use the whole syntax of the prefix. -/
def LeafStep (F : O → O) : Prop :=
  ∀ (i : Roots) {ρ σ : O}, Valid (read i) → HasRankRaw (read i) ρ → F i.eval.val ≤ ρ →
    HasRankRaw (BOReactivatedBridge.p5 (body i)) σ → F (i.eval.val+1) ≤ σ

private theorem child_valid {P Q : Pat} {m : ℕ} (v : Valid P) (k : Raw.case P=.limit)
    (e : E P m=some Q) : Valid Q := by
  obtain ⟨B,b,vb⟩ := limit_E_total v k m
  exact Option.some.inj (b.symm.trans e) ▸ vb

/-- Induct on the original evaluation and transient delay. Rank existence
    and validity are passed down along actual calls and stable prefixes. -/
theorem rank_append_normal {F : O → O} (nf : Order.IsNormal F)
    (zero : F 0 ≤ BOCutSeries.gain 1) (step : LeafStep F)
    (t : Roots) {σ : O} (v : Valid (read t)) (h : HasRankRaw (read t) σ) :
    F t.eval.val ≤ σ := by
  have plain : Term.Plain .roots := by simp [Term.Plain]
  suffices H : ∀ α : O, ∀ n : ℕ, ∀ x : Roots, x.eval.val = α → x.delay 0 = n →
      ∀ {β : O}, Valid (read x) → HasRankRaw (read x) β → F x.eval.val ≤ β from
    H _ _ _ rfl rfl v h
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hv hd β vx hx
      rcases Term.classify .nil x with rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
      · exact zero.trans_eq (hasRankRaw_unique (compact_rank 0) hx)
      · have val := Term.node_leaf_val i
        have lt : i.eval.val < α := hv ▸ val ▸ lt_add_one _
        have pre : read i <+: read (.node i .nil) := by
          change read i <+: relocated (suffix i ++ [nodeRow 0 (8+i.word.size)])
          rw [snoc];exact List.prefix_append ..
        have vi := vx.prefix ((compact_valid 1).starts.trans (List.prefix_append ..)) pre
        obtain ⟨ρ,_,hr⟩ := below_prefix (read_stable i vi) vi.base_len pre hx
        obtain ⟨kind,mv⟩ := leaf i vi
        obtain ⟨σ,le,hs⟩ := below_M kind mv hx
        rw [val]
        exact (step i vi hr (ihα _ lt _ i rfl rfl vi hr) hs).trans le
      · obtain ⟨kind,mv⟩ := move hm vx
        obtain ⟨σ,le,hs⟩ := below_M kind mv hx
        have eq := hm.agree.1 plain
        have less : u.delay 0 < n := by
          have d := hm.decreases
          change u.delay 0+1 = x.delay 0 at d
          omega
        rw [eq]
        exact (ihn _ less u (eq.symm.trans hv) rfl (M_valid vx mv) hs).trans le
      · obtain ⟨Q,kind,mv,k,ex⟩ := limit hl vx
        obtain ⟨σ,le,hs⟩ := below_M kind mv hx
        have conv := hl.converges.1 plain
        rw [← (conv.map nf).2]
        apply Ordinal.iSup_le
        intro m
        obtain ⟨ρ,l,r⟩ := below_E m k (ex (m+1)) hs
        exact (ihα _ (hv ▸ conv.1 (m+1)) _ _ rfl rfl
          (child_valid (M_valid vx mv) k (ex (m+1))) r).trans (l.trans le)

def block := read (flatTerm 1) ++ [nodeRow 12 13]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem opening : moves 7 (compact 2) = some block := by decide

theorem block_E (m : ℕ) : E block m = some (read (flatTerm (2^m))) := by
  have old := childBlock_E (compact 1 |>.drop 2) 8 rfl m
  have e : E (original (suffix (flatTerm 1)) ++ [nodeRow 12 13]) m =
      some (original (suffix (flatTerm (2^m)))) := old
  rw [E_concat,fromEnd_nodeRow (by decide)] at e
  rw [block,E_concat,fromEnd_nodeRow (by decide)]
  exact iterate (by decide : 8 ≤ 12) m (by change 12 ≤ 12;decide) e

open LogicUnity.Lanes.AstraA6 Operators BOCutSeries

theorem gain_two_normal {F : O → O} (nf : Order.IsNormal F) (zero : F 0 ≤ gain 1)
    (step : LeafStep F) : F smallVeblenOrdinal ≤ gain 2 := by
  have valid : Valid block := valid_iff_syntax.mpr (by decide)
  have kind : Raw.case block = .limit := by decide
  obtain ⟨σ,le,rank⟩ := below_moves opening (compact_rank 1)
  rw [← candidate_eq_smallVeblenOrdinal,←dyadic_candidate,nf.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro m
  let d := 2^(m+1)
  have val : (flatTerm d).eval.val = predicted d :=
    hasRankRaw_unique (flatTerm d).rank (flat_rows d ▸ raw_flat d)
  obtain ⟨ρ,l,h⟩ := below_E m kind (block_E (m+1)) rank
  rw [← val]
  exact (rank_append_normal nf zero step _ (child_valid valid kind (block_E (m+1))) h).trans
    (l.trans le)

noncomputable def factor : O := (ω^ω)^ω
theorem factor_gt : 1 < factor :=
  one_lt_opow.mpr ⟨one_lt_opow.mpr ⟨one_lt_omega0,omega0_pos.ne'⟩,omega0_pos.ne'⟩

theorem factor_lt : factor < smallVeblenOrdinal := by
  rw [←candidate_eq_smallVeblenOrdinal,factor,←opow_mul]
  have lt : ω^ω < candidate := (Domination.small_iff _).mp (by simpa using Domination.sm_one.pow.pow)
  have two : (2:O) < ω := by simpa using natCast_lt_omega0 2
  have h : ω*ω < candidate := by
    have e : (ω:O)^(2:O)=ω*ω := by rw [show (2:O)=1+1 from one_add_one_eq_two.symm,opow_add_one,opow_one]
    rw [←e]
    exact ((isNormal_opow one_lt_omega0).strictMono two).trans lt
  exact ((isNormal_opow one_lt_omega0).strictMono h).trans_eq candidate_epsilon

theorem leaf_factor (i : Roots) {ρ σ : O} (v : Valid (read i)) (h : HasRankRaw (read i) ρ)
    (k : HasRankRaw (BOReactivatedBridge.p5 (body i)) σ) : ρ * factor ≤ σ := by
  have st := read_stable i v
  rw [body_eq] at v st h
  exact BOReactivatedBridge.reactivated_bridge_bound (D:=pairs 6 1 ++ relabel (suffix i))
    rfl v st (body_iso i) h k

theorem gain_two_square : smallVeblenOrdinal * smallVeblenOrdinal ≤ gain 2 := by
  have pos := (zero_lt_one.trans factor_gt).trans factor_lt
  let F : O → O := fun x => smallVeblenOrdinal * factor^x
  have nf : Order.IsNormal F := (isNormal_mul_right pos).comp (isNormal_opow factor_gt)
  have z : F 0 ≤ gain 1 := by simp [F,gain_one]
  have s : LeafStep F := by
    intro i ρ σ v h bound k
    rw [show F (i.eval.val+1) = F i.eval.val * factor by
      simp only [F,opow_add_one,mul_assoc]]
    exact (mul_le_mul_left bound _).trans (leaf_factor i v h k)
  exact ((isNormal_mul_right pos).monotone (right_le_opow _ factor_gt)).trans
    (gain_two_normal (F:=F) nf z s)

theorem beats_bridge : gain 1 * (ω^ω)^ω < gain 2 := by
  rw [gain_one]
  exact ((isNormal_mul_right ((zero_lt_one.trans factor_gt).trans factor_lt)).strictMono
    factor_lt).trans_le gain_two_square

/-- A precise restriction on the method. Increasing a uniform multiplier
    within (1,SVO) cannot improve the result of the iteration. -/
theorem small_factor_power {c : O} (one : 1 < c) (small : c < smallVeblenOrdinal) :
    c ^ smallVeblenOrdinal = smallVeblenOrdinal := by
  rw [←candidate_eq_smallVeblenOrdinal] at small ⊢
  have pr : IsPrincipal (· * ·) candidate := by
    simpa only [candidate_epsilon] using isPrincipal_mul_omega0_opow_opow candidate
  have cap : c * candidate ≤ candidate := by
    conv_lhs => rw [←dyadic_candidate]
    rw [(isNormal_mul_right (zero_lt_one.trans one)).map_iSup Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun _ => (pr small (predicted_lt_candidate _)).le
  refine le_antisymm ?_ (right_le_opow _ one)
  calc
    c ^ candidate ≤ (ω^c)^candidate := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = ω^(c*candidate) := (opow_mul ..).symm
    _ ≤ ω^candidate := (isNormal_opow one_lt_omega0).monotone cap
    _ = candidate := candidate_epsilon

/-- This bounds the certificate F, never the actual literal rank. -/
theorem multiplier_ceiling {F : O → O} (nf : Order.IsNormal F)
    (zero : F 0 ≤ smallVeblenOrdinal) {c : O} (one : 1 < c) (small : c < smallVeblenOrdinal)
    (step : ∀ a < smallVeblenOrdinal, F (a+1) ≤ F a * c) :
    F smallVeblenOrdinal ≤ smallVeblenOrdinal * smallVeblenOrdinal := by
  have pos := (zero_lt_one.trans one).trans small
  have bound (a : O) (ha : a ≤ smallVeblenOrdinal) : F a ≤ smallVeblenOrdinal * c^a := by
    induction a using Ordinal.limitRecOn with
    | zero => simpa using zero
    | add_one a ih =>
      have lt := (lt_add_one a).trans_le ha
      rw [opow_add_one,←mul_assoc]
      exact (step a lt).trans (mul_le_mul_left (ih lt.le) _)
    | limit a l ih =>
      apply (nf.le_iff_forall_le l).mpr
      intro b hb
      exact (ih b hb (hb.le.trans ha)).trans
        ((isNormal_mul_right pos).monotone ((isNormal_opow one).monotone hb.le))
  simpa only [small_factor_power one small] using bound _ le_rfl

open LogicUnity.Lanes.AstraA BOStageMatchedRanks RawLiteralReach

/-- A single fixed positive expansion already realizes the entire interval. -/
theorem first_child_square :
    ∃ P, E Named.bo 1 = some P ∧ ∀ a ≤ smallVeblenOrdinal * smallVeblenOrdinal,
      ∃ Q, Reaches P Q ∧ HasRankRaw Q a := by
  obtain ⟨P,_,hp,_⟩ := positive_child_ranks 0
  exact ⟨P,hp,fun a ha => (exact_child_spectrum 0 hp a).mpr (ha.trans gain_two_square)⟩

#print axioms expose
#print axioms leaf_expansion
#print axioms small_factor_power
#print axioms multiplier_ceiling
#print axioms first_child_square
#print axioms move
#print axioms limit
#print axioms leaf
#print axioms rank_append_normal
#print axioms gain_two_normal
#print axioms gain_two_square
#print axioms beats_bridge
end LogicUnity.CrossRepo.ParamChildBlock
