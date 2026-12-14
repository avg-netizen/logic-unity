import LogicUnity.CrossRepo.RawAffineTransient
import LogicUnity.CrossRepo.RawMinimalBadSpine

/-! Global reduction: a syntactic pointer shadow makes an affine M
one pure limit expansion followed by cutting a suffix. The shadow is
defined on rows without testing their current contexts. -/
namespace LogicUnity.CrossRepo.RawAffineProjection

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RawNodeProjection RawPointerAccessible RawAffineTransient
open LogicUnity.CrossRepo.RawTransientClosure RawStableFrontier RawMinimalBadSpine
open LogicUnity.CrossRepo.RawReplicaSweep CheckedRawCallOrder RawStableCopy RawInfiniteDichotomy

private def NodeTag (r : Row×ℕ) : Prop :=
  3 ≤ fromEnd r.1 3 ∧ r = nodeRow (fromEnd r.1 3) (fromEnd r.1 2)

private instance (r : Row×ℕ) : Decidable (NodeTag r) := inferInstanceAs (Decidable (_ ∧ _))

def shadowAddress (r : Row×ℕ) : ℕ :=
  if NodeTag r then fromEnd r.1 3 else if 3 ≤ cutLo r then cutLo r else 0

def shadowRow (r : Row×ℕ) : Row×ℕ :=
  let n := fromEnd r.1 2
  if n ≤ 2 then r else nodeRow (shadowAddress r) n

def shadow (P : Pat) : Pat := P.map shadowRow

@[simp] theorem shadow_length (P : Pat) : (shadow P).length = P.length := List.length_map ..

private theorem shadowAddress_allowed {r : Row×ℕ} {n : ℕ} (v : RowAt n r) :
    shadowAddress r = 0 ∨ (3 ≤ shadowAddress r ∧ shadowAddress r < n) := by
  unfold shadowAddress
  split
  · rename_i tag
    right
    refine ⟨tag.1,?_⟩
    rw [←v.own]
    exact fromEnd_strict v.increasing (by decide) (by decide) v.nontrivial
  · split
    · rename_i c3
      exact .inr ⟨c3,(cuts v).1.trans_le (cuts v).2⟩
    · exact .inl rfl

theorem shadow_row {r : Row×ℕ} {n : ℕ} (v : RowAt n r) : RowAt n (shadowRow r) := by
  unfold shadowRow
  rw [v.own]
  dsimp only
  split
  · exact v
  · exact node_row (by omega) (shadowAddress_allowed v)

theorem shadow_valid {P : Pat} (v : Valid P) : Valid (shadow P) := by
  refine ⟨?_,?_⟩
  · have e : shadow base=base := by decide
    rw [←e]
    exact v.starts.map shadowRow
  · intro i hi
    simp only [shadow,List.getElem_map]
    exact shadow_row (v.rows i (by simpa using hi))

theorem shadow_pure {P : Pat} (v : Valid P) : Pure (shadow P) := by
  rw [pure_rows (shadow_valid v)]
  intro i hi i2
  have h : i < P.length := by simpa using hi
  have row := v.rows i h
  exact ⟨shadowAddress P[i],shadowAddress_allowed row,by
    simp only [shadow,List.getElem_map,shadowRow,row.own,if_neg (by omega : ¬ i+1≤2)]⟩

private theorem shadowRow_node {a n : ℕ} (a3 : 3 ≤ a) (n3 : 3 ≤ n) :
    shadowRow (nodeRow a n) = nodeRow a n := by
  simp [shadowRow,shadowAddress,NodeTag,nodeRow,fromEnd,show a≠0 by omega,
    show ¬n≤2 by omega,a3]

private theorem shadowAddress_shift {b d : ℕ} (b3 : 3 ≤ b)
    (r : Row×ℕ) (atR : b ≤ fromEnd r.1 2) :
    shadowAddress (mapRow (sh b d) r) = sh b d (shadowAddress r) := by
  let f := sh b d
  let p := fromEnd r.1 3
  let n := fromEnd r.1 2
  have f0 : f 0=0 := if_pos (by omega)
  have lower (i : ℕ) : 3 ≤ f i ↔ 3 ≤ i := by
    change 3 ≤ sh b d i ↔ 3 ≤ i
    unfold sh
    split <;> omega
  have tag : NodeTag (mapRow f r) ↔ NodeTag r := by
    unfold NodeTag
    rw [mapped_fromEnd f f0,mapped_fromEnd f f0]
    change (3 ≤ f p ∧ mapRow f r=nodeRow (f p) (f n)) ↔
      (3 ≤ p ∧ r=nodeRow p n)
    rw [lower]
    apply and_congr_right
    intro h
    have move : mapRow f (nodeRow p n) = nodeRow (f p) (f n) :=
      mapped_node b3 atR (.inr h)
    rw [←move]
    exact (mapRow_injective (shift_mono ..)).eq_iff
  have cut : cutLo (mapRow f r) = f (cutLo r) := by
    unfold cutLo
    exact mapped_fromEnd f f0 r (r.2+2)
  change shadowAddress (mapRow f r) = f (shadowAddress r)
  unfold shadowAddress
  simp only [tag,mapped_fromEnd f f0,cut,lower]
  split
  · rfl
  · split <;> simp [f0]

theorem shadowRow_shift {b d : ℕ} (b3 : 3 ≤ b)
    (r : Row×ℕ) (atR : b ≤ fromEnd r.1 2) :
    shadowRow (mapRow (sh b d) r) = mapRow (sh b d) (shadowRow r) := by
  let f := sh b d
  let n := fromEnd r.1 2
  have f0 : f 0=0 := if_pos (by omega)
  have fn : f n=n+d := if_neg (by omega)
  have n3 : ¬n≤2 := by omega
  have n3' : ¬f n≤2 := by rw [fn]; omega
  have allowed : shadowAddress r=0 ∨ 3≤shadowAddress r := by
    unfold shadowAddress
    split
    · rename_i tag
      exact .inr tag.1
    · split
      · exact .inr ‹3 ≤ cutLo r›
      · exact .inl rfl
  change shadowRow (mapRow f r) = mapRow f (shadowRow r)
  unfold shadowRow
  rw [mapped_fromEnd f f0,if_neg n3',if_neg n3,shadowAddress_shift b3 r atR]
  exact (mapped_node b3 atR allowed).symm

private theorem shadow_shift {a d : ℕ} {B : Pat} (a3 : 3 ≤ a)
    (owns : ∀ r∈B,a ≤ fromEnd r.1 2) :
    shadow (B.map (mapRow (sh a d))) = (shadow B).map (mapRow (sh a d)) := by
  simp only [shadow,List.map_map]
  exact List.map_congr_left (fun r hr => shadowRow_shift a3 r (owns r hr))

private theorem shadow_copies {a : ℕ} {B : Pat} (a3 : 3 ≤ a)
    (owns : ∀ r∈B,a ≤ fromEnd r.1 2) (k : ℕ) :
    shadow (RawTransientClosure.copies a B k) = RawTransientClosure.copies a (shadow B) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,RawTransientClosure.copies,
      show shadow (RawTransientClosure.copies a B k ++ B.map (mapRow (sh a (B.length*k)))) =
        shadow (RawTransientClosure.copies a B k) ++ shadow (B.map (mapRow (sh a (B.length*k))))
          from List.map_append ..,
      ih,shadow_length]
    exact congrArg (RawTransientClosure.copies a (shadow B) k ++ ·) (shadow_shift a3 owns)

private theorem suffix_owns {Z : Pat} (v : Valid Z) {a : ℕ} (a0 : 0 < a) :
    ∀ r ∈ Z.drop (a-1), a ≤ fromEnd r.1 2 := by
  intro r hr
  obtain ⟨i,hi,ri⟩ := List.getElem_of_mem hr
  have p : a-1+i < Z.length := by simp only [List.length_drop] at hi; omega
  have tr := (v.rows (a-1+i) p).own
  rw [← List.getElem_drop (h:=hi),ri] at tr
  rw [tr]
  omega

private theorem shadow_snoc (Z : Pat) (r : Row×ℕ) :
    shadow (Z++[r]) = shadow Z++[shadowRow r] := List.map_append ..

theorem shadow_limit {P Q : Pat} {j : ℕ} (v : Valid P) (lim : case P = .limit)
    (go : rawStep P j = some Q) : rawStep (shadow P) j = some (shadow Q) := by
  obtain ⟨Z,a,rfl,a3,aZ⟩ := limit_node v lim
  have vz : Valid Z := by simpa using v.dropLast (by simp; omega)
  have run := node_step v a3 aZ j
  rw [go] at run
  have eq := Option.some.inj run
  rw [shadow_snoc,shadowRow_node a3 (by omega)]
  have sv := shadow_valid v
  rw [shadow_snoc,shadowRow_node a3 (by omega),←shadow_length Z] at sv
  rw [←shadow_length Z,node_step sv a3 (by simpa),eq]
  congr 1
  rw [show shadow (Z.take (a-1) ++ RawTransientClosure.copies a (Z.drop (a-1)) (2^(j+1))) =
    shadow (Z.take (a-1)) ++ shadow (RawTransientClosure.copies a (Z.drop (a-1)) (2^(j+1))) from List.map_append ..,
    shadow_copies a3 (suffix_owns vz (by omega))]
  simp [shadow,List.map_take,List.map_drop]

/-- An actual affine M is simulated by the first pure E child,
possibly cutting the unused rest of the duplicated suffix. -/
theorem shadow_affine_M {P Q : Pat} (v : Valid P) (st : Stable P) (mat : case P=.M)
    (aff : Affine P) (go : StepR rawStep Q P) : CutMove (shadow Q) (shadow P) := by
  obtain ⟨r,last,lw,acts⟩ := aff
  let Z := P.dropLast
  have whole : P=Z++[r] :=
    (List.dropLast_append_getLast? r (by rw [last]; simp)).symm
  have v' : Valid (Z++[r]) := whole ▸ v
  have st' : Stable (Z++[r]) := whole ▸ st
  have mat' : case (Z++[r])=.M := whole ▸ mat
  have go' : StepR rawStep Q (Z++[r]) := whole ▸ go
  have vZ : Valid Z := by simpa using v'.dropLast (case_nonzero_size v' (by simp [mat']))
  have ⟨lo,fit⟩ := (affine_snoc v').1 (whole ▸ (show Affine P from ⟨r,last,lw,acts⟩))
  let a := cutLo r
  let B := Z.drop (a-1)
  let C := spanRows Z r
  have c3 : 3 ≤ a := lo
  have aZ : a ≤ Z.length := by have h := cuts (rowAt_last v'); dsimp [a]; omega
  have row := rowAt_last v'
  have notNode : ¬NodeTag r := by
    intro t
    have shape : case (Z++[r])=.limit := by
      rw [t.2]
      exact RawCompleteReduction.terminal_limit vZ.starts t.1
    simp [mat'] at shape
  have shlast : shadowRow r = nodeRow a (Z.length+1) := by
    simp [shadowRow,shadowAddress,notNode,row.own,show ¬ Z.length+1≤2 by
      have := vZ.base_len; omega,lo,a]
  have sv := shadow_valid v'
  rw [shadow_snoc,shlast,←shadow_length Z] at sv
  have raw := node_step sv c3 (show a ≤ (shadow Z).length by simpa) 0
  have src : shadow P=shadow Z++[nodeRow a ((shadow Z).length+1)] := by
    rw [whole,shadow_snoc,shlast,shadow_length]
  have dropEq : shadow B = (shadow Z).drop (a-1) := by simp [shadow,B,List.map_drop]
  have head : (shadow Z).take (a-1) ++ shadow B = shadow Z := by
    rw [dropEq,List.take_append_drop]
  have depth : B.length=Z.length+1-a := by dsimp [B]; rw [List.length_drop]; omega
  have moved : rawStep (shadow P) 0 =
      some (shadow Z ++ (shadow B).map (mapRow (sh a B.length))) := by
    rw [src,raw]
    congr 1
    rw [←dropEq,
      show (2 : ℕ)^(0+1)=2 from rfl,
      show RawTransientClosure.copies a (shadow B) 2 =
        RawTransientClosure.copies a (shadow B) 1 ++
          (shadow B).map (mapRow (sh a ((shadow B).length*1))) from rfl,
      copies_one,Nat.mul_one,shadow_length,←List.append_assoc,head]
  have cIn : C <+: B := List.take_prefix ..
  have cv : ∀ s∈C, a ≤ fromEnd s.1 2 :=
    fun s mem => suffix_owns vZ (by omega) s (cIn.sublist.subset mem)
  have result : Q=child Z r := by
    obtain ⟨j,run⟩ := go'
    exact step_M mat' (affine_M v' st' lo fit) run
  have liftPre : shadow Q <+: shadow Z ++ (shadow B).map (mapRow (sh a B.length)) := by
    rw [result]
    change shadow (Z++C.map (mapRow (sh a (Z.length+1-a)))) <+: _
    rw [←depth,show shadow (Z++C.map (mapRow (sh a B.length))) =
      shadow Z++shadow (C.map (mapRow (sh a B.length))) from List.map_append ..,
      shadow_shift c3 cv]
    exact (List.prefix_append_right_inj _).mpr ((cIn.map shadowRow).map (mapRow (sh a B.length)))
  have vQ : Valid Q := by obtain ⟨_,run⟩ := go; exact raw_call_valid v run
  exact ⟨_,⟨0,moved⟩,liftPre,by simpa using vQ.base_len⟩

/-- Try one polynomial-size pure child. At a limit the exponent
is logarithmic in the proposed prefix length; a unary call uses zero. -/
def shadowIndex (P Q : Pat) : ℕ :=
  if case (shadow P)=.limit then Q.length.log2 else 0

def shadowFits (P Q : Pat) : Bool :=
  match rawStep (shadow P) (shadowIndex P Q) with
  | none => false
  | some R => decide (shadow Q <+: R)

theorem shadowFits_iff {P Q : Pat} (v : Valid P) (small : 2 ≤ Q.length) :
    shadowFits P Q = true ↔ CutMove (shadow Q) (shadow P) := by
  constructor
  · intro yes
    unfold shadowFits at yes
    split at yes
    · exact Bool.noConfusion yes
    · rename_i R run
      exact ⟨R,⟨shadowIndex P Q,run⟩,of_decide_eq_true yes,by simpa using small⟩
  · rintro ⟨T,⟨i,run⟩,pre,_⟩
    have vs := shadow_valid v
    by_cases c : case (shadow P)=.limit
    · let j := Q.length.log2
      obtain ⟨R,e,_⟩ := required_valid_call vs (i:=j) (by simp [needs,c])
      have idx : shadowIndex P Q=j := by simp [shadowIndex,c,j]
      have enough : Q.length ≤ R.length := by
        obtain ⟨Y,a,form,a3,aY⟩ := limit_node vs c
        have calcE := node_step (form ▸ vs) a3 aY j
        rw [←form,e] at calcE
        have endR := Option.some.inj calcE
        have pow : Q.length < 2^(j+1) := (Nat.log2_lt (by omega : Q.length≠0)).1 (by dsimp [j]; omega)
        have blk : 0 < (Y.drop (a-1)).length := by rw [List.length_drop]; omega
        rw [endR,List.length_append,RawTransientClosure.copies_len]
        exact pow.le.trans ((Nat.le_mul_of_pos_left _ blk).trans (Nat.le_add_left ..))
      have fits : shadow Q <+: R := by
        rcases le_total i j with le|ge
        · exact pre.trans (RawLimitCofinal.children_nested vs c le run e)
        · exact List.prefix_of_prefix_length_le pre
            (RawLimitCofinal.children_nested vs c ge e run) (by simpa using enough)
      simp [shadowFits,idx,e,fits]
    · have zero : i=0 := by
        cases h : case (shadow P) with
        | limit => contradiction
        | zero => simp [rawStep,h] at run
        | del | successor | M => exact (by simpa [rawStep,h] using run :
          i=0 ∧ (match case (shadow P) with
            | .del | .successor => some (shadow P).dropLast
            | _ => M (shadow P))=some T).1
      rw [zero] at run
      simp [shadowFits,shadowIndex,c,run,pre]

/-- The first-bad spine must repeatedly use a real M whose
*retained* prefix already fails the finite pointer-shadow test.
An incompatibility wholly in the abandoned suffix does not count. -/
theorem infinitely_many_failed_cut_shadow_tests (w : ℕ → Pat)
    (bad : ∀ n, FirstBad (w n)) (go : ∀ n,CutMove (w (n+1)) (w n)) :
    ∀ N,∃ n ≥ N,case (w n)=.M ∧ shadowFits (w n) (w (n+1)) = false := by
  intro N
  by_contra! no
  let s (n : ℕ) := shadow (w (N+n))
  have run (n : ℕ) : CutMove (s (n+1)) (s n) := by
    obtain ⟨Q,⟨j,e⟩,part,len⟩ := go (N+n)
    have b := bad (N+n)
    have pre : s (n+1) <+: shadow Q := part.map shadowRow
    rcases first_bad_active b with mat|lim
    · have fit : shadowFits (w (N+n)) (w (N+n+1)) = true := by
        cases h : shadowFits (w (N+n)) (w (N+n+1))
        · exact (no (N+n) (by omega) mat h).elim
        · rfl
      exact (shadowFits_iff b.valid len).1 fit
    · exact ⟨shadow Q,⟨j,shadow_limit b.valid lim e⟩,pre,
        by simpa only [s,Nat.add_assoc,shadow_length] using len⟩
  have v := shadow_valid (bad (N+0)).valid
  have pure := shadow_pure (bad (N+0)).valid
  exact (not_acc_iff_exists_descending_chain.mpr ⟨s,rfl,run⟩)
    ((ranked_iff_cut_accessible v (pure_stable v pure)).1 (pure_ranked _ v pure))

theorem infinitely_many_failed_shadow_tests (w : ℕ → Pat)
    (bad : ∀ n, FirstBad (w n)) (go : ∀ n,CutMove (w (n+1)) (w n)) :
    ∀ N,∃ n ≥ N,∃ Q,case (w n)=.M ∧ M (w n)=some Q ∧ shadowFits (w n) Q = false := by
  intro N
  obtain ⟨n,nn,mat,fail⟩ := infinitely_many_failed_cut_shadow_tests w bad go N
  obtain ⟨Q,⟨j,run⟩,cut,len⟩ := go n
  have lit := (show j=0 ∧ M (w n)=some Q by simpa [rawStep,mat] using run).2
  refine ⟨n,nn,Q,mat,lit,?_⟩
  cases h : shadowFits (w n) Q
  · rfl
  · obtain ⟨T,step,pre,_⟩ := (shadowFits_iff (bad n).valid
        (raw_call_valid (bad n).valid run).base_len).1 h
    have h' := (shadowFits_iff (bad n).valid len).2
      ⟨T,step,(cut.map shadowRow).trans pre,by simpa using len⟩
    rw [fail] at h'
    contradiction

/-- Along a first-bad spine affine materializations are not merely
dispensable in a proof by append-closure: the actual sequence must
perform genuinely non-affine materializations cofinally often. -/
theorem infinitely_many_nonaffine_M (w : ℕ → Pat)
    (bad : ∀ n, FirstBad (w n)) (go : ∀ n,CutMove (w (n+1)) (w n)) :
    ∀ N,∃ n,N ≤ n ∧ case (w n)=.M ∧ ¬Affine (w n) := by
  intro N
  obtain ⟨n,nn,Q,mat,lit,fail⟩ := infinitely_many_failed_shadow_tests w bad go N
  refine ⟨n,nn,mat,fun aff => ?_⟩
  have b := bad n
  have run : rawStep (w n) 0 = some Q := by simp [rawStep,mat,lit]
  have yes := (shadowFits_iff b.valid (raw_call_valid b.valid run).base_len).2
    (shadow_affine_M b.valid b.complete mat aff ⟨0,run⟩)
  rw [fail] at yes
  contradiction

/-- Exact remaining obstruction with the stronger readable wall. -/
theorem failure_iff_shadow_obstruction :
    (¬ ∀ P,Valid P → Ranked P) ↔ ∃ w : ℕ → Pat,
      (∀ n,FirstBad (w n)) ∧ (∀ n,CutMove (w (n+1)) (w n)) ∧ Grows w ∧
      (∀ n,(w n).dropLast <+: (w (n+1)).dropLast ∧ Ranked (w n).dropLast) ∧
      (∀ N,∃ n ≥ N,case (w n)=.M ∧ shadowFits (w n) (w (n+1))=false) := by
  constructor
  · intro no
    obtain ⟨w,bad,go,grows,frames,rank,_⟩ := failure_iff_permanently_ranked_frames.1 no
    exact ⟨w,bad,go,grows,fun n=>⟨frames n,rank n⟩,infinitely_many_failed_cut_shadow_tests w bad go⟩
  · rintro ⟨w,bad,_,_,_,_⟩ all
    exact (bad 0).bad (all _ (bad 0).valid)

section Controls

/-- The copied 1 really changes to 3, but it is not a
projected lookup in the four-entry donor. -/
def hiddenMove : Pat := base ++ [([0,3,4],1),([1,3,4,5],1),([1,3,5,6],1)]
def hiddenChild : Pat := hiddenMove.dropLast ++ [([0,5,6],1),([3,5,6,7],1)]

/-- Changing only the donor so that the moved 1 is its cutoff makes
the exact same transport visible in the projected word. -/
def visibleMove : Pat := base ++ [([0,3,4],1),([1,4,5],1),([1,3,5,6],1)]
def visibleChild : Pat := visibleMove.dropLast ++ [([0,5,6],1),([3,6,7],1)]

theorem shadow_controls :
    Valid hiddenMove ∧ Valid visibleMove ∧
    M hiddenMove = some hiddenChild ∧ M visibleMove = some visibleChild ∧
    shadowFits hiddenMove hiddenChild = true ∧ shadowFits visibleMove visibleChild = false := by
  exact ⟨valid_iff_syntax.2 (by decide),valid_iff_syntax.2 (by decide),
    by decide,by decide,by decide,by decide⟩

theorem hiddenMove_complete : Stable hiddenMove := by
  intro D r mr ok
  have noneSuitable : ∀ s ∈ hiddenMove, suitable s.1=false := by
    intro s hs
    simp [hiddenMove,base] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [noneSuitable r mr] at ok
  contradiction

theorem hiddenMove_nonaffine : ¬ Affine hiddenMove := by
  rintro ⟨r,last,_,safe⟩
  have eq : r=(([1,3,5,6] : Row),1) := by simpa [hiddenMove,base] using last.symm
  subst r
  have found : (([1,3,4,5] : Row),1) ∈ spanRows hiddenMove (([1,3,5,6] : Row),1) := by decide
  have falseClaim := safe _ found 1 (by simp)
  simp [cutLo,fromEnd] at falseClaim

end Controls

end LogicUnity.CrossRepo.RawAffineProjection

#print axioms LogicUnity.CrossRepo.RawAffineProjection.shadowRow_shift
#print axioms LogicUnity.CrossRepo.RawAffineProjection.shadow_limit
#print axioms LogicUnity.CrossRepo.RawAffineProjection.shadow_affine_M
#print axioms LogicUnity.CrossRepo.RawAffineProjection.infinitely_many_nonaffine_M

#print axioms LogicUnity.CrossRepo.RawAffineProjection.shadowFits_iff
#print axioms LogicUnity.CrossRepo.RawAffineProjection.infinitely_many_failed_shadow_tests

#print axioms LogicUnity.CrossRepo.RawAffineProjection.failure_iff_shadow_obstruction
#print axioms LogicUnity.CrossRepo.RawAffineProjection.shadow_controls
#print axioms LogicUnity.CrossRepo.RawAffineProjection.hiddenMove_complete
#print axioms LogicUnity.CrossRepo.RawAffineProjection.hiddenMove_nonaffine

#print axioms LogicUnity.CrossRepo.RawAffineProjection.infinitely_many_failed_cut_shadow_tests
