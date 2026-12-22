import LogicUnity.CrossRepo.RoadCrossRootLiteral
import LogicUnity.CrossRepo.PointerCoverParseCompare

/-!
# CROSS-ROOT on recognized Mixed inputs: what literal occurrence gives, and where it stops

* `mixedName`: a fuel-indexed search taking a tape alone. It parses the input as a Mixed
  tape and looks for an accepted chain name whose child is a recognized Mixed tape of
  equal rank (decided by `Mixed.exactEq`). Sound on every input (`mixed_sound`).
* `absent`: the tape of a legal Mixed source other than the seed tape is not a prefix of
  any node in the cone of any chain root.
* `mixed_halts_iff`: therefore `mixedName` halts exactly on the seed tape (rank `C`).
  No translation that only inspects cone nodes for Mixed tapes reaches a Mixed rank above `C`.
* `free_base`, `mixed_free_base`, `seed_free_base`: the rank of a Mixed move with empty
  index word is the rank of the same inscribed segment over any base block whose rank
  lies in `[rank p, rank (move p q))`; in particular over the first chain root minus its
  last row.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open PointerCover.Stack.Mixed.Parse (decode)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W : Pat} {xs ys : List ℕ} {a b z : O}
variable {i : ℕ × ℕ} {fuel : ℕ}

/-! ## Two tapes at the divergence between the chain and the Mixed language -/

/-- Position `C`, unit coefficient, over the seed, at the `m`-th base. -/
def wRows (T : ℕ → Pat) (m : ℕ) : Pat :=
  factorRows ++ BOPath.Above.Product.attach (atBlock factorRows) (lifted T m) (slot factorRows)

/-- The chain root at level `m` without its last row: the position is still unread. -/
def bRows (T : ℕ → Pat) (m : ℕ) : Pat :=
  factorRows ++ movePosition (lifted T m) (slot factorRows)

theorem wBlock (g : Jumps T F) (m : ℕ) :
    Block (wRows T m) (nextOf (firstLevel (stage F m) coreBound) coreBound) :=
  (factor_block.position.atOne (support g m)).step factor_block core_power (by decide)

theorem bBlock (g : Jumps T F) (m : ℕ) :
    Block (bRows T m) (nextOf (firstLevel (stage F m) coreBound) coreBound) :=
  (support g m).self_position factor_block core_power (by decide)

theorem stem_len (X : Pat) : (stem ++ X).length = 3 + X.length := by
  rw [List.length_append,show stem.length = 3 from rfl]

theorem tape_len (v : Mixed) (T : ℕ → Pat) : (v.tape T).length = 3 + (v.rows T).length :=
  stem_len _

theorem attach_len (V : Pat) (S : ℕ → Pat) (j : ℕ) :
    (BOPath.Above.Product.attach (atBlock V) S j).length = (S j).length + 4 + V.length := by
  simp [BOPath.Above.Product.attach,atBlock,extendBy,BOPath.Above.Product.placed,relabel,
    pairAt,arityPair]
  omega

theorem len_bw (T : ℕ → Pat) (m : ℕ) : (bRows T m).length + 4 = (wRows T m).length := by
  simp only [bRows,wRows,movePosition,List.length_append,attach_len,List.length_cons,
    List.length_nil,show factorRows.length = 5 from rfl]
  omega

theorem bRows_family (T : ℕ → Pat) (m : ℕ) : stem ++ bRows T m <+: family T m := by
  refine ⟨[nodeRow (slot factorRows)
    (slot factorRows + (movePosition (lifted T m) (slot factorRows)).length)],?_⟩
  simp [family,bRows,largeRows,capStep]

theorem step_prefix (S : ℕ → Pat) (j : ℕ) : S j <+: largeRows S j := by
  unfold largeRows capStep movePosition BOPath.Above.Product.attach
  exact ⟨_,by simp only [List.append_assoc]; rfl⟩

theorem lifted_prefix {n m : ℕ} (h : n ≤ m) (j : ℕ) : lifted T n j <+: lifted T m j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [lifted_succ]
    exact ih.trans (step_prefix _ _)

theorem family_wRows {n m : ℕ} (h : n < m) : family T n <+: stem ++ wRows T m := by
  unfold family wRows
  rw [← lifted_succ]
  refine (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ?_)
  exact (lifted_prefix h _).trans (List.prefix_append _ _)

theorem lifted_shift (T : ℕ → Pat) (m : ℕ) : lifted (largeRows T) m = lifted T (m+1) := by
  unfold lifted
  exact (Function.iterate_succ_apply _ _ _).symm

theorem wRows_shift (T : ℕ → Pat) (m : ℕ) : wRows (largeRows T) m = wRows T (m+1) := by
  unfold wRows
  rw [lifted_shift]

/-! ## The position spine of a Mixed tape -/

theorem rows_pos (v : Mixed) (T : ℕ → Pat) : 0 < (v.rows T).length := by
  induction v generalizing T with
  | seed => change 0 < factorRows.length; decide
  | raise t ih => exact ih _
  | move p q d kids w ihp ihq ihk =>
    rw [Mixed.rows]
    exact Diagram.following_length (ihp T) _ _ _ _ _

theorem inscribe_split (V Q : Pat) (S : ℕ → Pat) (j : ℕ) :
    ∃ X, inscribe (atBlock V) Q S j = BOPath.Above.Product.attach (atBlock V) S j ++ X ∧
      X.length = Q.length := by
  refine ⟨relabel (j+(S j).length-3) (j+(S j).length-4+(atBlock V j (j+(S j).length)).length) Q,
    ?_,by simp [relabel]⟩
  simp only [inscribe,BOPath.Above.Product.attach,writeAt,BOPath.Above.Product.placed,
    List.append_assoc]

theorem move_prefix (p q : Mixed) (d : ℕ) (kids : Fin d → Mixed) (w : RawPointerWords.Word)
    (T : ℕ → Pat) :
    p.rows T ++ inscribe (atBlock (p.rows T)) (q.rows T) T (slot (p.rows T)) <+:
      (Mixed.move p q d kids w).rows T := by
  rw [Mixed.rows]
  unfold Diagram.following Diagram.baseStep indexed PointerCover.Stack.build
  exact List.prefix_append _ _

/-- With the seed tape at the position, the tape of a move properly extends `wRows T 0`. -/
theorem seed_spine (p q : Mixed) (d : ℕ) (kids : Fin d → Mixed) (w : RawPointerWords.Word)
    (T : ℕ → Pat) (h : p.rows T = factorRows) :
    wRows T 0 <+: (Mixed.move p q d kids w).rows T ∧
      (wRows T 0).length < ((Mixed.move p q d kids w).rows T).length := by
  have big := move_prefix p q d kids w T
  rw [h] at big
  obtain ⟨X,e,len⟩ := inscribe_split factorRows (q.rows T) T (slot factorRows)
  rw [e,← List.append_assoc] at big
  have pre : wRows T 0 <+: wRows T 0 ++ X := List.prefix_append _ _
  have pos := rows_pos q T
  refine ⟨pre.trans big,?_⟩
  have l := big.length_le
  rw [List.length_append] at l
  change (wRows T 0).length + X.length ≤ _ at l
  omega

/-- Either the tape is the seed tape, or it properly extends some `wRows T m`. -/
theorem spine (v : Mixed) (T : ℕ → Pat) :
    v.rows T = factorRows ∨
      ∃ m, wRows T m <+: v.rows T ∧ (wRows T m).length < (v.rows T).length := by
  induction v generalizing T with
  | seed => exact .inl rfl
  | raise t ih =>
    rcases ih (largeRows T) with h|⟨m,pre,lt⟩
    · exact .inl h
    · rw [wRows_shift] at pre lt
      exact .inr ⟨m+1,pre,lt⟩
  | move p q d kids w ihp ihq ihk =>
    right
    rcases ihp T with h|⟨m,pre,lt⟩
    · exact ⟨0,seed_spine p q d kids w T h⟩
    · have big := (List.prefix_append _ _).trans (move_prefix p q d kids w T)
      exact ⟨m,pre.trans big,lt.trans_le big.length_le⟩

/-! ## Mixed tapes other than the seed tape are absent from every cone of the chain -/

theorem absent (g : Jumps T F) (v : Mixed) (lv : v.legal) (ne : v.rows T ≠ factorRows)
    {n : ℕ} (w : walk rawStep (family T n) xs = some N) : ¬ v.tape T <+: N := by
  intro pv
  obtain ⟨m,pre,lt⟩ := (spine v T).resolve_left ne
  have hV := (Mixed.exact g v lv).block
  have hW := wBlock g m
  have hB := bBlock g m
  obtain ⟨hR,rR⟩ := rootAt g n
  have hN := root_walk hR w
  obtain ⟨c,cle,rN⟩ := DotConeDescent.rank_below_walk rR w
  have lenV : (v.tape T).length = 3 + (v.rows T).length := tape_len v T
  have lenW : (stem ++ wRows T m).length = 3 + (wRows T m).length := stem_len _
  have lenB : (stem ++ bRows T m).length = 3 + (bRows T m).length := stem_len _
  have lbw := len_bw T m
  have pre' : stem ++ wRows T m <+: v.tape T := (List.prefix_append_right_inj _).mpr pre
  have twoW : 2 ≤ (stem ++ wRows T m).length := by omega
  have twoB : 2 ≤ (stem ++ bRows T m).length := by omega
  have twoV : 2 ≤ (v.tape T).length := by omega
  have ltWV : (stem ++ wRows T m).length < (v.tape T).length := by omega
  have rV : HasRankRaw (v.tape T) (v.rank F) := hV.rank
  have gap := prefix_gap hV.root.valid hV.root.stable hV.root.free rV hW.rank pre' twoW ltWV
  have up := Gain2StrictPrefix.prefix_rank_mono hN.valid hN.stable pv twoV rN rV
  rcases Nat.lt_or_ge n m with k|k
  · have f := family_wRows (T:=T) k
    have twoF : 2 ≤ (family T n).length := by
      have := stem_len (factorRows ++ largeRows (lifted T n) (slot factorRows))
      change (family T n).length = _ at this
      omega
    have low := Gain2StrictPrefix.prefix_rank_mono hW.root.valid hW.root.stable f twoF
      hW.rank rR
    exact (lt_add_one _).not_ge (gap.trans (up.trans (cle.trans low)))
  · have pb : stem ++ bRows T m <+: family T n := (bRows_family T m).trans (ordered k)
    rcases frozen hR pb w with q|⟨ys,q⟩
    · have bv : stem ++ bRows T m <+: v.tape T :=
        List.prefix_of_prefix_length_le q pv (by omega)
      have bw : stem ++ bRows T m <+: stem ++ wRows T m :=
        List.prefix_of_prefix_length_le bv pre' (by omega)
      have ltBW : (stem ++ bRows T m).length < (stem ++ wRows T m).length := by omega
      have bad := prefix_gap hW.root.valid hW.root.stable hW.root.free hW.rank hB.rank bw
        twoB ltBW
      exact (lt_add_one _).not_ge bad
    · obtain ⟨e,ele,rB⟩ := DotConeDescent.rank_below_walk hB.rank q
      have eq := hasRankRaw_unique rN rB
      rw [← eq] at ele
      exact (lt_add_one _).not_ge (gap.trans (up.trans ele))

/-- No accepted chain name has the tape of a legal non-seed Mixed source as its child. -/
theorem not_named (g : Jumps T F) (v : Mixed) (lv : v.legal) (ne : v.rows T ≠ factorRows)
    (i : ℕ × ℕ) : nameChild T i ≠ some (v.tape T) := by
  intro e
  obtain ⟨Q,w,_,d⟩ := childAt_iff.mp e
  exact absent g v lv ne w (d ▸ List.dropLast_prefix Q)

/-- The literal search diverges on the tape of every legal non-seed Mixed source. -/
theorem literal_diverges (g : Jumps T F) (v : Mixed) (lv : v.legal)
    (ne : v.rows T ≠ factorRows) (fuel : ℕ) : literal T fuel (v.tape T) = none := by
  cases h : literal T fuel (v.tape T) with
  | none => rfl
  | some i => exact (not_named g v lv ne i (of_decide_eq_true (search_some h))).elim

/-! ## The search through recognized Mixed children -/

def mixedTest (T : ℕ → Pat) (u : Mixed) (i : ℕ × ℕ) : Bool :=
  match nameChild T i with
  | some Q =>
    match decode (T 5) Q with
    | some v => u.exactEq v
    | none => false
  | none => false

/-- Input: a tape alone. It is parsed at the block `T 5`; the search then runs over chain names. -/
def mixedName (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  (decode (T 5) P).bind fun u => search (mixedTest T u) fuel

theorem mixedTest_iff {u : Mixed} : mixedTest T u i = true ↔
    ∃ Q v, nameChild T i = some Q ∧ decode (T 5) Q = some v ∧ u.exactEq v = true := by
  unfold mixedTest
  cases h : nameChild T i with
  | none => simp
  | some Q =>
    cases k : decode (T 5) Q with
    | none => simp [k]
    | some v => simp [k]

theorem mixed_sound (g : Jumps T F) (h : mixedName T fuel P = some i) :
    ∃ u, decode (T 5) P = some u ∧ u.legal ∧ u.tape T = P ∧ HasRankRaw P (u.rank F) ∧
      accepts T i = true ∧ denotes T i (u.rank F) := by
  obtain ⟨u,du,s⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Q,v,nq,dv,e⟩ := mixedTest_iff.mp (search_some s)
  obtain ⟨lu,tu⟩ := Mixed.Parse.decoded g.toSegment du
  obtain ⟨acc,_,a,ra,na,_⟩ := nameChild_sound g nq
  have eq : u.rank F = a := ((Mixed.exactEq_iff g u v).mp e).trans (Mixed.Parse.unique g dv ra)
  exact ⟨u,du,lu,tu,(Mixed.Parse.literal g du).2,acc,eq ▸ na⟩

theorem mixed_mono {fuel' : ℕ} (l : fuel ≤ fuel') (h : mixedName T fuel P = some i) :
    mixedName T fuel' P = some i := by
  obtain ⟨u,du,s⟩ := Option.bind_eq_some_iff.mp h
  rw [mixedName,du]
  exact search_mono l s

theorem seed_located (g : Jumps T F) : ∃ i, nameChild T i = some (stem ++ factorRows) := by
  have w : walk rawStep (family T 0) [] = some (family T 0) := rfl
  have len : 8 < (family T 0).length := by
    have a := stem_len (factorRows ++ largeRows (lifted T 0) (slot factorRows))
    have b : (factorRows ++ largeRows (lifted T 0) (slot factorRows)).length =
        5 + ((lifted T 0 (slot factorRows)).length + 6) := by
      rw [List.length_append,largeRows_len,show factorRows.length = 5 from rfl]
    change (family T 0).length = _ at a
    omega
  obtain ⟨i,e⟩ := prefix_located g w (show 2 ≤ 8 by decide) len
  refine ⟨i,?_⟩
  rw [e,family,← List.append_assoc]
  exact congrArg some (List.take_left' rfl)

/-- The search through recognized Mixed children halts exactly on the seed tape. -/
theorem mixed_halts_iff (g : Jumps T F) (P : Pat) :
    (∃ fuel i, mixedName T fuel P = some i) ↔ P = stem ++ factorRows := by
  constructor
  · rintro ⟨fuel,i,h⟩
    obtain ⟨u,du,s⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Q,v,nq,dv,e⟩ := mixedTest_iff.mp (search_some s)
    obtain ⟨lu,tu⟩ := Mixed.Parse.decoded g.toSegment du
    obtain ⟨lv,tv⟩ := Mixed.Parse.decoded g.toSegment dv
    have sv : v.rows T = factorRows := by
      by_contra ne
      exact not_named g v lv ne i (by rw [tv]; exact nq)
    have rv : v.rank F = coreBound := by
      have r : HasRankRaw (stem ++ v.rows T) (v.rank F) := (Mixed.literal g v lv).2
      rw [sv] at r
      exact hasRankRaw_unique r factor_block.rank
    have ru : u.rank F = coreBound := ((Mixed.exactEq_iff g u v).mp e).trans rv
    rcases spine u T with su|⟨m,pre,lt⟩
    · rw [← tu]
      change stem ++ u.rows T = _
      rw [su]
    · exfalso
      have hU := (Mixed.exact g u lu).block
      have hW := wBlock g m
      have lenU : (stem ++ u.rows T).length = 3 + (u.rows T).length := stem_len _
      have lenW : (stem ++ wRows T m).length = 3 + (wRows T m).length := stem_len _
      have twoW : 2 ≤ (stem ++ wRows T m).length := by omega
      have ltWU : (stem ++ wRows T m).length < (stem ++ u.rows T).length := by omega
      have gap := prefix_gap hU.root.valid hU.root.stable hU.root.free hU.rank hW.rank
        ((List.prefix_append_right_inj _).mpr pre) twoW ltWU
      have above := (next_spec (factor_block.position.atOne (support g m)).normal coreBound).1.1
      rw [ru] at gap
      exact (above.trans (lt_add_one _)).not_ge gap
  · rintro rfl
    have acc := Mixed.Parse.accepted g.toSegment (p := Mixed.seed) (show Mixed.seed.legal from trivial)
    obtain ⟨u,du⟩ := Option.isSome_iff_exists.mp acc
    change decode (T 5) (stem ++ factorRows) = some u at du
    obtain ⟨i,ni⟩ := seed_located g
    have t : mixedTest T u i = true :=
      mixedTest_iff.mpr ⟨_,u,ni,du,(Mixed.exactEq_iff g u u).mpr rfl⟩
    obtain ⟨fuel,j,s⟩ := search_halts t
    exact ⟨fuel,j,by rw [mixedName,du]; exact s⟩

/-- Rank `C` is translated: the seed tape gets an accepted name denoting `coreBound`. -/
theorem seed_translated (g : Jumps T F) :
    ∃ fuel i, mixedName T fuel (stem ++ factorRows) = some i ∧ accepts T i = true ∧
      denotes T i coreBound := by
  obtain ⟨fuel,i,h⟩ := (mixed_halts_iff g _).mpr rfl
  obtain ⟨u,_,_,_,r,acc,n⟩ := mixed_sound g h
  have e : u.rank F = coreBound := hasRankRaw_unique r factor_block.rank
  rw [e] at n
  exact ⟨fuel,i,h,acc,n⟩

/-- On every recognized input of rank other than `C` the search diverges. -/
theorem mixed_diverges (g : Jumps T F) (u : Mixed) (lu : u.legal) (ne : u.rank F ≠ coreBound)
    (fuel : ℕ) : mixedName T fuel (u.tape T) = none := by
  cases h : mixedName T fuel (u.tape T) with
  | none => rfl
  | some i =>
    have e := (mixed_halts_iff g _).mp ⟨fuel,i,h⟩
    have r := (Mixed.literal g u lu).2
    rw [e] at r
    exact (ne (hasRankRaw_unique r factor_block.rank)).elim

/-! ## Where the Mixed ranks are: the same segment over a free base -/

theorem free_base (g : Jumps T F) (hV : Block V a) (hW : Block W b) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (lo : a ≤ z) (hi : z < nextOf (level a F b) a) :
    Block (U ++ inscribe (atBlock V) W T (slot U)) (nextOf (level a F b) a) := by
  have j := linked_level hV hW g
  have s := j.step hU e l
  have pz := next_spec j.normal z
  have pa := next_spec j.normal a
  have eq : nextOf (level a F b) z = nextOf (level a F b) a :=
    le_antisymm (pz.2 ⟨hi,pa.1.2⟩) (pa.2 ⟨lo.trans_lt pz.1.1,pz.1.2⟩)
  rwa [eq] at s

theorem move_rank (g : Jumps T F) {p q : Mixed} {d : ℕ} {kids : Fin d → Mixed}
    (lv : (Mixed.move p q d kids []).legal) :
    (Mixed.move p q d kids []).rank F =
      nextOf (level (p.rank F) F (q.rank F)) (p.rank F) := by
  obtain ⟨_,lq,lk,_⟩ := lv
  rw [Mixed.move_eq (Mixed.exact g q lq) (fun i => Mixed.exact g (kids i) (lk i))]
  change level _ F _ (offset (level _ F _) _ + 0) = _
  rw [add_zero]
  exact offset_next (level_normal g.normal g.eps _ _) _

/-- The rank of a Mixed move with empty index word, over any base block in the gap. -/
theorem mixed_free_base (g : Jumps T F) {p q : Mixed} {d : ℕ} {kids : Fin d → Mixed}
    (lv : (Mixed.move p q d kids []).legal) (hU : Block U z) (e : (ω:O)^z = z)
    (l : 0 < U.length) (lo : p.rank F ≤ z) (hi : z < (Mixed.move p q d kids []).rank F) :
    Block (U ++ inscribe (atBlock (p.rows T)) (q.rows T) T (slot U))
      ((Mixed.move p q d kids []).rank F) := by
  rw [move_rank g lv] at hi ⊢
  exact free_base g (Mixed.exact g p lv.1).block (Mixed.exact g q lv.2.1).block hU e l lo hi

/-- The rank of `move seed q` with empty index word is carried by a valid stable tape that
extends the first chain root minus its last row. That tape is not in the cone-prefix class. -/
theorem seed_free_base (g : Jumps T F) {q : Mixed} {d : ℕ} {kids : Fin d → Mixed}
    (lv : (Mixed.move .seed q d kids []).legal) :
    Block (bRows T 0 ++ inscribe (atBlock factorRows) (q.rows T) T (slot (bRows T 0)))
      ((Mixed.move .seed q d kids []).rank F) := by
  have hB := bBlock g 0
  have hW := wBlock g 0
  have hV := (Mixed.exact g _ lv).block
  obtain ⟨pre,lt⟩ := seed_spine .seed q d kids [] T rfl
  have lenV : (stem ++ (Mixed.move .seed q d kids []).rows T).length =
      3 + ((Mixed.move .seed q d kids []).rows T).length := stem_len _
  have lenW : (stem ++ wRows T 0).length = 3 + (wRows T 0).length := stem_len _
  have twoW : 2 ≤ (stem ++ wRows T 0).length := by omega
  have ltWV : (stem ++ wRows T 0).length <
      (stem ++ (Mixed.move .seed q d kids []).rows T).length := by omega
  have rs : Mixed.rank F .seed = coreBound :=
    hasRankRaw_unique (Mixed.exact g .seed trivial).block.rank factor_block.rank
  have gap := prefix_gap hV.root.valid hV.root.stable hV.root.free hV.rank hW.rank
    ((List.prefix_append_right_inj _).mpr pre) twoW ltWV
  have j := factor_block.position.atOne (support g 0)
  have sp := next_spec j.normal coreBound
  obtain ⟨x,ex⟩ := sp.1.2
  have eps : (ω:O)^(nextOf (firstLevel (stage F 0) coreBound) coreBound) =
      nextOf (firstLevel (stage F 0) coreBound) coreBound := by
    rw [← ex]
    exact j.eps x
  have pos : 0 < (bRows T 0).length := by
    rw [bRows,List.length_append]
    exact Nat.lt_of_lt_of_le (show 0 < factorRows.length by decide) (Nat.le_add_right _ _)
  exact mixed_free_base (p := .seed) g lv hB eps pos (by rw [rs]; exact sp.1.1.le)
    ((lt_add_one _).trans_le gap)

/-- Every chain name of a rank other than `C` names a tape outside the Mixed language. -/
theorem outside (g : Jumps T F) (e : nameChild T i = some Q) (r : HasRankRaw Q a)
    (ne : a ≠ coreBound) : ¬ Mixed.Parse.InLanguage T Q := by
  rintro ⟨v,lv,rfl⟩
  by_cases sv : v.rows T = factorRows
  · have r' : HasRankRaw (stem ++ v.rows T) a := r
    rw [sv] at r'
    exact ne (hasRankRaw_unique r' factor_block.rank)
  · exact not_named g v lv sv i e

/-! ## The exact form of the missing statement

A translation of an input of rank `a` is the same thing as a three-way test of `a` against
the ordinal of each accepted chain name. `byOracle` turns such a test into the translation;
`cmpName_spec` turns a translation back into the test. -/

def byOracle (T : ℕ → Pat) (c : ℕ × ℕ → Ordering) (fuel : ℕ) : Option (ℕ × ℕ) :=
  search (fun i => accepts T i && (c i == .eq)) fuel

theorem byOracle_sound (g : Jumps T F) {c : ℕ × ℕ → Ordering}
    (spec : ∀ i b, denotes T i b → (c i).Compares b a) (h : byOracle T c fuel = some i) :
    accepts T i = true ∧ denotes T i a := by
  have t : (accepts T i && (c i == .eq)) = true := search_some h
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨b,n⟩ := (domain g i).mp t.1
  have k := spec i b n
  rw [t.2] at k
  have e : b = a := k
  rw [← e]
  exact ⟨t.1,n⟩

theorem byOracle_halts (g : Jumps T F) {c : ℕ × ℕ → Ordering}
    (spec : ∀ i b, denotes T i b → (c i).Compares b a) (ha : a < height F) :
    ∃ fuel i, byOracle T c fuel = some i := by
  obtain ⟨i,n⟩ := (spectrum g a).mpr ha
  have k := spec i a n
  have e : c i = .eq := by
    cases h : c i with
    | lt => rw [h] at k; exact (lt_irrefl _ k).elim
    | eq => rfl
    | gt => rw [h] at k; exact (lt_irrefl _ k).elim
  have t : (accepts T i && (c i == .eq)) = true := by
    simp only [Bool.and_eq_true,beq_iff_eq]
    exact ⟨(domain g i).mpr ⟨a,n⟩,e⟩
  exact search_halts (p := fun i => accepts T i && (c i == .eq)) t

def cmpName (T : ℕ → Pat) (i j : ℕ × ℕ) : Ordering :=
  if ltName T i j then .lt else if ltName T j i then .gt else .eq

theorem cmpName_spec (g : Jumps T F) {j : ℕ × ℕ} (n : denotes T j a) (i : ℕ × ℕ) (b : O)
    (m : denotes T i b) : (cmpName T i j).Compares b a := by
  unfold cmpName
  by_cases h : ltName T i j = true
  · rw [if_pos h]
    exact (comparison g m n).mp h
  · rw [if_neg h]
    by_cases k : ltName T j i = true
    · rw [if_pos k]
      exact (comparison g n m).mp k
    · rw [if_neg k]
      exact le_antisymm (le_of_not_gt fun x => k ((comparison g n m).mpr x))
        (le_of_not_gt fun x => h ((comparison g m n).mpr x))

end LogicUnity.CrossRepo.RoadCrossRoot

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.spine
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.absent
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.not_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_diverges
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.mixed_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.mixed_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.seed_located
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.mixed_halts_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.seed_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.mixed_diverges
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.free_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.move_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.mixed_free_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.seed_free_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.outside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.byOracle_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.byOracle_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.cmpName_spec
