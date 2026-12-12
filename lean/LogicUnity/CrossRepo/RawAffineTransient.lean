import LogicUnity.CrossRepo.RawTransientClosure

/-! Transient rows that move no reference never obstruct rank
existence. Such a row copies an interval of earlier rows by one
shift, so its child is a concatenation of two tails over the context
before the interval and no completion is triggered. The closure
hypothesis of `RawTransientClosure` is therefore needed only for
transient rows that are not of this affine kind. -/
namespace LogicUnity.CrossRepo.RawAffineTransient

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawStableFrontier RawStablePrefixAccess
open LogicUnity.CrossRepo.RawCompleteReduction RawPointerAccessible RawTransientClosure

/-- The last row copies a segment without moving any reference: its lower cut is at
least 3 and no copied row uses a name between the head of the row and its lower cut. -/
def Affine (P : Pat) : Prop :=
  ∃ r,P.getLast?=some r ∧ 3≤ cutLo r ∧
    ∀ s∈spanRows P r,∀ x∈s.1,x<r.1.headD 0 ∨ cutLo r≤ x

/-- Ranked complete patterns are closed under appending one transient row
that is not affine. -/
def MovingClosure : Prop :=
  ∀ P,Valid P→Stable P→Raw.case P=.M→¬ Affine P→Ranked P.dropLast→Ranked P

/-- The copy made by an affine last row `r` over the earlier rows `Z`. -/
def child (Z : Pat) (r : Row×ℕ) : Pat :=
  Z++(spanRows Z r).map (mapRow (sh (cutLo r) (Z.length+1-cutLo r)))

theorem rowAt_last {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) : RowAt (Z.length+1) r := by
  have := v.rows Z.length (by simp)
  simpa using this

theorem span_snoc {Z : Pat} {r : Row×ℕ} (c1 : 1≤ cutLo r) (cd : cutLo r<cutHi r)
    (dZ : cutHi r≤ Z.length+1) : spanRows (Z++[r]) r=spanRows Z r := by
  unfold spanRows
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem affine_snoc {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) :
    Affine (Z++[r]) ↔ 3≤ cutLo r ∧ ∀ s∈spanRows Z r,∀ x∈s.1,x<r.1.headD 0 ∨ cutLo r≤ x := by
  have bd := cuts (rowAt_last v)
  constructor
  · rintro ⟨r',e,c3,aff⟩
    rw [List.getLast?_concat] at e
    obtain rfl := Option.some.inj e
    rw [span_snoc (by omega) bd.1 bd.2] at aff
    exact ⟨c3,aff⟩
  · rintro ⟨c3,aff⟩
    refine ⟨r,List.getLast?_concat,c3,?_⟩
    rw [span_snoc (by omega) bd.1 bd.2]
    exact aff

/-- An affine last row copies its interval by one shift. -/
theorem copied_affine {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (c3 : 3≤ cutLo r)
    (aff : ∀ s∈spanRows Z r,∀ x∈s.1,x<r.1.headD 0 ∨ cutLo r≤ x) :
    copied (Z++[r])=some (child Z r) := by
  have R := rowAt_last v
  have bd := cuts R
  have fit := R.step_fits
  have own := R.own
  have hd := head_le_cut R.increasing fit
  have vZ : Valid Z := by
    have := v.dropLast (by simp only [List.length_append,List.length_singleton]; omega)
    rwa [List.dropLast_concat] at this
  have each : ∀ s∈spanRows Z r,
      (ap s.1 r.1 r.2).map (fun y=>(y,s.2))=
        some (mapRow (sh (cutLo r) (Z.length+1-cutLo r)) s) := by
    intro s hs
    obtain ⟨k,klen,eq⟩ := List.getElem_of_mem hs
    obtain ⟨j,same⟩ := span_get k klen
    have kd : k<cutHi r-cutLo r := by
      simp only [spanRows,List.length_take,List.length_drop] at klen; omega
    have row : RowAt (cutLo r-1+k+1) s := by
      have := vZ.rows _ j
      rwa [←same,eq] at this
    have entries : ∀ x∈s.1,apEntry r.1 r.2 x=some (sh (cutLo r) (Z.length+1-cutLo r) x) := by
      intro x hx
      have up := row.entry_le hx
      have hi : x≤ fromEnd r.1 (r.2+1) := by change x≤ cutHi r; omega
      rcases aff s hs x hx with low|high
      · unfold apEntry
        rw [if_neg (not_lt.mpr hi),if_pos low]
        unfold sh
        rw [if_pos (show x<cutLo r from lt_of_lt_of_le low hd)]
      · rw [entry_affine R.increasing fit high hi,own]
        unfold sh
        rw [if_neg (by omega)]
        congr 1
        change Z.length+1+x-cutLo r=x+(Z.length+1-cutLo r)
        omega
    unfold ap
    rw [if_neg (by
      rintro (h|h)
      · omega
      · change cutLo r=0 at h; omega),optMap_eq_map entries]
    rfl
  have zl : Z.length≠1 := by omega
  obtain ⟨t,l⟩ := r
  rw [copied_concat zl]
  unfold copiedWith
  rw [if_neg (by
    rintro (h|h)
    · exact absurd fit (by change ¬ l+2≤ t.length; omega)
    · change cutLo (t,l)<1 at h; omega),List.dropLast_concat]
  have sp : ((Z++[(t,l)]).drop (fromEnd t (l+2)-1)).take (fromEnd t (l+1)-fromEnd t (l+2))=
      spanRows Z (t,l) := span_snoc (r:=(t,l)) (by omega) bd.1 bd.2
  rw [sp,optMap_eq_map each]
  rfl

/-- The copy of an affine row triggers no completion. -/
theorem child_stable {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (st : Stable (Z++[r]))
    (c3 : 3≤ cutLo r) : Stable (child Z r) := by
  have bd := cuts (rowAt_last v)
  have vZ : Valid Z := by
    have := v.dropLast (by simp only [List.length_append,List.length_singleton]; omega)
    rwa [List.dropLast_concat] at this
  have sZ : Stable Z := stable_prefix v st (List.prefix_append ..)
  have len : (Z.take (cutLo r-1)).length+1=cutLo r := by rw [List.length_take]; omega
  have whole : Z.take (cutLo r-1)++Z.drop (cutLo r-1)=Z := List.take_append_drop ..
  have pre : Z.take (cutLo r-1)++spanRows Z r<+:Z := by
    unfold spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have bH : base<+:Z.take (cutLo r-1)++spanRows Z r :=
    List.prefix_of_prefix_length_le vZ.starts pre (by
      simp only [List.length_append,List.length_take,base,List.length_cons,List.length_nil]
      omega)
  have := stable_concat (H:=Z.take (cutLo r-1)) (U:=Z.drop (cutLo r-1)) (V:=spanRows Z r)
    (vZ.prefix bH pre) (stable_prefix vZ sZ pre) (whole.symm ▸ sZ)
  rw [whole,len,List.length_drop] at this
  rwa [show Z.length-(cutLo r-1)=Z.length+1-cutLo r by omega] at this

theorem affine_M {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (st : Stable (Z++[r]))
    (c3 : 3≤ cutLo r) (aff : ∀ s∈spanRows Z r,∀ x∈s.1,x<r.1.headD 0 ∨ cutLo r≤ x) :
    M (Z++[r])=some (child Z r) :=
  M_of_triv (copied_affine v c3 aff) (fun s hs su=>by
    simpa only [List.append_nil] using child_stable v st c3 [] s hs su)

theorem step_M {X z Q : Pat} {m : ℕ} (c : Raw.case X=.M) (hM : M X=some Q)
    (h : rawStep X m=some z) : z=Q :=
  Option.some.inj (((show m=0 ∧ M X=some z by simpa [rawStep,c] using h).2).symm.trans hM)

/-- The child of an affine row is accessible, given concatenation over the
context before the copied interval. -/
theorem child_acc {Z : Pat} {r : Row×ℕ} (vZ : Valid Z) (sZ : Stable Z)
    (aZ : Acc (StepR rawStep) Z) (c3 : 3≤ cutLo r) (cd : cutLo r<cutHi r)
    (dZ : cutHi r≤ Z.length+1)
    (cat : ∀ U V : Pat,Valid (Z.take (cutLo r-1)++U)→Stable (Z.take (cutLo r-1)++U)→
      Valid (Z.take (cutLo r-1)++V)→Stable (Z.take (cutLo r-1)++V)→
      Acc (StepR rawStep) (Z.take (cutLo r-1)++U)→Acc (StepR rawStep) (Z.take (cutLo r-1)++V)→
      Acc (StepR rawStep) (Z.take (cutLo r-1)++U++
        V.map (mapRow (sh ((Z.take (cutLo r-1)).length+1) U.length)))) :
    Acc (StepR rawStep) (child Z r) := by
  have len : (Z.take (cutLo r-1)).length+1=cutLo r := by rw [List.length_take]; omega
  have whole : Z.take (cutLo r-1)++Z.drop (cutLo r-1)=Z := List.take_append_drop ..
  have pre : Z.take (cutLo r-1)++spanRows Z r=Z.take (cutHi r-1) := by
    unfold spanRows
    rw [←List.take_add]
    congr 1
    omega
  have bH : base<+:Z.take (cutHi r-1) :=
    List.prefix_of_prefix_length_le vZ.starts (List.take_prefix ..) (by
      simp only [List.length_take,base,List.length_cons,List.length_nil]
      omega)
  have vV : Valid (Z.take (cutHi r-1)) := vZ.prefix bH (List.take_prefix ..)
  have sV : Stable (Z.take (cutHi r-1)) := stable_prefix vZ sZ (List.take_prefix ..)
  have aV : Acc (StepR rawStep) (Z.take (cutHi r-1)) := by
    by_cases full : Z.length≤ cutHi r-1
    · rw [List.take_of_length_le full]; exact aZ
    · have strict := complete_proper_prefix_strict vZ sZ ((ranked_iff_acc vZ).mpr aZ)
        (k:=cutHi r-1) (by omega) (by omega)
      exact acc_transGen_iff.mp ((acc_transGen_iff.mpr aZ).inv strict)
  have := cat (Z.drop (cutLo r-1)) (spanRows Z r) (whole.symm ▸ vZ) (whole.symm ▸ sZ)
    (pre.symm ▸ vV) (pre.symm ▸ sV) (whole.symm ▸ aZ) (pre.symm ▸ aV)
  rw [whole,len,List.length_drop] at this
  rwa [show Z.length-(cutLo r-1)=Z.length+1-cutLo r by omega] at this

theorem take3_map {a d : ℕ} (a3 : 3≤ a) (s : Row) :
    (s.map (sh a d)).take 3=[0,1,2] ↔ s.take 3=[0,1,2] := by
  have e : ([0,1,2] : Row).map (sh a d)=[0,1,2] := by
    simp only [List.map_cons,List.map_nil,sh,if_pos (show 0<a by omega),
      if_pos (show 1<a by omega),if_pos (show 2<a by omega)]
  rw [←List.map_take]
  constructor
  · intro h
    exact List.map_injective_iff.mpr (shift_mono a d).injective (h.trans e.symm)
  · intro h
    rw [h,e]

/-- The type of a last row is unchanged by a shift above the base. -/
theorem kind_transport {Q Q' : Pat} {a d : ℕ} (a3 : 3≤ a) (t : Row×ℕ)
    (h : Q.length≠1) (h' : Q'.length≠1) :
    kind (Q++[mapRow (sh a d) t])=kind (Q'++[t]) := by
  obtain ⟨s,l⟩ := t
  change kind (Q++[(s.map (sh a d),l)])=_
  simp only [kind_concat h,kind_concat h',List.length_map,take3_map a3]

theorem span_transport {H U V : Pat} {t : Row×ℕ} (fit : t.2+2≤ t.1.length)
    (lo : H.length+1≤ cutLo t) (cd : cutLo t≤ cutHi t) :
    spanRows (H++U++V.map (mapRow (sh (H.length+1) U.length)))
        (mapRow (sh (H.length+1) U.length) t)=
      (spanRows (H++V) t).map (mapRow (sh (H.length+1) U.length)) := by
  have cτ : cutLo (mapRow (sh (H.length+1) U.length) t)=cutLo t+U.length := by
    change fromEnd (t.1.map (sh (H.length+1) U.length)) (t.2+2)=_
    rw [fromEnd_map _ _ (by omega) fit]
    unfold sh; rw [if_neg (by change ¬ cutLo t<H.length+1; omega)]; rfl
  have dτ : cutHi (mapRow (sh (H.length+1) U.length) t)=cutHi t+U.length := by
    change fromEnd (t.1.map (sh (H.length+1) U.length)) (t.2+1)=_
    rw [fromEnd_map _ _ (by omega) (by omega)]
    unfold sh; rw [if_neg (by change ¬ cutHi t<H.length+1; omega)]; rfl
  unfold spanRows
  rw [cτ,dτ]
  have e1 : (H++U++V.map (mapRow (sh (H.length+1) U.length))).drop (cutLo t+U.length-1)=
      (V.map (mapRow (sh (H.length+1) U.length))).drop (cutLo t-1-H.length) := by
    rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.nil_append]
    congr 1
    simp; omega
  have e2 : (H++V).drop (cutLo t-1)=V.drop (cutLo t-1-H.length) := by
    rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append]
  rw [e1,e2,List.map_take,List.map_drop]
  congr 1
  omega

/-- An affine row whose interval lies in the later tail: the untransported
pattern takes the same transient step, and the two children correspond. -/
theorem internal_affine {H U V : Pat} {t : Row×ℕ} (bH : base<+:H)
    (vx : Valid (H++V++[t])) (sx : Stable (H++V++[t]))
    (vX : Valid (H++U++V.map (mapRow (sh (H.length+1) U.length))++
      [mapRow (sh (H.length+1) U.length) t]))
    (cX : Raw.case (H++U++V.map (mapRow (sh (H.length+1) U.length))++
      [mapRow (sh (H.length+1) U.length) t])=.M)
    (aff : Affine (H++U++V.map (mapRow (sh (H.length+1) U.length))++
      [mapRow (sh (H.length+1) U.length) t]))
    (inside : H.length<cutLo (mapRow (sh (H.length+1) U.length) t)) :
    rawStep (H++V++[t]) 0=some (child (H++V) t) ∧
    child (H++U++V.map (mapRow (sh (H.length+1) U.length)))
        (mapRow (sh (H.length+1) U.length) t)=
      H++U++(V++(spanRows (H++V) t).map
        (mapRow (sh (cutLo t) ((H++V).length+1-cutLo t)))).map
          (mapRow (sh (H.length+1) U.length)) := by
  have h2 : 2≤ H.length := by have := bH.length_le; simpa [base] using this
  have R := rowAt_last vx
  have fit := R.step_fits
  have bd := cuts R
  have cτ : cutLo (mapRow (sh (H.length+1) U.length) t)=
      sh (H.length+1) U.length (cutLo t) := fromEnd_map _ _ (by omega) fit
  have lo : H.length+1≤ cutLo t := by
    rw [cτ] at inside
    unfold sh at inside
    split_ifs at inside <;> omega
  have cτ' : cutLo (mapRow (sh (H.length+1) U.length) t)=cutLo t+U.length := by
    rw [cτ]; unfold sh; rw [if_neg (by omega)]
  have span := span_transport (U:=U) (V:=V) fit lo bd.1.le
  obtain ⟨_,affX⟩ := (affine_snoc vX).mp aff
  rw [span] at affX
  have ne : t.1≠[] := by intro e; rw [e] at fit; simp at fit
  have hdτ : (mapRow (sh (H.length+1) U.length) t).1.headD 0=
      sh (H.length+1) U.length (t.1.headD 0) := by
    change (t.1.map (sh (H.length+1) U.length)).headD 0=_
    cases e : t.1 with
    | nil => exact absurd e ne
    | cons y ys => rfl
  have affx : ∀ s∈spanRows (H++V) t,∀ y∈s.1,y<t.1.headD 0 ∨ cutLo t≤ y := by
    intro s hs y hy
    have := affX _ (List.mem_map_of_mem hs) (sh (H.length+1) U.length y)
      (List.mem_map_of_mem hy)
    rw [hdτ,cτ] at this
    rcases this with low|high
    · exact .inl ((shift_mono _ _).lt_iff_lt.mp low)
    · exact .inr ((shift_mono _ _).le_iff_le.mp high)
  have c3 : 3≤ cutLo t := by omega
  have hc := copied_affine vx c3 affx
  have hM := affine_M vx sx c3 affx
  have kX : kind (H++U++V.map (mapRow (sh (H.length+1) U.length))++
      [mapRow (sh (H.length+1) U.length) t])=.M := by
    unfold Raw.case at cX
    split_ifs at cX
    exact cX
  have hl : (H++V).length≠1 := by simp only [List.length_append]; omega
  have hl' : (H++U++V.map (mapRow (sh (H.length+1) U.length))).length≠1 := by
    simp only [List.length_append]; omega
  rw [kind_transport (Q':=H++V) (by omega) t hl' hl] at kX
  have cx : Raw.case (H++V++[t])=.M := by
    unfold Raw.case
    rw [if_neg (by simp only [List.length_append,List.length_singleton]; omega),hc,
      if_neg (by simp)]
    exact kX
  refine ⟨by simp only [rawStep,cx,if_pos,hM],?_⟩
  unfold child
  rw [span,cτ',List.map_append,List.map_map,List.map_map]
  have dl : (H++U++V.map (mapRow (sh (H.length+1) U.length))).length+1-(cutLo t+U.length)=
      (H++V).length+1-cutLo t := by
    simp only [List.length_append,List.length_map]; omega
  rw [dl,List.append_assoc (H++U)]
  congr 2
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro y _
  exact sh_comm lo

/-- Concatenation over a context that contains the base, with the closure
hypothesis restricted to transient rows that are not affine. -/
theorem concat' (hyp : MovingClosure) (n : ℕ) : ∀ H : Pat,H.length=n→base<+:H→
    ∀ U V : Pat,Valid (H++U)→Stable (H++U)→Valid (H++V)→Stable (H++V)→
    Acc (StepR rawStep) (H++U)→Acc (StepR rawStep) (H++V)→
    Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
  induction n using Nat.strong_induction_on with
  | h n outer =>
    intro H hn bH
    have n2 : 2≤ n := by have := bH.length_le; simpa [base,hn] using this
    have inner : ∀ x,Acc (TransGen (StepR rawStep)) x→∀ V,x=H++V→Valid x→Stable x→
        ∀ U,Valid (H++U)→Stable (H++U)→Acc (StepR rawStep) (H++U)→
          Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
      intro x hx
      induction hx with
      | intro x hacc ih =>
        intro V e vx sx U vU sU aU
        have ax : Acc (StepR rawStep) x := acc_transGen_iff.mp (Acc.intro x hacc)
        rcases nil_or_last V with rfl|⟨V₀,t,rfl⟩
        · simpa using aU
        · subst e
          have fit : (H++V₀).length<(H++(V₀++[t])).length := by simp
          have tk : (H++(V₀++[t])).take (H++V₀).length=H++V₀ := by
            rw [←List.append_assoc,List.take_left]
          have strict := complete_proper_prefix_strict vx sx ((ranked_iff_acc vx).mpr ax)
            (k:=(H++V₀).length) (by simp only [List.length_append]; omega) fit
          rw [tk] at strict
          have pfx : H++V₀<+:H++(V₀++[t]) := by
            rw [←List.append_assoc]; exact List.prefix_append ..
          have vpre : Valid (H++V₀) := vx.prefix (bH.trans (List.prefix_append ..)) pfx
          have spre : Stable (H++V₀) := stable_prefix vx sx pfx
          have apre := ih _ strict V₀ rfl vpre spre U vU sU aU
          have vX := valid_concat vU vx
          have sX := stable_concat vx sx sU
          rw [hn] at vX sX
          rw [List.map_append,List.map_singleton,←List.append_assoc] at vX sX ⊢
          have vZ : Valid (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
            have := valid_concat vU vpre; rwa [hn] at this
          have sZ : Stable (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
            have := stable_concat vpre spre sU; rwa [hn] at this
          refine Acc.intro _ ?_
          rintro z ⟨m,hz⟩
          cases cX : Raw.case (H++U++V₀.map (mapRow (sh (n+1) U.length))++
              [mapRow (sh (n+1) U.length) t]) with
          | zero => exact (step_zero cX hz).elim
          | del =>
            obtain rfl := step_del cX hz
            rw [List.dropLast_concat]; exact apre
          | successor =>
            obtain rfl := step_succ cX hz
            rw [List.dropLast_concat]; exact apre
          | M =>
            by_cases aff : Affine (H++U++V₀.map (mapRow (sh (n+1) U.length))++
                [mapRow (sh (n+1) U.length) t])
            · subst hn
              obtain ⟨c3,affX⟩ := (affine_snoc vX).mp aff
              have bd := cuts (rowAt_last vX)
              obtain rfl := step_M cX (affine_M vX sX c3 affX) hz
              by_cases ext : cutLo (mapRow (sh (H.length+1) U.length) t)≤ H.length
              · -- the copied interval starts in the context
                have tH : (H++U++V₀.map (mapRow (sh (H.length+1) U.length))).take
                    (cutLo (mapRow (sh (H.length+1) U.length) t)-1)=
                    H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1) := by
                  rw [List.append_assoc,List.take_append_of_le_length (by omega)]
                have lt : (H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1)).length<
                    H.length := by rw [List.length_take]; omega
                have bH₀ : base<+:H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1) :=
                  List.prefix_of_prefix_length_le bH (List.take_prefix ..)
                    (by rw [List.length_take]; simp [base]; omega)
                have cat := outer _ lt (H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1))
                  rfl bH₀
                exact child_acc vZ sZ apre c3 bd.1 bd.2 (by rw [tH]; exact cat)
              · -- the copied interval lies in the tail
                rw [←List.append_assoc] at vx sx ih
                obtain ⟨hy,shape⟩ := internal_affine bH vx sx vX cX aff (by omega)
                have step := ih _ (TransGen.single ⟨0,hy⟩)
                  (V₀++(spanRows (H++V₀) t).map
                    (mapRow (sh (cutLo t) ((H++V₀).length+1-cutLo t))))
                  (List.append_assoc ..) (raw_call_valid vx hy) (raw_stable vx sx ⟨0,hy⟩)
                  U vU sU aU
                rw [shape]
                exact step
            · have rk := hyp _ vX sX cX aff (by
                rw [List.dropLast_concat]; exact (ranked_iff_acc vZ).mpr apre)
              exact ((ranked_iff_acc vX).mp rk).inv ⟨m,hz⟩
          | limit =>
            obtain ⟨Y,a',eq,a3,aY⟩ := limit_node vX cX
            have lenEq : (H++U++V₀.map (mapRow (sh (n+1) U.length))).length=Y.length := by
              have := congrArg List.length eq
              simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using this
            obtain ⟨rfl,rowEq⟩ := List.append_inj eq lenEq
            have rowEq : mapRow (sh (n+1) U.length) t=nodeRow a'
                ((H++U++V₀.map (mapRow (sh (n+1) U.length))).length+1) :=
              List.singleton_inj.mp rowEq
            have run := node_step (eq ▸ vX) a3 aY m
            rw [←rowEq,hz] at run
            obtain rfl := Option.some.inj run
            by_cases ext : a'≤ n
            · -- the source lies in the context
              have tH : (H++U++V₀.map (mapRow (sh (n+1) U.length))).take (a'-1)=H.take (a'-1) := by
                rw [List.append_assoc,List.take_append_of_le_length (by omega)]
              have lt : (H.take (a'-1)).length<n := by rw [List.length_take]; omega
              have bH₀ : base<+:H.take (a'-1) :=
                List.prefix_of_prefix_length_le bH (List.take_prefix ..)
                  (by rw [List.length_take]; simp [base]; omega)
              have cat := outer _ lt (H.take (a'-1)) rfl bH₀
              exact limit_children vZ sZ apre aY (by rw [tH]; exact cat) (by omega) m
            · -- the source lies in the tail
              obtain ⟨s,l⟩ := t
              have sl : s.length=6 ∧ l=3 := by
                have := rowEq
                simp only [mapRow,nodeRow,if_neg (show a'≠0 by omega),Prod.mk.injEq] at this
                have h6 := congrArg List.length this.1
                simp only [List.length_map,List.length_cons,List.length_nil] at h6
                exact ⟨h6,this.2⟩
              obtain ⟨sl,rfl⟩ := sl
              rcases s with _|⟨y0,_|⟨y1,_|⟨y2,_|⟨y3,_|⟨y4,_|⟨y5,_|⟨y6,s⟩⟩⟩⟩⟩⟩⟩ <;>
                simp only [List.length_cons,List.length_nil] at sl <;> try omega
              simp only [mapRow,nodeRow,if_neg (show a'≠0 by omega),Prod.mk.injEq,List.map_cons,
                List.map_nil,List.cons.injEq,and_true,List.length_append,List.length_map] at rowEq
              obtain ⟨e0,e1,e2,e3,e4,e5⟩ := rowEq
              have z0 : y0=0 := (sh_small (by omega)).symm.trans e0
              have z1 : y1=1 := (sh_small (by omega)).symm.trans e1
              have z2 : y2=2 := (sh_small (by omega)).symm.trans e2
              have z3 : n+1≤ y3 ∧ y3+U.length=a' := by
                unfold sh at e3; split_ifs at e3 <;> omega
              have z4 : y4=(H++V₀).length+1 := by
                simp only [List.length_append]
                unfold sh at e4; split_ifs at e4 <;> omega
              have z5 : y5=(H++V₀).length+1+1 := by
                simp only [List.length_append]
                unfold sh at e5; split_ifs at e5 <;> omega
              have node : (([y0,y1,y2,y3,y4,y5] : Row),3)=nodeRow y3 ((H++V₀).length+1) := by
                simp only [nodeRow,if_neg (show y3≠0 by omega),z0,z1,z2,z4,z5]
              rw [node,←List.append_assoc] at vx sx ih
              have aV : y3≤(H++V₀).length := by
                simp only [List.length_append,List.length_map] at aY ⊢; omega
              have hy := node_step vx (by omega) aV m
              have tk : (H++V₀).take (y3-1)=H++V₀.take (y3-1-n) := by
                rw [List.take_append,List.take_of_length_le (by omega),hn]
              have dr : (H++V₀).drop (y3-1)=V₀.drop (y3-1-n) := by
                rw [List.drop_append,List.drop_of_length_le (by omega),hn,List.nil_append]
              rw [tk,dr] at hy
              have step := ih _ (TransGen.single ⟨m,hy⟩) _ (List.append_assoc ..)
                (raw_call_valid vx hy) (raw_stable vx sx ⟨m,hy⟩) U vU sU aU
              rw [List.map_append,←copies_map (by omega : n+1≤ y3)] at step
              have shape : (H++U++V₀.map (mapRow (sh (n+1) U.length))).take (a'-1)=
                  H++U++(V₀.take (y3-1-n)).map (mapRow (sh (n+1) U.length)) := by
                rw [List.take_append,List.take_of_length_le (by simp; omega),List.map_take]
                congr 2
                simp; omega
              have shape' : (H++U++V₀.map (mapRow (sh (n+1) U.length))).drop (a'-1)=
                  (V₀.drop (y3-1-n)).map (mapRow (sh (n+1) U.length)) := by
                rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                  List.nil_append]
                congr 1
                simp; omega
              rw [shape,shape',←z3.2]
              simpa [List.append_assoc] using step
    intro U V vU sU vV sV aU aV
    exact inner _ (acc_transGen_iff.mpr aV) V rfl vV sV U vU sU aU

/-- Under the restricted closure hypothesis every valid complete pattern has a rank. -/
theorem complete_ranked' (hyp : MovingClosure) : ∀ P,Valid P→Stable P→Ranked P := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro v; have := v.base_len; simp at this
  | append_singleton Q t ih =>
    intro v st
    apply (ranked_iff_acc v).mpr
    by_cases small : Q.length<2
    · have two : (Q++[t]).length=2 := by
        have := v.base_len
        simp only [List.length_append,List.length_singleton] at this ⊢; omega
      exact Acc.intro _ (by rintro z ⟨m,hz⟩; simp [rawStep,Raw.case,two] at hz)
    · have size : 2<(Q++[t]).length := by
        simp only [List.length_append,List.length_singleton]; omega
      have vQ : Valid Q := by have := v.dropLast size; rwa [List.dropLast_concat] at this
      have sQ : Stable Q := stable_prefix v st (List.prefix_append ..)
      have aQ := (ranked_iff_acc vQ).mp (ih vQ sQ)
      refine Acc.intro _ ?_
      rintro z ⟨m,hz⟩
      cases c : Raw.case (Q++[t]) with
      | zero => exact (step_zero c hz).elim
      | del =>
        obtain rfl := step_del c hz
        rw [List.dropLast_concat]; exact aQ
      | successor =>
        obtain rfl := step_succ c hz
        rw [List.dropLast_concat]; exact aQ
      | M =>
        by_cases aff : Affine (Q++[t])
        · obtain ⟨c3,affQ⟩ := (affine_snoc v).mp aff
          have bd := cuts (rowAt_last v)
          obtain rfl := step_M c (affine_M v st c3 affQ) hz
          have bH₀ : base<+:Q.take (cutLo t-1) :=
            List.prefix_of_prefix_length_le vQ.starts (List.take_prefix ..)
              (by rw [List.length_take]; simp [base]; omega)
          exact child_acc vQ sQ aQ c3 bd.1 bd.2 (concat' hyp _ (Q.take (cutLo t-1)) rfl bH₀)
        · have rk := hyp _ v st c aff (by rw [List.dropLast_concat]; exact ih vQ sQ)
          exact ((ranked_iff_acc v).mp rk).inv ⟨m,hz⟩
      | limit =>
        obtain ⟨Y,a,eq,a3,aY⟩ := limit_node v c
        have lenEq : Q.length=Y.length := by
          have := congrArg List.length eq
          simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using this
        obtain ⟨rfl,rowEq⟩ := List.append_inj eq lenEq
        have run := node_step (eq ▸ v) a3 aY m
        rw [←List.singleton_inj.mp rowEq,hz] at run
        obtain rfl := Option.some.inj run
        have bH₀ : base<+:Q.take (a-1) :=
          List.prefix_of_prefix_length_le vQ.starts (List.take_prefix ..)
            (by rw [List.length_take]; simp [base]; omega)
        exact limit_children vQ sQ aQ aY
          (concat' hyp _ (Q.take (a-1)) rfl bH₀) (by omega) m

/-- General I-1 is exactly closure of ranked complete patterns under one
transient row that moves a reference. -/
theorem general_i1_iff_movingClosure : (∀ P,Valid P→Ranked P) ↔ MovingClosure :=
  ⟨fun all P v _ _ _ _=>all P v,fun h=>general_i1_iff_complete.mpr (complete_ranked' h)⟩

/-- The restricted closure hypothesis is no weaker than the full one. -/
theorem transientClosure_iff_movingClosure : TransientClosure ↔ MovingClosure :=
  general_i1_iff_transientClosure.symm.trans general_i1_iff_movingClosure

/-- A failure of general I-1 has a ranked complete pattern whose extension by
one transient row that is not affine is unranked. -/
theorem failure_has_moving_frontier (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ ¬ Affine P ∧ Ranked P.dropLast ∧ ¬ Ranked P := by
  by_contra none
  refine fail (general_i1_iff_movingClosure.mpr ?_)
  intro P v s c a r
  by_contra bad
  exact none ⟨P,v,s,c,a,r,bad⟩

/-! Controls for the definition of `Affine`. -/

example : Affine (base++[([0,1,2,3,4],2),([3,4,5],1)]) :=
  ⟨([3,4,5],1),rfl,by decide,by decide⟩

example : Raw.case (base++[([0,1,2,3,4],2),([3,4,5],1)])=.M := by decide

example : M (base++[([0,1,2,3,4],2),([3,4,5],1)])=
    some (child (base++[([0,1,2,3,4],2)]) ([3,4,5],1)) := by decide

example : Raw.case (base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1)])=.M := by decide

example : ¬ Affine (base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1)]) := by
  rintro ⟨r,e,_,aff⟩
  obtain rfl : (([3,4,5,6] : Row),1)=r := Option.some.inj e
  revert aff
  decide

end LogicUnity.CrossRepo.RawAffineTransient

#print axioms LogicUnity.CrossRepo.RawAffineTransient.general_i1_iff_movingClosure
#print axioms LogicUnity.CrossRepo.RawAffineTransient.failure_has_moving_frontier
