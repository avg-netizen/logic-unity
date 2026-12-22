import LogicUnity.CrossRepo.RoadCrossRootCalcCross

/-!
# CROSS-ROOT: cones are chains, and in-place descent is complete on linked blocks

* `cone_chain`: in the cone of a root, a node of smaller rank is in the cone of every node
  of larger rank.
* `inplace_complete`: a linked block reached from a block is reached in place.
* `inplace_of_ranks`: two blocks in place below a common block, the one of smaller rank is in
  place below the other. This is statement (G) with `Y` the image itself.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W Y D B X A C : Pat} {a b z x y : O}
variable {p i j m pivot : ℕ}

/-! ## Cones are chains -/

theorem reach_cases (w : Reaches P Q) : P = Q ∨ ∃ c, StepR rawStep c P ∧ Reaches c Q := by
  cases w with
  | refl => exact .inl rfl
  | tail h s => exact .inr ⟨_,s,h⟩

theorem walk_reach {xs : List ℕ} : ∀ {P : Pat}, walk rawStep P xs = some Q → Reaches P Q := by
  induction xs with
  | nil =>
    intro P w
    obtain rfl : P = Q := Option.some.inj w
    exact Reaches.refl _
  | cons i xs ih =>
    intro P w
    obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
    exact (Reaches.call ⟨i,e⟩).trans (ih f)

theorem reach_rank (w : Reaches P Q) (r : HasRankRaw P x) : ∃ y ≤ x, HasRankRaw Q y := by
  obtain ⟨xs,e⟩ := reach_walk w
  exact DotConeDescent.rank_below_walk r e

/-- Two calls of one node: the call with the smaller index is in the cone of the other. -/
theorem step_join (h : Root N) (ea : rawStep N i = some A) (eb : rawStep N j = some C)
    (le : i ≤ j) : Reaches C A := by
  cases c : Raw.case N with
  | zero => simp [rawStep,c] at ea
  | del =>
    obtain rfl : N.dropLast = A := by
      by_cases i0 : i = 0
      · simpa [rawStep,c,i0] using ea
      · simp [rawStep,c,i0] at ea
    obtain rfl : N.dropLast = C := by
      by_cases j0 : j = 0
      · simpa [rawStep,c,j0] using eb
      · simp [rawStep,c,j0] at eb
    exact Reaches.refl _
  | successor =>
    obtain rfl : N.dropLast = A := by
      by_cases i0 : i = 0
      · simpa [rawStep,c,i0] using ea
      · simp [rawStep,c,i0] at ea
    obtain rfl : N.dropLast = C := by
      by_cases j0 : j = 0
      · simpa [rawStep,c,j0] using eb
      · simp [rawStep,c,j0] at eb
    exact Reaches.refl _
  | M =>
    have ma : M N = some A := by
      by_cases i0 : i = 0
      · simpa [rawStep,c,i0] using ea
      · simp [rawStep,c,i0] at ea
    have mb : M N = some C := by
      by_cases j0 : j = 0
      · simpa [rawStep,c,j0] using eb
      · simp [rawStep,c,j0] at eb
    obtain rfl : A = C := Option.some.inj (ma.symm.trans mb)
    exact Reaches.refl _
  | limit =>
    have ha : E N (i+1) = some A := by simpa [rawStep,c] using ea
    have hb : E N (j+1) = some C := by simpa [rawStep,c] using eb
    have pre := DotConeDescent.E_prefix_at (Nat.succ_le_succ le) ha hb
    exact reach_pre (h.child eb) pre ((h.child ea).valid.starts.length_le)

/-- **Cones are chains.** -/
theorem cone_chain {N : Pat} (acc : Acc (StepR rawStep) N) :
    ∀ {A C : Pat} {x y : O}, Root N → Reaches N A → Reaches N C → HasRankRaw A x →
      HasRankRaw C y → x < y → Reaches C A := by
  induction acc with
  | intro N _ ih =>
    intro A C x y h wa wc ra rc lt
    rcases reach_cases wc with rfl|⟨c,⟨j,ej⟩,rc'⟩
    · exact wa
    rcases reach_cases wa with rfl|⟨a',⟨i,ei⟩,ra'⟩
    · obtain ⟨y',le,ry⟩ := reach_rank wc ra
      rw [hasRankRaw_unique rc ry] at lt
      exact absurd lt (not_lt.mpr le)
    rcases le_total i j with le|le
    · exact ih c ⟨j,ej⟩ (h.child ej) ((step_join h ei ej le).trans ra') rc' ra rc lt
    · exact ih a' ⟨i,ei⟩ (h.child ei) ra' ((step_join h ej ei le).trans rc') ra rc lt

/-! ## Leaving an initial node -/

theorem not_form_root (j : ℕ) : ¬ Form (nodeRow 0 j) := by
  intro h
  have e : nodeRow 0 j = ([0,1,2,j,j+1],2) := rfl
  rw [e] at h
  cases h with
  | upper u => exact absurd (u.1 0 (by simp)) (by decide)

theorem copies_mono {n n' : ℕ} (h : n ≤ n') (c : ℕ) (R : Pat) :
    RawTransientClosure.copies c R n <+: RawTransientClosure.copies c R n' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [RawTransientClosure.copies]
    exact ih.trans (List.prefix_append _ _)

/-- A linked block reached through a call at an initial node is reached from the block under
the initial node. -/
theorem initial_exit (k : Block (D ++ [nodeRow 3 (slot D)]) b)
    (ei : rawStep (stem ++ (D ++ [nodeRow 3 (slot D)])) i = some C) (lY : Linked Y)
    (rc : Reaches C (stem ++ Y)) : Reaches (stem ++ D) (stem ++ Y) := by
  obtain ⟨_,kD,_⟩ := k.prefix
  have vD : Valid (base ++ (Above.leaf ++ D)) := by
    rw [← List.append_assoc]
    exact kD.root.valid
  have pos : 0 < (Above.leaf ++ D).length := by simp [Above.leaf]
  have bd := valid_suffix_bounds vD rfl (show base.length+1=3 by decide)
  have eqN : stem ++ (D ++ [nodeRow 3 (slot D)]) =
      (base ++ (Above.leaf ++ D)) ++ [nodeRow 3 (slot D)] := by
    simp only [stem,List.append_assoc]
  have cl : Raw.case (stem ++ (D ++ [nodeRow 3 (slot D)])) = .limit := by
    rw [eqN]
    exact case_node (Above.leaf ++ D) 3 _
  have hE : E (stem ++ (D ++ [nodeRow 3 (slot D)])) (i+1) = some C := by
    simpa [rawStep,cl] using ei
  have eC : C = base ++ RawTransientClosure.copies 3 (Above.leaf ++ D) (2^(i+1)) := by
    rw [eqN,E_suffix (U:=base) (B:=Above.leaf ++ D) (h:=3) rfl le_rfl pos bd (slot D) (i+1),
      layout_copies] at hE
    exact (Option.some.inj hE).symm
  have two : RawTransientClosure.copies 3 (Above.leaf ++ D) (1+1) =
      (Above.leaf ++ D) ++ (Above.leaf ++ D).map
        (mapRow (sh 3 (Above.leaf ++ D).length)) := by
    rw [RawTransientClosure.copies,copies_one,Nat.mul_one]
  have row : mapRow (sh 3 (Above.leaf ++ D).length) (nodeRow 0 3) =
      nodeRow 0 (3+(Above.leaf ++ D).length) := by
    simp [mapRow,nodeRow,sh]
    omega
  have pre : base ++ ((Above.leaf ++ D) ++ [nodeRow 0 (3+(Above.leaf ++ D).length)]) <+: C := by
    rw [eC]
    refine (List.prefix_append_right_inj _).mpr (List.IsPrefix.trans ?_
      (copies_mono (show 1+1 ≤ 2^(i+1) from by
        have := Nat.one_le_two_pow (n:=i)
        rw [pow_succ]
        omega) 3 _))
    rw [two]
    refine (List.prefix_append_right_inj _).mpr ?_
    change [nodeRow 0 (3+(Above.leaf ++ D).length)] <+:
      (nodeRow 0 3 :: D).map (mapRow (sh 3 (Above.leaf ++ D).length))
    rw [List.map_cons,row]
    exact ⟨_,rfl⟩
  have bad : ¬ base ++ ((Above.leaf ++ D) ++ [nodeRow 0 (3+(Above.leaf ++ D).length)]) <+:
      stem ++ Y := by
    intro pr
    have e2 : base ++ ((Above.leaf ++ D) ++ [nodeRow 0 (3+(Above.leaf ++ D).length)]) =
        stem ++ (D ++ [nodeRow 0 (3+(Above.leaf ++ D).length)]) := by
      simp only [stem,List.append_assoc]
    rw [e2] at pr
    obtain ⟨Z,hZ⟩ := (List.prefix_append_right_inj _).mp pr
    exact not_form_root _ (lY (nodeRow 0 (3+(Above.leaf ++ D).length)) (by rw [← hZ]; simp))
  obtain ⟨xs,w⟩ := reach_walk rc
  rcases frozen (k.root.child ei) pre w with q|⟨ys,q⟩
  · exact absurd q bad
  · cases ys with
    | nil =>
      have e3 := Option.some.inj q
      exact absurd (e3 ▸ List.prefix_refl _) bad
    | cons i' ys =>
      obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp q
      have cs : Raw.case (base ++ ((Above.leaf ++ D) ++
          [nodeRow 0 (3+(Above.leaf ++ D).length)])) = .successor := by
        rw [← List.append_assoc]
        exact case_node (Above.leaf ++ D) 0 _
      have eR : R = stem ++ D := by
        have key : ∀ Bp : Pat, Raw.case Bp = .successor → rawStep Bp i' = some R →
            Bp.dropLast = R := by
          intro Bp cb eb
          by_cases i0 : i' = 0
          · simpa [rawStep,cb,i0] using eb
          · simp [rawStep,cb,i0] at eb
        have x := key _ cs e
        rw [← x,← List.append_assoc,List.dropLast_concat]
        simp only [stem,List.append_assoc]
      rw [eR] at f
      exact walk_reach f

/-! ## In-place descent is complete -/

theorem inplace_complete : ∀ P, Acc (StepR rawStep) P → ∀ {X : Pat} {b : O}, Block X b →
    Reaches P (stem ++ X) → ∀ {Y : Pat}, Linked Y → Reaches (stem ++ X) (stem ++ Y) →
      InPlace X Y := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro X b k rP Y lY w
    rcases reach_cases rP with rfl|⟨c,sc,rc⟩
    swap
    · exact ih c sc k rc lY w
    rcases reach_cases w with eqY|⟨c,⟨i,ei⟩,rc⟩
    · obtain rfl := List.append_cancel_left eqY
      exact .refl _
    rcases nil_or_last X with rfl|⟨D,t,rfl⟩
    · by_cases y0 : Y = []
      · rw [y0]
        exact .refl _
      · exfalso
        obtain ⟨y,le,ry⟩ := reach_rank w k.rank
        have rt := k.root.reached w
        have gap := prefix_gap rt.valid rt.stable rt.free ry k.rank
          ((List.prefix_append_right_inj stem).mpr (List.nil_prefix))
          (by rw [stem_len]; omega)
          (by
            rw [stem_len,stem_len]
            have : 0 < Y.length := List.length_pos_iff.mpr y0
            simp only [List.length_nil]
            omega)
        exact absurd (gap.trans le) (not_le.mpr (lt_add_one _))
    · have v' : Valid ((stem ++ D) ++ [t]) := by
        rw [List.append_assoc]
        exact k.root.valid
      rcases Form.view (i:=slot D) (RawAffineTransient.rowAt_last v') (k.linked t (by simp)) with hi|⟨p,lo,fit,rfl⟩
      · obtain ⟨g0,_,r⟩ := upper_calls (pivot:=0) unit k hi
        have hM : M (stem++(D++[t])) = some c := by
          by_cases i0 : i = 0
          · simpa [rawStep,g0,i0] using ei
          · simp [rawStep,g0,i0] at ei
        obtain ⟨W,rfl,_,lk⟩ := r c hM
        have rw := k.root.child ei
        obtain ⟨x,rx⟩ := rw.ranked
        exact .upper hi hM (ih _ ⟨i,ei⟩ ⟨lk,rw,rx⟩ (Reaches.refl _) lY rc)
      · obtain ⟨_,kD,rD⟩ := k.prefix
        have big : 4 ≤ slot D := by rw [slot_eq]; omega
        rcases lo.eq_or_lt with rfl|lo4
        · rcases reach_cases rD with eqD|⟨c',sc',rc'⟩
          · have := congrArg List.length eqD
            simp at this
          · exact .pre (List.prefix_append D _)
              (ih c' sc' kD rc' lY (initial_exit k ei lY rc))
        · obtain ⟨g0,_⟩ := node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=slot D) lo big
          have hE : E (stem++(D++[nodeRow p (slot D)])) (i+1) = some c := by
            simpa [rawStep,g0] using ei
          have r := later_calls (pivot:=0) unit kD.root.valid kD.linked lo4 fit big (i+1)
          obtain ⟨W,rfl,_,lk⟩ := r c hE
          have rw := k.root.child ei
          obtain ⟨x,rx⟩ := rw.ranked
          exact .node lo4 fit hE (ih _ ⟨i,ei⟩ ⟨lk,rw,rx⟩ (Reaches.refl _) lY rc)

/-- **Statement (G), in general.** Two blocks in place below a common block: the one of
smaller rank is in place below the other. -/
theorem inplace_of_ranks (hU : Block U z) (dX : InPlace U X) (dY : InPlace U Y)
    (hX : Block X x) (hY : Block Y y) (lt : y < x) : InPlace X Y := by
  have r0 : Root (lay 0 [] U) := by rw [lay_nil]; exact hU.root
  obtain ⟨aX,_⟩ := InPlace.under (pivot:=0) unit dX hU r0
  obtain ⟨aY,_⟩ := InPlace.under (pivot:=0) unit dY hU r0
  rw [lay_nil,lay_nil] at aX aY
  have ch := cone_chain (raw_calls_accessible hU.rank) hU.root aY aX hY.rank hX.rank lt
  exact inplace_complete _ (raw_calls_accessible hX.rank) hX (Reaches.refl _) hY.linked ch

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cone_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.initial_exit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inplace_of_ranks
