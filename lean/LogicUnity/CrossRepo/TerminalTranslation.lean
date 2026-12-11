import LogicUnity.CrossRepo.MixedCore

/-! The last ordinary marker in a mixed row. The exceptional case is
a limit prefix with no intervening bare markers. Here the answer is
the omega-th value of the prefix enumeration. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {n d : ℕ}

private noncomputable abbrev stage (d : ℕ) (c : O) := Lv (Sd d) (scale 0) c

noncomputable def terminalValue (d : ℕ) (c : O) (x : ℕ) : O :=
  if IsSuccLimit c ∧ x=0 then stage d c ω
  else veblenWith (stage d c) (squarePhaseShift c+(x:O)) 0

noncomputable def terminalTarget (d : ℕ) (c : O) (x : ℕ) (a : O) : O :=
  if c=0 then a*((x+2:ℕ):O)
  else if c=1 then nestedPower a d+a*((x+1:ℕ):O)
  else if IsSuccLimit c ∧ x=0 then nestedPower a d*c+scaleTail c+1
  else nestedPower a d*c+a*(x:O)

/-- At a limit the incoming operator steps through the enumeration.
With no further transfers the closing leaf takes its first omega steps. -/
theorem raw_closed_mixed (d : ℕ) (es : List ℕ) (x : ℕ) :
    HasRankRaw (closedRowsD d es x) (terminalValue d (shapeOrd es) x) := by
  let c := shapeOrd es
  by_cases lim : IsSuccLimit c
  · let g := it (B (d+1)) c (action 0)
    let f := stage d c
    have C := calibrationG (good_all d) (calibrates 0) c
    have N := C.1.normal
    have nextR := C.2.1 lim
    have exp : Exp g := it_exp (raises_B _) (calibrates 0).expansive _
    have hr := (atUnit .nil .nil (.node (markerSeq 0 x (highMarkersD d es .nil)) .nil)).rank
    rw [atUnit_val] at hr
    change HasRankRaw (closedRowsD d es x)
      ((0:O)+ω^ω^(Hier ((markerSeq 0 x (highMarkersD d es .nil)).eval.op) (ω^(0:O)) 0)) at hr
    rw [zero_add,markerSeq_op,highD_op,opow_zero,B_zero_iter] at hr
    change HasRankRaw _ (ω^ω^(Hier (MH g (x:O)) 1 0)) at hr
    cases x with
    | zero =>
      have first : g 0 = f 0 := by
        apply (nextR 0).unique
        refine ⟨⟨C.1.positive,⟨0,rfl⟩⟩,?_⟩
        rintro z ⟨_,j,rfl⟩
        exact N.monotone zero_le
      have jump : Hier g 1 0 = f ω := by
        rw [←Hier_absorb exp 1 le_rfl 0,first,
          Hier_closed g N (LogicUnity.Lanes.AstraA5.range_step N nextR),zero_add,opow_one]
      have eps : (ω:O)^(f ω)=f ω := by
        have h := relative_coefficient_stage_eps (good_all d) (calibrates 0) c 0 ω
        simpa only [squarePhaseShift,if_pos lim,zero_add,veblenWith_zero] using h
      rw [Nat.cast_zero,MH_zero,jump,eps,eps] at hr
      rw [terminalValue,if_pos (And.intro lim rfl)]
      exact hr
    | succ x =>
      have cal : Calibrates f (Delta g) := by
        simpa only [wrkG,if_pos lim] using C.1
      have e : ((x+1:ℕ):O)=1+(x:O) := by rw [Nat.add_comm,Nat.cast_add,Nat.cast_one]
      rw [e,←MH_add exp,MH_one,LogicUnity.Lanes.AstraA5.calibrated_tail cal] at hr
      rw [terminalValue,if_neg (fun h=>Nat.succ_ne_zero x h.2),squarePhaseShift,if_pos lim,zero_add,e]
      exact hr
  · rw [terminalValue,if_neg (fun h=>lim h.1),squarePhaseShift,if_neg lim]
    exact raw_mixed_level_succ d es lim x

private theorem empty_context (d : ℕ) :
    ∃ C : PowerContext 0 d, C.floor = 0 := by
  suffices ∀ j D, ∀ C : PowerContext j D, C.floor = 0 →
      ∃ P : PowerContext 0 D, P.floor=0 from this d d (.hole d) rfl
  intro j
  induction j with
  | zero => exact fun _ C h=>⟨C,h⟩
  | succ j ih =>
    intro D C h
    exact ih D (C.extend 0) (by simp [PowerContext.floor,h])

private theorem coefficient_small {c a : O} (cs : c < ω^ω) (ea : (ω:O)^a=a) : c<a :=
  cs.trans (((isNormal_opow one_lt_omega0).strictMono (omega_lt_of_epsilon ea)).trans_eq ea)

private theorem terminal_chart (hR : presents (· ≤ 1) true R) (d : ℕ)
    {c : O} (hc : 1<c) :
    SourceOffsetChart R c (fun u a => nestedPower a d*c+a*u)
      (fun u a => nestedPower a d*c+a*u+(if u=0 then scaleTail c else 0)) := by
  obtain ⟨P,h⟩ := empty_context d
  have J := P.source_chart hR (zero_lt_one.trans hc) (Or.inl hc)
  change SourceOffsetChart _ _ (fun u a => P.sourceTop c u a) (fun u a => P.sourceBuffered c u a) at J
  simpa only [PowerContext.sourceBuffered,PowerContext.sourceTop,PowerContext.top,
    PowerContext.shift,h,P.prefix_eq_zero h,add_zero,max_eq_left zero_le,true_and] using J

/-- At a limit coefficient the buffered endpoint enumerates precisely the
sources for the level, so one further successor tests a positive index
divisible by omega. -/
theorem terminal_limit_endpoint (hR : presents (· ≤ 1) true R) (d : ℕ)
    {c : O} (hl : IsSuccLimit c) :
    CofinalEndpoint R (fun a => nestedPower a d*c+scaleTail c) (Lv (Sd d) (scale 0) c) c := by
  have hc := Ordinal.one_lt_of_isSuccLimit hl
  have C := terminal_chart hR d hc
  refine ⟨(calibrationG (good_all d) (calibrates 0) c).1.normal,?_,?_,?_,?_⟩
  · intro i
    simpa only [squarePhaseShift,if_pos hl,zero_add,veblenWith_zero] using
      relative_coefficient_stage_eps (good_all d) (calibrates 0) c 0 i
  · intro a ea ca
    simpa only [mul_zero,add_zero,if_true] using C.bufferLow ea ca (epsilon_pos ea)
  · intro a ea ca
    have H := C.bufferIff ea ca (epsilon_pos ea)
    simpa only [mul_zero,add_zero,if_true,original_all_ordinal_power_coefficients hR d ea
      (zero_lt_one.trans hc) ca.le,coefficientTest,if_pos hl] using H
  · intro a r ea ca ra
    simpa only [mul_zero,add_zero,if_true,max_eq_left zero_le] using
      C.step (u:=0) ea (by simpa only [max_eq_left zero_le] using ca) ra

private theorem wide_minimum (hR : presents (· ≤ 1) true R) (d : ℕ) (x : ℕ)
    {c : O} (hc : 1<c) (cs : c<ω^ω) :
    IsLeast (PowerTarget.sources R (terminalTarget d c x)) (terminalValue d c x) := by
  have C := terminal_chart hR d hc
  have N := (calibrationG (good_all d) (calibrates 0) c).1.normal
  have cp := zero_lt_one.trans hc
  simp only [terminalValue,PowerTarget.sources,terminalTarget,if_neg cp.ne',if_neg hc.ne']
  by_cases h : IsSuccLimit c ∧ x=0
  · simp only [if_pos h]
    have L := terminal_limit_endpoint hR d h.1
    have test (i : O) : R 1 (stage d c i) (nestedPower (stage d c i) d*c+scaleTail c+1) ↔
        ω ∣ i ∧ 0 < i := by
      have E := L.short_tail hR 1 i (coefficient_small cs (L.eps i))
        (one_lt_omega0.trans (omega_lt_of_epsilon (L.eps i)))
      simpa only [opow_one,zero_lt_one, true_implies] using E
    refine ⟨⟨L.eps ω,(test ω).mpr ⟨dvd_refl _,omega0_pos⟩⟩,?_⟩
    rintro a ⟨ea,reach⟩
    have ca := coefficient_small cs ea
    obtain ⟨i,rfl⟩ := (L.base ea ca).mp (rowOne_between hR le_rfl (L.lower ea ca) le_self_add reach)
    obtain ⟨⟨k,hk⟩,ip⟩ := (test i).mp reach
    apply N.monotone
    rw [hk] at ip ⊢
    exact Ordinal.le_mul_left _ (pos_of_ne_zero (fun z=>ip.ne' (by rw [z,mul_zero])))
  · simp only [if_neg h]
    have shifts : squarePhaseShift c = 0 ∨ squarePhaseShift c = 1 := by
      unfold squarePhaseShift; split <;> simp
    have phase {a : O} (ea : (ω:O)^a=a) :
        R 1 a (nestedPower a d*c+a*(x:O)) ↔
          a ∈ Set.range (veblenWith (stage d c) (squarePhaseShift c+(x:O))) := by
      apply C.phase hR N shifts (relative_coefficient_stage_eps (good_all d) (calibrates 0) c)
        _ _ _ ea (coefficient_small cs ea) ((natCast_lt_omega0 x).trans (omega_lt_of_epsilon ea)).le
      intro b eb cb
      rw [mul_zero,add_zero,original_all_ordinal_power_coefficients hR d eb cp cb.le]
      exact relative_coefficient_range (good_all d) (calibrates 0) c b
    have e := relative_coefficient_stage_eps (good_all d) (calibrates 0) c (x:O) 0
    refine ⟨⟨e,(phase e).mpr ⟨0,rfl⟩⟩,?_⟩
    rintro a ⟨ea,reach⟩
    obtain ⟨i,rfl⟩ := (phase ea).mp reach
    exact (isNormal_veblenWith N _).monotone zero_le

private theorem zero_forced (hR : presents (· ≤ n) true R) (hn : 1≤n) (d x : ℕ) :
    ForcedMinimum R n (terminalTarget d 0 x) (terminalValue d 0 x) := by
  have nl : ¬ IsSuccLimit (0:O) := fun h => (Ordinal.one_lt_of_isSuccLimit h).not_ge zero_le
  have val : terminalValue d 0 x = finiteFamily x 0 := by
    simp only [terminalValue,stage,nl,false_and,if_false,squarePhaseShift,Lv_zero,
      finiteFamily,Nat.add_comm x 1,Nat.cast_add,Nat.cast_one]
    rfl
  have bd : finiteFamily x 0 ≤ VeblenOmegaZero := by
    apply ((finiteFamily_normal x).monotone (zero_le : (0:O)≤VeblenOmegaZero)).trans_eq
    exact (mem_range_veblen omega0_ne_zero).mp
      (show VeblenOmegaZero∈Set.range (veblen ω) from ⟨0,rfl⟩) _ (natCast_lt_omega0 _)
  rw [val]
  rw [show terminalTarget d 0 x = fun a=>a*((x+2:ℕ):O) from funext (fun _=>if_pos rfl)]
  have A := finite_family_zero_anchor hR hn x bd
  have B (k : ℕ) : Anchor R n (finiteFamily x 0 * (k:O)) := by
    induction k with
    | zero => simp only [Nat.cast_zero,mul_zero]; exact anchor_zero _ _
    | succ k ih => rw [Nat.cast_succ,mul_add_one]; exact anchor_add ih A
  obtain ⟨S,sa,fs⟩ := A
  obtain ⟨T,tb,ft⟩ := B (x+2)
  refine ⟨⟨⟨finiteFamily_eps x 0,?_⟩,?_⟩,S∪T,Finset.mem_union_left _ sa,
    Finset.mem_union_right _ tb,forces_union fs ft⟩
  · exact (additive_omegaScale_conservative hR (Nat.zero_le _) hn
      ((mul_le_mul' bd (natCast_lt_omega0 _).le).trans (Order.le_succ _))).mpr
      (family_reaches_finite_scale hQ x 0 (bd.trans veblenOmega_lt_first_band.le))
  · rintro a ⟨ea,h⟩
    obtain ⟨i,rfl⟩ := finite_scale_in_family hR hn x a (epsilon_pos ea) h
    exact (finiteFamily_normal x).monotone zero_le

private theorem one_minimum (d x : ℕ) :
    IsLeast (PowerTarget.sources Q (terminalTarget d 1 x)) (terminalValue d 1 x) := by
  have nl : ¬ IsSuccLimit (1:O) := fun h => (Ordinal.one_lt_of_isSuccLimit h).ne rfl
  have val : terminalValue d 1 x = finiteNestedRank d 0 x 0 := by
    simp only [terminalValue,stage,nl,false_and,if_false,squarePhaseShift]
    rw [←Nat.cast_one (R:=O),Lv_nat,Nat.cast_one]
    rfl
  have top : terminalTarget d 1 x = fun a => nestedTop a (nestedPower a d) 0 x := by
    funext a
    simp only [terminalTarget,one_ne_zero,if_false,if_true,nestedTop,Nat.add_comm x 1,
      Nat.cast_add,Nat.cast_one]
  have eps : (ω:O)^(terminalValue d 1 x)=terminalValue d 1 x := by
    rw [terminalValue,if_neg (fun h=>nl h.1)]
    exact relative_coefficient_stage_eps (good_all d) (calibrates 0) 1 (x:O) 0
  rw [val] at eps
  rw [val,top]
  obtain ⟨_,least,G,_⟩ := original_all_signed_nested_bridge hQ d 0 x
  refine ⟨⟨eps,(presented_nested_normalization hQ le_rfl G.toNestedGadgetAt).2.2⟩,?_⟩
  rintro a ⟨ea,h⟩
  apply least.2
  rw [Set.mem_setOf_eq,presented_signed_nested_realization_iff hQ le_rfl (fun _ h=>h)]
  refine ⟨mem_range_gamma.mp ((rowOne_square_iff_gamma hQ ea).mp
    (rowOne_between hQ le_rfl (square_lt ea).le ?_ h)),h⟩
  have sq : a*a=nestedPower a 0 := by
    change a*a=a^((2:ℕ):O)
    rw [opow_natCast,pow_two]
  rw [sq]
  exact (opow_le_opow_right (epsilon_pos ea)
    (Nat.cast_le.mpr (show 0+2≤d+2 by omega))).trans le_self_add

/-- Source and endpoint are forced on a common finite sample. -/
theorem closed_mixed_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (x : ℕ) :
    ForcedMinimum R n (terminalTarget d (shapeOrd es) x) (terminalValue d (shapeOrd es) x) := by
  have cs := LogicUnity.Lanes.OpusA.shapeOrd_lt es
  have H := (PowerTarget.power (le_refl d)).shape es
  generalize shapeOrd es = c at *
  by_cases z : c=0
  · subst c; exact zero_forced hR hn d x
  rcases (Order.one_le_iff_pos.mpr (pos_of_ne_zero z)).eq_or_lt with e|hc
  · subst c
    apply PowerTarget.forcedMinimum (d:=d) _ _ hR hn (one_minimum d x)
    · rw [show terminalTarget d 1 x = fun a=>nestedPower a d+a*((x+1:ℕ):O) by
        funext; simp [terminalTarget]]
      exact (PowerTarget.power le_rfl).add (.finite .base (x+1))
    · intro a ea
      simp only [terminalTarget,one_ne_zero,if_false,if_true]
      exact add_le_add le_rfl (Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos x))
  apply PowerTarget.forcedMinimum (d:=d) _ _ hR hn (wide_minimum hQ d x hc cs)
  · by_cases h : IsSuccLimit c ∧ x=0
    · have const (b : O) (hb : b < VeblenOmegaZero) : PowerTarget d (fun _=>b) :=
        .const (hb.le.trans (iv6_candidate_ge_veblen_omega ((iv6_exact_remaining _).mpr rfl)))
          (fun _ _ hr hn=>additive_anchors_below_omegaScale hr hn _ hb)
      rw [show terminalTarget d c x = fun a=>nestedPower a d*c+scaleTail c+1 by
        funext; simp only [terminalTarget,if_neg z,if_neg hc.ne',if_pos h]]
      exact (H.add (const _ ((scaleTail_le c).trans_lt (coefficient_small cs veblenOmega_epsilon)))).add
        (const _ (one_lt_omega0.trans (omega_lt_of_epsilon veblenOmega_epsilon)))
    · rw [show terminalTarget d c x = fun a=>nestedPower a d*c+a*(x:O) by
        funext; simp only [terminalTarget,if_neg z,if_neg hc.ne',if_neg h]]
      exact H.add (.finite .base x)
  · intro a ea
    simp only [terminalTarget,if_neg z,if_neg hc.ne']
    apply (nested_grown_coeff_lower ea hc d).trans
    split
    · exact le_self_add.trans le_self_add
    · exact le_self_add

open LogicUnity.Lanes.AstraA2

/-- The first genuine lower-depth operation at the bottom of the hierarchy.
The last depth-zero marker closes by a literal M step. -/
theorem mixed_terminal_fundamental_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (es : List ℕ) (m : ℕ) :
    let k := 2^m
    let l := highMarkersD 0 es .nil
    let q := (atUnit .nil .nil (.mark l (.node (bare 0) .nil))).rows
    let child := (atUnit .nil .nil (markerSeq 0 k l)).rows
    let b := terminalValue 0 (shapeOrd es) (k-1)
    Raw.M (openRowsD 0 (es ++ [0])) = some q ∧ Raw.E q m = some child ∧
      HasRankRaw child b ∧ Raw.case child = .M ∧ Raw.M child = some (closedRowsD 0 es (k-1)) ∧
      ForcedMinimum R n (terminalTarget 0 (shapeOrd es) (k-1)) b := by
  dsimp only
  obtain ⟨_,m0,_,step,_⟩ := mixed_transient_forced hR hn 0 es
  let l := highMarkersD 0 es .nil
  let j := markerSeq 0 (2^m-1) l
  have last : markerSeq 0 (2^m) l = .mark j .nil := by
    have cnt : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
    exact (congrArg (fun k => markerSeq 0 k l) cnt.symm).trans (Term.rep_succ _ _ _)
  have hm : Term.Move .nil (atUnit .nil .nil (.mark j .nil))
      (atUnit .nil .nil (.node j .nil)) := .node (.node (.unit .mark0))
  have mv := hm.raw Placed.root (stable_of_local (by decide))
  refine ⟨m0,step m,?_⟩
  rw [last]
  have close : Raw.M (atUnit .nil .nil (.mark j .nil)).rows = some (closedRowsD 0 es (2^m-1)) := mv.2
  have hr := HasRankRaw.trans mv.1 close (raw_closed_mixed 0 es (2^m-1))
  exact ⟨hr,mv.1,close,closed_mixed_forced hR hn 0 es (2^m-1)⟩

theorem mixed_terminal_fundamental_sup (es : List ℕ) :
    (⨆ m : ℕ, terminalValue 0 (shapeOrd es) (2^(m+1)-1))=mixedOpenValue 0 (shapeOrd es+1) := by
  obtain ⟨_,_,lim,step,_,rank,_⟩ := mixed_transient_forced hQ le_rfl 0 es
  exact hasRankRaw_unique (.lim _ _ lim (fun m=>step (m+1))
    (fun m=>(mixed_terminal_fundamental_forced hQ le_rfl es (m+1)).2.2.1)) rank

theorem ii6_closed_mixed_core (d : ℕ) (es : List ℕ) (x : ℕ) :
    let b := terminalValue d (shapeOrd es) x
    b ∈ canonicalCore 2 true ∧ terminalTarget d (shapeOrd es) x b ∈ canonicalCore 2 true :=
  (closed_mixed_forced (presents_canon (· ≤ 2) true) (by decide) d es x).core

end LogicUnity.CrossRepo
