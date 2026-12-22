import LogicUnity.CrossRepo.RoadCrossRootIncIdx

/-!
# CROSS-ROOT: closing rows over one-function words on every Mixed-recognized base

The third head case and the recursion. `idxF` computes, from the description of a base and
the forms of the step's position and coefficient, a sum whose value is the index of the base
in the step's section up to one. The cases: value at or below the position (index 0); a fixed
point of the diagonal at the step's position (later stage or larger position: index the base
itself, or 1, or 0, by the coefficient); same position and same, larger or smaller
coefficient (the sum of the base; the base itself; the index of the leading digit); smaller
position (the index of the larger of the coefficient and the leading digit).

* `idxF`, `IdxOK`, `idx_spec`: the index function and its correctness.
* `proper_gen`, `all_rank`, `all_named`: rank law and name for words with index letters over
  any described base.
* `allW`, `allW_law`, `allW_names`: the program. The class `AllW` is: a closing row over a
  word in the inscribed step of two sources (with index steps by source images), over the row
  part of a recognized Mixed tape. No rank hypothesis.
* `liftW`, `den_lift`, `allG_law`, `one_function_law`: the same for words without letters, in
  the form used by the earlier clauses.
* `allCode12`, `all_law12`, `limitLaw_of_rest12`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {up uq : Expr}

/-! ## The index of a description, computed on expressions -/

/-- The expression of the leading digit of a sum. -/
def leadOf : Cnf → Option Expr
  | (some w₁,_)::_ => some w₁
  | _ => none

/-- The index sum of a description `w` relative to the head `(0, up, uq)`: the sum whose value
is, up to one, the number of points of the section of `(up, uq)` at or below the value of
`w`. Comparisons are Codex's exact comparator. -/
def idxF (up uq : Expr) : ℕ → Expr → Cnf
  | 0, _ => []
  | _+1, .seed => []
  | f+1, .move i u' v' s' =>
    if cmpExpr (.move i u' v' s') up = .gt then
      if 0 < i ∨ cmpExpr up u' = .lt then
        (if cmpExpr uq (.move i u' v' s') = .lt then [(some (.move i u' v' s'),0)] else [])
      else if cmpExpr u' up = .eq then
        if cmpExpr v' uq = .eq then s'
        else if cmpExpr v' uq = .gt then [(some (.move i u' v' s'),0)]
        else (leadOf s').elim [] (fun w₁ => idxF up uq f w₁)
      else
        (leadOf s').elim (idxF up uq f v')
          (fun w₁ => if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v')
    else []

/-- The invariant: a clean printable sorted sum below stage `n` whose value is the index of
`z` in `S` up to one. -/
structure IdxOK (F : O → O) (S : O → O) (I : Cnf) (z : O) (n : ℕ) : Prop where
  sorted : cnfSorted F I
  print : PrintableSum 0 I
  clean : CleanSum F I
  stage : lastSum I ≤ n
  lo : cnfVal F I ≤ offset S z
  hi : offset S z ≤ cnfVal F I + 1

theorem IdxOK.nil {S : O → O} {z : O} {n : ℕ} (h : offset S z ≤ 1) : IdxOK F S [] z n :=
  ⟨⟨trivial,trivial⟩,trivial,trivial,Nat.zero_le n,zero_le,by
    change offset S z ≤ 0 + 1
    rwa [zero_add]⟩

theorem IdxOK.move {S : O → O} {I : Cnf} {z z' : O} {n n' : ℕ} (h : IdxOK F S I z n)
    (e : offset S z' = offset S z) (l : n ≤ n') : IdxOK F S I z' n' :=
  ⟨h.sorted,h.print,h.clean,h.stage.trans l,e ▸ h.lo,e ▸ h.hi⟩

theorem IdxOK.self (g : Jumps T F) {S : O → O} {w : Expr} (wf : w.WF F) (cl : Clean F w)
    (pw : Printable 0 w) (h : offset S (w.val F) = w.val F + 1) :
    IdxOK F S [(some w,0)] (w.val F) (lastStage w) := by
  have v : cnfVal F [(some w,0)] = w.val F := by
    change (ω:O)^(w.val F + (0:NONote).repr) + 0 = _
    rw [zero_repr,add_zero,add_zero,Expr.val_eps g]
  refine ⟨⟨⟨wf,trivial⟩,trivial⟩,⟨pw,trivial⟩,⟨cl,trivial⟩,?_,?_,?_⟩
  · change max (lastStage w) 0 ≤ _
    exact max_le le_rfl (Nat.zero_le _)
  · rw [v,h]
    exact le_self_add
  · rw [v,h]

theorem cmp_gt_val (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : cmpExpr u w = .gt) : w.val F < u.val F := by
  have x := cmpExpr_spec g hu hw
  rw [c] at x
  exact x

theorem cmp_not_gt (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : ¬ cmpExpr u w = .gt) : u.val F ≤ w.val F := by
  have x := cmpExpr_spec g hu hw
  cases e : cmpExpr u w with
  | lt =>
    rw [e] at x
    exact (show u.val F < w.val F from x).le
  | eq =>
    rw [e] at x
    exact (show u.val F = w.val F from x).le
  | gt => exact absurd e c

theorem cmp_not_lt (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : ¬ cmpExpr u w = .lt) : w.val F ≤ u.val F := by
  have x := cmpExpr_spec g hu hw
  cases e : cmpExpr u w with
  | lt => exact absurd e c
  | eq =>
    rw [e] at x
    exact (show u.val F = w.val F from x).ge
  | gt =>
    rw [e] at x
    exact (show w.val F < u.val F from x).le

theorem printableSum_lower {i : ℕ} : ∀ s : Cnf, PrintableSum i s → PrintableSum 0 s
  | [], _ => trivial
  | (none,_)::_, h => h.elim
  | (some _,_)::t, h => ⟨h.1.lower (Nat.zero_le i),printableSum_lower t h.2⟩
/-- **The index function is correct.** For a clean, well-formed, printable description `w`,
the sum `idxF up uq fuel w` is clean, printable, sorted, below the stages of `w`, and its
value is the index of the value of `w` in the section of `(up, uq)`, up to one. -/
theorem idx_spec (g : Jumps T F) (wp : up.WF F) (wq : uq.WF F) :
    ∀ (fuel : ℕ) (w : Expr), w.wt ≤ fuel → Clean F w → w.WF F → Printable 0 w →
      IdxOK F (sectionAfter F (up.val F) (uq.val F)) (idxF up uq fuel w) (w.val F)
        (lastStage w) := by
  have hn := g.normal
  have he := g.eps
  have nS := section_normal hn he (up.val F) (uq.val F)
  have nG := level_normal hn he (up.val F) (uq.val F)
  have b0 : 0 < uq.val F := uq.val_pos g
  have aC : coreBound ≤ up.val F := up.val_ge_coreBound g
  have Sgt : ∀ c, up.val F < sectionAfter F (up.val F) (uq.val F) c := section_gt hn he _ _
  have Smem : ∀ c, sectionAfter F (up.val F) (uq.val F) c ∈
      Set.range (level (up.val F) F (uq.val F)) :=
    fun c => ((section_tail hn he _ _ _).mp ⟨c,rfl⟩).2
  have Seps : ∀ c, (ω:O)^(sectionAfter F (up.val F) (uq.val F) c) =
      sectionAfter F (up.val F) (uq.val F) c := fun c => he.atLevel hn _ _ _
  have below : ∀ {z : O} {n : ℕ}, z ≤ up.val F →
      IdxOK F (sectionAfter F (up.val F) (uq.val F)) [] z n := by
    intro z n h
    refine .nil ?_
    rw [offset_zero nS (h.trans_lt (Sgt 0))]
    exact zero_le
  intro fuel
  induction fuel with
  | zero =>
    intro w h
    cases w with
    | seed => simp [Expr.wt] at h
    | move i u' v' s' =>
      rw [Expr.wt] at h
      omega
  | succ f ih =>
    intro w hw cl wf pw
    cases w with
    | seed =>
      rw [idxF]
      exact below aC
    | move i u' v' s' =>
      have cl' := cl
      have wf' := wf
      have pw' := pw
      obtain ⟨pr,cu,cv,cs,ss⟩ := cl
      obtain ⟨wu,wv,was,_⟩ := wf
      obtain ⟨_,pu,pv,ps⟩ := pw
      rw [Expr.wt] at hw
      rw [idxF]
      by_cases gt : cmpExpr (.move i u' v' s') up = .gt
      swap
      · rw [if_neg gt]
        exact below (cmp_not_gt g wf' wp gt)
      rw [if_pos gt]
      have az : up.val F < headVal F i u' v' s' := cmp_gt_val g wf' wp gt
      have ez : (ω:O)^(headVal F i u' v' s') = headVal F i u' v' s' :=
        Expr.val_eps g (.move i u' v' s')
      by_cases dg : 0 < i ∨ cmpExpr up u' = .lt
      · rw [if_pos dg]
        have hd : Diag (up.val F) F (headVal F i u' v' s') = headVal F i u' v' s' := by
          rcases Nat.eq_zero_or_pos i with rfl|pos
          · have c : cmpExpr up u' = .lt := dg.resolve_left (lt_irrefl 0)
            have hdat := head_data g 0 u' v' s'
            have y := sec_fix (u'.val F) hn (he.pos 0) (v'.val_pos g) hdat.2
            rw [sec_zero_coef] at y
            exact y.2 _ (cmp_lt_val g wp wu c)
          · have j := support g i
            have hdat := head_data g i u' v' s'
            have fx : stage F i (headVal F i u' v' s') = headVal F i u' v' s' :=
              base_fix_of_sec (u'.val F) j.normal (j.eps.pos 0) (v'.val_pos g) hdat.2
            exact (stage_large_mem g pos ⟨_,fx⟩).2 _ az
        obtain ⟨d1,d2,d3⟩ := diag_index hn he (b:=uq.val F) az hd
        by_cases bz : cmpExpr uq (.move i u' v' s') = .lt
        · rw [if_pos bz]
          exact IdxOK.self g wf' cl' pw' (d1 (cmp_lt_val g wq wf' bz))
        · rw [if_neg bz]
          refine .nil ?_
          rcases (cmp_not_lt g wq wf' bz).eq_or_lt with e|l
          · rw [d2 e.symm]
          · rw [d3 l]
            exact zero_le_one
      rw [if_neg dg]
      obtain rfl : i = 0 := Nat.eq_zero_of_not_pos fun h => dg (.inl h)
      have ale : u'.val F ≤ up.val F := cmp_not_lt g wp wu fun h => dg (.inr h)
      by_cases ea : cmpExpr u' up = .eq
      · rw [if_pos ea]
        have eA : u'.val F = up.val F := cmp_eq_val g wu wp ea
        by_cases ce : cmpExpr v' uq = .eq
        · rw [if_pos ce]
          have eB : v'.val F = uq.val F := cmp_eq_val g wv wq ce
          have zz : Expr.val F (.move 0 u' v' s') =
              sectionAfter F (up.val F) (uq.val F) (cnfVal F s') := by
            change sectionAfter F (u'.val F) (v'.val F) _ = _
            rw [eA,eB]
          have st : lastSum s' ≤ lastStage (.move 0 u' v' s') := by
            rw [lastStage]
            exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
          exact ⟨ss,ps,cs,st,by rw [zz,offset_point nS]; exact le_self_add,
            by rw [zz,offset_point nS]⟩
        rw [if_neg ce]
        by_cases cg : cmpExpr v' uq = .gt
        · rw [if_pos cg]
          have bz : uq.val F < v'.val F := cmp_gt_val g wv wq cg
          have fixed := head_fixed g az (bz.trans pr.coeff) (.inr (.inr ⟨rfl,eA.symm,bz⟩))
          have Sz : sectionAfter F (up.val F) (uq.val F) (headVal F 0 u' v' s') =
              headVal F 0 u' v' s' := by
            change level (up.val F) F (uq.val F)
              (offset (level (up.val F) F (uq.val F)) (up.val F) + headVal F 0 u' v' s') = _
            rw [offset_absorb nG az ez]
            exact fixed
          exact IdxOK.self g wf' cl' pw' (offset_fixed nS Sz)
        rw [if_neg cg]
        have lb : v'.val F < uq.val F := by
          refine lt_of_le_of_ne (cmp_not_gt g wv wq cg) fun e => ?_
          have x := cmpExpr_spec g wv wq
          cases c : cmpExpr v' uq with
          | lt =>
            rw [c] at x
            exact absurd e (ne_of_lt x)
          | eq => exact ce c
          | gt => exact cg c
        have fsame : ∀ c, level (u'.val F) F (v'.val F)
            (sectionAfter F (up.val F) (uq.val F) c) = sectionAfter F (up.val F) (uq.val F) c := by
          intro c
          rw [eA]
          exact spoint_same hn he lb (Smem c)
        rcases s' with _|⟨⟨_|w₁,f₁⟩,t⟩
        · show IdxOK F _ [] _ _
          refine .nil ?_
          have z0 : headVal F 0 u' v' [] < sectionAfter F (up.val F) (uq.val F) 0 := by
            refine lt_of_not_ge fun h => ?_
            have h1 := (point_le_head hn he (fsame 0) (eA ▸ Sgt 0) (Seps 0) (cnfVal F [])).mp h
            exact absurd ((zero_le.trans_lt (Sgt 0)).trans_le h1) (lt_irrefl (0:O))
          rw [offset_zero nS z0]
          exact zero_le
        · exact ps.elim
        · show IdxOK F _ (idxF up uq f w₁) _ _
          have key : ∀ c, sectionAfter F (up.val F) (uq.val F) c ≤
              headVal F 0 u' v' ((some w₁,f₁)::t) ↔
              sectionAfter F (up.val F) (uq.val F) c ≤ w₁.val F := by
            intro c
            exact (point_le_head hn he (fsame c) (eA ▸ Sgt c) (Seps c) _).trans
              (le_sum_iff g ss (Seps c) (aC.trans (Sgt c).le))
          rw [cnfWt] at hw
          have r := ih w₁ (by omega) cs.1 was.1 (ps.1.lower (Nat.zero_le _))
          refine r.move (offset_congr key) ?_
          rw [lastStage,lastSum]
          exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      · rw [if_neg ea]
        have la : u'.val F < up.val F := by
          refine lt_of_le_of_ne ale fun e => ?_
          have x := cmpExpr_spec g wu wp
          cases c : cmpExpr u' up with
          | lt =>
            rw [c] at x
            exact absurd e (ne_of_lt x)
          | eq => exact ea c
          | gt =>
            rw [c] at x
            exact absurd e (ne_of_gt x)
        have flow : ∀ c, v'.val F < sectionAfter F (up.val F) (uq.val F) c →
            level (u'.val F) F (v'.val F) (sectionAfter F (up.val F) (uq.val F) c) =
              sectionAfter F (up.val F) (uq.val F) c :=
          fun c h => spoint_lower hn he la b0 (Smem c) h
        have stv : lastStage v' ≤ lastStage (.move 0 u' v' s') := by
          rw [lastStage]
          exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
        have rv := ih v' (by omega) cv wv (pv.lower (Nat.zero_le _))
        rcases s' with _|⟨⟨_|w₁,f₁⟩,t⟩
        · show IdxOK F _ (idxF up uq f v') _ _
          have key : ∀ c, sectionAfter F (up.val F) (uq.val F) c ≤ headVal F 0 u' v' [] ↔
              sectionAfter F (up.val F) (uq.val F) c ≤ v'.val F := by
            intro c
            constructor
            · intro h
              refine le_of_not_gt fun hb => ?_
              have h1 := (point_le_head hn he (flow c hb) (la.trans (Sgt c)) (Seps c)
                (cnfVal F [])).mp h
              exact absurd ((zero_le.trans_lt (Sgt c)).trans_le h1) (lt_irrefl (0:O))
            · intro h
              exact (h.trans_lt pr.coeff).le
          exact rv.move (offset_congr key) stv
        · exact ps.elim
        · have w1le : w₁.val F ≤ cnfVal F ((some w₁,f₁)::t) :=
            (le_sum_iff g ss (Expr.val_eps g w₁) (w₁.val_ge_coreBound g)).mpr le_rfl
          have key : ∀ c, sectionAfter F (up.val F) (uq.val F) c ≤
                headVal F 0 u' v' ((some w₁,f₁)::t) ↔
                sectionAfter F (up.val F) (uq.val F) c ≤ max (v'.val F) (w₁.val F) := by
            intro c
            constructor
            · intro h
              by_cases hb : sectionAfter F (up.val F) (uq.val F) c ≤ v'.val F
              · exact le_max_of_le_left hb
              · have h1 := (point_le_head hn he (flow c (not_le.mp hb)) (la.trans (Sgt c))
                  (Seps c) _).mp h
                exact le_max_of_le_right
                  ((le_sum_iff g ss (Seps c) (aC.trans (Sgt c).le)).mp h1)
            · intro h
              rcases le_max_iff.mp h with h|h
              · exact (h.trans_lt pr.coeff).le
              · exact ((h.trans w1le).trans_lt pr.last).le
          rw [cnfWt] at hw
          have rw₁ := ih w₁ (by omega) cs.1 was.1 (ps.1.lower (Nat.zero_le _))
          have stw : lastStage w₁ ≤ lastStage (.move 0 u' v' ((some w₁,f₁)::t)) := by
            rw [lastStage,lastSum]
            exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          by_cases cw : cmpExpr v' w₁ = .lt
          · show IdxOK F _ (if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v') _ _
            rw [if_pos cw]
            have m : max (v'.val F) (w₁.val F) = w₁.val F :=
              max_eq_right (cmp_lt_val g wv was.1 cw).le
            exact rw₁.move ((offset_congr key).trans (by rw [m])) stw
          · show IdxOK F _ (if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v') _ _
            rw [if_neg cw]
            have m : max (v'.val F) (w₁.val F) = v'.val F :=
              max_eq_left (cmp_not_lt g wv was.1 cw)
            exact rv.move ((offset_congr key).trans (by rw [m])) stv


local notation "εF" => (fun a : O => ε_ a)

/-! ## From the index to the rank -/

theorem absorb_one {x o δ : O} (lo : x ≤ o) (hi : o ≤ x + 1) (hδ : ω ≤ δ) : o + δ = x + δ := by
  have d : o - x ≤ 1 := (Ordinal.sub_le).mpr hi
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le lo]
  rw [add_assoc]
  congr 1
  rw [← Ordinal.add_sub_cancel_of_le hδ,← add_assoc,
    Ordinal.add_omega0 (d.trans_lt one_lt_omega0)]

/-- The answer head is proper for every sorted index sum. -/
theorem proper_gen {I : Cnf} (ss : cnfSorted εF I) (e : SegE (Option Src)) :
    Proper εF 0 up uq (ansSum I e) := by
  have g := epsilon_jump
  have hn := g.normal
  have he := g.eps
  obtain ⟨_,vs⟩ := ans_spec ss e
  have nS := section_normal hn he (up.val εF) (uq.val εF)
  have dpos : 0 < e.inc (advWeights Lr) * ω := mul_pos (inc_pos e) omega0_pos
  have hv : headVal εF 0 up uq (ansSum I e) = sectionAfter εF (up.val εF) (uq.val εF)
      (cnfVal εF I + e.inc (advWeights Lr) * ω) := by
    change sectionAfter (stage εF 0) _ _ (cnfVal εF (ansSum I e)) = _
    rw [vs]
    rfl
  constructor
  · rw [hv]
    have b0 : uq.val εF ≤ sectionAfter εF (up.val εF) (uq.val εF) 0 :=
      reach_coeff hn he ((section_tail hn he _ _ _).mp ⟨0,rfl⟩).2
    exact b0.trans_lt (nS.strictMono (dpos.trans_le le_add_self))
  · have big : cnfVal εF (ansSum I e) ≤ headVal εF 0 up uq (ansSum I e) :=
      le_section g (up.val εF) (uq.val εF) _
    have il : cnfVal εF I < headVal εF 0 up uq (ansSum I e) := by
      rw [hv]
      exact (le_section g _ _ _).trans_lt (nS.strictMono (lt_add_of_pos_right _ dpos))
    have dl : cnfVal εF (deltaCnf e) < headVal εF 0 up uq (ansSum I e) := by
      have le : cnfVal εF (deltaCnf e) ≤ headVal εF 0 up uq (ansSum I e) := by
        refine le_trans ?_ big
        rw [vs,(delta_spec e).2]
        exact le_add_self
      obtain ⟨o,e₀,hd⟩ := delta_form e
      rw [hd,cnfVal_cons] at le ⊢
      change (ω:O)^optExp εF o (e₀ + nOne) + 0 ≤ _ at le
      change (ω:O)^optExp εF o (e₀ + nOne) + 0 < _
      rw [add_zero] at le ⊢
      cases o with
      | none =>
        exact (small_lt_core (e₀ + nOne)).trans_le (Expr.val_ge_coreBound g _)
      | some w =>
        refine digit_lt_eps g w ?_ (Expr.val_eps g (.move 0 up uq (ansSum I e))) le
        rw [NONote.repr_add,nOne_repr]
        exact lt_of_lt_of_le zero_lt_one le_add_self
    rw [vs,← (delta_spec e).2]
    exact Expr.val_add_principal g (.move 0 up uq (ansSum I e)) il dl

variable {U : Pat} {w : Expr}

/-- The index sum of a description relative to two sources. -/
def idxOf (p q : Src) (w : Expr) : Cnf := idxF (form p.term) (form q.term) w.wt w

theorem idxOf_ok {p q : Src} {P : Pat} (k : describe (epsStep 5) P = some w) :
    IdxOK εF (sectionAfter εF (p.term.rank εF) (q.term.rank εF)) (idxOf p q w) (w.val εF)
      (lastStage w) := by
  have g := epsilon_jump
  obtain ⟨_,_,cw,wf⟩ := describe_in g k
  obtain ⟨_,wp,ep⟩ := form_data g p.term
  obtain ⟨_,wq,eq⟩ := form_data g q.term
  have r := idx_spec g wp wq w.wt w le_rfl cw wf (described_printable g k)
  rwa [ep,eq] at r

/-- **The rank over any described base.** The closing row over a word in the inscribed step
of two sources, its index steps by source images, and closings, over the row part of any
tape that `describe` parses, has the value of the head `(0, p, q)` with the sum
`idx + inc e · ω`. -/
theorem all_rank {p q : Src} (e : SegE (Option Src)) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (k : describe (epsStep 5) (stem ++ U) = some w) :
    HasRankRaw (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)))
      (headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨hU,eU,lU⟩ := base_of_described k
  have ok := idxOf_ok (p:=p) (q:=q) k
  have hδ : ω ≤ e.inc (advWeights Lr) * ω := Ordinal.le_mul_right _ (inc_pos e)
  have r := (jump_expr_close j LX_block e hU eU lU).rank
  rw [rank_via_section g.normal g.eps (src_pos lq) _ hδ,absorb_one ok.lo ok.hi hδ] at r
  have tgt : headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e) =
      sectionAfter εF (p.term.rank εF) (q.term.rank εF)
        (cnfVal εF (idxOf p q w) + e.inc (advWeights Lr) * ω) := by
    rw [← (form_data g p.term).2.2,← (form_data g q.term).2.2,← (ans_spec ok.sorted e).2]
    rfl
  rw [tgt]
  exact r

/-- The root at which the answer is named. -/
def rootA (w : Expr) (p q : Src) (e : SegE (Option Src)) : ℕ :=
  max (lastStage w) (max (lastStage (form p.term))
    (max (lastStage (form q.term)) (lastSum (deltaCnf e))))

theorem all_named {p q : Src} {P : Pat} (e : SegE (Option Src))
    (k : describe (epsStep 5) P = some w) :
    ∃ c, Trial.Hits (nameHead epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
        (rootA w p q e)) c ∧
      denotes epsStep (rootA w p q e,c)
        (headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)) ∧
      headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e) < height εF := by
  have g := epsilon_jump
  have ok := idxOf_ok (p:=p) (q:=q) k
  obtain ⟨cp,_,_⟩ := form_data g p.term
  obtain ⟨cq,_,_⟩ := form_data g q.term
  have dp : Digs (Printable 0) (ansSum (idxOf p q w) e) :=
    (digs_of_printable _ ok.print).add (incCnf_digs Lw_print e).mulOne
  have dc : Digs (Clean εF) (ansSum (idxOf p q w) e) :=
    (digs_of_clean _ ok.clean).add (incCnf_digs (fun i => (Lw_data i).1) e).mulOne
  have dn : Digs (fun x => lastStage x ≤ rootA w p q e) (ansSum (idxOf p q w) e) :=
    (digs_of_stage _ (ok.stage.trans (le_max_left _ _))).add
      (digs_of_stage (deltaCnf e)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨c,h,_,d,lt⟩ := nameHead_hits (n:=rootA w p q e) g (form_printable (Src.legal p)) cp
    (form_printable (Src.legal q)) cq (dp.print (ans_none ok.print e)) dc.clean
    (ans_spec ok.sorted e).1 (proper_gen ok.sorted e)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    dn.stage (Nat.zero_le _)
  exact ⟨c,h,d,lt⟩

/-! ## The program -/

section program

def tryA (P : Pat) (n : ℕ) (p q : Src) (e : SegE (Option Src)) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      ((nameHead epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
        (rootA w p q e)).run n).map fun c => (rootA w p q e,c)
  else none

def bodyA (P : Pat) (n c : ℕ) : Option Address :=
  tryA P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat wdec c.unpair.2.unpair.2 c.unpair.2.unpair.2)

/-- **The program for closing rows over a one-function word on a Mixed-recognized base.**
Parse the base with `describe`, compute the index sum with `idxF`, add the increment of the
word, compile the head. -/
def allW : LimitCode := fun P n _ => firstSome (bodyA P n) n

end program

theorem tryA_sound {p q : Src} {n : ℕ} {e : SegE (Option Src)} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryA P n p q e = some i) : denotes epsStep i x := by
  unfold tryA at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := all_named (p:=p) (q:=q) e hw
  obtain rfl := trial_value hit hc
  have rP := all_rank e lp lq hw
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

theorem allW_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : allW P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryA_sound tg hc

/-- **The class: one syntactic condition.** A closing row over a word in the inscribed step
of two sources, its index steps by source images, concatenations, repetitions and closings,
over the row part of a recognized Mixed tape. -/
def AllW (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (e : SegE (Option Src)),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)) ∧
    recognized epsStep (stem ++ U) = true

theorem allW_solves {P : Pat} (K : AllW P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (allW P n s).isSome = true := by
  obtain ⟨U,p,q,e,lp,lq,eP,rc⟩ := K
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := all_named (p:=p) (q:=q) e k
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (wCode e))
  refine ⟨max n₁ (c+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyA
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,wCode_spec e _ le_rfl]
  unfold tryA
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (((nameHead epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
    (rootA w p q e)).run n).map fun c => (rootA w p q e,c)).isSome = true
  rw [(nameHead epsStep 0 _ _ _ _).stays l1 hit]
  rfl

/-- **The program is a limit law on the whole class.** -/
theorem allW_law : LimitLawOn AllW allW :=
  ⟨fun _ _ tg _ _ _ _ _ h => allW_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := allW_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- **Every tape of the class is a target and is named.** -/
theorem allW_names {P : Pat} (K : AllW P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i, allW P n s = some i ∧
      denotes epsStep i x := by
  have g := epsilon_jump
  obtain ⟨k₀,h⟩ := allW_solves K
  obtain ⟨U,p,q,e,lp,lq,eP,rc⟩ := K
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨_,_,_,lt⟩ := all_named (p:=p) (q:=q) e k
  have rP := all_rank e lp lq k
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨hU,eU,lU⟩ := base_of_described k
  have vd : Valid (stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))) :=
    (jump_expr_close (linked_level hV hW g) LX_block e hU eU lU).root.valid
  rw [← eP] at rP vd
  have tg : Target P _ := ⟨vd,rP,lt⟩
  refine ⟨_,tg,k₀,fun n hn s' => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (h n hn s')
  exact ⟨i,ei,allW_safe tg ei⟩

/-! ## Words without letters -/

/-- A word in the step alone, as a word with letters. -/
def liftW : SegE Unit → SegE (Option Src)
  | .atom _ => .atom none
  | .cat x y => .cat (liftW x) (liftW y)
  | .rep x m => .rep (liftW x) m
  | .cap x => .cap (liftW x)

theorem den_lift (L : ℕ → Pat) (X : Src → Pat) : ∀ e : SegE Unit,
    (liftW e).den (advAtoms L X) = e.den (fun _ => L)
  | .atom _ => rfl
  | .cat x y => by rw [liftW,SegE.den,SegE.den,den_lift L X x,den_lift L X y]
  | .rep x m => by rw [liftW,SegE.den,SegE.den,den_lift L X x]
  | .cap x => by rw [liftW,SegE.den,SegE.den,den_lift L X x]

/-- **The one-function case over Mixed-recognized bases, complete.** For all sources `p`, `q`
with levels, every word `e` in the inscribed step of `p`, `q` and its closings, and every
base `U` such that `stem ++ U` is a recognized Mixed tape: the closing row over `e` on `U` is
a target, and from some fuel on the program `allW` returns a name of its rank. One syntactic
class, no rank hypothesis. -/
theorem one_function_law {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (rc : recognized epsStep (stem ++ U) = true) :
    ∃ x, Target (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) x ∧
      ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i,
        allW (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) n s = some i ∧
          denotes epsStep i x := by
  have K : AllW (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) :=
    ⟨U,p,q,liftW e,lp,lq,by rw [den_lift],rc⟩
  exact allW_names K

/-! ## The combined program -/

def allCode12 : LimitCode := orCode allCode11 allW

def Covered12 (P : Pat) : Prop := Covered11 P ∨ AllW P

theorem all_law12 : LimitLawOn Covered12 allCode12 := all_law11.or allW_law

theorem limitLaw_of_rest12 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered12 P) f) :
    LimitLaw (orCode allCode12 f) := by
  refine limitLaw_iff.mpr ((all_law12.or h).mono fun P n => ?_)
  by_cases c : Covered12 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.idx_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.proper_gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.allW_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.allW_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.one_function_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law12
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest12
