import LogicUnity.CrossRepo.RoadCrossRootIncAll

/-!
# CROSS-ROOT: descriptions with small digits at every depth

The answer for a closing row over a described base is a head whose sum may contain digits
`ω^f` with `f` a notation below `ε₀`. No Mixed tape has such a description. `Fine` allows them
at every depth, and the index function `idxF` stays correct on `Fine` descriptions.

* `Fine`, `FineSum`: printable expressions with positive small digits allowed.
* `none_small`: a sorted sum that starts with a small digit is below `C`.
* `idx_fine`: the index function is correct on every clean, well-formed, fine description.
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

variable {T : ℕ → Pat} {F : O → O} {up uq : Expr} {i j : ℕ}

mutual
  /-- Stages do not decrease inward; digits below the seed are positive. -/
  def Fine (i : ℕ) : Expr → Prop
    | .seed => True
    | .move j a b s => i ≤ j ∧ Fine j a ∧ Fine j b ∧ FineSum j s
  def FineSum (i : ℕ) : Cnf → Prop
    | [] => True
    | (none,f)::t => 0 < f.repr ∧ FineSum i t
    | (some u,_)::t => Fine i u ∧ FineSum i t
end

theorem Fine.lower {u : Expr} (e : Fine j u) (h : i ≤ j) : Fine i u := by
  cases u with
  | seed => trivial
  | move => exact ⟨h.trans e.1,e.2⟩

mutual
  theorem fine_of_printable {i : ℕ} : ∀ u : Expr, Printable i u → Fine i u
    | .seed, _ => trivial
    | .move _ a b s, h =>
      ⟨h.1,fine_of_printable a h.2.1,fine_of_printable b h.2.2.1,fineSum_of_printable s h.2.2.2⟩
  theorem fineSum_of_printable {i : ℕ} : ∀ s : Cnf, PrintableSum i s → FineSum i s
    | [], _ => trivial
    | (none,_)::_, h => h.elim
    | (some u,_)::t, h => ⟨fine_of_printable u h.1,fineSum_of_printable t h.2⟩
end

/-- A sorted sum starting with a digit below the seed is below the seed. -/
theorem none_small {f : NONote} {t : Cnf} (ss : cnfSorted F ((none,f)::t)) :
    cnfVal F ((none,f)::t) < coreBound := by
  refine (cnfVal_lt_opow_succ F (α:=f.repr) ss le_rfl).trans ?_
  have l : f.repr + 1 < coreBound := by
    have h := isPrincipal_add_omega0_opow (coreBound : O)
    rw [core_power] at h
    refine h (nonote_repr_lt_coreBound f) ?_
    have := nonote_repr_lt_coreBound nOne
    rwa [nOne_repr] at this
  exact ((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq core_power

/-- `IdxOK` with fine sums. -/
structure IdxF (F : O → O) (S : O → O) (I : Cnf) (z : O) (n : ℕ) : Prop where
  sorted : cnfSorted F I
  print : FineSum 0 I
  clean : CleanSum F I
  stage : lastSum I ≤ n
  lo : cnfVal F I ≤ offset S z
  hi : offset S z ≤ cnfVal F I + 1

theorem IdxF.nil {S : O → O} {z : O} {n : ℕ} (h : offset S z ≤ 1) : IdxF F S [] z n :=
  ⟨⟨trivial,trivial⟩,trivial,trivial,Nat.zero_le n,zero_le,by
    change offset S z ≤ 0 + 1
    rwa [zero_add]⟩

theorem IdxF.move {S : O → O} {I : Cnf} {z z' : O} {n n' : ℕ} (h : IdxF F S I z n)
    (e : offset S z' = offset S z) (l : n ≤ n') : IdxF F S I z' n' :=
  ⟨h.sorted,h.print,h.clean,h.stage.trans l,e ▸ h.lo,e ▸ h.hi⟩

theorem IdxF.self (g : Jumps T F) {S : O → O} {w : Expr} (wf : w.WF F) (cl : Clean F w)
    (pw : Fine 0 w) (h : offset S (w.val F) = w.val F + 1) :
    IdxF F S [(some w,0)] (w.val F) (lastStage w) := by
  have v : cnfVal F [(some w,0)] = w.val F := by
    change (ω:O)^(w.val F + (0:NONote).repr) + 0 = _
    rw [zero_repr,add_zero,add_zero,Expr.val_eps g]
  refine ⟨⟨⟨wf,trivial⟩,trivial⟩,⟨pw,trivial⟩,⟨cl,trivial⟩,?_,?_,?_⟩
  · change max (lastStage w) 0 ≤ _
    exact max_le le_rfl (Nat.zero_le _)
  · rw [v,h]
    exact le_self_add
  · rw [v,h]

/-- **The index function is correct on fine descriptions.** -/
theorem idx_fine (g : Jumps T F) (wp : up.WF F) (wq : uq.WF F) :
    ∀ (fuel : ℕ) (w : Expr), w.wt ≤ fuel → Clean F w → w.WF F → Fine 0 w →
      IdxF F (sectionAfter F (up.val F) (uq.val F)) (idxF up uq fuel w) (w.val F)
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
      IdxF F (sectionAfter F (up.val F) (uq.val F)) [] z n := by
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
          exact IdxF.self g wf' cl' pw' (d1 (cmp_lt_val g wq wf' bz))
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
          exact IdxF.self g wf' cl' pw' (offset_fixed nS Sz)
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
        · show IdxF F _ [] _ _
          refine .nil ?_
          have z0 : headVal F 0 u' v' [] < sectionAfter F (up.val F) (uq.val F) 0 := by
            refine lt_of_not_ge fun h => ?_
            have h1 := (point_le_head hn he (fsame 0) (eA ▸ Sgt 0) (Seps 0) (cnfVal F [])).mp h
            exact absurd ((zero_le.trans_lt (Sgt 0)).trans_le h1) (lt_irrefl (0:O))
          rw [offset_zero nS z0]
          exact zero_le
        · show IdxF F _ [] _ _
          refine .nil ?_
          have z0 : headVal F 0 u' v' ((none,f₁)::t) <
              sectionAfter F (up.val F) (uq.val F) 0 := by
            refine lt_of_not_ge fun h => ?_
            have h1 := (point_le_head hn he (fsame 0) (eA ▸ Sgt 0) (Seps 0) _).mp h
            exact absurd ((none_small ss).trans (aC.trans_lt (Sgt 0))) (not_lt.mpr h1)
          rw [offset_zero nS z0]
          exact zero_le
        · show IdxF F _ (idxF up uq f w₁) _ _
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
        · show IdxF F _ (idxF up uq f v') _ _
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
        · show IdxF F _ (idxF up uq f v') _ _
          have key : ∀ c, sectionAfter F (up.val F) (uq.val F) c ≤
                headVal F 0 u' v' ((none,f₁)::t) ↔
              sectionAfter F (up.val F) (uq.val F) c ≤ v'.val F := by
            intro c
            constructor
            · intro h
              refine le_of_not_gt fun hb => ?_
              have h1 := (point_le_head hn he (flow c hb) (la.trans (Sgt c)) (Seps c) _).mp h
              exact absurd ((none_small ss).trans (aC.trans_lt (Sgt c))) (not_lt.mpr h1)
            · intro h
              exact (h.trans_lt pr.coeff).le
          exact rv.move (offset_congr key) stv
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
          · show IdxF F _ (if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v') _ _
            rw [if_pos cw]
            have m : max (v'.val F) (w₁.val F) = w₁.val F :=
              max_eq_right (cmp_lt_val g wv was.1 cw).le
            exact rw₁.move ((offset_congr key).trans (by rw [m])) stw
          · show IdxF F _ (if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v') _ _
            rw [if_neg cw]
            have m : max (v'.val F) (w₁.val F) = v'.val F :=
              max_eq_left (cmp_not_lt g wv was.1 cw)
            exact rv.move ((offset_congr key).trans (by rw [m])) stv

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
