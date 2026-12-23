import LogicUnity.CrossRepo.RoadCrossRootGenDesc

/-!
# CROSS-ROOT: the index relative to a head of any stage

* `idxS k up uq`: from an expression, a sum whose value is, up to one, the number of points of
  the section of `(k, up, uq)` at or below it. `idxS_spec`.
* `idxDS`, `headS`, `head_rankS`: the same for a description, and the rank of a step of stage
  `k` over a described base with a good increment whose letters are fine at stage `k`.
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
variable {T : ℕ → Pat} {F : O → O} {a b s z : O} {i j k m n : ℕ}
variable {u v w up uq : Expr} {c d I J : Cnf} {f : NONote}

/-- The larger of two expressions. -/
def maxE (u v : Expr) : Expr := if cmpExpr u v = .lt then v else u

theorem maxE_val (g : Jumps T F) (hu : u.WF F) (hv : v.WF F) :
    (maxE u v).val F = max (u.val F) (v.val F) := by
  unfold maxE
  split_ifs with h
  · exact (max_eq_right (cmp_lt_val g hu hv h).le).symm
  · exact (max_eq_left (cmp_not_lt g hu hv h)).symm

theorem maxE_cases (u v : Expr) : maxE u v = u ∨ maxE u v = v := by
  unfold maxE; split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- The largest of the position, the coefficient and the leading letter. -/
def topE (u v : Expr) (s : Cnf) : Expr :=
  match s with
  | (some w,_)::_ => maxE (maxE u v) w
  | _ => maxE u v

def idxS (k : ℕ) (up uq : Expr) : ℕ → Expr → Cnf
  | 0, _ => []
  | _+1, .seed => []
  | n+1, .move i u v s =>
    if cmpExpr (.move i u v s) up = .gt then
      if k < i ∨ (i = k ∧ cmpExpr up u = .lt) then
        if cmpExpr uq (.move i u v s) = .lt then [(some (.move i u v s),0)] else []
      else if i = k ∧ cmpExpr u up = .eq ∧ cmpExpr v uq = .eq then s
      else if i = k ∧ cmpExpr u up = .eq ∧ cmpExpr v uq = .gt then [(some (.move i u v s),0)]
      else idxS k up uq n (topE u v s)
    else []

/-- The invariant. -/
structure IdxK (k : ℕ) (F : O → O) (S : O → O) (I : Cnf) (z : O) : Prop where
  sorted : cnfSorted F I
  print : FineSum k I
  clean : CleanSum F I
  lo : cnfVal F I ≤ offset S z
  hi : offset S z ≤ cnfVal F I + 1

theorem IdxK.nil {S : O → O} (h : offset S z ≤ 1) : IdxK k F S [] z :=
  ⟨⟨trivial,trivial⟩,trivial,trivial,zero_le,by
    change offset S z ≤ 0 + 1
    rwa [zero_add]⟩

theorem IdxK.move {S : O → O} {z' : O} (h : IdxK k F S I z) (e : offset S z' = offset S z) :
    IdxK k F S I z' :=
  ⟨h.sorted,h.print,h.clean,e ▸ h.lo,e ▸ h.hi⟩

theorem IdxK.self (g : Jumps T F) {S : O → O} (wf : w.WF F) (cl : Clean F w)
    (pw : Fine k w) (h : offset S (w.val F) = w.val F + 1) :
    IdxK k F S [(some w,0)] (w.val F) := by
  have v : cnfVal F [(some w,0)] = w.val F := by
    change (ω:O)^(w.val F + (0:NONote).repr) + 0 = _
    rw [zero_repr,add_zero,add_zero,Expr.val_eps g]
  refine ⟨⟨⟨wf,trivial⟩,trivial⟩,⟨pw,trivial⟩,⟨cl,trivial⟩,?_,?_⟩
  · rw [v,h]; exact le_self_add
  · rw [v,h]

/-- The three parts of `topE` as a bound. -/
theorem topE_spec (g : Jumps T F) (hu : u.WF F) (hv : v.WF F) (hs : cnfSorted F c)
    (es : (ω:O)^s = s) (cs : coreBound ≤ s) (cc : CleanSum F c) (cu : Clean F u) (cv : Clean F v)
    (fu : Fine i u) (fv : Fine i v) (fs : FineSum i c) :
    (topE u v c).WF F ∧ Clean F (topE u v c) ∧ Fine i (topE u v c) ∧
      (s ≤ (topE u v c).val F ↔ s ≤ u.val F ∨ s ≤ v.val F ∨ s ≤ cnfVal F c) ∧
      (topE u v c).wt < (Expr.move j u v c).wt := by
  have m1 : (maxE u v).WF F ∧ Clean F (maxE u v) ∧ Fine i (maxE u v) ∧
      (maxE u v).wt ≤ u.wt + v.wt := by
    rcases maxE_cases u v with e|e <;> rw [e]
    · exact ⟨hu,cu,fu,Nat.le_add_right _ _⟩
    · exact ⟨hv,cv,fv,Nat.le_add_left _ _⟩
  have small : cnfVal F c < coreBound → (s ≤ (maxE u v).val F ↔
      s ≤ u.val F ∨ s ≤ v.val F ∨ s ≤ cnfVal F c) := fun h => by
    rw [maxE_val g hu hv,le_max_iff]
    exact ⟨fun h => h.imp_right .inl,fun q => q.imp_right fun q => q.resolve_right
      (not_le.mpr (h.trans_le cs))⟩
  rcases c with _|⟨⟨_|w,e⟩,t⟩
  · refine ⟨m1.1,m1.2.1,m1.2.2.1,small (Expr.val_pos g .seed),?_⟩
    have := m1.2.2.2
    change (maxE u v).wt < _
    rw [Expr.wt]; omega
  · refine ⟨m1.1,m1.2.1,m1.2.2.1,small (none_small hs),?_⟩
    have := m1.2.2.2
    change (maxE u v).wt < _
    rw [Expr.wt]; omega
  · have hw := hs.1.1
    refine ⟨?_,?_,?_,?_,?_⟩
    · rcases maxE_cases (maxE u v) w with e|e <;> rw [topE,e]
      · exact m1.1
      · exact hw
    · rcases maxE_cases (maxE u v) w with e|e <;> rw [topE,e]
      · exact m1.2.1
      · exact cc.1
    · rcases maxE_cases (maxE u v) w with e|e <;> rw [topE,e]
      · exact m1.2.2.1
      · exact fs.1
    · rw [topE,maxE_val g m1.1 hw,maxE_val g hu hv,le_max_iff,le_max_iff,or_assoc,
        le_sum_iff g hs es cs]
    · have := m1.2.2.2
      rcases maxE_cases (maxE u v) w with e|e <;> rw [topE,e,Expr.wt,cnfWt] <;> omega

/-- A point of a section of stage `k` is fixed by every earlier or lower function with smaller
arguments. -/
theorem lower_fixed (g : Jumps T F) (hb : 0 < b) (hs : s ∈ Set.range (level a (stage F k) b))
    {a' b' : O} (h : i < k ∨ (i = k ∧ a' < a) ∨ (i = k ∧ a' = a ∧ b' < b))
    (as : a' < s) (bs : b' < s) : level a' (stage F i) b' s = s := by
  have jk := support g k
  rcases h with h|⟨rfl,h⟩|⟨rfl,rfl,h⟩
  · have ji := support g i
    have fx := base_fix_of_sec a jk.normal (jk.eps.pos 0) hb hs
    have d := (stage_large_mem g h ⟨_,fx⟩).2 _ as
    have mem := (diag_eq_self_iff a' ji.normal (ji.eps.pos 0) (zero_le.trans_lt bs)).mp d
    exact (sec_fix a' ji.normal (ji.eps.pos 0) bs mem).1
  · exact spoint_lower jk.normal jk.eps h hb hs bs
  · exact spoint_same jk.normal jk.eps h hs

theorem idxS_spec (g : Jumps T F) (wp : up.WF F) (wq : uq.WF F) :
    ∀ (n : ℕ) (w : Expr), w.wt ≤ n → Clean F w → w.WF F → Fine 0 w →
      IdxK k F (sectionAfter (stage F k) (up.val F) (uq.val F)) (idxS k up uq n w) (w.val F) := by
  have jk := support g k
  have hn := jk.normal
  have he := jk.eps
  have nS := section_normal hn he (up.val F) (uq.val F)
  have b0 : 0 < uq.val F := uq.val_pos g
  have aC : coreBound ≤ up.val F := up.val_ge_coreBound g
  have Sgt : ∀ c, up.val F < sectionAfter (stage F k) (up.val F) (uq.val F) c :=
    section_gt hn he _ _
  have Smem : ∀ c, sectionAfter (stage F k) (up.val F) (uq.val F) c ∈
      Set.range (level (up.val F) (stage F k) (uq.val F)) :=
    fun c => ((section_tail hn he _ _ _).mp ⟨c,rfl⟩).2
  have Seps : ∀ c, (ω:O)^(sectionAfter (stage F k) (up.val F) (uq.val F) c) =
      sectionAfter (stage F k) (up.val F) (uq.val F) c := fun c => he.atLevel hn _ _ _
  have below : ∀ {z : O}, z ≤ up.val F →
      IdxK k F (sectionAfter (stage F k) (up.val F) (uq.val F)) [] z := by
    intro z h
    refine .nil ?_
    rw [offset_zero nS (h.trans_lt (Sgt 0))]
    exact zero_le
  intro n
  induction n with
  | zero =>
    intro w h
    cases w with
    | seed => simp [Expr.wt] at h
    | move i u v s => rw [Expr.wt] at h; omega
  | succ n ih =>
    intro w hw cl wf pw
    cases w with
    | seed => rw [idxS]; exact below aC
    | move i u v s =>
      have cl' := cl
      have wf' := wf
      have pw' := pw
      obtain ⟨pr,cu,cv,cs,ss⟩ := cl
      obtain ⟨wu,wv,_,_⟩ := wf
      obtain ⟨_,pu,pv,ps⟩ := pw
      rw [idxS]
      by_cases gt : cmpExpr (.move i u v s) up = .gt
      swap
      · rw [if_neg gt]; exact below (cmp_not_gt g wf' wp gt)
      rw [if_pos gt]
      have az : up.val F < headVal F i u v s := cmp_gt_val g wf' wp gt
      have hdat := head_data g i u v s
      by_cases dg : k < i ∨ (i = k ∧ cmpExpr up u = .lt)
      · rw [if_pos dg]
        have ki : k ≤ i := dg.elim le_of_lt fun h => h.1.ge
        have hd : Diag (up.val F) (stage F k) (headVal F i u v s) = headVal F i u v s := by
          rcases dg with h|⟨rfl,h⟩
          · have j := support g i
            have fx := base_fix_of_sec (u.val F) j.normal (j.eps.pos 0) (v.val_pos g) hdat.2
            exact (stage_large_mem g h ⟨_,fx⟩).2 _ az
          · have y := sec_fix (u.val F) hn (he.pos 0) (v.val_pos g) hdat.2
            rw [sec_zero_coef] at y
            exact y.2 _ (cmp_lt_val g wp wu h)
        obtain ⟨d1,d2,d3⟩ := diag_index hn he (b:=uq.val F) az hd
        by_cases bz : cmpExpr uq (.move i u v s) = .lt
        · rw [if_pos bz]
          exact IdxK.self g wf' cl' ⟨ki,pu,pv,ps⟩ (d1 (cmp_lt_val g wq wf' bz))
        · rw [if_neg bz]
          refine .nil ?_
          rcases (cmp_not_lt g wq wf' bz).eq_or_lt with e|l
          · rw [d2 e.symm]
          · rw [d3 l]; exact zero_le_one
      rw [if_neg dg]
      have ik : i ≤ k := not_lt.mp fun h => dg (.inl h)
      by_cases eq : i = k ∧ cmpExpr u up = .eq ∧ cmpExpr v uq = .eq
      · rw [if_pos eq]
        obtain ⟨rfl,ea,eb⟩ := eq
        have zz : Expr.val F (.move i u v s) =
            sectionAfter (stage F i) (up.val F) (uq.val F) (cnfVal F s) := by
          change sectionAfter (stage F i) (u.val F) (v.val F) _ = _
          rw [cmp_eq_val g wu wp ea,cmp_eq_val g wv wq eb]
        exact ⟨ss,ps,cs,by rw [zz,offset_point nS]; exact le_self_add,by rw [zz,offset_point nS]⟩
      rw [if_neg eq]
      by_cases la : i = k ∧ cmpExpr u up = .eq ∧ cmpExpr v uq = .gt
      · rw [if_pos la]
        obtain ⟨rfl,ea,eb⟩ := la
        have eA := cmp_eq_val g wu wp ea
        have bz := cmp_gt_val g wv wq eb
        have mem := hdat.2
        rw [eA] at mem
        have fixed := spoint_same hn he bz mem
        have Sz : sectionAfter (stage F i) (up.val F) (uq.val F) (headVal F i u v s) =
            headVal F i u v s := by
          change level (up.val F) (stage F i) (uq.val F)
            (offset (level (up.val F) (stage F i) (uq.val F)) (up.val F) + headVal F i u v s) = _
          rw [offset_absorb (level_normal hn he _ _) az (Expr.val_eps g (.move i u v s))]
          exact fixed
        exact IdxK.self g wf' cl' ⟨le_rfl,pu,pv,ps⟩ (offset_fixed nS Sz)
      rw [if_neg la]
      have low : i < k ∨ (i = k ∧ u.val F < up.val F) ∨
          (i = k ∧ u.val F = up.val F ∧ v.val F < uq.val F) := by
        rcases ik.lt_or_eq with h|h
        · exact .inl h
        right
        have ale : u.val F ≤ up.val F := cmp_not_lt g wp wu fun q => dg (.inr ⟨h,q⟩)
        rcases ale.lt_or_eq with q|q
        · exact .inl ⟨h,q⟩
        right
        have ea : cmpExpr u up = .eq := by
          have x := cmpExpr_spec g wu wp
          cases c : cmpExpr u up with
          | eq => rfl
          | lt => rw [c] at x; exact absurd q (ne_of_lt x)
          | gt => rw [c] at x; exact absurd q (ne_of_gt x)
        refine ⟨h,q,lt_of_le_of_ne (cmp_not_gt g wv wq fun e => la ⟨h,ea,e⟩) fun e => ?_⟩
        have x := cmpExpr_spec g wv wq
        cases c : cmpExpr v uq with
        | eq => exact eq ⟨h,ea,c⟩
        | lt => rw [c] at x; exact absurd e (ne_of_lt x)
        | gt => rw [c] at x; exact absurd e (ne_of_gt x)
      have top : ∀ c, _ := fun c => topE_spec (i:=i) (j:=i) g wu wv ss (Seps c)
        (aC.trans (Sgt c).le) cs cu cv pu pv ps
      have ji := support g i
      have key : ∀ c, sectionAfter (stage F k) (up.val F) (uq.val F) c ≤ headVal F i u v s ↔
          sectionAfter (stage F k) (up.val F) (uq.val F) c ≤ (topE u v s).val F := by
        intro c
        rw [(top c).2.2.2.1]
        constructor
        · intro h
          by_cases hu : sectionAfter (stage F k) (up.val F) (uq.val F) c ≤ u.val F
          · exact .inl hu
          by_cases hv : sectionAfter (stage F k) (up.val F) (uq.val F) c ≤ v.val F
          · exact .inr (.inl hv)
          exact .inr (.inr ((point_le_head ji.normal ji.eps
            (lower_fixed g b0 (Smem c) low (not_le.mp hu) (not_le.mp hv)) (not_le.mp hu)
            (Seps c) _).mp h))
        · rintro (h|h|h)
          · exact h.trans hdat.1.le
          · exact h.trans pr.coeff.le
          · exact h.trans pr.last.le
      obtain ⟨t1,t2,t3,_,t5⟩ := top 0
      exact (ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))).move (offset_congr key)

/-! ## Descriptions -/

def idxDS (k : ℕ) (u v : Expr) : Desc → Cnf
  | .idx ((some w,_)::_) => idxS k u v w.wt w
  | _ => []

/-- Values of a section are fixed by the base function. -/
theorem section_fixedS (hb : 0 < b) (c : O) :
    ε_ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c := by
  have j := support epsilon_jump k
  have mem := ((section_tail j.normal j.eps a b _).mp ⟨c,rfl⟩).2
  have fx := base_fix_of_sec a j.normal (j.eps.pos 0) hb mem
  refine le_antisymm ?_ epsilon_jump.normal.strictMono.le_apply
  conv_rhs => rw [← fx]
  exact stage_mono epsilon_jump (Nat.zero_le k) _

theorem offset_leadS (hb : 0 < b) (ha : coreBound ≤ a) {t : Cnf}
    (ss : cnfSorted εF ((some w,f)::t)) :
    offset (sectionAfter (stage εF k) a b) (ε_ (cnfVal εF ((some w,f)::t))) =
      offset (sectionAfter (stage εF k) a b) (w.val εF) := by
  have g := epsilon_jump
  have j := support epsilon_jump k
  refine offset_congr fun c => ?_
  have fx := section_fixedS (k:=k) (a:=a) hb c
  have cs : coreBound ≤ sectionAfter (stage εF k) a b c :=
    ha.trans (section_gt j.normal j.eps a b c).le
  have es : (ω:O)^(sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    j.eps.atLevel j.normal a b _
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

theorem idxDS_ok {D : Desc} (hu : GoodE u) (hv : GoodE v) (ok : D.Ok) :
    IdxK k εF (sectionAfter (stage εF k) (u.val εF) (v.val εF)) (idxDS k u v D) D.rank := by
  have g := epsilon_jump
  have j := support epsilon_jump k
  cases D with
  | low f =>
    refine .nil ?_
    have lt : ε_ f.repr < sectionAfter (stage εF k) (u.val εF) (v.val εF) 0 :=
      (low_lt_core f).trans ((u.val_ge_coreBound g).trans_lt (section_gt j.normal j.eps _ _ 0))
    rw [Desc.rank,offset_zero (section_normal j.normal j.eps _ _) lt]
    exact zero_le
  | idx c =>
    obtain ⟨gc,_,w,f,t,rfl⟩ := ok
    have r := idxS_spec (k:=k) g hu.wf hv.wf w.wt w le_rfl gc.clean.1 gc.sorted.1.1
      (gc.fine _ _ List.mem_cons_self w rfl)
    exact r.move (offset_leadS (v.val_pos g) (u.val_ge_coreBound g) gc.sorted)

/-- The head `(k,u,v)` with the sum `J`, or the last letter when the head reaches it. -/
def headS (k : ℕ) (u v : Expr) (J : Cnf) : Expr :=
  match J with
  | [(some w,f)] => if f.1 = 0 ∧ cmpExpr (.move k u v [(some w,f)]) w = .eq then w
      else .move k u v [(some w,f)]
  | J => .move k u v J

theorem headS_or (k : ℕ) (u v : Expr) (J : Cnf) : headS k u v J = .move k u v J ∨
    ∃ w, J = [(some w,0)] ∧ cmpExpr (.move k u v J) w = .eq ∧ headS k u v J = w := by
  unfold headS
  split
  next w f =>
    split
    next h =>
      obtain rfl : f = 0 := Subtype.ext h.1
      exact .inr ⟨w,rfl,h.2,rfl⟩
    next => exact .inl rfl
  next => exact .inl rfl

theorem headS_spec (hu : GoodE u) (hv : GoodE v) (fu : Fine k u) (fv : Fine k v) (gJ : Good J)
    (fJ : FineSum k J) (pJ : Pos J) (ne : J ≠ []) :
    GoodE (headS k u v J) ∧ (headS k u v J).val εF = headVal εF k u v J := by
  have g := epsilon_jump
  have j := support epsilon_jump k
  have wfm : (Expr.move k u v J).WF εF := ⟨hu.wf,hv.wf,gJ.sorted.1,gJ.sorted.2⟩
  have h0 : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ ne)
  rcases headS_or k u v J with e|⟨w,rfl,hc,e⟩
  swap
  · rw [e]
    have hv' := cmp_eq_val g wfm gJ.sorted.1.1 hc
    exact ⟨⟨gJ.sorted.1.1,gJ.clean.1,gJ.fine _ _ List.mem_cons_self w rfl⟩,hv'.symm⟩
  have fin : Fine 0 (.move k u v J) := ⟨Nat.zero_le _,fu,fv,fJ⟩
  have nS := section_normal j.normal j.eps (u.val εF) (v.val εF)
  rw [e]
  refine ⟨⟨wfm,⟨⟨?_,?_⟩,hu.clean,hv.clean,gJ.clean,gJ.sorted⟩,fin⟩,rfl⟩
  · have b0 : v.val εF ≤ sectionAfter (stage εF k) (u.val εF) (v.val εF) 0 :=
      reach_coeff j.normal j.eps ((section_tail j.normal j.eps _ _ _).mp ⟨0,rfl⟩).2
    exact b0.trans_lt (nS.strictMono h0)
  · refine lt_of_le_of_ne nS.strictMono.le_apply fun h => ?_
    obtain ⟨w,rfl⟩ := single_of_eps gJ (Expr.val_eps g (.move k u v J))
      (Expr.val_ge_coreBound g _) h
    have hw : Expr.val εF (.move k u v [(some w,0)]) = w.val εF := by
      rw [← digit_val w]; exact h.symm
    have q := cmpExpr_spec g wfm gJ.sorted.1.1
    have hc : cmpExpr (.move k u v [(some w,0)]) w = .eq := by
      cases c : cmpExpr (.move k u v [(some w,0)]) w with
      | eq => rfl
      | lt => rw [c] at q; exact absurd hw (ne_of_lt q)
      | gt => rw [c] at q; exact absurd hw (ne_of_gt q)
    have e' : headS k u v [(some w,0)] = w := if_pos ⟨rfl,hc⟩
    rw [e'] at e
    have s := congrArg Expr.wt e
    simp only [Expr.wt,cnfWt] at s
    omega

/-- Fineness at stage `k`, decidable. -/
def fineB (k : ℕ) (w : Expr) : Bool := match w with
  | .seed => true
  | .move i _ _ _ => decide (k ≤ i)

theorem fineB_spec (h : fineB k w = true) (f : Fine 0 w) : Fine k w := by
  cases w with
  | seed => trivial
  | move i u v s =>
    obtain ⟨_,a,b,c⟩ := f
    exact ⟨of_decide_eq_true h,a,b,c⟩

def fineSumB (k : ℕ) (c : Cnf) : Bool := c.all fun d => (d.1.map (fineB k)).getD true

theorem fineSumB_spec (h : fineSumB k c = true) (g : Good c) : Digs (Fine k) c := by
  intro o e m w ow
  subst ow
  exact fineB_spec (List.all_eq_true.mp h _ m) (g.fine _ _ m w rfl)

/-- **The rank law at stage `k`** through the section, for any good increment. -/
theorem head_rankS {D : Desc} (hu : GoodE u) (hv : GoodE v) (fu : Fine k u) (fv : Fine k v)
    (ok : D.Ok) (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    level (u.val εF) (stage εF k) (v.val εF)
        (offset (level (u.val εF) (stage εF k) (v.val εF)) D.rank + cnfVal εF d) =
          (pureD (headS k u v (cnfAdd (idxDS k u v D) d))).rank ∧
      (pureD (headS k u v (cnfAdd (idxDS k u v D) d))).Ok := by
  have g := epsilon_jump
  have j := support epsilon_jump k
  have ix := idxDS_ok (k:=k) hu hv ok
  have fI : Digs (Fine k) (idxDS k u v D) := digs_of_fine _ ix.print
  have gI : Good (idxDS k u v D) := ⟨ix.sorted,ix.clean,fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxDS k u v D) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have ne : cnfAdd (idxDS k u v D) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0:O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  have pJ := pI.add pd
  obtain ⟨ge,ve⟩ := headS_spec hu hv fu fv (gI.add gd) (fineSum_of (fI.add fd) pJ) pJ ne
  refine ⟨?_,pureD_ok ge⟩
  rw [pureD_rank,ve,rank_via_section j.normal j.eps (v.val_pos g) _ om,absorb_one ix.lo ix.hi om,
    ← vJ]
  rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
