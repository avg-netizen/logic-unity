import LogicUnity.CrossRepo.RoadCrossRootIncEps

/-!
# CROSS-ROOT: closing rows over a base whose head is above the step

The second case of the index of a base. If the description of the base is a head strictly
above the step `(0, p, q)` (a later stage, or stage zero with a larger position, or the same
position with a larger coefficient), the rank `z` of the base is a fixed point of the step's
function, its index is `z` itself, and the rank of the closing row over a word `e` is the
value of the head `move 0 p q [z, ω^(ht e + 1)]`, where the digit `z` is the description of
the base.

* `offset_absorb`, `fixed_index`, `head_fixed`: the index of a fixed point.
* `fixedTest`, `fixedTest_spec`: a decidable test on the description.
* `fixed_rank`, `fixed_named`: the rank law and the name.
* `fixG`, `fixG_law`, `fixG_names`: the program; the class `FixG` is a decidable condition.
* `fixed_raise`: membership of a base of stage one.
* `allCode11`, `all_law11`, `limitLaw_of_rest11`.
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
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i : ℕ} {w : Expr} {a b z δ : O}

/-! ## The index of a fixed point -/

theorem offset_absorb {G : O → O} (nG : IsNormal G) (az : a < z) (ez : (ω:O)^z = z) :
    offset G a + z = z := by
  have le : offset G a ≤ a + 1 :=
    (offset_spec nG a).2 ((lt_add_one a).trans_le nG.strictMono.le_apply)
  have pr := isPrincipal_add_omega0_opow z
  rw [ez] at pr
  have one : (1:O) < z := one_lt_omega0.trans_le (epsilon_ge ez)
  exact Ordinal.add_of_omega0_opow_le (le.trans_lt (pr az one) |>.trans_eq ez.symm) ez.le

theorem fixed_index {G : O → O} (nG : IsNormal G) (az : a < z) (ez : (ω:O)^z = z)
    (fz : G z = z) (hδ : ω ≤ δ) : G (offset G z + δ) = G (offset G a + (z + δ)) := by
  have o := offset_point nG z
  rw [fz] at o
  rw [o,add_assoc,Ordinal.one_add_of_omega0_le hδ,← add_assoc,offset_absorb nG az ez]

/-- A head strictly above `(0, a, b)` is a fixed point of `level a F b`. -/
theorem head_fixed (g : Jumps T F) {u' v' : Expr} {s' : Cnf}
    (az : a < headVal F i u' v' s') (bz : b < headVal F i u' v' s')
    (h : 0 < i ∨ (i = 0 ∧ a < u'.val F) ∨ (i = 0 ∧ a = u'.val F ∧ b < v'.val F)) :
    level a F b (headVal F i u' v' s') = headVal F i u' v' s' := by
  have nG := level_normal g.normal g.eps a b
  have ez : (ω:O)^(headVal F i u' v' s') = headVal F i u' v' s' :=
    Expr.val_eps g (.move i u' v' s')
  have hd := head_data g i u' v' s'
  have fromSection : sectionAfter F a b (headVal F i u' v' s') = headVal F i u' v' s' →
      level a F b (headVal F i u' v' s') = headVal F i u' v' s' := by
    intro e
    change level a F b (offset (level a F b) a + headVal F i u' v' s') = _ at e
    rwa [offset_absorb nG az ez] at e
  rcases h with pos|⟨rfl,l⟩|⟨rfl,rfl,l⟩
  · have j := support g i
    have f : stage F i (headVal F i u' v' s') = headVal F i u' v' s' :=
      base_fix_of_sec (u'.val F) j.normal (j.eps.pos 0) (v'.val_pos g) hd.2
    have m : headVal F i u' v' s' ∈ Set.range (stage F i) := ⟨_,f⟩
    exact fromSection (diag_section g az bz ((stage_large_mem g pos m).2 a az))
  · have y := sec_fix (u'.val F) g.normal (g.eps.pos 0) (v'.val_pos g) hd.2
    rw [sec_zero_coef] at y
    exact fromSection (diag_section g az bz (y.2 a l))
  · exact (sec_fix (u'.val F) g.normal (g.eps.pos 0) l hd.2).1

/-! ## The test on the description -/

theorem cmp_lt_val (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : cmpExpr u w = .lt) : u.val F < w.val F := by
  have x := cmpExpr_spec g hu hw
  rw [c] at x
  exact x

/-- The description of the base is above the head `(0, p, q)` and above both arguments. -/
def fixedTest (w : Expr) (p q : Src) : Bool :=
  decide (cmpExpr (form p.term) w = .lt) && decide (cmpExpr (form q.term) w = .lt) &&
  match w with
  | .seed => false
  | .move i u' v' _ =>
    decide (0 < i) || (decide (i = 0) && decide (cmpExpr (form p.term) u' = .lt)) ||
      (decide (i = 0) && decide (cmpExpr u' (form p.term) = .eq) &&
        decide (cmpExpr (form q.term) v' = .lt))

theorem fixedTest_spec {p q : Src} (h : fixedTest w p q = true) (wf : w.WF εF) :
    p.term.rank εF < w.val εF ∧ q.term.rank εF < w.val εF ∧
      level (p.term.rank εF) εF (q.term.rank εF) (w.val εF) = w.val εF := by
  have g := epsilon_jump
  obtain ⟨_,wp,ep⟩ := form_data g p.term
  obtain ⟨_,wq,eq⟩ := form_data g q.term
  unfold fixedTest at h
  obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
  have az : p.term.rank εF < w.val εF := ep ▸ cmp_lt_val g wp wf (of_decide_eq_true h1)
  have bz : q.term.rank εF < w.val εF := eq ▸ cmp_lt_val g wq wf (of_decide_eq_true h2)
  refine ⟨az,bz,?_⟩
  cases w with
  | seed => cases h3
  | move i u' v' s' =>
    obtain ⟨wu,wv,_,_⟩ := wf
    refine head_fixed g az bz ?_
    rcases Bool.or_eq_true_iff.mp h3 with h3|h3
    · rcases Bool.or_eq_true_iff.mp h3 with h3|h3
      · exact .inl (of_decide_eq_true h3)
      · obtain ⟨i0,c⟩ := Bool.and_eq_true_iff.mp h3
        exact .inr (.inl ⟨of_decide_eq_true i0,ep ▸ cmp_lt_val g wp wu (of_decide_eq_true c)⟩)
    · obtain ⟨h3,c2⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨i0,c1⟩ := Bool.and_eq_true_iff.mp h3
      exact .inr (.inr ⟨of_decide_eq_true i0,
        ep ▸ (cmp_eq_val g wu wp (of_decide_eq_true c1)).symm,
        eq ▸ cmp_lt_val g wq wv (of_decide_eq_true c2)⟩)

/-! ## The rank law and the name -/

/-- The sum `z + ω^(h+1)` with `z` the description of the base. -/
def fixSum (w : Expr) (h : ℕ) : Cnf := [(some w,0),(none,wDigit h)]

theorem fixSum_val (g : Jumps T F) (w : Expr) (h : ℕ) :
    cnfVal F (fixSum w h) = w.val F + (ω:O)^(h+1) := by
  change (ω:O)^(w.val F + (0:NONote).repr) + ((ω:O)^(wDigit h).repr + 0) = _
  rw [zero_repr,add_zero,add_zero,Expr.val_eps g,wDigit_pow]

theorem fixed_rank {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (k : describe (epsStep 5) (stem ++ U) = some w)
    (ft : fixedTest w p q = true) :
    HasRankRaw (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)))
      (headVal εF 0 (form p.term) (form q.term) (fixSum w e.ht)) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨hU,eU,lU⟩ := base_of_described k
  obtain ⟨_,_,_,wf⟩ := describe_in g k
  obtain ⟨az,bz,fz⟩ := fixedTest_spec ft wf
  obtain ⟨c1,_⟩ := expr_twin j e hU eU lU
  have r := c1.rank
  rw [fixed_index j.normal az eU fz (le_wpow _)] at r
  have tgt : headVal εF 0 (form p.term) (form q.term) (fixSum w e.ht) =
      level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (p.term.rank εF) +
          (w.val εF + (ω:O)^(e.ht+1))) := by
    rw [← (form_data g p.term).2.2,← (form_data g q.term).2.2,← fixSum_val g]
    rfl
  rw [tgt]
  exact r

/-- The root at which the answer is named. -/
def rootF (w : Expr) (p q : Src) : ℕ :=
  max (lastStage w) (max (lastStage (form p.term)) (lastStage (form q.term)))

theorem fixed_named {p q : Src} {P : Pat} (h : ℕ)
    (k : describe (epsStep 5) P = some w) (ft : fixedTest w p q = true) :
    ∃ c, Hits (nameHead epsStep 0 (form p.term) (form q.term) (fixSum w h) (rootF w p q)) c ∧
      denotes epsStep (rootF w p q,c) (headVal εF 0 (form p.term) (form q.term) (fixSum w h)) ∧
      headVal εF 0 (form p.term) (form q.term) (fixSum w h) < height εF := by
  have g := epsilon_jump
  obtain ⟨_,_,cw,wf⟩ := describe_in g k
  have pw := described_printable g k
  obtain ⟨cp,_,ep⟩ := form_data g p.term
  obtain ⟨cq,_,eq⟩ := form_data g q.term
  obtain ⟨az,bz,fz⟩ := fixedTest_spec ft wf
  have nG := level_normal g.normal g.eps (p.term.rank εF) (q.term.rank εF)
  have ez := Expr.val_eps g w
  have hv : headVal εF 0 (form p.term) (form q.term) (fixSum w h) =
      level (p.term.rank εF) εF (q.term.rank εF) (w.val εF + (ω:O)^(h+1)) := by
    change sectionAfter (stage εF 0) ((form p.term).val εF) ((form q.term).val εF)
      (cnfVal εF (fixSum w h)) = _
    rw [ep,eq,fixSum_val g]
    change level (p.term.rank εF) εF (q.term.rank εF)
      (offset (level (p.term.rank εF) εF (q.term.rank εF)) (p.term.rank εF) +
        (w.val εF + (ω:O)^(h+1))) = _
    rw [← add_assoc,offset_absorb nG az ez]
  have zlt : w.val εF < headVal εF 0 (form p.term) (form q.term) (fixSum w h) := by
    rw [hv]
    have x := nG.strictMono (lt_add_of_pos_right (w.val εF)
      (pow_pos omega0_pos (h+1) : (0:O) < (ω:O)^(h+1)))
    rwa [fz] at x
  have pr : Proper εF 0 (form p.term) (form q.term) (fixSum w h) := by
    refine ⟨?_,?_⟩
    · rw [eq]
      exact bz.trans zlt
    · rw [fixSum_val g]
      refine Expr.val_add_principal g (.move 0 (form p.term) (form q.term) (fixSum w h)) zlt ?_
      rw [← wDigit_pow]
      exact (small_lt_core (wDigit h)).trans_le (Expr.val_ge_coreBound g _)
  have ss : cnfSorted εF (fixSum w h) := by
    refine ⟨⟨wf,trivial⟩,?_,trivial⟩
    change (wDigit h).repr ≤ w.val εF + (0:NONote).repr
    exact ((nonote_repr_lt_coreBound _).le.trans (w.val_ge_coreBound g)).trans le_self_add
  have ls : lastSum (fixSum w h) ≤ rootF w p q := by
    change max (lastStage w) 0 ≤ _
    exact max_le (le_max_left _ _) (Nat.zero_le _)
  obtain ⟨c,hc,_,d,lt⟩ := nameHead_hits (n:=rootF w p q) g (form_printable (Src.legal p)) cp
    (form_printable (Src.legal q)) cq (s:=fixSum w h) ⟨pw,wDigit_pos h,trivial⟩ ⟨cw,trivial⟩ ss pr
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ls (Nat.zero_le _)
  exact ⟨c,hc,d,lt⟩

/-! ## The program -/

section program

def tryF (P : Pat) (n : ℕ) (p q : Src) (e : SegE Unit) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      if fixedTest w p q = true then
        ((nameHead epsStep 0 (form p.term) (form q.term) (fixSum w e.ht) (rootF w p q)).run n).map
          fun c => (rootF w p q,c)
      else none
  else none

def bodyF (P : Pat) (n c : ℕ) : Option Address :=
  tryF P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2 c.unpair.2.unpair.2)

/-- **The program for closing rows over a base whose head is above the step.** -/
def fixG : LimitCode := fun P n _ => firstSome (bodyF P n) n

end program

theorem tryF_sound {p q : Src} {n : ℕ} {e : SegE Unit} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryF P n p q e = some i) : denotes epsStep i x := by
  unfold tryF at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases d : fixedTest w p q = true
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := fixed_named e.ht hw d
  obtain rfl := trial_value hit hc
  have rP := fixed_rank e lp lq hw d
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

theorem fixG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : fixG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryF_sound tg hc

/-- **The class: a decidable condition on the tape.** -/
def FixG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (e : SegE Unit) (w : Expr),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)) ∧
    describe (epsStep 5) (stem ++ U) = some w ∧ fixedTest w p q = true

theorem fixG_solves {P : Pat} (K : FixG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (fixG P n s).isSome = true := by
  obtain ⟨U,p,q,e,w,lp,lq,eP,k,ft⟩ := K
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := fixed_named e.ht k ft
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (segCode e))
  refine ⟨max n₁ (c+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyF
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,segCode_spec e _ le_rfl]
  unfold tryF
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (if fixedTest w p q = true then
    ((nameHead epsStep 0 (form p.term) (form q.term) (fixSum w e.ht) (rootF w p q)).run n).map
      fun c => (rootF w p q,c) else none).isSome = true
  rw [if_pos ft,(nameHead epsStep 0 _ _ _ _).stays l1 hit]
  rfl

theorem fixG_law : LimitLawOn FixG fixG :=
  ⟨fun _ _ tg _ _ _ _ _ h => fixG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := fixG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- On the class the parent is a target, and the program returns a name of its rank. -/
theorem fixG_names {P : Pat} (K : FixG P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i, fixG P n s = some i ∧
      denotes epsStep i x := by
  have g := epsilon_jump
  obtain ⟨k₀,h⟩ := fixG_solves K
  obtain ⟨U,p,q,e,w,lp,lq,eP,k,ft⟩ := K
  obtain ⟨_,_,_,lt⟩ := fixed_named e.ht k ft
  have rP := fixed_rank e lp lq k ft
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨hU,eU,lU⟩ := base_of_described k
  have vd : Valid (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) :=
    (expr_twin (linked_level hV hW g) e hU eU lU).1.root.valid
  rw [← eP] at rP vd
  have tg : Target P _ := ⟨vd,rP,lt⟩
  refine ⟨_,tg,k₀,fun n hn s' => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (h n hn s')
  exact ⟨i,ei,fixG_safe tg ei⟩

/-- **A base of a later stage.** Over the Mixed tape `raise (move seed seed)`, a tape of
stage one, the closing row over every word in the first inscribed step of stage zero is in
the class; its rank is named at root one. -/
theorem fixed_raise (e : SegE Unit) :
    FixG (stem ++ closeAt ((Mixed.raise first).rows epsStep)
      (e.den (fun _ => gStep .seed .seed) (slot ((Mixed.raise first).rows epsStep)))) := by
  have k : describe (epsStep 5) (stem ++ (Mixed.raise first).rows epsStep) =
      some (form (.raise first)) := describe_out epsilon_jump (p:=.raise first) first_legal
  exact ⟨_,.seed,.seed,e,_,rfl,rfl,rfl,k,by decide⟩

/-! ## The combined program -/

def allCode11 : LimitCode := orCode allCode10 fixG

def Covered11 (P : Pat) : Prop := Covered10 P ∨ FixG P

theorem all_law11 : LimitLawOn Covered11 allCode11 := all_law10.or fixG_law

theorem limitLaw_of_rest11 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered11 P) f) :
    LimitLaw (orCode allCode11 f) := by
  refine limitLaw_iff.mpr ((all_law11.or h).mono fun P n => ?_)
  by_cases c : Covered11 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.head_fixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixedTest_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixed_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixed_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixG_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixed_raise
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law11
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest11
