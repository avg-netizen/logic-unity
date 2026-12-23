import LogicUnity.CrossRepo.RoadCrossRootWqoSyn
import LogicUnity.CrossRepo.RoadCrossRootSameOrder
/-!
# CROSS-ROOT: the embedding of trees is monotone for the ranks

The action of a word on ranks is a composition of functions that are monotone and do not decrease (`Moves`).
Each constructor of words is a monotone operation on these functions, so an embedding of words gives a pointwise
bound of the actions (`Wd.le_act`), with no condition on where a larger step is inserted.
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
variable {U V X : Pat} {D E : Desc} {i j n : ℕ} {o o' : Op} {c d : Cnf} {f g h f' g' h' G H : O → O}
variable {S T : ℕ → Pat} {k k' : SKey} {r r' α β e e' : O}

/-! ## Leaves -/

theorem oLe_repr : ∀ {b a : ONote}, oLe a b = true → a.repr ≤ b.repr
  | .zero, a, h => by
    cases a with
    | zero => exact le_rfl
    | oadd _ _ _ => simp [oLe] at h
  | .oadd e n r, a, h => by
    have e1 : (ω:O)^e.repr ≤ ω^e.repr*(n:ℕ) := Ordinal.le_mul_left _ (by exact_mod_cast n.pos)
    have l1 : e.repr ≤ (ONote.oadd e n r).repr :=
      (right_le_opow _ one_lt_omega0).trans (e1.trans le_self_add)
    rw [oLe.eq_def] at h; dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (oLe_repr h).trans l1
      · exact (oLe_repr h).trans le_add_self
    · cases a with
      | zero => exact zero_le
      | oadd e' n' r' =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨h1,h2⟩,h3⟩ := h
        change (ω:O)^e'.repr*(n':ℕ)+r'.repr ≤ ω^e.repr*(n:ℕ)+r.repr
        refine add_le_add (mul_le_mul' (opow_le_opow_right omega0_pos (oLe_repr h1)) ?_) (oLe_repr h3)
        exact_mod_cast h2

theorem tmLe_val : ∀ {B A : Compose.Tm}, tmLe A B = true → A.val ≤ B.val
  | .z, A, h => by
    cases A with
    | z => exact le_rfl
    | pw _ _ => simp [tmLe] at h
    | ep _ _ => simp [tmLe] at h
  | .pw e r, A, h => by
    rw [tmLe.eq_def] at h; dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (tmLe_val h).trans ((right_le_opow _ one_lt_omega0).trans le_self_add)
      · exact (tmLe_val h).trans le_add_self
    · cases A with
      | z => exact zero_le
      | pw e' r' =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        exact add_le_add (opow_le_opow_right omega0_pos (tmLe_val h1)) (tmLe_val h2)
      | ep _ _ => cases h
  | .ep f r, A, h => by
    rw [tmLe.eq_def] at h; dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (tmLe_val h).trans le_add_self
    · cases A with
      | z => exact zero_le
      | pw _ _ => cases h
      | ep f' r' =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        exact add_le_add (epsilon_jump.normal.strictMono.monotone (oLe_repr h1)) (tmLe_val h2)

/-- The exponent of a small letter. -/
theorem smallG_tm {t : NONote} (h : smallG n X = some t) : ∃ A, smTm n X = some A ∧ A.val = t.repr := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨A,hA,toNote_repr h⟩

theorem smLe_repr {n' : ℕ} {X' : Pat} {t t' : NONote} (h : smLe (smTm n X) (smTm n' X') = true)
    (a : smallG n X = some t) (b : smallG n' X' = some t') : t.repr ≤ t'.repr := by
  obtain ⟨A,hA,eA⟩ := smallG_tm a
  obtain ⟨B,hB,eB⟩ := smallG_tm b
  rw [hA,hB] at h
  rw [← eA,← eB]
  exact tmLe_val h

/-- The rank that a leaf stands for. -/
noncomputable def Bas.val : Bas → O
  | .mix p => p.rank εF
  | .tm (some A) => A.val
  | .tm none => 0

theorem Bas.le_val : ∀ {a b : Bas}, a.le b = true → a.val ≤ b.val
  | .mix p, .mix q, h => (Mixed.test_iff.mp h).mono epsilon_jump
  | .tm (some A), .tm (some B), h => tmLe_val h
  | .tm none, .tm none, _ => le_rfl
  | .tm (some _), .tm none, h => by cases h
  | .tm none, .tm (some _), h => by cases h
  | .mix _, .tm _, h => by cases h
  | .tm _, .mix _, h => by cases h

theorem leafB_val (h : leafG n U = some D) : D.rank = (leafB n U).val := by
  unfold leafG describe at h
  unfold leafB
  cases q : Mixed.Parse.decode (epsStep 5) (stem ++ U) with
  | some p =>
    rw [q] at h
    obtain rfl := Option.some.inj h
    rw [pureD_rank]
    exact (form_data epsilon_jump p).2.2
  | none =>
    rw [q] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo
      (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    have hA : smTm n U = some A := hA
    rw [hA]
    split at h
    · obtain rfl := Option.some.inj h
      change ε_ _ = ε_ _ + (0:O)
      rw [add_zero]
    · cases h

theorem Tr.bas_val {s : Tr} {b : Bas} (h : s.bas = some b) (hd : s.desc = some D) : D.rank = b.val := by
  cases s with
  | leaf U n => rw [Tr.bas] at h; obtain rfl := Option.some.inj h; rw [Tr.desc] at hd; exact leafB_val hd
  | src p =>
    rw [Tr.bas] at h; obtain rfl := Option.some.inj h
    rw [Tr.desc] at hd
    split at hd
    · obtain rfl := Option.some.inj hd
      rw [pureD_rank]; exact (form_data epsilon_jump p.term).2.2
    · cases hd
  | stub _ => cases h
  | row _ _ _ _ => cases h
  | big _ _ _ _ _ => cases h

theorem basLe_val {s : Tr} {b : Bas} (h : basLe s.bas b = true) (hd : s.desc = some D) : D.rank ≤ b.val := by
  cases q : s.bas with
  | none => rw [q] at h; cases h
  | some a => rw [q] at h; rw [Tr.bas_val q hd]; exact Bas.le_val h

/-! ## Steps -/

/-- Every point of a step lies strictly above the position. -/
theorem point_gt_pos {F : O → O} {a b s : O} (hn : IsNormal F) (he : EpsilonRange F) (hb : 1 < b)
    (hs : s ∈ Set.range (level a F b)) : a < s := by
  refine lt_of_le_of_ne (point_ge_pos hn he (zero_lt_one.trans hb) hs) fun q => ?_
  subst q
  have fx := (sec_fix a hn (he.pos 0) hb hs).1
  have p0 : a ≤ level a F 1 0 := point_ge_pos hn he zero_lt_one ⟨0,rfl⟩
  have ap : 0 < a := by
    obtain ⟨y,e⟩ := hs
    rw [← e]; exact (he.atLevel hn a b).pos y
  exact absurd (p0.trans_lt ((level_normal hn he a 1).strictMono ap)) (not_lt.mpr fx.le)

/-- A higher stage, position and coefficient leave fewer points. -/
theorem thinS {a a' b b' : O} (hi : i ≤ j) (ha : a ≤ a') (hb : b ≤ b') (b1 : 1 < b') :
    Set.range (level a' (stage εF j) b') ⊆ Set.range (level a (stage εF i) b) := by
  have ji := support epsilon_jump i
  have jj := support epsilon_jump j
  rcases hi.eq_or_lt with rfl|l
  · exact thin ji.normal ji.eps ha hb (zero_lt_one.trans b1)
  intro s hs
  have as : a < s := ha.trans_lt (point_gt_pos jj.normal jj.eps b1 hs)
  have bs : b ≤ s := hb.trans (reach_coeff jj.normal jj.eps hs)
  have fx := base_fix_of_sec a' jj.normal (jj.eps.pos 0) (zero_lt_one.trans b1) hs
  have d := (stage_large_mem epsilon_jump l ⟨_,fx⟩).2 _ as
  have mem := (diag_eq_self_iff a ji.normal (ji.eps.pos 0) (zero_le.trans_lt as)).mp d
  exact TransfiniteVeblenCodeSem.range_sec_mono a ji.normal (ji.eps.pos 0) bs mem

/-- Fewer points and a larger letter: a larger action. -/
theorem tail_mono (nG : IsNormal G) (nH : IsNormal H) (t : Set.range H ⊆ Set.range G) (a0 : 0 < α)
    (ab : α ≤ β) (r : O) : tailF G r α ≤ tailF H r β := by
  obtain ⟨ξ,rfl⟩ := one_add_form a0.ne'
  obtain ⟨η,rfl⟩ := one_add_form (a0.trans_le ab).ne'
  have ab : ξ ≤ η := (add_le_add_iff_left _).mp ab
  rw [tail_add,tail_add]
  have n1 : IsNormal (fun x => G (offset G r + x)) := nG.comp (isNormal_add_right _)
  have n2 : IsNormal (fun x => H (offset H r + x)) := nH.comp (isNormal_add_right _)
  refine (compare_ranges n1 n2 ?_ ξ).trans (n2.strictMono.monotone ab)
  rintro _ ⟨x,rfl⟩
  have gt : r < H (offset H r + x) := (offset_spec nH r).1.trans_le (nH.strictMono.monotone le_self_add)
  obtain ⟨y,hy⟩ := t ⟨offset H r + x,rfl⟩
  have le : offset G r ≤ y := (offset_spec nG r).2 (show r < G y from hy ▸ gt)
  exact ⟨y - offset G r,by dsimp only; rw [Ordinal.add_sub_cancel_of_le le,hy]⟩

theorem fnS_eps (g : KGoodS k) : Set.range (fnS k) ⊆ Set.range (fnS none) := by
  cases k with
  | none => exact subset_rfl
  | some k => exact fun p m => ⟨p,fn_eps_fixed m⟩

/-! ## Closings of functions -/


theorem powF_mono (mf : Monotone f) (h : ∀ r, f r ≤ f' r) : ∀ (e r : O), powF f e r ≤ powF f' e r := by
  have q : ∀ e : O, Monotone (powF f e) := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro a b l
      by_cases z : e = 0
      · subst z; rw [powF_zero,powF_zero]; exact mf l
      · rw [powF_pos z,powF_pos z]
        exact ciSup_mono bddAbove_of_small fun i => limF_mono (ih i.1 i.2) l
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro r
    by_cases z : e = 0
    · subst z; rw [powF_zero,powF_zero]; exact h r
    · rw [powF_pos z,powF_pos z]
      exact ciSup_mono bddAbove_of_small fun i => limF_le (q i.1) (ih i.1 i.2) r

/-- Larger function and more closings. -/
theorem pow_le (m : Moves S f) (m' : Moves T f') (h : ∀ r, f r ≤ f' r) (l : e ≤ e') (r : O) :
    powF f e r ≤ powF f' e' r := (powF_mono m.mono h e r).trans (powF_le m'.mono m'.le l r)

theorem pow_ge (m : Moves S f) (e r : O) : f r ≤ powF f e r :=
  (powF_zero f r).symm.le.trans (powF_le m.mono m.le zero_le r)

theorem innF_mono' (m : Moves S f) (h : ∀ r, f r ≤ f' r) (r : O) : innF f r ≤ innF f' r := by
  have q : ∀ n : ℕ, Monotone (limF^[n] f) ∧ ∀ r, (limF^[n] f) r ≤ (limF^[n] f') r := by
    intro n
    induction n with
    | zero => exact ⟨m.mono,h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨limF_mono ih.1,limF_le ih.1 ih.2⟩
  exact Ordinal.iSup_le fun n => ((q _).2 r).trans
    (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] f') r) n)

theorem Moves.uniq (m : Moves S f) (m' : Moves S g) {V : Pat} (b : Block V r) (l : 0 < V.length)
    (e : (ω:O)^r = r) : f r = g r :=
  hasRankRaw_unique (m.run b l e).1.rank (m'.run b l e).1.rank

/-- Every notation below `ε₀` is the exponent of a block. -/
theorem note_block (t : NONote) : ∃ X, Block X ((ω:O)^t.repr) := by
  obtain ⟨p,q⟩ := Compose.Tm.ofNote_spec t.2
  exact ⟨_,by
    have b := Compose.Tm.pTape_block p (by
      rw [q]; exact Compose.small_limit (LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon t.1))
    rw [q] at b; exact b⟩

/-- The action of a segment that is an iterated closing of `S` may be computed from any action of `S`. -/
theorem Moves.swap (m : Moves S h) (m' : Moves S f) (t : NONote) (w : Moves T (powF h t.repr)) :
    Moves T (powF f t.repr) := by
  obtain ⟨X,hX⟩ := note_block t
  have a := m.over hX
  have b := m'.over hX
  rw [log_pow] at a b
  refine ⟨w.seg,b.mono,b.le,fun V r hV l e => ?_⟩
  rw [b.uniq a hV l e]
  exact w.run hV l e

/-! ## The action of each constructor -/

/-- The word has an amount in some step over some description. -/
def Wd.Dsc (e : Wd) : Prop := ∃ (D : Desc) (k : SKey) (c : Cnf), e.inc D k = some c

theorem Wd.one_act {s : Sp} (h : (Wd.one s).Dsc) : ∃ k, s.key = some k ∧
    Moves (Wd.one s).den (fun r => tailF (fnS k) r 1) := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g',j'⟩ := Sp.jumps s hk
  obtain ⟨gc,pc,sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
  have t := moves_atom j' pc sp
  rw [Wrd.den,one_val,zero_repr,opow_zero] at t
  exact ⟨k',hk,by rw [Wd.den]; exact t⟩

theorem Wd.put_act {s : Sp} {X : Tr} (h : (Wd.put s X).Dsc) : ∃ k E, s.key = some k ∧ X.desc = some E ∧
    Moves (Wd.put s X).den (fun r => tailF (fnS k) r E.rank) := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g',j'⟩ := Sp.jumps s hk
  obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
  have rx := Tr.reads X hx
  obtain ⟨gw,ew⟩ := rx.ok.expr hw
  obtain ⟨gc,pc,sp⟩ := letter_put gw (ew ▸ rx.block)
  have t := moves_atom j' pc sp
  rw [digit_val,← ew] at t
  exact ⟨k',Dx,hk,hx,by rw [Wd.den]; exact t⟩

theorem Wd.sm_act {s : Sp} {X : Pat} (h : (Wd.sm s X n).Dsc) : ∃ k t, s.key = some k ∧
    smallG n X = some t ∧ Moves (Wd.sm s X n).den (fun r => tailF (fnS k) r ((ω:O)^t.repr)) := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g',j'⟩ := Sp.jumps s hk
  obtain ⟨gc,pc,sp⟩ := Wrd.spec (.sm X n) (c:=[(none,t)]) (by rw [Wrd.inc,ht]; rfl)
  have m := moves_atom j' pc sp
  rw [Wrd.den,one_val] at m
  exact ⟨k',t,hk,ht,by rw [Wd.den]; exact m⟩

theorem Wd.cat_dsc {a b : Wd} (h : (Wd.cat a b).Dsc) : a.Dsc ∧ b.Dsc := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨_,_,_,hx⟩,⟨_,_,_,hy⟩⟩
theorem Wd.cap_dsc {s : Sp} {a : Wd} (h : (Wd.cap s a).Dsc) : a.Dsc := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_,_,_,hc⟩
theorem Wd.inn_dsc {s : Sp} {a : Wd} (h : (Wd.inn s a).Dsc) : a.Dsc := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_,_,_,hc⟩
theorem Wd.ptr_dsc {s : Sp} {a b : Wd} (h : (Wd.ptr s a b).Dsc) : a.Dsc ∧ b.Dsc := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨⟨_,_,_,h1⟩,⟨_,_,_,h2⟩⟩
theorem Wd.ovr_dsc {s : Sp} {a : Wd} (h : (Wd.ovr s a X n).Dsc) : a.Dsc ∧ ∃ t, smallG n X = some t := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨⟨_,_,_,hc⟩,t,ht⟩
theorem Wd.nst_dsc {s : Sp} {a b d : Wd} (h : (Wd.nst s a b d).Dsc) : a.Dsc ∧ b.Dsc ∧ d.Dsc := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨⟨_,_,_,h1⟩,⟨_,_,_,h2⟩,⟨_,_,_,h3⟩⟩

theorem Wd.ovr_act {s : Sp} {a : Wd} {t : NONote} (ht : smallG n X = some t) (m : Moves a.den f) :
    Moves (Wd.ovr s a X n).den (powF f t.repr) := by
  have w := m.over (smallG_sound ht)
  rw [log_pow] at w
  rw [Wd.den]; exact w

/-- The exponent of a deep pointer. -/
theorem Wd.hi_act {s : Sp} {a : Wd} {N : ℕ} (h : (Wd.hi s a N).Dsc) : a.Dsc ∧
    ∀ {f}, Moves a.den f → Moves (Wd.hi s a N).den (powF f (towN N).repr) := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next ne =>
  have wd := not_not.mp (not_or.mp ne).2
  obtain ⟨u,g,ma,mg,_⟩ := Wd.spine a (N+1) wd hc
  have W := (wds_moves' (N+1) ma).two mg
  rw [Wd.spine_den (N+1) a wd] at W
  refine ⟨⟨_,_,_,hc⟩,fun m => W.swap m _ ?_⟩
  rw [Wd.den,if_pos wd,towN_repr]
  exact Moves.high ma mg

theorem Wd.mk_act {s : Sp} {a : Wd} {p : List Dir} {v : ℕ} (h : (Wd.mk s a p v).Dsc) : a.Dsc ∧
    ∃ n, a.dS p = some n ∧
      ∀ {f}, Moves a.den f → Moves (Wd.mk s a p v).den (powF f (rpN n.1 (n.2+v)).repr) := by
  obtain ⟨D,k,c,h⟩ := h
  rw [Wd.inc] at h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨L',b,l,de,pe,cl,lt,zl,rg⟩ := Wd.markS a p hn hc
  obtain ⟨f,mS,mV,le⟩ := Moves.same n.1 L' b cl l lt v de
  have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by
    rw [Wd.mk_den hn,pe] : _ = (Wd.mk s a p v).den)) mV
  rw [zl] at mV
  exact ⟨⟨_,_,_,hc⟩,n,hn,fun m => mS.swap m _ mV⟩

theorem cutLe_repr {m m' : ℕ × ℕ} {v v' : ℕ} (h : cutLe (some m) v (some m') v' = true) :
    (rpN m.1 (m.2+v)).repr ≤ (rpN m'.1 (m'.2+v')).repr := by
  refine not_lt.mp fun l => ?_
  have h : (decide (m.1 < m'.1) || (decide (m.1 = m'.1) && decide (m.2+v ≤ m'.2+v'))) = true := h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have q := (rpN_lt_iff _ _ _ _).mp l
  omega

/-- The action of a row on the rank of its base. -/
noncomputable def opF : Op → (O → O) → O → O
  | .opn, f => f
  | .cls, f => limF f
  | .inn, f => innF f

theorem opF_ge (m : Moves S f) : ∀ (o : Op) (r : O), f r ≤ opF o f r
  | .opn, _ => le_rfl
  | .cls, r => m.lim_ge r 1
  | .inn, r => m.innF_ge r

theorem opF_mono (m : Moves S f) (m' : Moves T f') (h : ∀ r, f r ≤ f' r) (l : opLe o o' = true) (hr : r ≤ r') :
    opF o f r ≤ opF o' f' r' := by
  have lc : ∀ r, limF f' r ≤ innF f' r := fun r =>
    (m'.level_le r (Nat.one_le_two_pow (n:=0+1))).trans
      (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] f') r) 0)
  cases o <;> cases o' <;> try cases l
  · exact (h r).trans (m'.mono hr)
  · exact ((h r).trans (m'.mono hr)).trans (m'.lim_ge r' 1)
  · exact ((h r).trans (m'.mono hr)).trans (m'.innF_ge r')
  · exact (limF_le m.mono h r).trans (m'.lim_mono hr)
  · exact ((limF_le m.mono h r).trans (m'.lim_mono hr)).trans (lc r')
  · exact (innF_mono' m h r).trans (m'.innF_mono hr)

theorem opF_rank (m : Moves S f) (hU : Reads U D) (h : Reads (opRows o U (S (slot U))) E) :
    E.rank = opF o f D.rank := by
  refine hasRankRaw_unique h.block.rank ?_
  cases o with
  | opn => exact (m.run hU.block hU.len D.rank_eps).1.rank
  | cls => exact (m.close hU.block hU.len D.rank_eps).1.rank
  | inn => exact (m.inner hU.block hU.len D.rank_eps).rank

theorem Tr.row_rank {U : Tr} {s : Sp} {w : Wd} (h : (Tr.row o U s w).desc = some E) :
    ∃ D, U.desc = some D ∧ w.Dsc ∧ ∀ {f}, Moves w.den f → E.rank = opF o f D.rank := by
  have R := Tr.reads _ h
  rw [Tr.desc] at h
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  rw [Tr.rows] at R
  exact ⟨D,hD,⟨_,_,_,hc⟩,fun m => opF_rank m (Tr.reads U hD) R⟩
theorem Tr.big_rank {U X : Tr} {s : Sp} {w : Wd} (h : (Tr.big o U X s w).desc = some E) :
    ∃ D, U.desc = some D ∧ w.Dsc ∧ ∀ {f}, Moves w.den f → E.rank = opF o f D.rank := by
  have R := Tr.reads _ h
  rw [Tr.desc] at h
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  rw [Tr.rows] at R
  exact ⟨D,hD,⟨_,_,_,hc⟩,fun m => opF_rank m (Tr.reads U hD) R⟩

theorem Tr.stub_rank {U : Tr} (h : (Tr.stub U).desc = some E) : ∃ D α, U.desc = some D ∧
    D.rank = ε_ α ∧ E.rank = ε_ (α+(ω:O)^(ω:O)) := by
  rw [Tr.desc] at h
  obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp h
  have po : Pos [(none,omegaNote)] := by
    intro e m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    rw [omegaNote_repr]; exact omega0_pos
  obtain ⟨ok,α,x,y⟩ := Desc.add_spec (Tr.reads U hD).ok (Good.one omegaNote) po
  rw [one_val,omegaNote_repr] at y
  exact ⟨D,α,hD,x,y⟩

/-! ## The main theorem -/

theorem Sp.ins_key {i : ℕ} {p q : Tr} {k : SKey} (h : (Sp.ins i p q).key = some k) :
    ∃ u v Dp Dq, k = some (i,u,v) ∧ p.desc = some Dp ∧ q.desc = some Dq ∧ Dp.rank = u.val εF ∧
      Dq.rank = v.val εF := by
  rw [Sp.key] at h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  exact ⟨u,v,Dp,Dq,rfl,hp,hq,((Tr.reads p hp).ok.expr hu).2,((Tr.reads q hq).ok.expr hv).2⟩

/-- A bound for the action of a word at all ε numbers. -/
def Over (x : O) (e : Wd) : Prop := ∃ f, Moves e.den f ∧ ∀ r, (ω:O)^r = r → x ≤ f r
/-- The action of `d` is at most that of `e`. -/
def LeAct (d e : Wd) : Prop := ∃ f g, Moves d.den f ∧ Moves e.den g ∧ ∀ r, f r ≤ g r

theorem Over.up {x : O} {a e : Wd} (h : Over x a)
    (up : ∀ {f}, Moves a.den f → ∃ g, Moves e.den g ∧ ∀ r, f r ≤ g r) : Over x e := by
  obtain ⟨f,m,l⟩ := h
  obtain ⟨g,m',l'⟩ := up m
  exact ⟨g,m',fun r er => (l r er).trans (l' r)⟩
theorem LeAct.up {d a e : Wd} (h : LeAct d a)
    (up : ∀ {f}, Moves a.den f → ∃ g, Moves e.den g ∧ ∀ r, f r ≤ g r) : LeAct d e := by
  obtain ⟨f₀,f,m₀,m,l⟩ := h
  obtain ⟨g,m',l'⟩ := up m
  exact ⟨f₀,g,m₀,m',fun r => (l r).trans (l' r)⟩

theorem Wd.act {e : Wd} (h : e.Dsc) : ∃ f, Moves e.den f := by
  obtain ⟨D,k,c,h⟩ := h
  obtain ⟨f,m,_⟩ := Wd.moves e h
  exact ⟨f,m⟩

theorem up_l {a b : Wd} (hb : b.Dsc) (m : Moves a.den f) :
    ∃ g, Moves (Wd.cat a b).den g ∧ ∀ r, f r ≤ g r := by
  obtain ⟨g,m'⟩ := Wd.act hb
  exact ⟨g ∘ f,by rw [Wd.den]; exact m.two m',fun r => m'.le _⟩
theorem up_r {a b : Wd} (ha : a.Dsc) (m : Moves b.den f) :
    ∃ g, Moves (Wd.cat a b).den g ∧ ∀ r, f r ≤ g r := by
  obtain ⟨g,m'⟩ := Wd.act ha
  exact ⟨f ∘ g,by rw [Wd.den]; exact m'.two m,fun r => m.mono (m'.le r)⟩
theorem up_cap {s : Sp} {a : Wd} (m : Moves a.den f) :
    ∃ g, Moves (Wd.cap s a).den g ∧ ∀ r, f r ≤ g r :=
  ⟨_,by rw [Wd.den]; exact m.cap,fun r => m.lim_ge r 1⟩
theorem up_inn {s : Sp} {a : Wd} (m : Moves a.den f) :
    ∃ g, Moves (Wd.inn s a).den g ∧ ∀ r, f r ≤ g r :=
  ⟨_,by rw [Wd.den]; exact m.innS,fun r => m.innF_ge r⟩
/-- From the word `a b` to the closed row with a pointer at the cut. -/
theorem up_ptr {s : Sp} {a b : Wd} (ha : a.Dsc) (hb : b.Dsc) :
    (∀ {f}, Moves a.den f → ∃ g, Moves (Wd.ptr s a b).den g ∧ ∀ r, f r ≤ g r) ∧
    ∀ {f}, Moves b.den f → ∃ g, Moves (Wd.ptr s a b).den g ∧ ∀ r, f r ≤ g r := by
  obtain ⟨u,mu⟩ := Wd.act ha
  obtain ⟨v,mv⟩ := Wd.act hb
  exact ⟨fun {f} m => ⟨_,by rw [Wd.den]; exact m.ptrS mv,fun r => (mv.le _).trans ((m.two mv).innF_ge r)⟩,
    fun {f} m => ⟨_,by rw [Wd.den]; exact mu.ptrS m,fun r =>
      (m.mono (mu.le r)).trans ((mu.two m).innF_ge r)⟩⟩
theorem up_nst {s : Sp} {a b d : Wd} (ha : a.Dsc) (hb : b.Dsc) (hd : d.Dsc) :
    (∀ {f}, Moves a.den f → ∃ g, Moves (Wd.nst s a b d).den g ∧ ∀ r, f r ≤ g r) ∧
    (∀ {f}, Moves b.den f → ∃ g, Moves (Wd.nst s a b d).den g ∧ ∀ r, f r ≤ g r) ∧
    ∀ {f}, Moves d.den f → ∃ g, Moves (Wd.nst s a b d).den g ∧ ∀ r, f r ≤ g r := by
  obtain ⟨u,mu⟩ := Wd.act ha
  obtain ⟨v,mv⟩ := Wd.act hb
  obtain ⟨w,mw⟩ := Wd.act hd
  refine ⟨fun {f} m => ⟨_,by rw [Wd.den]; exact Moves.nest m mv mw,fun r => ?_⟩,
    fun {f} m => ⟨_,by rw [Wd.den]; exact Moves.nest mu m mw,fun r => ?_⟩,
    fun {f} m => ⟨_,by rw [Wd.den]; exact Moves.nest mu mv m,fun r => ?_⟩⟩
  · exact ((mv.le _).trans (mw.le _)).trans (pow_ge (nest_word m mv mw) _ r)
  · exact ((m.mono (mu.le r)).trans (mw.le _)).trans (pow_ge (nest_word mu m mw) _ r)
  · exact (m.mono ((mu.le r).trans (mv.le _))).trans (pow_ge (nest_word mu mv m) _ r)

theorem leAct_two {a b a' b' : Wd} (h : LeAct a a') (h' : LeAct b b') :
    ∃ f g f' g', Moves a.den f ∧ Moves b.den g ∧ Moves a'.den f' ∧ Moves b'.den g' ∧
      ∀ r, (g ∘ f) r ≤ (g' ∘ f') r := by
  obtain ⟨f,f',m,m',l⟩ := h
  obtain ⟨g,g',n,n',l'⟩ := h'
  exact ⟨f,g,f',g',m,n,m',n',fun r => (l' _).trans (n'.mono (l r))⟩

theorem towN_le {N N' : ℕ} (h : N ≤ N') : (towN N).repr ≤ (towN N').repr := by
  rw [towN_repr,towN_repr]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [twr_add]
  exact (fun n {x y : O} (h : x ≤ y) => h.lt_or_eq.elim (fun h => (twr_mono n h).le) (fun h => h ▸ le_rfl) : ∀ (n : ℕ) {x y : O}, x ≤ y → twr n x ≤ twr n y) _ (twr_ge d _)

/-- The step for rows, with the results for the parts as hypotheses. -/
theorem Tr.le_step {s V : Tr} {w' : Wd} {Dv : Desc}
    (h : ((Tr.le s V || Tr.inW s w') || match s with
      | .row o U _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
      | .big o U _ _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
      | _ => false) = true)
    (hs : s.desc = some D) (dw : w'.Dsc)
    (eE : ∀ {f}, Moves w'.den f → E.rank = opF o' f Dv.rank)
    (h1 : Tr.le s V = true → D.rank ≤ Dv.rank) (h2 : Tr.inW s w' = true → Over D.rank w')
    (h3 : ∀ {U : Tr} {Du : Desc}, Tr.le U V = true → U.desc = some Du → Du.rank ≤ Dv.rank)
    (h4 : ∀ {w : Wd}, w.le w' = true → w.Dsc → LeAct w w') : D.rank ≤ E.rank := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain ⟨f,m⟩ := Wd.act dw
      rw [eE m]
      exact ((h1 h).trans (m.le _)).trans (opF_ge m o' _)
    · obtain ⟨f,m,l⟩ := h2 h
      rw [eE m]
      exact (l _ Dv.rank_eps).trans (opF_ge m o' _)
  · cases s with
    | row o U t w =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ho,hU⟩,hw⟩ := h
      obtain ⟨Du,hu,du,eD⟩ := Tr.row_rank hs
      obtain ⟨f,g,m,m',l⟩ := h4 hw du
      rw [eD m,eE m']
      exact opF_mono m m' l ho (h3 hU hu)
    | big o U X t w =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ho,hU⟩,hw⟩ := h
      obtain ⟨Du,hu,du,eD⟩ := Tr.big_rank hs
      obtain ⟨f,g,m,m',l⟩ := h4 hw du
      rw [eD m,eE m']
      exact opF_mono m m' l ho (h3 hU hu)
    | _ => cases h

mutual
/-- **The embedding is monotone for the ranks.** -/
theorem Tr.le_rank : ∀ (t : Tr) {s : Tr} {D E : Desc}, s.le t = true → s.desc = some D → t.desc = some E →
    D.rank ≤ E.rank
  | .leaf U n, s, D, E, h, hs, ht => by
    rw [Tr.le.eq_def] at h; dsimp only at h
    rw [Tr.bas_val (b:=leafB n U) rfl ht]
    exact basLe_val h hs
  | .src p, s, D, E, h, hs, ht => by
    rw [Tr.le.eq_def] at h; dsimp only at h
    rw [Tr.bas_val (b:=.mix p.term) rfl ht]
    exact basLe_val h hs
  | .stub V, s, D, E, h, hs, ht => by
    rw [Tr.le.eq_def] at h; dsimp only at h
    obtain ⟨Dv,β,hv,ev,eE⟩ := Tr.stub_rank ht
    rcases Bool.or_eq_true_iff.mp h with h|h
    · refine (Tr.le_rank V h hs hv).trans ?_
      rw [ev,eE]
      exact epsilon_jump.normal.strictMono.monotone le_self_add
    · cases s with
      | stub U =>
        obtain ⟨Du,α,hu,eu,eD⟩ := Tr.stub_rank hs
        have q := Tr.le_rank V h hu hv
        rw [eu,ev] at q
        have q := epsilon_jump.normal.strictMono.le_iff_le.mp q
        rw [eE,eD]
        exact epsilon_jump.normal.strictMono.monotone (add_le_add_left q _)
      | _ => cases h
  | .row o' V t' w', s, D, E, h, hs, ht => by
    rw [Tr.le.eq_def] at h; dsimp only at h
    obtain ⟨Dv,hv,dw,eE⟩ := Tr.row_rank ht
    refine Tr.le_step h hs dw eE (fun h => Tr.le_rank V h hs hv) (fun h => Tr.inW_rank w' h hs dw)
      (fun h hu => Tr.le_rank V h hu hv) (fun h du => Wd.le_act w' h du dw)
  | .big o' V X t' w', s, D, E, h, hs, ht => by
    rw [Tr.le.eq_def] at h; dsimp only at h
    obtain ⟨Dv,hv,dw,eE⟩ := Tr.big_rank ht
    refine Tr.le_step h hs dw eE (fun h => Tr.le_rank V h hs hv) (fun h => Tr.inW_rank w' h hs dw)
      (fun h hu => Tr.le_rank V h hu hv) (fun h du => Wd.le_act w' h du dw)
theorem Tr.inS_rank : ∀ (t : Sp) {s : Tr} {D : Desc} {k : SKey}, s.inS t = true → s.desc = some D →
    t.key = some k → ∀ p, p ∈ Set.range (fnS k) → D.rank ≤ p
  | .eps, s, D, k, h, hs, ht, p, hp => by rw [Tr.inS] at h; cases h
  | .ins i P Q, s, D, k, h, hs, ht, p, hp => by
    rw [Tr.inS] at h
    obtain ⟨u,v,Dp,Dq,rfl,hP,hQ,eP,eQ⟩ := Sp.ins_key ht
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Tr.le_rank P h hs hP).trans (Sp.reach (.ins i P Q) ht (Tr.reads P hP).block (by simp [Sp.has]) hp)
    · exact (Tr.le_rank Q h hs hQ).trans (Sp.reach (.ins i P Q) ht (Tr.reads Q hQ).block (by simp [Sp.has]) hp)
theorem Tr.inW_rank : ∀ (e : Wd) {s : Tr} {D : Desc}, s.inW e = true → s.desc = some D → e.Dsc →
    Over D.rank e
  | .one t, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨k,hk,m⟩ := Wd.one_act de
    exact ⟨_,m,fun r _ => Tr.inS_rank t h hs hk _ (tail_range zero_lt_one)⟩
  | .put t X, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨k,E,hk,hE,m⟩ := Wd.put_act de
    have p0 : 0 < E.rank := (Tr.reads X hE).block.positive
    refine ⟨_,m,fun r er => ?_⟩
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact Tr.inS_rank t h hs hk _ (tail_range p0)
    · exact (Tr.le_rank X h hs hE).trans
        (tail_adv (Sp.jumps t hk).2 er).normal.strictMono.le_apply
  | .sm t X n, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨k,f,hk,hf,m⟩ := Wd.sm_act de
    exact ⟨_,m,fun r _ => Tr.inS_rank t h hs hk _ (tail_range (opow_pos _ omega0_pos))⟩
  | .cat a b, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,db⟩ := Wd.cat_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Tr.inW_rank a h hs da).up (up_l db)
    · exact (Tr.inW_rank b h hs db).up (up_r da)
  | .cap _ a, s, D, h, hs, de => by
    rw [Tr.inW] at h
    exact (Tr.inW_rank a h hs (Wd.cap_dsc de)).up up_cap
  | .inn _ a, s, D, h, hs, de => by
    rw [Tr.inW] at h
    exact (Tr.inW_rank a h hs (Wd.inn_dsc de)).up up_inn
  | .ptr _ a b, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,db⟩ := Wd.ptr_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Tr.inW_rank a h hs da).up (up_ptr da db).1
    · exact (Tr.inW_rank b h hs db).up (up_ptr da db).2
  | .ovr _ a X n, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,t,ht⟩ := Wd.ovr_dsc de
    exact (Tr.inW_rank a h hs da).up fun m => ⟨_,Wd.ovr_act ht m,pow_ge m _⟩
  | .nst _ a b d, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,db,dd⟩ := Wd.nst_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (Tr.inW_rank a h hs da).up (up_nst da db dd).1
      · exact (Tr.inW_rank b h hs db).up (up_nst da db dd).2.1
    · exact (Tr.inW_rank d h hs dd).up (up_nst da db dd).2.2
  | .hi _ a N, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,ac⟩ := Wd.hi_act de
    exact (Tr.inW_rank a h hs da).up fun m => ⟨_,ac m,pow_ge m _⟩
  | .mk _ a p v, s, D, h, hs, de => by
    rw [Tr.inW] at h
    obtain ⟨da,n,_,ac⟩ := Wd.mk_act de
    exact (Tr.inW_rank a h hs da).up fun m => ⟨_,ac m,pow_ge m _⟩
theorem Sp.le_range : ∀ (t : Sp) {s : Sp} {k k' : SKey}, s.le t = true → s.key = some k → t.key = some k' →
    Set.range (fnS k') ⊆ Set.range (fnS k)
  | .eps, s, k, k', h, hs, ht => by
    rw [Sp.le.eq_def] at h; dsimp only at h
    cases s with
    | eps => rw [hs] at ht; obtain rfl := Option.some.inj ht; exact subset_rfl
    | ins _ _ _ => cases h
  | .ins i P Q, s, k, k', h, hs, ht => by
    rw [Sp.le.eq_def] at h; dsimp only at h
    cases s with
    | eps =>
      rw [Sp.key] at hs
      obtain rfl := Option.some.inj hs
      exact fnS_eps (Sp.jumps _ ht).1
    | ins i' P' Q' =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hi,h1⟩,h2⟩ := h
      obtain ⟨u,v,Dp,Dq,rfl,hP,hQ,eP,eQ⟩ := Sp.ins_key ht
      obtain ⟨u',v',Dp',Dq',rfl,hP',hQ',eP',eQ'⟩ := Sp.ins_key hs
      have a := Tr.le_rank P h1 hP' hP
      have b := Tr.le_rank Q h2 hQ' hQ
      rw [eP,eP'] at a
      rw [eQ,eQ'] at b
      exact thinS hi a b ((one_lt_omega0.trans_le (epsilon_ge (Expr.val_eps epsilon_jump v))))
/-- **An embedding of words bounds the action.** -/
theorem Wd.le_act : ∀ (e : Wd) {d : Wd}, d.le e = true → d.Dsc → e.Dsc → LeAct d e
  | .one t', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨k',hk',m'⟩ := Wd.one_act de
    cases d with
    | one t =>
      obtain ⟨k,hk,m⟩ := Wd.one_act dd
      exact ⟨_,_,m,m',tail_mono (Sp.jumps t hk).2.normal (Sp.jumps t' hk').2.normal
        (Sp.le_range t' h hk hk') zero_lt_one le_rfl⟩
    | _ => cases h
  | .put t' X', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨k',E',hk',hE',m'⟩ := Wd.put_act de
    have p' : 0 < E'.rank := (Tr.reads X' hE').block.positive
    cases d with
    | one t =>
      obtain ⟨k,hk,m⟩ := Wd.one_act dd
      exact ⟨_,_,m,m',tail_mono (Sp.jumps t hk).2.normal (Sp.jumps t' hk').2.normal
        (Sp.le_range t' h hk hk') zero_lt_one (Order.one_le_iff_pos.mpr p')⟩
    | put t X =>
      obtain ⟨h,h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨k,E,hk,hE,m⟩ := Wd.put_act dd
      exact ⟨_,_,m,m',tail_mono (Sp.jumps t hk).2.normal (Sp.jumps t' hk').2.normal
        (Sp.le_range t' h hk hk') (Tr.reads X hE).block.positive (Tr.le_rank X' h2 hE hE')⟩
    | _ => cases h
  | .sm t' X' n', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨k',f',hk',hf',m'⟩ := Wd.sm_act de
    have p' : (0:O) < (ω:O)^f'.repr := opow_pos _ omega0_pos
    cases d with
    | one t =>
      obtain ⟨k,hk,m⟩ := Wd.one_act dd
      exact ⟨_,_,m,m',tail_mono (Sp.jumps t hk).2.normal (Sp.jumps t' hk').2.normal
        (Sp.le_range t' h hk hk') zero_lt_one (Order.one_le_iff_pos.mpr p')⟩
    | sm t X n =>
      obtain ⟨h,h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨k,f,hk,hf,m⟩ := Wd.sm_act dd
      exact ⟨_,_,m,m',tail_mono (Sp.jumps t hk).2.normal (Sp.jumps t' hk').2.normal
        (Sp.le_range t' h hk hk') (opow_pos _ omega0_pos)
          (opow_le_opow_right omega0_pos (smLe_repr h2 hf hf'))⟩
    | _ => cases h
  | .cat a' b', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',db'⟩ := Wd.cat_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (Wd.le_act a' h dd da').up (up_l db')
      · exact (Wd.le_act b' h dd db').up (up_r da')
    · cases d with
      | cat a b =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨da,db⟩ := Wd.cat_dsc dd
        obtain ⟨f,g,f',g',m,n,m',n',l⟩ := leAct_two (Wd.le_act a' h1 da da') (Wd.le_act b' h2 db db')
        exact ⟨_,_,by rw [Wd.den]; exact m.two n,by rw [Wd.den]; exact m'.two n',l⟩
      | _ => cases h
  | .cap _ a', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    have da' := Wd.cap_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Wd.le_act a' h dd da').up up_cap
    · cases d with
      | cap _ a =>
        obtain ⟨f,g,m,m',l⟩ := Wd.le_act a' h (Wd.cap_dsc dd) da'
        exact ⟨_,_,by rw [Wd.den]; exact m.cap,by rw [Wd.den]; exact m'.cap,limF_le m.mono l⟩
      | _ => cases h
  | .inn _ a', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    have da' := Wd.inn_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Wd.le_act a' h dd da').up up_inn
    · cases d with
      | inn _ a =>
        obtain ⟨f,g,m,m',l⟩ := Wd.le_act a' h (Wd.inn_dsc dd) da'
        exact ⟨_,_,by rw [Wd.den]; exact m.innS,by rw [Wd.den]; exact m'.innS,innF_mono' m l⟩
      | _ => cases h
  | .ptr _ a' b', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',db'⟩ := Wd.ptr_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact (Wd.le_act a' h dd da').up (up_ptr da' db').1
      · exact (Wd.le_act b' h dd db').up (up_ptr da' db').2
    · cases d with
      | ptr _ a b =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨da,db⟩ := Wd.ptr_dsc dd
        obtain ⟨f,g,f',g',m,n,m',n',l⟩ := leAct_two (Wd.le_act a' h1 da da') (Wd.le_act b' h2 db db')
        exact ⟨_,_,by rw [Wd.den]; exact m.ptrS n,by rw [Wd.den]; exact m'.ptrS n',innF_mono' (m.two n) l⟩
      | _ => cases h
  | .ovr _ a' X' n', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',t',ht'⟩ := Wd.ovr_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Wd.le_act a' h dd da').up fun m => ⟨_,Wd.ovr_act ht' m,pow_ge m _⟩
    · cases d with
      | ovr _ a X n =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨da,t,ht⟩ := Wd.ovr_dsc dd
        obtain ⟨f,g,m,m',l⟩ := Wd.le_act a' h1 da da'
        exact ⟨_,_,Wd.ovr_act ht m,Wd.ovr_act ht' m',pow_le m m' l (smLe_repr h2 ht ht')⟩
      | _ => cases h
  | .nst _ a' b' c', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',db',dc'⟩ := Wd.nst_dsc de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · rcases Bool.or_eq_true_iff.mp h with h|h
        · exact (Wd.le_act a' h dd da').up (up_nst da' db' dc').1
        · exact (Wd.le_act b' h dd db').up (up_nst da' db' dc').2.1
      · exact (Wd.le_act c' h dd dc').up (up_nst da' db' dc').2.2
    · cases d with
      | nst _ a b c =>
        obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
        obtain ⟨da,db,dc⟩ := Wd.nst_dsc dd
        obtain ⟨f,g,f',g',m,n,m',n',l⟩ := leAct_two (Wd.le_act a' h1 da da') (Wd.le_act b' h2 db db')
        obtain ⟨u,u',q,q',l'⟩ := Wd.le_act c' h3 dc dc'
        exact ⟨_,_,by rw [Wd.den]; exact Moves.nest m n q,by rw [Wd.den]; exact Moves.nest m' n' q',
          pow_le (nest_word m n q) (nest_word m' n' q') (fun r => (l' _).trans (q'.mono (l r))) le_rfl⟩
      | _ => cases h
  | .hi _ a' N', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',ac'⟩ := Wd.hi_act de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Wd.le_act a' h dd da').up fun m => ⟨_,ac' m,pow_ge m _⟩
    · cases d with
      | hi _ a N =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨da,ac⟩ := Wd.hi_act dd
        obtain ⟨f,g,m,m',l⟩ := Wd.le_act a' h2 da da'
        exact ⟨_,_,ac m,ac' m',pow_le m m' l (towN_le (of_decide_eq_true h1))⟩
      | _ => cases h
  | .mk _ a' p' v', d, h, dd, de => by
    rw [Wd.le.eq_def] at h; dsimp only at h
    obtain ⟨da',n',hn',ac'⟩ := Wd.mk_act de
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (Wd.le_act a' h dd da').up fun m => ⟨_,ac' m,pow_ge m _⟩
    · cases d with
      | mk _ a p v =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨da,n,hn,ac⟩ := Wd.mk_act dd
        obtain ⟨f,g,m,m',l⟩ := Wd.le_act a' h2 da da'
        rw [hn,hn'] at h1
        exact ⟨_,_,ac m,ac' m',pow_le m m' l (cutLe_repr h1)⟩
      | _ => cases h
end

/-- The answer of the exact comparison on embedded trees. -/
theorem Tr.le_cmp {s t : Tr} (h : s.le t = true) (hs : s.desc = some D) (ht : t.desc = some E) :
    cmpG D E ≠ .gt := fun q => by
  have c := cmpG_spec (Tr.reads s hs).ok (Tr.reads t ht).ok
  rw [q] at c
  exact absurd (Tr.le_rank t h hs ht) (not_le.mpr c)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_rank
