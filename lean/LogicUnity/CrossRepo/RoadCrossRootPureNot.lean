import LogicUnity.CrossRepo.RoadCrossRootPureHole

/-!
# CROSS-ROOT: the constructors `ptr`, `nst`, `hi` are not redundant

`not_redundant`: `holeT` is a described tree and no described tree without the three constructors has its rows.
`redundant_fit`: for the trees of the class `Fit` such a tree exists, with the same description.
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
open BOGainMultiplication (stub)
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {e : Wd} {U V : Pat} {j : ℕ}

/-- The kernel compares both sides. -/
local elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  match t.eq? with
  | some (_,a,_) => g.assign (← Lean.Meta.mkEqRefl a); Lean.Elab.Tactic.replaceMainGoal []
  | none => throwError "not an equation"

def k11 : SKey := some (1,.seed,.seed)

theorem sd_desc : sd.desc = some (pureD .seed) := by krfl
theorem ins1_key : ins1.key = some k11 := by krfl
theorem one_amt : (Wd.one ins1).inc (pureD .seed) k11 = some [(none,0)] := by krfl
theorem inW_amt : (par1.desc.bind fun D => inW.inc D k11) = some [(none,0)] := by krfl
theorem par1_pure : (par1.desc.bind asExpr).isSome = true := by decide +kernel
/-- The inner word closed, with the amount computed over `par1`. -/
def inT : Tr := .big .cls sd par1 ins1 inW
theorem inT_gt : (par1.desc.bind fun D => inT.desc.map fun E => cmpG D E) = some .lt := by decide +kernel
theorem k11_good : KGoodS k11 := (ins1.jumps ins1_key).1

/-! ## Keys are linearly ordered -/

theorem expr_inj {u v : Expr} (g : GoodE u) (g' : GoodE v) (h : u.val εF = v.val εF) : u = v := by
  have q := Desc.unique (pureD_ok g) (pureD_ok g') (by rw [pureD_rank,pureD_rank,h])
  have r := asExpr_pure u
  rw [q,asExpr_pure] at r
  exact (Option.some.inj r).symm

theorem key_tri (g : KGoodS k) (g' : KGoodS k') : SLt k k' ∨ k = k' ∨ SLt k' k := by
  cases k with
  | none => cases k' with
    | none => exact .inr (.inl rfl)
    | some _ => exact .inl trivial
  | some a => cases k' with
    | none => exact .inr (.inr trivial)
    | some b =>
      obtain ⟨i,u,v⟩ := a
      obtain ⟨i',u',v'⟩ := b
      rcases lt_trichotomy i i' with q|rfl|q
      · exact .inl (.inl q)
      · rcases lt_trichotomy (u.val εF) (u'.val εF) with q|q|q
        · exact .inl (.inr (.inl ⟨rfl,q⟩))
        · rcases lt_trichotomy (v.val εF) (v'.val εF) with r|r|r
          · exact .inl (.inr (.inr ⟨rfl,q,r⟩))
          · obtain rfl := expr_inj g.pos g'.pos q
            obtain rfl := expr_inj g.coef g'.coef r
            exact .inr (.inl rfl)
          · exact .inr (.inr (.inr (.inr ⟨rfl,q.symm,r⟩)))
        · exact .inr (.inr (.inr (.inl ⟨rfl,q⟩)))
      · exact .inr (.inr (.inl q))

/-! ## A base above all parts -/

theorem part_good {X : Tr} {w : Expr} (h : X.desc.bind asExpr = some w) :
    GoodE w ∧ Reads X.rows (pureD w) := by
  obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := asExpr_some h
  have r := X.reads hE
  have g : Good [(some w,0)] := r.ok.1
  exact ⟨⟨g.sorted.1.1,g.clean.1,g.fine _ _ List.mem_cons_self w rfl⟩,r⟩

theorem big_base (h : Reads U D) : ∀ l : List Tr, ∃ V N, Reads V N ∧ D.rank ≤ N.rank ∧ Bounds N l
  | [] => ⟨U,D,h,le_rfl,fun _ m => absurd m List.not_mem_nil⟩
  | X::l => by
    obtain ⟨V,N,r,le,b⟩ := big_base h l
    cases hx : X.desc.bind asExpr with
    | none =>
      refine ⟨V,N,r,le,fun Y m w hw => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · rw [hx] at hw; cases hw
      · exact b Y m w hw
    | some x =>
      obtain ⟨gx,rx⟩ := part_good hx
      rcases le_total N.rank (pureD x).rank with q|q
      · refine ⟨_,_,rx,le.trans q,fun Y m w hw => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · rw [hx] at hw
          obtain rfl := Option.some.inj hw
          exact (leB_iff rx.ok gx).mpr (pureD_rank _).ge
        · exact leB_mono r.ok rx.ok q (part_good hw).1 (b Y m w hw)
      · refine ⟨V,N,r,le,fun Y m w hw => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · rw [hx] at hw
          obtain rfl := Option.some.inj hw
          exact (leB_iff r.ok gx).mpr (pureD_rank x ▸ q)
        · exact b Y m w hw

/-- There are blocks of every length above a base. -/
theorem at_all (r : Reads U D) : ∀ n, AtT D.rank (5+n)
  | 0 => ⟨U,_,r.block,r.len,by omega,slot_gt r.len,D.rank_eps,le_rfl⟩
  | n+1 => by
    obtain ⟨V,p,b,l,h4,lj,e,g⟩ := at_all r n
    have s := next_spec epsilon_jump.normal p
    obtain ⟨x,hx⟩ := s.1.2
    refine ⟨_,_,epsilon_jump.step b e l,by rw [List.length_append]; omega,by omega,?_,
      by rw [← hx]; exact eps_range x,g.trans s.1.1.le⟩
    rw [slot_add]
    have : (epsStep (slot V)).length = 2 := rfl
    omega

/-! ## The inner word has no amount over the seed -/

theorem part_false (p : Part (pureD .seed)) : False := by
  obtain ⟨z,s,k,c,hs,hz,ne,same⟩ := p
  obtain ⟨gk,js⟩ := s.jumps hs
  obtain ⟨w1,h1⟩ := Option.isSome_iff_exists.mp par1_pure
  obtain ⟨P1,d1,a1⟩ := Option.bind_eq_some_iff.mp h1
  obtain rfl := asExpr_some a1
  have g1 := (part_good h1).1
  have ok0 := (sd.reads sd_desc).ok
  have hW := inW_amt
  rw [d1,Option.bind_some] at hW
  obtain ⟨V,N,r,le,b⟩ := big_base (sd.reads sd_desc) (par1::(inW.trees ++ z.trees))
  have le1 : (pureD w1).rank ≤ N.rank := by
    rw [pureD_rank]; exact (leB_iff r.ok g1).mp (b par1 List.mem_cons_self w1 h1)
  have bW : Bounds N inW.trees := fun X m => b X (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  have bz : Bounds N z.trees := fun X m => b X (List.mem_cons_of_mem _ (List.mem_append_right _ m))
  have at' : AtT N.rank 79 := at_all r 74
  have hz' := inc_mono ok0 r.ok le z hz
  have hW' := inc_mono (pureD_ok g1) r.ok le1 inW hW
  have uz := inc_up z gk hz' (inc_low z hz' bz)
  have uW := inc_up inW k11_good hW' (inc_low inW hW' bW)
  have ek : k = k11 := by
    rcases key_tri gk k11_good with q|q|q
    · have t := Wd.inc_unique r.ok k11_good (ins1.jumps ins1_key).2 at' hW' (uz.up _ k11_good q) same
      cases t
    · exact q
    · exfalso
      have t := Wd.inc_unique r.ok gk js at' (uW.up _ gk q) hz' same
      exact ne (by rw [t]; rfl)
  subst ek
  have ec := Wd.inc_unique r.ok k11_good (ins1.jumps ins1_key).2 at' hW' hz' same
  subst ec
  have same9 : z.den 9 = inW.den 9 := by
    have a := (word_seg hz).shift 9 (by omega) 9 (by omega) le_rfl 70
    have b := (word_seg hW).shift 9 (by omega) 9 (by omega) le_rfl 70
    have q : liftAt 9 70 (z.den 9) = liftAt 9 70 (inW.den 9) := by rw [a,b]; exact same
    refine List.map_injective_iff.mpr ?_ q
    rintro ⟨x,n⟩ ⟨y,m⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    refine Prod.ext (List.map_injective_iff.mpr (fun s t h => ?_) h) rfl
    unfold sh at h
    split_ifs at h <;> omega
  have dT : (Tr.row .cls sd ins1 z).desc = par1.desc := by
    rw [par1,Tr.desc,Tr.desc,sd_desc,ins1_key]
    simp only [Option.bind_some]
    rw [hz,one_amt]
    rfl
  have rT : (Tr.row .cls sd ins1 z).rows = inT.rows := by
    rw [inT,Tr.rows,Tr.rows]
    exact congrArg (fun S => closeAt sd.rows S) same9
  have o := inT_gt
  rw [d1,Option.bind_some] at o
  obtain ⟨E,hE,o⟩ := Option.map_eq_some_iff.mp o
  have q := (rT ▸ Tr.reads _ (dT.trans d1)).unique (inT.reads hE)
  subst q
  have s := cmpG_spec (pureD_ok g1) (pureD_ok g1)
  rw [o] at s
  exact lt_irrefl _ s

/-! ## Two bases without a description -/

theorem no_unit (r : Reads [nodeRow 3 4] D) : False := by
  have b := smallG_sound (n:=3) (X:=[nodeRow 3 4]) (f:=nOne) (by decide +kernel)
  have e := hasRankRaw_unique r.block.rank b.rank
  have q := D.rank_eps
  rw [e,nOne_repr,opow_one,← opow_one (ω:O),← opow_mul] at q
  simp only [opow_one,one_mul] at q
  have l := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  rw [opow_one] at l
  exact l.ne' q

theorem no_next (r : Reads (factorRows ++ epsStep 9) D) : False := by
  have rs := sd.reads sd_desc
  have b := epsilon_jump.step rs.block (Desc.rank_eps _) rs.len
  have e := hasRankRaw_unique r.block.rank b.rank
  change D.rank = nextOf εF (εF (cnfVal εF [(some .seed,0)])) at e
  rw [next_at epsilon_jump.normal] at e
  have inj := epsilon_jump.normal.strictMono
  cases D with
  | low f =>
    have l := low_lt_idx f rs.ok.2.2
    rw [e] at l
    exact absurd (inj.lt_iff_lt.mp l) (not_lt.mpr le_self_add)
  | idx c =>
    have e := inj.injective e
    have h : (Wd.cat (.put .eps sd) (.one .eps)).inc (pureD .seed) none = some [(some .seed,0),(none,0)] := by krfl
    have g := inc_good (s:=.eps) rs.ok (by rw [Sp.key]) h
    have v : cnfVal εF [(some .seed,0),(none,0)] = cnfVal εF [(some .seed,0)] + 1 := by
      simp [cnfVal,zero_repr]
    obtain rfl := good_unique r.ok.1 g (e.trans v.symm)
    exact lt_irrefl _ (r.ok.2.1 0 (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## No plain last word gives the rows -/

theorem hole_idx : (holeT.desc.map fun D => match D with | .low _ => false | .idx _ => true) = some true := by
  decide +kernel
theorem hole_r7 : hr 7 ≠ back 9 11 := by decide +kernel
theorem hole_t1 : holeT.rows.take 1 = [nodeRow 3 4] := by decide +kernel
theorem hole_t5 : holeT.rows.take 5 = factorRows := by decide +kernel
theorem hole_t7 : holeT.rows.take 7 = factorRows ++ epsStep 9 := by decide +kernel

theorem hole_head : ¬ Head holeT.rows := by
  rintro (h|⟨R,h⟩)
  · have := congrArg List.length h
    rw [hole_len] at this
    exact absurd this (by decide)
  · refine hole_r7 ?_
    rw [hr,h]; rfl

theorem hole_end {A : Pat} {r : Row × ℕ} (h : A ++ [r] = holeT.rows) : A.length = 138 ∧ r = nodeRow 118 142 := by
  have l := congrArg List.length h
  rw [hole_len,List.length_append,List.length_singleton] at l
  have l : A.length = 138 := by omega
  refine ⟨l,?_⟩
  rw [← hole_c3,hr,← h,List.getD_eq_getElem?_getD,← l]
  simp

theorem slot_len (U : Pat) : slot U = U.length+4 := by rw [slot_eq]; omega

/-- **The last operation is open and its base is the seed.** -/
theorem hole_op (o : Op) (rU : Reads U D) (h : e.inc N k = some c) (q : opRows o U (e.den (slot U)) = holeT.rows) :
    o = .opn ∧ U = factorRows := by
  have lU := rU.len
  have cov : Cov U.length (e.den (U.length+4)) := by
    rw [← slot_len]
    cases o with
    | opn => exact ⟨[],by rw [← q,opRows,List.drop_left,List.append_nil]⟩
    | cls => exact ⟨_,by rw [← q,opRows,closeAt,List.append_assoc,List.drop_left]⟩
    | inn => exact ⟨_,by rw [← q,opRows,closeAt,List.append_assoc,List.append_assoc,List.drop_left]⟩
  have bad : ∀ i y, U.length ≤ i → i < U.length+(e.den (U.length+4)).length → y ∈ (hr i).1 → 5 ≤ y →
      y < U.length+4 → False := fun i y a b m p p' => by
    have := word_ref h (j:=U.length+4) (by omega) (cov.mem a b) m
    omega
  have c1 : 79 ∈ (hr 136).1 := by rw [hole_c1]; exact node_has _ _ (by omega)
  have c2 : 11 ∈ (hr 137).1 := by rw [hole_c2]; exact node_has _ _ (by omega)
  cases o with
  | cls =>
    exfalso
    rw [opRows,closeAt] at q
    obtain ⟨l,r⟩ := hole_end q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    rw [slot_len] at r
    rw [List.length_append,slot_len] at l
    exact bad 136 79 (by omega) (by omega) c1 (by omega) (by omega)
  | inn =>
    exfalso
    rw [opRows,closeAt] at q
    obtain ⟨l,r⟩ := hole_end q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    rw [slot_len,List.length_append] at r
    rw [List.length_append,List.length_append,List.length_singleton] at l
    omega
  | opn =>
    refine ⟨rfl,?_⟩
    rw [opRows,slot_len] at q
    have l := congrArg List.length q
    rw [hole_len,List.length_append] at l
    have t : U = holeT.rows.take U.length := by rw [← q,List.take_left]
    rcases word_start h lU cov with m|m|m|m|m
    · rw [m,hole_t1] at t; exact (no_unit (t ▸ rU)).elim
    · rw [m,hole_t5] at t; exact t
    · rw [m,hole_t7] at t; exact (no_next (t ▸ rU)).elim
    · exact (bad 137 11 (by omega) (by omega) c2 (by omega) (by omega)).elim
    · exact (bad 136 79 (by omega) (by omega) c1 (by omega) (by omega)).elim

/-- The last word has none of the three constructors; the parts are arbitrary. -/
def Tr.Last : Tr → Prop
  | .row _ _ _ w => w.Plain
  | .big _ _ _ _ w => w.Plain
  | _ => True

/-- **No described tree whose last word is free of `ptr`, `nst` and `hi` has the rows of `holeT`.** -/
theorem hole_last_word (t : Tr) (p : t.Last) (h : t.desc.isSome = true) : t.rows ≠ holeT.rows := by
  intro q
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  cases t with
  | leaf U n =>
    rw [Tr.rows] at q
    subst q
    obtain ⟨H,hH⟩ := Option.isSome_iff_exists.mp holeT_desc
    obtain rfl := (Tr.reads _ h).unique (holeT.reads hH)
    have i := hole_idx
    rw [hH] at i
    rw [Tr.desc,leafG] at h
    cases x : describe (epsStep 5) (stem ++ holeT.rows) with
    | some w => exact hole_head (describe_head (Option.isSome_iff_exists.mpr ⟨w,x⟩))
    | none =>
      rw [x] at h
      rw [Option.map_none,Option.orElse_none] at h
      obtain ⟨A,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain rfl := Option.some.inj h
        cases i
      · cases h
  | src s =>
    rw [Tr.desc] at h
    split at h
    next l => rw [Tr.rows] at q; exact hole_head (q ▸ src_head s l)
    next => cases h
  | stub U =>
    rw [Tr.rows,innRows,closeAt] at q
    obtain ⟨l,r⟩ := hole_end q
    have r := (node_inj (by rw [slot_len]; omega) (by omega) r).1
    simp only [slot_len,List.length_append,List.length_singleton] at r l
    omega
  | row o U s w =>
    rw [Tr.desc] at h
    obtain ⟨E,hU,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.rows] at q
    obtain ⟨rfl,u⟩ := hole_op o (U.reads hU) hc q
    obtain rfl := (u ▸ U.reads hU : Reads factorRows E).unique (sd.reads sd_desc)
    rw [u,opRows] at q
    refine part_false (hole_word w (m:=5) p hc (by omega) (by omega) ⟨[],?_⟩ ?_)
    · rw [← q,List.append_nil]; rfl
    · have l := congrArg List.length q
      rw [hole_len,List.length_append] at l
      change 5+(w.den 9).length = 139 at l
      change 136 < 5+(w.den 9).length
      omega
  | big o U X s w =>
    rw [Tr.desc] at h
    obtain ⟨E,hU,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.rows] at q
    obtain ⟨rfl,u⟩ := hole_op o (U.reads hU) hc q
    split at h
    next v =>
      rw [u,opRows] at q
      refine hole_shut (m:=5) p (v.1.resolve_left (fun n => n rfl)).1 hc (by omega) le_rfl ⟨[],?_⟩ ?_
      · rw [← q,List.append_nil]; rfl
      · have l := congrArg List.length q
        rw [hole_len,List.length_append] at l
        exact l
    next => cases h

theorem Wd.plain_of_pure : ∀ e : Wd, e.Pure → e.Plain
  | .one _, _ => trivial
  | .put _ _, _ => trivial
  | .sm _ _ _, _ => trivial
  | .cat a b, h => by rw [Wd.Pure] at h; exact ⟨a.plain_of_pure h.1,b.plain_of_pure h.2⟩
  | .cap _ a, h => by rw [Wd.Pure] at h; exact a.plain_of_pure h.2
  | .inn _ a, h => by rw [Wd.Pure] at h; exact a.plain_of_pure h.2
  | .ovr _ a _ _, h => by rw [Wd.Pure] at h; exact a.plain_of_pure h.2
  | .mk _ w _ _, h => by rw [Wd.Pure] at h; exact w.plain_of_pure h.2
  | .ptr _ _ _, h => by rw [Wd.Pure] at h; exact h.elim
  | .nst _ _ _ _, h => by rw [Wd.Pure] at h; exact h.elim
  | .hi _ _ _, h => by rw [Wd.Pure] at h; exact h.elim

theorem Tr.last_of_pure (t : Tr) (h : t.Pure) : t.Last := by
  cases t with
  | row o U s w => rw [Tr.Pure] at h; exact w.plain_of_pure h.2.2
  | big o U X s w => rw [Tr.Pure] at h; exact w.plain_of_pure h.2.2.2
  | _ => trivial

/-- **The three constructors are not redundant.** `holeT` is described, and no described tree free of `ptr`, `nst`
and `hi` has its rows. -/
theorem not_redundant : ¬ ∀ t : Tr, t.desc.isSome = true →
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ t'.Pure := fun h => by
  obtain ⟨t',r,d,p⟩ := h holeT holeT_desc
  exact hole_last_word t' (t'.last_of_pure p) d r

/-- For the trees of the class `Fit` they are. -/
theorem redundant_fit (t : Tr) (h : t.desc.isSome = true) (f : t.Fit) :
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc = t.desc ∧ t'.Pure := by
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t',p,r,d⟩ := pure_tree t h f
  exact ⟨t',r,d,p⟩

theorem holeT_not_fit : ¬ holeT.Fit := fun f => by
  obtain ⟨t',r,d,p⟩ := redundant_fit holeT holeT_desc f
  exact hole_last_word t' (t'.last_of_pure p) (d ▸ holeT_desc) r

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
