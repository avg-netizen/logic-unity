import LogicUnity.CrossRepo.RoadCrossRootPlainArithNames
import LogicUnity.CrossRepo.RoadCrossRootWqoEname
import LogicUnity.CrossRepo.RoadCrossRootWqoXlow

/-! # The sequences x[n]

`entry_iff`: on names the plain entry is `CNam.fs`. `seqOne`, `seqKnown`, `bachmannKnown`, `seqFormulas`, `seqRows`, `hardyKnown`, `hardyRows`. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 100000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain hiding isName_iff
open PlainMore
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {x y z : O} {i j k : CutAddr} {u v : CNam} {P Q : Tape} {n m : ℕ}

theorem limit_tape (c : InChain P) : rule P = 4 ↔ Raw.case P = .limit := by
  have v := chain_valid c
  exact ⟨fun h => rule_case v (c:=.limit) h,fun h => by rw [rule_eq v,h]; rfl⟩
theorem chain_call (c : InChain P) (e : call P n = some Q) : InChain Q := c.imp fun _ h => .call h e

/-- **The entry is the sequence of the library.** -/
theorem entry_iff : Entry u.ord n y ↔ y = (fs u n).ord := by
  constructor
  · rintro (⟨a,rfl⟩|a|⟨P,Q,c,r,p,e,q⟩)
    · have : u = 0 := ord_inj (a.trans ord_zero.symm)
      rw [this,CNam.fs_zero,ord_zero]
    · obtain ⟨v,rfl⟩ := name_ord ((lt_add_one y).trans (a ▸ ord_low u))
      have : u = v+1 := ord_inj (by rw [a,ord_add,ord_one])
      rw [this,CNam.fs_succ]
    · have h := fs_any (inChain_iff.mp c) ((limit_tape c).mp r) ((chain_rank c).mp p) (by rw [← call_eq (chain_valid c)]; exact e)
      exact hasRankRaw_unique ((chain_rank (chain_call c e)).mp q) h
  · rintro rfl
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; exact .inl ⟨ord_zero,by rw [CNam.fs_zero,ord_zero]⟩
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp k; exact .inr (.inl (by rw [CNam.fs_succ,ord_add,ord_one]))
    | limit =>
      have c : InChain (limC u k) := inChain_iff.mpr (limC_cone k)
      have e : call (limC u k) n = some (callC u k n) := by rw [call_eq (chain_valid c)]; exact callC_eq k n
      exact .inr (.inr ⟨_,_,c,(limit_tape c).mpr (limC_at k).tag,(chain_rank c).mpr (limC_at k).rank,e,(chain_rank (chain_call c e)).mpr (fs_rank k n)⟩)
theorem entry_fs (u : CNam) (n : ℕ) : Entry u.ord n (fs u n).ord := entry_iff.mpr rfl

theorem kind_limit (h : Order.IsSuccLimit u.ord) : u.kindC = .limit := (u.kindC_spec _).mpr h
theorem pos_ne : 0 < u.ord ↔ u ≠ 0 := by rw [ord_ne]; exact pos_iff_ne_zero
theorem limit_ne (l : Order.IsSuccLimit x) : x ≠ 0 := fun h => l.ne_bot h
theorem succ_ne_limit (l : Order.IsSuccLimit (x+1)) : False := l.isSuccPrelimit.succ_ne x rfl

theorem seqOne : SeqOne := fun x l n => by
  obtain ⟨u,rfl⟩ := name_ord l
  exact ⟨⟨_,entry_fs u n,fun y h => entry_iff.mp h⟩,fun y e h => by rw [entry_iff.mp e]; exact lt_ord.mp (fs_lt (pos_ne.mp h) n)⟩

/-! ## The program for the entry -/

theorem addCalls_eq (i : CutAddr) (a b : ℕ) : addCalls (i,a,b) = (i.1,i.2++List.replicate a (.call b)) := rfl
attribute [local irreducible] addCalls
/-- One step at the end of a settled name. -/
def nextOf (q : (CutAddr × ℕ) × ℕ) : CutAddr := if q.1.2 = 1 then q.1.1 else if q.1.2 = 3 then addCalls (q.1.1,1,0) else addCalls (q.1.1,1,q.2)
/-- One of three, by the rule. -/
def pick (r : ℕ × CutAddr × CutAddr × CutAddr) : CutAddr := if r.1 = 1 then r.2.1 else if r.1 = 3 then r.2.2.1 else r.2.2.2
theorem pick_computable : Computable pick := by
  have t : Computable fun r : ℕ × CutAddr × CutAddr × CutAddr => if r.1 = 1 then r.2.1 else if r.1 = 3 then r.2.2.1 else r.2.2.2 := by comp
  exact t
theorem nextOf_pick (q : (CutAddr × ℕ) × ℕ) : pick (q.1.2,q.1.1,addCalls (q.1.1,1,0),addCalls (q.1.1,1,q.2)) = nextOf q := rfl
attribute [local irreducible] pick
theorem nextOf_computable : Computable nextOf := by
  have a : Computable fun q : (CutAddr × ℕ) × ℕ => addCalls (q.1.1,1,0) := addCalls_computable.comp ((Computable.fst.comp .fst).pair ((Computable.const 1).pair (Computable.const 0)))
  have b : Computable fun q : (CutAddr × ℕ) × ℕ => addCalls (q.1.1,1,q.2) := addCalls_computable.comp ((Computable.fst.comp .fst).pair ((Computable.const 1).pair Computable.snd))
  exact (pick_computable.comp ((Computable.snd.comp .fst).pair ((Computable.fst.comp .fst).pair (a.pair b)))).of_eq nextOf_pick

theorem Settled.chain {r : ℕ} (s : Settled i x r Q) : InChain Q := inChain_iff.mpr ⟨_,cwalk_reach (rootAt epsilon_jump _).1 s.walk⟩
/-- A call added to a settled name. -/
theorem Settled.call {r : ℕ} (s : Settled i x r Q) {R : Pat} (e : rawStep Q m = some R) (h : HasRankRaw R y) : denotesE epsStep (addCalls (i,1,m)) y := by
  rw [addCalls_eq]
  refine ⟨R,?_,h⟩
  change cwalk (family epsStep i.1) (i.2++List.replicate 1 (.call m)) = _
  rw [cwalk_append,s.walk]
  change (cstep Q (.call m)).bind _ = _
  rw [cstep,e]; rfl
/-- **The three cases of a settled name**: zero, a successor and its predecessor, a limit and its entries. -/
theorem Settled.next {r : ℕ} (s : Settled i x r Q) :
    r = 1 ∧ x = 0 ∨ r = 3 ∧ (∃ y, x = y+1 ∧ denotesE epsStep (nextOf ((i,r),n)) y) ∨ r = 4 ∧ Order.IsSuccLimit x ∧ ∃ y, Entry x n y ∧ denotesE epsStep (nextOf ((i,r),n)) y := by
  rcases s.cases with ⟨rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩
  · exact .inl ⟨rfl,zero_rule s.rank c⟩
  · obtain ⟨y,e,h⟩ := succ_rule s.rank c
    exact .inr (.inl ⟨rfl,y,e,s.call (m:=0) (by unfold rawStep; rw [c]; rfl) h⟩)
  · obtain ⟨m,w⟩ := inChain_iff.mp s.chain
    have l := limit_rule ⟨m,w⟩ s.rank c
    obtain ⟨u,rfl⟩ := name_ord (name_low (ofAddr i) ((isName_of i).mpr ⟨Q,s.walk,s.rank⟩))
    obtain ⟨R,e⟩ := lim_call c s.rank n
    exact .inr (.inr ⟨rfl,l,_,entry_fs u n,s.call (m:=n) e (fs_any ⟨m,w⟩ c s.rank e)⟩)

theorem seqKnown : SeqKnown := by
  refine ⟨fun x l h => ?_,?_⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    have k := kind_limit h
    refine ⟨fun m n y z lt a b => ?_,?_⟩
    · rw [entry_iff.mp a,entry_iff.mp b]; exact lt_ord.mp (fs_strict k lt)
    · have e : {y | ∃ n, Entry u.ord n y} = Set.range fun n => (fs u n).ord := by
        ext y; exact exists_congr fun n => entry_iff.trans eq_comm
      rw [e,← fs_sup k]
      exact isLUB_ciSup (Ordinal.bddAbove_of_small)
  · obtain ⟨f,cf,h⟩ := settle_program
    obtain ⟨g,cg,hg⟩ := of_addr1 (R:=fun (n : ℕ) x y => Entry x n y) ⟨fun q : CutAddr × ℕ => nextOf (f q.1,q.2),nextOf_computable.comp ((cf.comp .fst).pair .snd),fun i n x d => by
      obtain ⟨Q,s⟩ := h i x d
      rcases s.next (n:=n) with ⟨r,rfl⟩|⟨_,y,rfl,e⟩|⟨_,_,y,a,e⟩
      · refine ⟨0,.inl ⟨rfl,rfl⟩,?_⟩
        change denotesE epsStep (nextOf (f i,n)) 0
        unfold nextOf; rw [if_pos r]; exact ⟨Q,s.walk,s.rank⟩
      · exact ⟨y,.inr (.inl rfl),e⟩
      · exact ⟨y,a,e⟩⟩
    exact ⟨g,cg,fun i n x d => hg i n x d⟩

theorem bachmannKnown : Bachmann := fun x l y ly n m z w a lt b => by
  obtain ⟨u,rfl⟩ := name_ord l
  obtain ⟨v,rfl⟩ := name_ord (ly.trans l)
  obtain rfl := entry_iff.mp a
  obtain rfl := entry_iff.mp b
  exact le_ord.mp (CNam.bachmann (lt_ord.mpr lt) (lt_ord.mpr ly) m)

/-! ## Formulas -/

theorem tower_eq : ∀ k x, tower k x = tw k x
  | 0,_ => rfl
  | k+1,x => by rw [tower,tw,tower_eq k x]
theorem omega_low : (ω:O) < H := by have := ord_low (1:CNam).mulW; rwa [ord_mulW,ord_one,one_mul] at this
theorem ww_low : ω^(ω:O) < H := by have h := omega_low; rw [H_eq] at *; exact height_opow h h
theorem eps_low (h : x < H) : ε_ x < H := by rw [H_eq] at *; exact Wide.height_index h
theorem zero_low : (0:O) < H := by have := ord_low (0:CNam); rwa [ord_zero] at this

/-- Parts of a multiple of ω^e are at least ω^e. -/
theorem part_ge {e q : O} (h : u.ord = ω^e*q) {p : CNam} (m : p ∈ u.parts) : ω^e ≤ p.ord := by
  by_contra! l
  obtain ⟨a,b,eq⟩ := List.append_of_mem m
  have ps := parts_is u
  have sm : ∀ c : List CNam, (∀ r ∈ c, r ≤ p) → c.sum.ord < ω^e := by
    intro c
    induction c with
    | nil => intro _; rw [List.sum_nil,ord_zero]; exact opow_pos _ omega0_pos
    | cons r c ih =>
      intro hc
      rw [List.sum_cons,ord_add]
      exact isPrincipal_add_omega0_opow e ((le_ord.mp (hc r List.mem_cons_self)).trans_lt l) (ih fun s hs => hc s (List.mem_cons_of_mem _ hs))
  have t : (p::b).sum.ord < ω^e := sm _ fun r hr => by
    rcases List.mem_cons.mp hr with rfl|hr
    · exact le_rfl
    · have := ps.1; rw [eq,List.pairwise_append] at this
      exact (List.pairwise_cons.mp this.2.1).1 r hr
  have pp : 0 < (p::b).sum.ord := by
    rw [List.sum_cons,ord_add]; exact (pos_ne.mpr (ps.2 p m).1).trans_le le_self_add
  have s : u.ord = a.sum.ord + (p::b).sum.ord := by rw [← ord_add,← List.sum_append,← eq,parts_sum]
  have la : a.sum.ord < ω^e*q := by rw [← h,s]; exact lt_add_of_pos_right _ pp
  have pe : (0:O) < ω^e := opow_pos _ omega0_pos
  have d := Ordinal.div_add_mod a.sum.ord (ω^e)
  have dq : a.sum.ord/ω^e < q := (Ordinal.lt_mul_iff_div_lt pe.ne').mp la
  have : u.ord < ω^e*(a.sum.ord/ω^e+1) := by
    rw [s,mul_add_one]; nth_rw 1 [← d]; rw [add_assoc]
    exact add_lt_add_right (isPrincipal_add_omega0_opow e (Ordinal.mod_lt _ pe.ne') t) _
  exact absurd (this.trans_le (mul_le_mul_right (Order.add_one_le_of_lt dq) _)) (by rw [← h]; exact lt_irrefl _)

theorem seqFormulas : SeqFormulas := by
  refine ⟨fun e n l => ?_,fun n => ?_,fun n => ?_,fun x l h n y a => ?_,fun n => ?_,fun e q y n z l h ly a => ?_⟩
  · obtain ⟨p,hp⟩ := name_ord (((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e)).trans l)
    have eq : ω^(e+1) = p.mulW.ord := by rw [ord_mulW,hp,opow_add,opow_one]
    rw [eq,← hp,← ord_nsmul,entry_iff,fs_mulW_indec (indec_pow.mpr ⟨e,hp⟩)]
  · rw [← ord_omW,entry_iff,fs_omW,ord_powW]
  · obtain ⟨u,hu⟩ := name_ord (eps_low zero_low)
    rw [← hu,entry_iff,fs_eps0 hu,tower_eq]
  · obtain ⟨w,rfl⟩ := name_ord (l.trans ww_low)
    obtain ⟨u,hu⟩ := name_ord (eps_low (ord_low w))
    rw [← hu,entry_iff,fs_eps_low h l hu,entry_iff.mp a]
  · obtain ⟨u,hu⟩ := name_ord (eps_low ww_low)
    rw [← hu,entry_iff,fs_eps_ww hu]
  · obtain ⟨u,hu⟩ := name_ord (le_self_add.trans_lt l)
    obtain ⟨v,rfl⟩ := name_ord (le_add_self.trans_lt l)
    obtain rfl := entry_iff.mp a
    rw [← hu,← ord_add,← ord_add,entry_iff,fs_add (kind_limit h) fun p m => ?_]
    refine le_ord.mpr (le_trans ?_ (part_ge hu m))
    have ne : v.ord ≠ 0 := limit_ne h
    rw [ord_head (ord_ne.mpr ne)]
    exact opow_le_opow_right omega0_pos (Order.lt_add_one_iff.mp ((lt_opow_iff_log_lt one_lt_omega0 ne).mp ly))

/-! ## Rows -/

theorem least_rows (h : LeastFor P u.ord) : P.length = rowsC u := by
  have a := beginning_least u
  obtain ⟨_,w⟩ := inChain_iff.mp h.1
  exact le_antisymm (h.2.2 _ (beginning_chain a.1) a.2) (rowsC_least w ((chain_rank h.1).mp h.2.1))
theorem least_ex (u : CNam) : ∃ P, LeastFor P u.ord := ⟨_,leastRows.2 _ _ (beginning_least u).1 (beginning_least u).2⟩

theorem seqRows : SeqRows := fun n b => by
  rw [← norm_sharp n b]
  constructor
  · intro H u v l k
    obtain ⟨P,h⟩ := least_ex v
    exact le_ord.mpr (H _ (ord_low u) _ (lt_ord.mp l) P _ h (by rw [least_rows h]; exact k) (entry_fs u n))
  · intro H x l y ly P z h k a
    obtain ⟨u,rfl⟩ := name_ord l
    obtain ⟨v,rfl⟩ := name_ord (ly.trans l)
    rw [entry_iff.mp a]
    exact le_ord.mp (H u v (lt_ord.mpr ly) (by rw [← least_rows h]; exact k))

/-! ## Hardy functions -/

theorem hardy_run (u : CNam) : ∀ n, Hardy u.ord n (hardy u n) := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro n
    cases k : u.kindC with
    | zero => obtain rfl := zero_iff.mp k; rw [ord_zero,hardy_zero]; exact .zero n
    | succ => obtain ⟨w,rfl⟩ := succ_iff.mp k; rw [ord_add,ord_one,hardy_succ]; exact .succ (ih w (lt_succ.mpr le_rfl) _)
    | limit => rw [hardy_limit k]; exact .limit ((u.kindC_spec _).mp k) (entry_fs u n) (ih _ (fs_lt (CNam.limit_iff.mp k).1 n) n)
theorem hardy_eq (h : Hardy x n m) : ∀ u : CNam, u.ord = x → m = hardy u n := by
  induction h with
  | zero n => intro u e; obtain rfl : u = 0 := ord_inj (e.trans ord_zero.symm); rw [hardy_zero]
  | @succ x n m _ ih =>
    intro u e
    obtain ⟨v,rfl⟩ := name_ord ((lt_add_one x).trans (e ▸ ord_low u))
    obtain rfl : u = v+1 := ord_inj (by rw [e,ord_add,ord_one])
    rw [hardy_succ]; exact ih v rfl
  | @limit x y n m l a _ ih =>
    intro u e
    subst e
    rw [hardy_limit (kind_limit l)]; exact ih _ (entry_iff.mp a).symm
theorem hardy_iff : Hardy u.ord n m ↔ m = hardy u n := ⟨fun h => hardy_eq h u rfl,fun h => h ▸ hardy_run u n⟩

/-- One step of the run: a name and a number. -/
def hstep (f : CutAddr → CutAddr × ℕ) (q : CutAddr × ℕ) : ℕ ⊕ (CutAddr × ℕ) :=
  if (f q.1).2 = 1 then .inl q.2 else if (f q.1).2 = 3 then .inr (nextOf (f q.1,q.2),q.2+1) else .inr (nextOf (f q.1,q.2),q.2)
theorem hstep_computable {f : CutAddr → CutAddr × ℕ} (cf : Computable f) : Computable (hstep f) := by
  have t : Computable fun r : (CutAddr × ℕ) × ((CutAddr × ℕ) × CutAddr) => (if r.2.1.2 = 1 then .inl r.1.2 else if r.2.1.2 = 3 then .inr (r.2.2,r.1.2+1) else .inr (r.2.2,r.1.2) : ℕ ⊕ (CutAddr × ℕ)) := by comp
  exact t.comp (Computable.id.pair ((cf.comp .fst).pair (nextOf_computable.comp ((cf.comp .fst).pair .snd))))

theorem hardyKnown : HardyKnown := by
  refine ⟨fun x l n => ?_,fun x l n n' m m' h a b => ?_,?_⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    exact ⟨_,hardy_run u n,fun m h => hardy_iff.mp h⟩
  · obtain ⟨u,rfl⟩ := name_ord l
    rw [hardy_iff.mp a,hardy_iff.mp b]; exact hardy_strict u h
  · obtain ⟨f,cf,h⟩ := settle_program
    let F : CutAddr × ℕ →. ℕ := PFun.fix (fun q => Part.some (hstep f q))
    have run : ∀ x n m, Hardy x n m → ∀ i, denotesE epsStep i x → m ∈ F (i,n) := by
      intro x n m hd
      induction hd with
      | zero n =>
        intro i d
        obtain ⟨Q,s⟩ := h i _ d
        refine PFun.mem_fix_iff.mpr (.inl (Part.mem_some_iff.mpr ?_))
        rcases s.next (n:=n) with ⟨r,_⟩|⟨_,y,e,_⟩|⟨_,l,_⟩
        · exact (if_pos r).symm
        · exact absurd e.symm (Order.succ_ne_bot y)
        · exact absurd rfl (limit_ne l)
      | @succ x n m _ ih =>
        intro i d
        obtain ⟨Q,s⟩ := h i _ d
        rcases s.next (n:=n) with ⟨_,e⟩|⟨r,y,e,d'⟩|⟨_,l,_⟩
        · exact absurd e (Order.succ_ne_bot x)
        · obtain rfl : x = y := Order.succ_injective e
          exact PFun.mem_fix_iff.mpr (.inr ⟨(nextOf (f i,n),n+1),Part.mem_some_iff.mpr (by simp [hstep,r]),ih _ d'⟩)
        · exact (succ_ne_limit l).elim
      | @limit x y n m l a _ ih =>
        intro i d
        obtain ⟨Q,s⟩ := h i _ d
        rcases s.next (n:=n) with ⟨_,e⟩|⟨_,z,e,_⟩|⟨r,_,z,b,d'⟩
        · exact absurd e (limit_ne l)
        · rw [e] at l; exact (succ_ne_limit l).elim
        · obtain ⟨u,rfl⟩ := name_ord (name_low (ofAddr i) ((isName_of i).mpr d))
          obtain rfl := (entry_iff.mp a).trans (entry_iff.mp b).symm
          exact PFun.mem_fix_iff.mpr (.inr ⟨(nextOf (f i,n),n),Part.mem_some_iff.mpr (by simp [hstep,r]),ih _ d'⟩)
    refine ⟨fun q => F (toAddr q.1,q.2),?_,fun i n x d => ?_⟩
    · exact (Partrec.fix (hstep_computable cf).partrec).comp ((toAddr_computable.comp .fst).pair .snd)
    · obtain ⟨u,rfl⟩ := name_ord (name_low i d)
      exact ⟨_,run _ _ _ (hardy_run u n) _ ((PlainMain.isName_iff i).mp d),hardy_run u n⟩

theorem hardyRows : HardyRows := fun n b => by
  rw [← hardy_sharp n b]
  constructor
  · intro H u v l k
    obtain ⟨P,h⟩ := least_ex v
    exact H _ (ord_low u) _ (lt_ord.mp l) P _ _ h (by rw [least_rows h]; exact k) (hardy_run v n) (hardy_run u n)
  · intro H x l y ly P m m' h k a b
    obtain ⟨u,rfl⟩ := name_ord l
    obtain ⟨v,rfl⟩ := name_ord (ly.trans l)
    rw [hardy_iff.mp a,hardy_iff.mp b]
    exact H u v (lt_ord.mpr ly) (by rw [← least_rows h]; exact k)
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
