import LogicUnity.CrossRepo.RoadCrossRootWqoWatt
/-!
# CROSS-ROOT: a tape for every attained exponent

`wT t`, `wA a` write a block for a term, an atom. The result has no closing: every infinite amount is written as a sum of open pieces over the seed or over the first epsilon row.
* **`wT_ex`**: a normal term with `attT` is the exponent of its block.
* **`image_iff`**: the exponents of the blocks of the wider class are exactly the normal terms with `attT`.
* **`wide_ranks`**: the ranks of the closing rows are exactly the values of the normal atoms with `attA`.
* `canon_iff`: two blocks have the same rank if and only if their canonical tapes agree.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x y s r z : O} {i j n : ℕ} {U V X P : Pat} {a b p q : At} {c d e t : Tm} {k k' : SK} {A B : Bl}

/-! ## Small terms as notations -/

def powN (e : NONote) : NONote := haveI := e.2; ⟨.oadd e.1 1 .zero,ONote.NF.oadd_zero e.1 1⟩
theorem powN_repr (e : NONote) : (powN e).repr = (ω:O)^e.repr := by
  change (ω:O)^e.1.repr*((1:ℕ+):ℕ) + 0 = _
  rw [add_zero,PNat.one_coe,Nat.cast_one,mul_one]; rfl

def toN : Tm → NONote
  | .z => 0
  | .pw e r => powN (toN e) + toN r
  | .at _ _ => 0

theorem toN_spec : ∀ {t : Tm}, t.Nf → t.val < ε₀ → (toN t).repr = t.val
  | .z,_,_ => by rw [toN,vz]; exact zero_repr
  | .pw e r,h,l => by
    rw [Tm.val] at l
    rw [toN,NONote.repr_add,powN_repr,toN_spec h.1 (((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l),toN_spec h.2.1 (le_add_self.trans_lt l),Tm.val]
  | .at a r,h,l => by
    rw [Tm.val] at l
    exact absurd (a.ge_e0.trans le_self_add) (not_le.mpr l)

/-! ## Printable atoms as expressions -/

mutual
def toEx : At → Expr
  | .sd => .seed
  | .ix _ => .seed
  | .mv j p q c => .move j (toEx p) (toEx q) (toCn c)
def toCn : Tm → Cnf
  | .z => []
  | .at a r => (some (toEx a),0)::toCn r
  | .pw (.at w f) r => (some (toEx w),toN f)::toCn r
  | .pw _ r => toCn r
end

theorem chain_cons {o : Option Expr} {f : NONote} {t : Cnf} (h : cnfChain εF t) (v : cnfVal εF t < (ω:O)^(optExp εF o f+1)) :
    cnfChain εF ((o,f)::t) := by
  rcases t with _|⟨⟨o',f'⟩,t⟩
  · trivial
  · refine ⟨?_,h⟩
    rw [cnfVal_cons] at v
    exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (le_self_add.trans_lt v))

mutual
theorem toEx_spec : ∀ (a : At) {i : ℕ}, a.Nf → prA i a = true →
    (Clean εF (toEx a) ∧ (toEx a).WF εF) ∧ (toEx a).val εF = a.val ∧ Printable i (toEx a)
  | .sd, _, _, _ => by rw [toEx,At.val]; exact ⟨⟨trivial,trivial⟩,by rw [Expr.val],trivial⟩
  | .ix _, _, _, h => by rw [prA] at h; exact absurd h (by simp)
  | .mv j p q c, i, n, h => by
    rw [prA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨np,nq,nc,_,l1,l2⟩ := n
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := toEx_spec p np h.2.1.1
    obtain ⟨⟨b1,b2⟩,b3,b4⟩ := toEx_spec q nq h.2.1.2
    obtain ⟨⟨c1,c2,c3⟩,c4,c5⟩ := toCn_spec c nc h.2.2
    rw [toEx]
    refine ⟨⟨⟨⟨?_,?_⟩,a1,b1,c1,c2,c3⟩,a2,b2,c2,c3⟩,by rw [Expr.val,At.val,a3,b3,c4],h.1,a4,b4,c5⟩
    · change (toEx q).val εF < sectionAfter (stage εF j) ((toEx p).val εF) ((toEx q).val εF) (cnfVal εF (toCn c))
      rw [a3,b3,c4]; exact l1
    · change cnfVal εF (toCn c) < sectionAfter (stage εF j) ((toEx p).val εF) ((toEx q).val εF) (cnfVal εF (toCn c))
      rw [a3,b3,c4]; exact l2
theorem toCn_spec : ∀ (c : Tm) {i : ℕ}, c.Nf → prT i c = true →
    (CleanSum εF (toCn c) ∧ cnfAllWF εF (toCn c) ∧ cnfChain εF (toCn c)) ∧ cnfVal εF (toCn c) = c.val ∧ PrintableSum i (toCn c)
  | .z, _, _, _ => by rw [toCn]; exact ⟨⟨trivial,trivial,trivial⟩,by rw [vz,cnfVal],trivial⟩
  | .at a r, i, n, h => by
    rw [prT,Bool.and_eq_true] at h
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := toEx_spec a n.1 h.1
    obtain ⟨⟨c1,c2,c3⟩,c4,c5⟩ := toCn_spec r n.2.1 h.2
    have o : optExp εF (some (toEx a)) 0 = a.val := by
      change (toEx a).val εF + (0:NONote).repr = _
      rw [zero_repr,add_zero,a3]
    rw [toCn]
    exact ⟨⟨⟨a1,c1⟩,⟨a2,c2⟩,chain_cons c3 (by rw [o,c4]; exact n.2.2)⟩,by rw [cnfVal_cons,o,c4,At.val_eps,Tm.val],a4,c5⟩
  | .pw (.at w f) r, i, n, h => by
    rw [prT,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨a1,a2⟩,a3,a4⟩ := toEx_spec w n.1.1 h.1.1
    obtain ⟨⟨c1,c2,c3⟩,c4,c5⟩ := toCn_spec r n.2.1 h.2
    have o : optExp εF (some (toEx w)) (toN f) = (Tm.at w f).val := by
      change (toEx w).val εF + (toN f).repr = _
      rw [a3,toN_spec n.1.2.1 ((small_iff n.1.2.1).mp h.1.2),Tm.val]
    rw [toCn]
    exact ⟨⟨⟨a1,c1⟩,⟨a2,c2⟩,chain_cons c3 (by rw [o,c4]; exact n.2.2.1)⟩,by rw [cnfVal_cons,o,c4,Tm.val],a4,c5⟩
  | .pw .z _, _, _, h => by simp [prT] at h
  | .pw (.pw _ _) _, _, _, h => by simp [prT] at h
end

/-- An atom with a printable expression is the exponent of the tape of its description. -/
theorem print_leaf (n : a.Nf) (h : prA 0 a = true) : (Bl.leaf (tapeW (pureD (toEx a)))).ex = some (.at a .z) := by
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := toEx_spec a n h
  have g : GoodE (toEx a) := ⟨a2,a1,fine_of_printable _ a4⟩
  have ok := pureD_ok g
  have d := treeW_desc ok (show Att (pureD (toEx a)) from ⟨held_of_printable _ a4,trivial⟩)
  have q := old_ex d
  rw [treeW_rows] at q
  rw [q,At.inj _ _ (ofD_spec ok).1 n ((ofD_spec ok).2.trans ((pureD_rank _).trans a3))]

/-! ## The writer -/

/-- The value of a finite term. -/
def natL : Tm → ℕ
  | .z => 0
  | .pw _ r => natL r + 1
  | .at _ r => natL r + 1

theorem natL_spec : ∀ {t : Tm}, t.Nf → t.val < ω → (natL t : O) = t.val
  | .z,_,_ => by rw [natL,vz,Nat.cast_zero]
  | .pw e r,h,l => by
    rw [Tm.val] at l
    have e0 : e.val = 0 := by
      by_contra ne
      refine absurd (le_self_add.trans_lt l) (not_lt.mpr ?_)
      conv_lhs => rw [← opow_one ω]
      exact opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr ne)
    have q := natL_spec h.2.1 (le_add_self.trans_lt l)
    rw [natL,Tm.val,e0,opow_zero,← q,Nat.add_comm,Nat.cast_add,Nat.cast_one]
  | .at a r,h,l => by
    rw [Tm.val] at l
    exact absurd ((om_e0.le.trans a.ge_e0).trans le_self_add) (not_le.mpr l)

def e0B : Bl := .leaf (tapeW (.low 0))
/-- One piece of the amount `ω^e`. -/
def pcW (s : St) (e : Tm) (X : Bl) : Ww := if e = .z then .st s else .ov (.st s) X

mutual
/-- **The canonical block of an exponent.** -/
def wT : Tm → Bl
  | .z => .leaf (powB .z)
  | .pw e r => .mul (.pow (.leaf atomRows) (wT e)) (wT r)
  | .at a r => .mul (wA a) (wT r)
/-- The canonical block of an epsilon number. -/
def wA : At → Bl
  | .sd => seedB
  | .ix c => if cmpT c omT = .lt then .leaf (tapeW (.low (NONote.ofNat (natL c)))) else .row e0B (wW .eps c)
  | .mv i p q c => if c = .z then .leaf (tapeW (pureD (toEx (.mv i p q c)))) else .row seedB (wW (.ins i (wA p) (wA q)) c)
/-- The word of an amount in the step `s`. -/
def wW (s : St) : Tm → Ww
  | .z => .st s
  | .pw e r => if r = .z then pcW s e (wT e) else .cat (pcW s e (wT e)) (wW s r)
  | .at a r => if r = .z then .ov (.st s) (wA a) else .cat (.ov (.st s) (wA a)) (wW s r)
end

/-! ## It is correct -/

theorem maxS_self (k : SK) : maxS k k = k := by
  unfold maxS
  rcases k with _|⟨i,p,q⟩
  · rfl
  · dsimp only; split_ifs <;> rfl

/-- What a word of pieces of one step does. -/
structure Pc (k : SK) (w : Ww) (c : Tm) : Prop where
  top : w.top = some k
  wf : w.wf = true
  fin : w.fin k = true
  inc : ∀ a : At, w.inc a k = some c

theorem pc_st {s : St} (h : s.key = some k) : Pc k (.st s) oneT :=
  ⟨by rw [Ww.top,h],by rw [Ww.wf,h]; rfl,by rw [Ww.fin,h]; exact decide_eq_true rfl,fun a => by rw [Ww.inc,h,Option.bind_some,absS_same]⟩

theorem pow_eq (h : (Tm.pw e .z).Nf) : mulPow oneT e = .pw e .z := by
  obtain ⟨u,v⟩ := mulPow_spec one_spec.1 h.1 (by rw [one_spec.2]; exact zero_lt_one)
  exact Tm.inj _ _ u h (by rw [v,one_spec.2,one_mul,Tm.val,vz,add_zero])
theorem pow_atom (h : a.Nf) : mulPow oneT (.at a .z) = .at a .z := by
  obtain ⟨u,v⟩ := mulPow_spec one_spec.1 (nf_atom h) (by rw [one_spec.2]; exact zero_lt_one)
  exact Tm.inj _ _ u (nf_atom h) (by rw [v,one_spec.2,one_mul,vat,At.val_eps])

theorem pc_ov {s : St} (h : s.key = some k) {X : Bl} (hX : X.ex = some e) (l : letB (some e) = true) : Pc k (.ov (.st s) X) (mulPow oneT e) := by
  have p := pc_st h
  refine ⟨by rw [Ww.top,p.top],by rw [Ww.wf,p.wf,hX,l]; rfl,by rw [Ww.fin,p.top]; exact decide_eq_true rfl,fun a => ?_⟩
  rw [Ww.inc,p.top,Option.bind_some,p.inc,nzT_pos (by rw [one_spec.2]; exact zero_lt_one),Option.bind_some,hX,Option.bind_some,absS_same]

theorem Pc.cat {u v : Ww} (h : Pc k u c) (g : Pc k v d) : Pc k (.cat u v) (add c d) :=
  ⟨by rw [Ww.top,h.top,Option.bind_some,g.top,Option.map_some,maxS_self],by rw [Ww.wf,h.wf,g.wf]; rfl,by rw [Ww.fin,g.fin],
    fun a => by rw [Ww.inc,h.inc,Option.bind_some,g.inc,Option.map_some]⟩

theorem let_of (ne : e ≠ .z) (h : dgE e = true) : letB (some e) = true := by
  rw [letB,(Bool.and_eq_true_iff.mp h).2,Bool.and_true]; exact decide_eq_true ne

theorem pc_pc {s : St} (h : s.key = some k) {X : Bl} (hX : X.ex = some e) (n : (Tm.pw e .z).Nf) (l : dgE e = true) : Pc k (pcW s e X) (.pw e .z) := by
  unfold pcW
  split_ifs with ez
  · subst ez; exact pc_st h
  · rw [← pow_eq n]; exact pc_ov h hX (let_of ez l)

theorem add_pw (h : (Tm.pw e d).Nf) : add (.pw e .z) d = .pw e d := by
  have n : (Tm.pw e .z).Nf := ⟨h.1,nz_z,by rw [vz]; exact opow_pos _ omega0_pos,h.2.2.2⟩
  obtain ⟨u,v⟩ := add_spec n h.2.1
  exact Tm.inj _ _ u h (by rw [v]; simp only [Tm.val,add_zero])
theorem add_at (h : (Tm.at a d).Nf) : add (.at a .z) d = .at a d := by
  obtain ⟨u,v⟩ := add_spec (nf_atom h.1) h.2.1
  exact Tm.inj _ _ u h (by rw [v]; simp only [Tm.val,add_zero])
theorem pw_nf (h : (Tm.pw e d).Nf) : (Tm.pw e .z).Nf := ⟨h.1,nz_z,by rw [vz]; exact opow_pos _ omega0_pos,h.2.2.2⟩

/-- A closed row with a word of pieces. -/
theorem pc_row {w : Ww} (hB : B.ex = some (.at a .z)) (h : Pc k w c) (nc : c.Nf) (om : ω ≤ c.val) :
    (Bl.row B w).ex = some (.at (outA k a c) .z) := by
  rw [Bl.ex,hB,atm,Option.bind_some,h.top,Option.bind_some,h.wf,h.fin,if_pos (show (true && true) = true from rfl),h.inc,Option.bind_some,finT,
    if_pos (by rw [bne_iff_ne,ne_eq,cmpT_lt nc om_spec.1,om_spec.2,not_lt]; exact om)]

theorem unit_ex : (Bl.leaf (powB .z)).ex = some .z :=
  (leaf_ex nz_z).mpr ⟨powB_blk (t:=.z) trivial,by rw [vz,opow_zero]; exact unit_asm.block⟩
theorem atom_ex : (Bl.leaf atomRows).ex = some oneT :=
  (leaf_ex one_spec.1).mpr ⟨.asm atom_asm,by rw [one_spec.2,opow_one]; exact atom_block⟩

theorem low_leaf {f : NONote} (h : f.repr < ω) : (Bl.leaf (tapeW (.low f))).ex = some (.at (ofD (.low f)) .z) := by
  have l : (ω:O) ≤ ω^ω := right_le_opow _ one_lt_omega0
  have d := treeW_desc (D:=.low f) trivial (.inl (h.trans_le l))
  rw [← treeW_rows]; exact old_ex d

theorem nat_repr (n : ℕ) : (NONote.ofNat n).repr = n := ONote.repr_ofNat n

theorem fin_leaf (n : (At.ix c).Nf) (h : c.val < ω) : (Bl.leaf (tapeW (.low (NONote.ofNat (natL c))))).ex = some (.at (.ix c) .z) := by
  have v := natL_spec n.1 h
  have r : (NONote.ofNat (natL c)).repr = c.val := by rw [nat_repr,v]
  rw [low_leaf (by rw [r]; exact h),At.inj _ _ (ofD_spec (D:=.low _) trivial).1 n ((ofD_spec (D:=.low _) trivial).2.trans (by
    rw [At.ix_fix]; change ε_ _ = _; rw [r]))]

theorem e0_ex : e0B.ex = some (.at (.ix .z) .z) := by
  have n : (At.ix .z).Nf := ⟨nz_z,by rw [vz]; exact (epsilon_pos _).ne'⟩
  rw [e0B,low_leaf (by rw [zero_repr]; exact omega0_pos),At.inj _ _ (ofD_spec (D:=.low 0) trivial).1 n ((ofD_spec (D:=.low 0) trivial).2.trans (by
    rw [At.ix_fix]; change ε_ _ = _; rw [zero_repr,vz]))]

theorem out_eps (n : (At.ix c).Nf) (om : ω ≤ c.val) : outA none (.ix .z) c = .ix c := by
  have n0 : (At.ix .z).Nf := ⟨nz_z,by rw [vz]; exact (epsilon_pos _).ne'⟩
  obtain ⟨u,v⟩ := outA_spec (k:=none) trivial n0 n.1 om
  refine At.inj _ _ u n ?_
  rw [v]
  change ε_ (offset εF (At.ix .z).val + c.val) = _
  rw [(idE_spec n0).2,add_assoc,Ordinal.one_add_of_omega0_le om,show idE (.ix .z) = .z from rfl,vz,zero_add,At.ix_fix]

theorem out_mv (n : (At.mv i p q c).Nf) (lq : coreBound ≤ q.val) (om : ω ≤ c.val) : outA (some (i,p,q)) .sd c = .mv i p q c := by
  have kn : KNf p q := ⟨n.1,n.2.1,n.2.2.2.1,lq⟩
  obtain ⟨u',v'⟩ := add_spec nz_z n.2.2.1
  rw [vz,zero_add] at v'
  obtain ⟨u,v⟩ := mkM_spec (i:=i) kn u' (by rw [v']; exact omega0_pos.trans_le om)
  rw [outA,idA]
  exact At.inj _ _ u n (by rw [v,v',At.val])

mutual
/-- **The writer is correct.** -/
theorem wT_ex : ∀ (t : Tm), t.Nf → attT t = true → (wT t).ex = some t
  | .z,_,_ => by rw [wT]; exact unit_ex
  | .pw e r,n,h => by
    rw [attT,Bool.and_eq_true] at h
    rw [wT,Bl.ex,Bl.ex,atom_ex,nzT_pos (by rw [one_spec.2]; exact zero_lt_one),wT_ex e n.1 h.1,wT_ex r n.2.1 h.2,Option.bind_some,Option.map_some,
      Option.bind_some,Option.map_some,pow_eq (pw_nf n),add_pw n]
  | .at a r,n,h => by
    rw [attT,Bool.and_eq_true] at h
    rw [wT,Bl.ex,wA_ex a n.1 h.1,wT_ex r n.2.1 h.2,Option.bind_some,Option.map_some,add_at n]
theorem wA_ex : ∀ (a : At), a.Nf → attA a = true → (wA a).ex = some (.at a .z)
  | .sd,_,_ => by rw [wA]; exact seed_ex
  | .ix c,n,h => by
    rw [attA] at h
    rw [wA]
    split_ifs with l
    · rw [cmpT_lt n.1 om_spec.1,om_spec.2] at l
      exact fin_leaf n l
    · rw [cmpT_lt n.1 om_spec.1,om_spec.2,not_lt] at l
      have ne : c ≠ .z := fun e => by rw [e,vz] at l; exact absurd l (not_le.mpr omega0_pos)
      rw [pc_row e0_ex (wW_pc (s:=.eps) (k:=none) (by rw [St.key]) c n.1 ne h) n.1 l,out_eps n l]
  | .mv i p q c,n,h => by
    have h0 := h
    rw [attA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hq⟩,lq⟩,hc,h⟩ := h
    rw [wA]
    split_ifs with e
    · rw [if_pos e] at h
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
      refine print_leaf n ?_
      rw [prA] 
      subst e
      rw [u,v,prT]; simp
    · rw [if_neg e,bne_iff_ne,ne_eq,cmpT_lt n.2.2.1 om_spec.1,om_spec.2,not_lt] at h
      have lp : large (.at p .z) = true := (large_iff (nf_atom n.1)).mpr (by rw [vat]; exact n.2.2.2.1)
      have ky : (St.ins i (wA p) (wA q)).key = some (some (i,p,q)) := by
        rw [St.key,wA_ex p n.1 hp,wA_ex q n.2.1 hq,atL,atL,atm,atm,Option.bind_some,Option.bind_some,if_pos lp,if_pos lq]; rfl
      rw [pc_row seed_ex (wW_pc ky c n.2.2.1 e hc) n.2.2.1 h,out_mv n (by
        have := (large_iff (nf_atom n.2.1)).mp lq; rwa [vat] at this) h]
theorem wW_pc {s : St} {k : SK} (hk : s.key = some k) : ∀ (c : Tm), c.Nf → c ≠ .z → digT c = true → Pc k (wW s c) c
  | .z,_,ne,_ => absurd rfl ne
  | .pw e r,n,_,h => by
    rw [digT,Bool.and_eq_true] at h
    have x := pc_pc hk (wT_ex e n.1 (Bool.and_eq_true_iff.mp h.1).1) (pw_nf n) h.1
    rw [wW]
    split_ifs with z
    · subst z; exact x
    · have := x.cat (wW_pc hk r n.2.1 z h.2)
      rwa [add_pw n] at this
  | .at a r,n,_,h => by
    rw [digT,Bool.and_eq_true] at h
    obtain ⟨ha,la⟩ := Bool.and_eq_true_iff.mp h.1
    have x := pc_ov hk (wA_ex a n.1 ha) (by rw [letB,la,Bool.or_true,Bool.and_true]; exact decide_eq_true (by simp))
    rw [pow_atom n.1] at x
    rw [wW]
    split_ifs with z
    · subst z; exact x
    · have := x.cat (wW_pc hk r n.2.1 z h.2)
      rwa [add_at n] at this
end

/-! ## The image -/

/-- **The exponents of the blocks of the wider class** are exactly the normal terms that pass `attT`. -/
theorem image_iff : (∃ B : Bl, B.ex = some t) ↔ t.Nf ∧ attT t = true :=
  ⟨fun ⟨B,h⟩ => ⟨(Bl.reads B h).1,B.att h⟩,fun h => ⟨_,wT_ex t h.1 h.2⟩⟩

/-- **The ranks of the wider class**: exactly `ω^e` for the normal terms `e` with `attT`. -/
theorem wide_blocks : (∃ B : Bl, B.ex.isSome = true ∧ HasRankRaw (stem ++ B.rows) x) ↔ ∃ t : Tm, t.Nf ∧ attT t = true ∧ (ω:O)^t.val = x := by
  constructor
  · rintro ⟨B,h,r⟩
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨u,v⟩ := Bl.reads B h
    exact ⟨t,u,B.att h,hasRankRaw_unique v.rank r⟩
  · rintro ⟨t,n,h,rfl⟩
    have q := wT_ex t n h
    exact ⟨_,by rw [q]; rfl,(Bl.reads _ q).2.rank⟩

/-- **The epsilon ranks of the wider class** are exactly the values of the normal atoms with `attA`. -/
theorem wide_ranks : (∃ B : Bl, B.ex.isSome = true ∧ HasRankRaw (stem ++ B.rows) x ∧ (ω:O)^x = x) ↔ ∃ a : At, a.Nf ∧ attA a = true ∧ a.val = x := by
  constructor
  · rintro ⟨B,h,r,e⟩
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨u,v⟩ := Bl.reads B h
    have q := hasRankRaw_unique v.rank r
    have tv : t.val = x := (isNormal_opow one_lt_omega0).strictMono.injective (q.trans e.symm)
    obtain ⟨a,rfl⟩ := Tm.eps_form u (by rw [q,tv])
    have y := B.att h
    rw [attT,Bool.and_eq_true] at y
    exact ⟨a,u.1,y.1,by rw [← tv,vat]⟩
  · rintro ⟨a,n,h,rfl⟩
    have q := wA_ex a n h
    have r := (Bl.reads _ q).2.rank
    rw [vat,At.val_eps] at r
    exact ⟨_,by rw [q]; rfl,r,a.val_eps⟩

/-- **Canonical tapes**: two blocks have the same rank if and only if the canonical tapes of their exponents agree. -/
theorem canon_iff (h : A.ex = some c) (k : B.ex = some d) :
    (∃ x, HasRankRaw (stem ++ A.rows) x ∧ HasRankRaw (stem ++ B.rows) x) ↔ (wT c).rows = (wT d).rows := by
  obtain ⟨u,v⟩ := Bl.reads A h
  obtain ⟨u',v'⟩ := Bl.reads B k
  constructor
  · rintro ⟨x,r,r'⟩
    rw [Tm.inj _ _ u u' ((isNormal_opow one_lt_omega0).strictMono.injective ((hasRankRaw_unique v.rank r).trans (hasRankRaw_unique v'.rank r').symm))]
  · intro e
    have := ex_unique (wT_ex c u (A.att h)) (wT_ex d u' (B.att k)) e
    subst this
    exact ⟨_,v.rank,v'.rank⟩

/-- The canonical tape of a block has the same rank. -/
theorem canon_rank (h : A.ex = some c) : (wT c).ex = some c ∧ Block (wT c).rows ((ω:O)^c.val) :=
  ⟨wT_ex c (Bl.reads A h).1 (A.att h),(Bl.reads _ (wT_ex c (Bl.reads A h).1 (A.att h))).2⟩

/-- The exponents are compared by a program. -/
theorem rank_lt (h : A.ex = some c) (k : B.ex = some d) (r : HasRankRaw (stem ++ A.rows) x) (s : HasRankRaw (stem ++ B.rows) y) :
    x < y ↔ cmpT c d = .lt := by
  obtain ⟨u,v⟩ := Bl.reads A h
  obtain ⟨u',v'⟩ := Bl.reads B k
  rw [hasRankRaw_unique r v.rank,hasRankRaw_unique s v'.rank,cmpT_lt u u',opow_lt_opow_iff_right one_lt_omega0]

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
