import LogicUnity.CrossRepo.RoadCrossRootWqoWbl
import LogicUnity.CrossRepo.RoadCrossRootOpsClass
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
/-!
# CROSS-ROOT: letters from `BlkM` give ranks outside the recursive class and `OrdP`

* `leaf_ex`: a leaf has exactly the exponent of its block. `old_ex`: every described tree is a leaf of the wider class, with its description as exponent.
* `new_index`: `ε_(ω^x)` is not the rank of a description if `x` is not `w + f` with an expression `w` and `f < ε₀`.
* `times_ex`: the closed ε-step over `B` with a letter of exponent `e` has the exponent `ε` at the index of `B` plus `ω^(e+1)`.
* **`not_closed`**: the row over the seed with the letter `C·C`, closed, has the rank `ε_(ω^(C·2+1))`. No tape of the recursive class
  (`TreeIn`) has this rank, and no tape of the class `OrdP` with products and powers of blocks has it.
* **`letter_new`**: already a described tree as a letter gives a new rank, for every attained description `idx c` whose rank `ρ` is not a fixed point
  of the epsilon function: over the seed the rank is `ε_(ω^(ρ+1))`.
* **`many_new`**: the same for the letters `C^(n+2)`: the ranks `ε_(ω^(C·(n+2)+1))` are all new and strictly increasing.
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
variable {x y s r z : O} {i j n : ℕ} {U V X P : Pat} {a b p q : At} {c d e : Tm} {k k' : SK} {A B X' : Bl}

/-! ## Leaves -/

theorem leaf_ex (h : e.Nf) : (Bl.leaf U).ex = some e ↔ BlkM U ∧ Block U ((ω:O)^e.val) := by
  constructor
  · intro q
    refine ⟨?_,(Bl.reads _ q).2⟩
    rw [Bl.ex] at q
    obtain ⟨A,q,_⟩ := Option.map_eq_some_iff.mp q
    exact expQ_iff.mp (by rw [q]; rfl)
  · rintro ⟨m,b⟩
    obtain ⟨A,q⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr m)
    have ex : (Bl.leaf U).ex = some (ofT A) := by rw [Bl.ex,q]; rfl
    obtain ⟨u,v⟩ := Bl.reads _ ex
    rw [ex,Tm.inj _ _ u h ((isNormal_opow one_lt_omega0).strictMono.injective (hasRankRaw_unique v.rank b.rank))]

/-- The exponent of a block is determined by its rows. -/
theorem ex_unique (h : A.ex = some c) (k : B.ex = some d) (r : A.rows = B.rows) : c = d := by
  obtain ⟨u,v⟩ := Bl.reads _ h
  obtain ⟨u',v'⟩ := Bl.reads _ k
  rw [r] at v
  exact Tm.inj _ _ u u' ((isNormal_opow one_lt_omega0).strictMono.injective (hasRankRaw_unique v.rank v'.rank))

/-- **Every described tree is a leaf**, and its exponent is the atom of its description. -/
theorem old_ex {t : Tr} {D : Desc} (h : t.desc = some D) : (Bl.leaf t.rows).ex = some (.at (ofD D) .z) := by
  have r := t.reads h
  obtain ⟨u,v⟩ := ofD_spec r.ok
  refine (leaf_ex (nf_atom u)).mpr ⟨.tree ⟨t,rfl,by rw [h]; rfl⟩,?_⟩
  rw [vat,At.val_eps,v]
  exact r.block

/-- **Every rank of the recursive class is the rank of a tape of the wider class.** -/
theorem old_ranks (h : ∃ P, TreeIn P ∧ HasRankRaw P x) : ∃ (B : Bl) (a : At), B.ex = some (.at a .z) ∧ a.val = x := by
  obtain ⟨_,⟨U,rfl,t,rfl,h⟩,r⟩ := h
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_,_,old_ex h,(ofD_spec (t.reads h).ok).2.trans (hasRankRaw_unique (t.reads h).block.rank r)⟩

def seedB : Bl := .leaf factorRows
theorem seed_ex : seedB.ex = some (.at .sd .z) := by
  refine (leaf_ex (nf_atom sd_nf)).mpr ⟨.tree ⟨.leaf factorRows 0,rfl,by decide +kernel⟩,?_⟩
  rw [vat,At.val_eps,At.val]
  exact factor_block

/-! ## Indices of descriptions -/

theorem new_index (h : ∀ (w : Expr) (f : NONote), x ≠ w.val εF + f.repr) (l : coreBound ≤ x) {D : Desc} (ok : D.Ok) :
    D.rank ≠ ε_ ((ω:O)^x) := by
  intro q
  cases D with
  | low f =>
    have q : f.repr = (ω:O)^x := epsilon_jump.normal.strictMono.injective q
    exact absurd (nonote_repr_lt_coreBound f) (not_lt.mpr (q ▸ l.trans (right_le_opow _ one_lt_omega0)))
  | idx c =>
    have q : cnfVal εF c = (ω:O)^x := epsilon_jump.normal.strictMono.injective q
    obtain ⟨gc,_,w,f,t,rfl⟩ := ok
    have lt := cnfVal_lt_opow_succ εF (α:=optExp εF (some w) f) gc.sorted le_rfl
    have ge := cnfVal_cons εF (some w) f t
    refine h w f (le_antisymm ?_ ?_)
    · rw [q] at lt
      exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp lt)
    · have le : (ω:O)^(optExp εF (some w) f) ≤ (ω:O)^x := by rw [← q,ge]; exact le_self_add
      exact (opow_le_opow_iff_right one_lt_omega0).mp le

/-- Below the next epsilon number after an epsilon number `a`, only `a + f` is a digit. -/
theorem no_digit (h : a.val + ε₀ ≤ x) (l : x < ε_ (a.val+1)) (w : Expr) (f : NONote) : x ≠ w.val εF + f.repr := by
  rintro rfl
  have f0 : f.repr < ε₀ := LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon f.1
  rcases le_or_gt (w.val εF) a.val with g|g
  · exact absurd h (not_le.mpr ((add_le_add_left g _).trans_lt ((add_lt_add_iff_left _).mpr f0)))
  · have e := expr_fixed w
    have : ε_ (a.val+1) ≤ ε_ (w.val εF) := epsilon_jump.normal.strictMono.monotone (Order.add_one_le_iff.mpr g)
    rw [e] at this
    exact absurd (this.trans le_self_add) (not_le.mpr l)

/-! ## A closed ε-step with a letter -/

/-- The ε-step over `B` with the letter `X`, closed. -/
def timesB (B X : Bl) : Bl := .row B (.cp (.ov (.st .eps) X))

theorem absS_same (a : At) (k : SK) (c : Tm) : absS a k k c = some c := by rw [absS,if_pos rfl]
theorem nzT_pos (h : 0 < c.val) : nzT (some c) = some c := by
  have : c ≠ .z := fun e => by rw [e,vz] at h; exact absurd h (lt_irrefl _)
  rw [nzT,Option.bind_some,if_neg this]

theorem times_ex (hB : B.ex = some (.at a .z)) (hX : X'.ex = some e) (l : letB X'.ex = true) :
    ∃ b : At, (timesB B X').ex = some (.at b .z) ∧ b.Nf ∧ b.val = ε_ ((idE a).val + (ω:O)^(e.val+1)) := by
  have na := (Bl.reads _ hB).1.1
  have ne := (Bl.reads _ hX).1
  obtain ⟨n1,v1⟩ := mulPow_spec one_spec.1 ne (by rw [one_spec.2]; exact zero_lt_one)
  rw [one_spec.2,one_mul] at v1
  have p1 : 0 < (mulPow oneT e).val := by rw [v1]; exact opow_pos _ omega0_pos
  obtain ⟨n2,v2⟩ := mulPow_spec n1 one_spec.1 p1
  rw [v1,one_spec.2,← opow_add] at v2
  have t0 : (Ww.st .eps).top = some none := by rw [Ww.top,St.key]
  have t1 : (Ww.ov (.st .eps) X').top = some none := by rw [Ww.top,t0]
  have t2 : (Ww.cp (.ov (.st .eps) X')).top = some none := by rw [Ww.top,t1]
  have i0 : (Ww.st .eps).inc a none = some oneT := by rw [Ww.inc,St.key,Option.bind_some,absS_same]
  have i1 : (Ww.ov (.st .eps) X').inc a none = some (mulPow oneT e) := by
    rw [Ww.inc,t0,Option.bind_some,i0,nzT_pos (by rw [one_spec.2]; exact zero_lt_one),Option.bind_some,hX,Option.bind_some,absS_same]
  have i2 : (Ww.cp (.ov (.st .eps) X')).inc a none = some (mulPow (mulPow oneT e) oneT) := by
    rw [Ww.inc,t1,Option.bind_some,i1,nzT_pos p1,Option.bind_some,absS_same]
  have w : (Ww.cp (.ov (.st .eps) X')).wf = true := by
    rw [Ww.wf,Ww.wf,Ww.wf,St.key,l]; rfl
  have f : (Ww.cp (.ov (.st .eps) X')).fin none = true := by rw [Ww.fin,t1]; exact decide_eq_true rfl
  have om : ω ≤ (mulPow (mulPow oneT e) oneT).val := by
    rw [v2]
    conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos le_add_self
  obtain ⟨u,v⟩ := outA_spec (k:=none) trivial na n2 om
  refine ⟨_,?_,u,?_⟩
  · rw [timesB,Bl.ex,hB,atm,Option.bind_some,t2,Option.bind_some,w,f,if_pos (show (true && true) = true from rfl),i2,Option.bind_some,finT,
      if_pos (by rw [bne_iff_ne,ne_eq,cmpT_lt n2 om_spec.1,om_spec.2,not_lt]; exact om)]
  · rw [v]
    change ε_ (offset εF a.val + _) = _
    rw [(idE_spec na).2,add_assoc,Ordinal.one_add_of_omega0_le om,v2]

/-! ## New ranks -/

/-- `C^(n+1)`. -/
def cpB : ℕ → Bl
  | 0 => seedB
  | n+1 => .mul (cpB n) seedB

theorem cpB_ex : ∀ n : ℕ, ∃ e, (cpB n).ex = some e ∧ e.Nf ∧ e.val = coreBound*((n+1 : ℕ) : O)
  | 0 => ⟨_,seed_ex,nf_atom sd_nf,by rw [vat,At.val]; simp⟩
  | n+1 => by
    obtain ⟨e,h,u,v⟩ := cpB_ex n
    obtain ⟨u',v'⟩ := add_spec u (nf_atom sd_nf)
    refine ⟨_,by rw [cpB,Bl.ex,h,seed_ex]; rfl,u',?_⟩
    rw [v',v,vat,At.val,Nat.cast_succ (n+1),mul_add_one]

theorem core_pos : 0 < coreBound := by
  have h := nonote_repr_lt_coreBound (0:NONote)
  exact zero_le.trans_lt h

theorem cpB_let (n : ℕ) : letB (cpB n).ex = true := by
  obtain ⟨e,h,u,v⟩ := cpB_ex n
  have le : coreBound ≤ e.val := by
    rw [v]
    exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos n)
  rw [h,letB,(large_iff u).mpr le,Bool.or_true,Bool.and_true]
  exact decide_eq_true fun q => by rw [q,vz] at le; exact absurd le (not_le.mpr core_pos)

/-- The closed ε-step over the seed with the letter `C^(n+2)`. -/
def newB (n : ℕ) : Bl := timesB seedB (cpB (n+1))
/-- The index of its rank. -/
noncomputable def newI (n : ℕ) : O := coreBound*((n+2 : ℕ) : O)+1

theorem newB_ex (n : ℕ) : ∃ b : At, (newB n).ex = some (.at b .z) ∧ b.Nf ∧ b.val = ε_ ((ω:O)^newI n) := by
  obtain ⟨e,h,u,v⟩ := cpB_ex (n+1)
  obtain ⟨b,q,w,t⟩ := times_ex seed_ex h (cpB_let _)
  refine ⟨b,q,w,?_⟩
  rw [t,v,newI]
  congr 1
  rw [show idE .sd = .at .sd .z from rfl,vat,At.val]
  refine Ordinal.add_of_omega0_opow_le ?_ le_rfl
  conv_lhs => rw [← core_power]
  refine (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr ?_)
  exact Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos (n+1))

theorem newI_digit (n : ℕ) (w : Expr) (f : NONote) : newI n ≠ w.val εF + f.repr := by
  have e0 : (ε₀:O) ≤ coreBound := by
    rw [← core_fixed]; exact epsilon_jump.normal.strictMono.monotone zero_le
  refine no_digit (a:=.sd) ?_ ?_ w f <;> rw [At.val]
  · refine le_trans ?_ (le_self_add (a:=coreBound*((n+2 : ℕ) : O)) (b:=1))
    calc coreBound + ε₀ ≤ coreBound + coreBound := (add_le_add_iff_left _).mpr e0
      _ = coreBound*((2:ℕ):O) := by rw [show ((2:ℕ):O) = 1+1 by norm_num,mul_add_one,mul_one]
      _ ≤ _ := mul_le_mul_right (by exact_mod_cast Nat.le_add_left 2 n) _
  · have lt : coreBound < ε_ (coreBound+1) := by
      conv_lhs => rw [← core_fixed]
      exact epsilon_jump.normal.strictMono (lt_add_one _)
    refine lt_of_lt_of_le ?_ (Compose.Tm.climb lt)
    calc newI n ≤ coreBound*((n+2 : ℕ) : O) + coreBound := (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr core_pos)
      _ = coreBound*((n+3 : ℕ) : O) := by rw [Nat.cast_succ (n+2),mul_add_one]
      _ < coreBound*ω := (mul_lt_mul_iff_right₀ core_pos).mpr (natCast_lt_omega0 _)
      _ = (ω:O)^(coreBound+1) := by rw [opow_add,opow_one,core_power]

theorem newI_ge (n : ℕ) : coreBound ≤ newI n :=
  (Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos (n+1))).trans le_self_add

/-- **Infinitely many new ranks**: the tape of `newB n` has the rank `ε_(ω^(C·(n+2)+1))`, no description has this rank, so no tape of the
recursive class, and no tape of `OrdP`. -/
theorem many_new (n : ℕ) : HasRankRaw (stem ++ (newB n).rows) (ε_ ((ω:O)^newI n)) ∧
    (∀ D : Desc, D.Ok → D.rank ≠ ε_ ((ω:O)^newI n)) ∧
    (¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^newI n))) ∧ ¬ RankP (ε_ ((ω:O)^newI n)) := by
  obtain ⟨b,h,u,v⟩ := newB_ex n
  have r := (Bl.reads _ h).2
  rw [vat,At.val_eps,v] at r
  have no : ∀ D : Desc, D.Ok → D.rank ≠ ε_ ((ω:O)^newI n) := fun D ok => new_index (newI_digit n) (newI_ge n) ok
  refine ⟨r.rank,no,fun q => ?_,fun q => ?_⟩
  · obtain ⟨D,ok,_,e⟩ := class_ranks.mp q
    exact no D ok e
  · obtain ⟨t,nt,_,e⟩ := ordP_ranks.mp q
    obtain ⟨D,rfl⟩ := Te.eps_form nt (by change (ω:O)^vl t = vl t; rw [e]; exact eps_fix _)
    rw [vl_atom] at e
    exact no D.d D.ok e

theorem newI_mono : StrictMono fun n => ε_ ((ω:O)^newI n) := fun n m h => by
  refine epsilon_jump.normal.strictMono ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)
  refine (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ core_pos).mpr ?_)).trans_lt (lt_add_one _)
  exact_mod_cast Nat.add_lt_add_right h 2

/-- **The recursive class is not closed under letters from `BlkM`**: a described base, the ε-step and a letter that is a product of two described
blocks, closed, give a rank that no tape of the class has. -/
theorem not_closed : ∃ U : Pat, BlkM (product factorRows factorRows) ∧ U = (timesB (.leaf factorRows) (.leaf (product factorRows factorRows))).rows ∧
    HasRankRaw (stem ++ U) (ε_ ((ω:O)^(coreBound*((2:ℕ):O)+1))) ∧
    (¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^(coreBound*((2:ℕ):O)+1)))) ∧ ¬ RankP (ε_ ((ω:O)^(coreBound*((2:ℕ):O)+1))) := by
  have t : BlkM factorRows := .tree ⟨.leaf factorRows 0,rfl,by decide +kernel⟩
  have m := many_new 0
  refine ⟨(newB 0).rows,.mul t t,?_,m.1,m.2.2⟩
  rw [newB,timesB,timesB,Bl.rows,Bl.rows,Ww.den,Ww.den,Ww.den,Ww.den,cpB,cpB,Bl.rows,seedB,Bl.rows,Ww.den,Ww.den,Bl.rows,Bl.rows,Bl.rows]

/-- **A described tree as a letter gives a new rank**, if its rank `ρ` is not a fixed point of the epsilon function (exactly the descriptions that the
recursive class does not take as letters; read off the definitions, no theorem). -/
theorem letter_new {c : Cnf} (ok : (Desc.idx c).Ok) (at' : Att (.idx c)) (nf : ε_ (Desc.idx c).rank ≠ (Desc.idx c).rank) :
    ∃ (t : Tr) (B : Bl), t.desc = some (.idx c) ∧ B = timesB seedB (.leaf t.rows) ∧
      HasRankRaw (stem ++ B.rows) (ε_ ((ω:O)^((Desc.idx c).rank+1))) ∧
      (¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^((Desc.idx c).rank+1)))) ∧ ¬ RankP (ε_ ((ω:O)^((Desc.idx c).rank+1))) := by
  set D := Desc.idx c with hD
  have hd := treeW_desc ok at'
  have ge : coreBound ≤ D.rank := by
    obtain ⟨gc,_,w,f,t,e⟩ := ok
    have h : coreBound ≤ cnfVal εF c := by
      rw [e,cnfVal_cons]
      refine le_trans ?_ (le_self_add (a:=(ω:O)^optExp εF (some w) f))
      exact ((w.val_ge_coreBound epsilon_jump).trans (le_self_add (b:=f.repr))).trans (right_le_opow _ one_lt_omega0)
    exact h.trans epsilon_jump.normal.strictMono.le_apply
  obtain ⟨u,v⟩ := ofD_spec ok
  have hX := old_ex hd
  have lb : letB (Bl.leaf (treeW D).rows).ex = true := by
    rw [hX,letB,(large_iff (nf_atom u)).mpr (by rw [vat,v]; exact ge),Bool.or_true,Bool.and_true]; exact decide_eq_true (by simp)
  obtain ⟨b,h,nb,vb⟩ := times_ex seed_ex hX lb
  rw [vat,v,show idE .sd = .at .sd .z from rfl,vat,At.val,Ordinal.add_of_omega0_opow_le (b:=D.rank+1) (by
    conv_lhs => rw [← core_power]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr ge)) le_rfl] at vb
  have r := (Bl.reads _ h).2
  rw [vat,At.val_eps,vb] at r
  have pr := isPrincipal_add_omega0_opow D.rank
  rw [D.rank_eps] at pr
  have dg : ∀ (w : Expr) (f : NONote), D.rank+1 ≠ w.val εF + f.repr := by
    intro w f e
    have f0 := nonote_repr_lt_coreBound f
    rcases lt_trichotomy (w.val εF) D.rank with g|g|g
    · exact absurd ((lt_add_one _).trans_eq e) (not_lt.mpr (pr g (f0.trans_le ge)).le)
    · exact nf (by rw [← g]; exact expr_fixed w)
    · have ew := w.val_eps epsilon_jump
      have pw := isPrincipal_add_omega0_opow (w.val εF)
      rw [ew] at pw
      exact absurd e ((pw g (one_lt_eps ew)).trans_le le_self_add).ne
  have no : ∀ E : Desc, E.Ok → E.rank ≠ ε_ ((ω:O)^(D.rank+1)) := fun E ok => new_index dg (ge.trans le_self_add) ok
  refine ⟨treeW D,_,hd,rfl,r.rank,fun q => ?_,fun q => ?_⟩
  · obtain ⟨E,ok,_,e⟩ := class_ranks.mp q
    exact no E ok e
  · obtain ⟨t,nt,_,e⟩ := ordP_ranks.mp q
    obtain ⟨E,rfl⟩ := Te.eps_form nt (by change (ω:O)^vl t = vl t; rw [e]; exact eps_fix _)
    rw [vl_atom] at e
    exact no E.d E.ok e

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
