import LogicUnity.CrossRepo.RoadCrossRootWqoEdesc
import LogicUnity.CrossRepo.RoadCrossRootToolWide

/-!
# CROSS-ROOT: the sequence of a term, as a term

* `CallAt P n x`: after copy steps `P` is a limit tape whose call `n` has the rank `x`. `CallAt.seq`: then the entry `n` of the sequence of `P` has the rank `x`; `CallAt.sum`: calls of a sum.
* `seqD D n` (descriptions) and `seqZ t n` (terms of `OrdZ`) return a term `Ty`; its normal term is `Ty.nt`, which always exists here (`seqD_nt`, `seqZ_nt` in the module `WqoEwide`).
* **`seqD_call`, `seqZ_call`**: call `n` of the canonical tape has the value of that term as its rank.
* **`seqD_none`, `seqZ_none`**: there is no answer exactly for 0, successors, and terms whose path of last letters ends at the seed `C`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
open Wide.Ask (Ty WT)
variable {U V W X P Q D : Pat} {a b c d x y z : O} {n m k i : ℕ} {w v u : Expr} {s s' : Cnf} {t e r : Te Ix}

/-! ## Calls of a tape -/

/-- After copy steps `P` is a limit tape, and its call `n` has the rank `x`. -/
inductive CallAt : Pat → ℕ → O → Prop
  | here {P Q : Pat} {n : ℕ} {x : O} : Raw.case P = .limit → rawStep P n = some Q → HasRankRaw Q x → CallAt P n x
  | copy {P Q : Pat} {n : ℕ} {x : O} : Raw.case P = .M → Raw.M P = some Q → CallAt Q n x → CallAt P n x

theorem CallAt.cast (h : CallAt P n x) (e : x = y) : CallAt P n y := e ▸ h

theorem CallAt.spec (h : CallAt P n x) : ∃ k Q, Raw.case (tie k P) = .limit ∧ rawStep (tie k P) n = some Q ∧ HasRankRaw Q x := by
  induction h with
  | here c e r => exact ⟨0,_,c,e,r⟩
  | copy c e _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,?_⟩
    rw [tie]
    simp only [tie1,c,e,Option.getD_some]
    exact h

/-- **The entry of the sequence.** -/
theorem CallAt.seq (h : CallAt P n x) (r : Ranked P) : HasRankRaw (seqT P r n) x := by
  obtain ⟨k,Q,c,e,q⟩ := h.spec
  have s : stopT P r = tie k P := by
    obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (stop_ex r) (m:=k) (by rw [c]; exact ⟨by decide,by decide⟩))
    rw [q,tie_add,tie_still (Nat.find_spec (stop_ex r))]; rfl
  rw [seqT,s,callR_lim c e]
  exact q

theorem MP.callAt (h : MP V W) (l : CallAt (stem++W) n x) : CallAt (stem++V) n x := by
  induction h with
  | refl => exact l
  | step c e _ ih => exact .copy c e (ih l)

theorem Call.callAt (h : Call V n x) : CallAt (stem++V) n x := by
  obtain ⟨g,⟨D,p,m,lo,fit,calls⟩,rfl⟩ := h
  obtain ⟨X,e,bX⟩ := calls n
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=(stem++D).length+1) (by omega) (by simp)).1
  change Raw.case (stem++(D++[nodeRow p ((stem++D).length+1)])) = .limit at c
  exact m.callAt (.here c (by simp only [rawStep,c]; exact e) bX.rank)

/-- **The calls of `x·ω`.** -/
theorem First.callAt (h : First V d) (n : ℕ) : CallAt (stem++V) n (d*((2^(n+1) : ℕ) : O)) := by
  obtain ⟨D,m,b⟩ := h
  refine m.callAt ?_
  have p := b.powered
  have pos : 0 < (Above.leaf++D).length := by simp [Above.leaf]
  have bd : ∀ r∈Above.leaf++D,∀ x∈r.1,x≤3+(Above.leaf++D).length := valid_suffix_bounds p.ok rfl (show base.length+1=3 by decide)
  have c := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=3) (i:=(stem++D).length+1) le_rfl (by simp)).1
  change Raw.case (stem++(D++[nodeRow 3 ((stem++D).length+1)])) = .limit at c
  have e : E (omegaPointer (Above.leaf++D)) (n+1)=some (base++RawTransientClosure.copies 3 (Above.leaf++D) (2^(n+1))) := by
    simpa only [omegaPointer,RawTransientClosure.layout_copies 3 (Above.leaf++D) pos bd] using
      (E_suffix (U:=base) (B:=Above.leaf++D) (h:=3) rfl le_rfl pos bd _ (n+1))
  have eq : stem++(D++[nodeRow 3 ((stem++D).length+1)]) = omegaPointer (Above.leaf++D) := by
    simp [omegaPointer,stem,base,Above.leaf]
  rw [eq] at c ⊢
  exact .here c (by simp only [rawStep,c]; exact e) (repeated_isolated p.ok p.st p.iso p.rank _).2.2

/-- **The calls of a sum** are those of its last part. -/
theorem CallAt.sum (h : CallAt P n x) (eq : P = base++D) (u : Valid U) (su : Stable U) (ru : HasRankRaw U b) (v : Valid P) (iso : Isolated D) :
    CallAt (inflate U D) n (b+x) := by
  induction h generalizing D with
  | @here P Q n x c e r =>
    subst eq
    have nd : D ≠ [] := by rintro rfl; exact absurd c (by decide)
    obtain ⟨Z,rfl,st,iZ⟩ := lift_call u su v iso e
    exact .here ((same_case_above u v iso nd).trans c) st (add_isolated u su (raw_call_valid v e) iZ ru r)
  | @copy P Q n x c e _ ih =>
    subst eq
    have nd : D ≠ [] := by rintro rfl; exact absurd c (by decide)
    have e' : rawStep (base++D) 0 = some Q := by simp [rawStep,c,e]
    obtain ⟨Z,rfl,st,iZ⟩ := lift_call u su v iso e'
    have kc := (same_case_above u v iso nd).trans c
    exact .copy kc (by simpa [rawStep,kc] using st) (ih rfl (raw_call_valid v e') iZ)

/-! ## Terms for the answers -/

/-- The term of a notation. -/
def noteTy : ONote → Ty
  | .zero => .num 0
  | .oadd e m r => .add (.mul (.pow .om (noteTy e)) (.num m)) (noteTy r)

theorem noteTy_val : ∀ e : ONote, (noteTy e).val = e.repr
  | .zero => by rw [noteTy,Ty.val]; exact Nat.cast_zero
  | .oadd e m r => by rw [noteTy,Ty.val,Ty.val,Ty.val,Ty.val,Ty.val,noteTy_val e,noteTy_val r]; rfl

mutual
/-- The term of an expression. -/
def exprTy : Expr → Ty
  | .seed => .sd
  | .move i u v s => .pt i (exprTy u) (exprTy v) (sumTy s)
/-- The term of a sum. -/
def sumTy : Cnf → Ty
  | [] => .num 0
  | (none,e)::t => .add (.pow .om (noteTy e.1)) (sumTy t)
  | (some w,e)::t => .add (.pow .om (.add (exprTy w) (noteTy e.1))) (sumTy t)
end

mutual
theorem exprTy_val : ∀ w : Expr, (exprTy w).val = w.val εF
  | .seed => by rw [exprTy,Ty.val,Expr.val]
  | .move i u v s => by rw [exprTy,Ty.val,Expr.val,exprTy_val u,exprTy_val v,sumTy_val s]
theorem sumTy_val : ∀ s : Cnf, (sumTy s).val = cnfVal εF s
  | [] => by rw [sumTy,Ty.val,cnfVal]; exact Nat.cast_zero
  | (none,e)::t => by rw [sumTy,Ty.val,Ty.val,Ty.val,noteTy_val,sumTy_val t,cnfVal]; rfl
  | (some w,e)::t => by rw [sumTy,Ty.val,Ty.val,Ty.val,Ty.val,noteTy_val,exprTy_val w,sumTy_val t,cnfVal]; rfl
end

/-- `ω^ω^…^t`. -/
def towTy : ℕ → Ty → Ty
  | 0, t => t
  | k+1, t => .pow .om (towTy k t)
theorem towTy_val (t : Ty) : ∀ k, (towTy k t).val = tw k t.val
  | 0 => rfl
  | k+1 => by rw [towTy,Ty.val,Ty.val,towTy_val t k,tw]

/-! ## Descriptions -/

/-- The answer for the index. -/
def idxTy (n : ℕ) : Act → Option Ty
  | .no => none
  | .head => some (towTy (2^(n+1)+1) (.num 1))
  | .succ s => some (towTy (2^(n+1)+1) (.mul (.eps (sumTy s)) (.num 2)))
  | .new s => some (.eps (sumTy s))

/-- **Call `n` of the canonical tape of a description, as a term.** -/
def seqD (D : Desc) (n : ℕ) : Option Ty := idxTy n (seqS D.sum n)

theorem seqD_block {D : Desc} {t : Ty} (h : seqD D n = some t) : Call (tapeW D) n t.val := by
  rw [idxT_desc]
  unfold seqD at h
  have two : ((2:ℕ):O) = 2 := rfl
  cases q : seqS D.sum n with
  | no => rw [q] at h; cases h
  | new s =>
    rw [q] at h; obtain rfl := Option.some.inj h
    rw [Ty.val,sumTy_val]; exact idx_new q
  | succ s =>
    rw [q] at h; obtain rfl := Option.some.inj h
    rw [towTy_val,Ty.val,Ty.val,Ty.val,sumTy_val,two]; exact idx_succ q
  | head =>
    rw [q] at h; obtain rfl := Option.some.inj h
    have k := seqS_call D.sum n
    rw [q] at k
    rw [show D.sum = [] from k,towTy_val,Ty.val,Nat.cast_one]; exact idx_zero n

/-- **The rank of call `n` is the value of the answer.** -/
theorem seqD_call {D : Desc} {t : Ty} (h : seqD D n = some t) : CallAt (stem++tapeW D) n t.val := (seqD_block h).callAt

/-- The path of the last letters ends at the seed. -/
def Desc.toSeed (D : Desc) : Bool := lastS D.sum == some true

theorem seqD_none {D : Desc} : seqD D n = none ↔ D.toSeed = true := by
  have k := seqS_end D.sum n
  unfold seqD Desc.toSeed
  generalize seqS D.sum n = A at k ⊢
  generalize lastS D.sum = r at k ⊢
  cases A <;> rcases r with _|_|_ <;> first | exact absurd k id | simp [idxTy]

/-! ## Terms of `OrdZ` -/

/-- One factor `ω^ω^…`: a block whose last row points at the stem. -/
theorem First.power (l : First V d) (k : Block V b) : Later (layer 1 atomRows V) (fun n => ω^(d*((2^(n+1) : ℕ) : O))) := by
  obtain ⟨D,m,r⟩ := l
  have pos : 0 < atomRows.length := by decide
  have q := layer_node (pivot:=1) (U:=atomRows) (D:=D) (p:=3) (by simp) le_rfl
  have j4 : jump 1 atomRows.length 3 = 4 := by decide
  rw [j4] at q
  have y : Block (layer 1 atomRows D) (ω^d) := atom_block.opow r pos
  have ypos : 0 < (Product.layer 1 atomRows D).length := by simp only [Product.layer,List.length_append]; omega
  refine ⟨Product.layer 1 atomRows D,4,q ▸ m.layer atom_block k 1,le_rfl,by simp [stem,base,Above.leaf]; omega,fun n => ?_⟩
  refine ⟨copies 4 (Product.layer 1 atomRows D) (2^(n+1)),?_,by show Block _ (ω^(d*((2^(n+1) : ℕ) : O))); rw [opow_mul]; exact y.finite _⟩
  have at4 : stem.length+1 = 4 := rfl
  have bd := valid_suffix_bounds y.root.valid rfl at4
  rw [← List.append_assoc,E_suffix at4 (by decide) ypos bd,layout_copies _ _ ypos bd]

theorem Call.power (h : Call V n x) (k : Block V b) : Call (layer 1 atomRows V) n (ω^x) := by
  obtain ⟨g,l,rfl⟩ := h
  exact (l.layer (φ := fun x => ω^x) atom_block k fun X x b => atom_block.opow b (by decide)).call n

/-- The term of a term of `OrdZ`. -/
def teTy : Te Ix → Ty
  | .z => .num 0
  | .pw e r => .add (.pow .om (teTy e)) (teTy r)
  | .ep D r => .add (.eps (sumTy D.d.sum)) (teTy r)

theorem desc_sum {D : Desc} (ok : D.Ok) : ε_ (cnfVal εF D.sum) = D.rank :=
  hasRankRaw_unique (idxT_block D.sum).1.rank (tapeW_reads ok).block.rank

theorem teTy_val : ∀ t : Te Ix, (teTy t).val = vl t
  | .z => by rw [teTy,Ty.val]; exact Nat.cast_zero
  | .pw e r => by rw [teTy,Ty.val,Ty.val,Ty.val,teTy_val e,teTy_val r]; rfl
  | .ep D r => by rw [teTy,Ty.val,Ty.val,teTy_val r,sumTy_val,desc_sum D.ok,vl_ep]

/-- The kinds of the calls of `ω^x`. -/
inductive PR
  | one
  | first (d : Ty)
  | later (x : Ty)
  | no

/-- A factor in front. -/
def PR.mul (p : Ty) : PR → PR → PR
  | .one, a => a
  | .first d, _ => .first (.mul p d)
  | .later x, _ => .later (.mul p x)
  | .no, _ => .no

/-- `ω^x` from `x`. -/
def PR.pow (n : ℕ) : PR → PR
  | .one => .first (.num 1)
  | .first d => .later (.pow .om (.mul d (.num (2^(n+1)))))
  | .later x => .later (.pow .om x)
  | .no => .no

def PR.of : Option Ty → PR
  | some x => .later x
  | none => .no

/-- The calls of the block of rank `ω^t`. -/
def powR (n : ℕ) : Te Ix → PR
  | .z => .one
  | .pw e r => (powR n r).mul (.pow .om (.pow .om (teTy e))) ((powR n e).pow n)
  | .ep D r => (powR n r).mul (.eps (sumTy D.d.sum)) (.of (seqD D.d n))

/-- What the answer says of the block. -/
def PR.Ok (t : Te Ix) (n : ℕ) : PR → Prop
  | .one => t = .z
  | .first d => First (powB t) d.val
  | .later x => Call (powB t) n x.val
  | .no => True

theorem powR_ok (n : ℕ) : ∀ t : Te Ix, (powR n t).Ok t n
  | .z => rfl
  | .pw e r => by
    have hr := powR_ok n r
    have he := powR_ok n e
    have be := powB_block e
    have u := Block.opow atom_block be (by decide)
    rw [powR]
    generalize powR n r = R at hr ⊢
    cases R with
    | no => trivial
    | first d => change First _ _; rw [powB,Ty.val,Ty.val,Ty.val,Ty.val,teTy_val]; exact hr.mul u (powB_block r)
    | later x => change Call _ _ _; rw [powB,Ty.val,Ty.val,Ty.val,Ty.val,teTy_val]; exact hr.mul u (powB_block r)
    | one =>
      obtain rfl : r = .z := hr
      have eq : powB (.pw e .z) = layer 1 atomRows (powB e) := product_empty _
      rw [PR.mul]
      generalize powR n e = R at he ⊢
      cases R with
      | no => trivial
      | one =>
        obtain rfl : e = .z := he
        change First _ _
        rw [eq,show layer 1 atomRows (powB .z) = atomRows by simp [powB,Product.layer,relabel],Ty.val,Nat.cast_one,← opow_zero ω]
        exact atom_first.first
      | first d => change Call _ _ _; rw [eq,Ty.val,Ty.val,Ty.val,Ty.val]; exact (First.power he be).call n
      | later x => change Call _ _ _; rw [eq,Ty.val,Ty.val]; exact Call.power he be
  | .ep D r => by
    have hr := powR_ok n r
    have u := (tapeW_reads D.ok).block
    rw [powR]
    generalize powR n r = R at hr ⊢
    cases R with
    | no => trivial
    | first d => change First _ _; rw [powB,Ty.val,Ty.val,sumTy_val,desc_sum D.ok]; exact First.mul hr u (powB_block r)
    | later x => change Call _ _ _; rw [powB,Ty.val,Ty.val,sumTy_val,desc_sum D.ok]; exact Call.mul hr u (powB_block r)
    | one =>
      obtain rfl : r = .z := hr
      have eq : powB (.ep D .z) = tapeW D.d := product_empty _
      rw [PR.mul]
      cases q : seqD D.d n with
      | none => trivial
      | some x => change Call _ _ _; rw [eq]; exact seqD_block q

/-- The answer for a single power. -/
def PR.ans (n : ℕ) : PR → Option Ty
  | .one => none
  | .first d => some (.mul d (.num (2^(n+1))))
  | .later x => some x
  | .no => none

/-- **Call `n` of the tape `tapeZ t` as a term.** Only the last part of the sum changes. -/
def seqZ : Te Ix → ℕ → Option Ty
  | .z, _ => none
  | .pw e .z, n => (powR n e).ans n
  | .pw e r, n => (seqZ r n).map (.add (.pow .om (teTy e)))
  | .ep D .z, n => seqD D.d n
  | .ep D r, n => (seqZ r n).map (.add (.eps (sumTy D.d.sum)))

theorem ans_call {s : Ty} (h : (powR n e).ans n = some s) : CallAt (stem++powB e) n s.val := by
  have k := powR_ok n e
  generalize powR n e = R at h k
  cases R with
  | one => cases h
  | no => cases h
  | first d => obtain rfl := Option.some.inj h; rw [Ty.val,Ty.val]; exact First.callAt k n
  | later x => obtain rfl := Option.some.inj h; exact Call.callAt k

theorem tape_one (U : Pat) : base ++ stack (Above.leaf++U) (partsZ .z) = stem++U := by
  rw [partsZ,stack_opsNil]; exact (List.append_assoc ..).symm

theorem sum_step {n : ℕ} {r : Te Ix} {U : Pat} {b x : O} (h : CallAt (tapeZ r) n x) (B : Block U b) :
    CallAt (base ++ stack (Above.leaf++U) (partsZ r)) n (b+x) := by
  have ne : r ≠ .z := by rintro rfl; cases h with
    | here c => exact absurd c (by decide)
    | copy c => exact absurd c (by decide)
  have S := (partsZ_solid r).resolve_left ne
  have u := B.powered
  rw [stack_eq]
  exact h.sum rfl u.ok u.st u.rank S.ok S.iso

/-- **The rank of call `n` is the value of the answer**, for every term. -/
theorem seqZ_call : ∀ {t : Te Ix} {n : ℕ} {s : Ty}, seqZ t n = some s → CallAt (tapeZ t) n s.val
  | .z, _, _, h => by cases h
  | .pw e .z, n, s, h => by
    rw [seqZ] at h
    rw [tapeZ,partsZ,tape_one]; exact ans_call h
  | .ep D .z, n, s, h => by
    rw [seqZ] at h
    rw [tapeZ,partsZ,tape_one]; exact seqD_call h
  | .pw e (.pw f r), n, s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Ty.val,Ty.val,Ty.val,teTy_val]; exact sum_step (seqZ_call hu) (powB_block e)
    · nofun
  | .pw e (.ep D r), n, s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Ty.val,Ty.val,Ty.val,teTy_val]; exact sum_step (seqZ_call hu) (powB_block e)
    · nofun
  | .ep E (.pw f r), n, s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Ty.val,Ty.val,sumTy_val,desc_sum E.ok]; exact sum_step (seqZ_call hu) (tapeW_reads E.ok).block
    · nofun
  | .ep E (.ep D r), n, s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Ty.val,Ty.val,sumTy_val,desc_sum E.ok]; exact sum_step (seqZ_call hu) (tapeW_reads E.ok).block
    · nofun

/-- The last part of a term. -/
def lastP : Te Ix → Te Ix
  | .z => .z
  | .pw e .z => .pw e .z
  | .pw _ r => lastP r
  | .ep D .z => .ep D .z
  | .ep _ r => lastP r

/-- The path of last letters in an exponent. -/
def powSeed : Te Ix → Bool
  | .z => false
  | .pw e .z => powSeed e
  | .pw _ r => powSeed r
  | .ep D .z => D.d.toSeed
  | .ep _ r => powSeed r

/-- **Where there is no answer**: 0, successors, and terms whose path of last letters ends at the seed. -/
def Stops (t : Te Ix) : Prop := match lastP t with
  | .z => True
  | .pw e _ => e = .z ∨ powSeed e = true
  | .ep D _ => D.d.toSeed = true

theorem powR_one : ∀ {t : Te Ix}, powR n t = .one ↔ t = .z
  | .z => iff_of_true rfl rfl
  | .pw e r => by
    refine iff_of_false (fun h => ?_) nofun
    rw [powR] at h
    cases hr : powR n r <;> rw [hr] at h <;> try cases h
    cases he : powR n e <;> rw [he] at h <;> cases h
  | .ep D r => by
    refine iff_of_false (fun h => ?_) nofun
    rw [powR] at h
    cases hr : powR n r <;> rw [hr] at h <;> try cases h
    cases he : seqD D.d n <;> rw [he] at h <;> cases h

theorem mul_no {p : Ty} {A B : PR} (h : A ≠ .one) : A.mul p B = .no ↔ A = .no := by
  cases A <;> simp_all [PR.mul]
theorem pow_no {A : PR} : A.pow n = .no ↔ A = .no := by cases A <;> simp [PR.pow]
theorem of_no {A : Option Ty} : PR.of A = .no ↔ A = none := by cases A <;> simp [PR.of]

theorem powR_no : ∀ t : Te Ix, powR n t = .no ↔ powSeed t = true
  | .z => iff_of_false nofun nofun
  | .pw e .z => by rw [powR,powSeed,powR,PR.mul,pow_no]; exact powR_no e
  | .ep D .z => by rw [powR,powSeed,powR,PR.mul,of_no]; exact seqD_none
  | .pw e (.pw f r) => by rw [powR,mul_no (fun h => by cases powR_one.mp h),powSeed]; exact powR_no _; nofun
  | .pw e (.ep f r) => by rw [powR,mul_no (fun h => by cases powR_one.mp h),powSeed]; exact powR_no _; nofun
  | .ep e (.pw f r) => by rw [powR,mul_no (fun h => by cases powR_one.mp h),powSeed]; exact powR_no _; nofun
  | .ep e (.ep f r) => by rw [powR,mul_no (fun h => by cases powR_one.mp h),powSeed]; exact powR_no _; nofun

/-- **`seqZ` is complete**: it answers for every limit term whose path of last letters does not end at the seed. -/
theorem seqZ_none : ∀ t : Te Ix, seqZ t n = none ↔ Stops t
  | .z => iff_of_true rfl trivial
  | .pw e .z => by
    rw [seqZ]
    change _ ↔ e = .z ∨ powSeed e = true
    rw [← powR_no (n:=n),← powR_one (n:=n)]
    cases powR n e <;> simp [PR.ans]
  | .ep D .z => by rw [seqZ]; exact seqD_none
  | .pw e (.pw f r) => by rw [seqZ,Option.map_eq_none_iff,seqZ_none]; · rfl
                          · nofun
  | .pw e (.ep f r) => by rw [seqZ,Option.map_eq_none_iff,seqZ_none]; · rfl
                          · nofun
  | .ep e (.pw f r) => by rw [seqZ,Option.map_eq_none_iff,seqZ_none]; · rfl
                          · nofun
  | .ep e (.ep f r) => by rw [seqZ,Option.map_eq_none_iff,seqZ_none]; · rfl
                          · nofun

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seqZ_call
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seqZ_none
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CallAt.seq
