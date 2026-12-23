import LogicUnity.CrossRepo.RoadCrossRootOpsTerm

/-!
# CROSS-ROOT: a tape for every normal term, and when it lies in the joint class

* `powB t`: rows over the stem with rank ω^(value of `t`); `tapeZ t`: a tape with the value of `t` as its rank.
  `tapeZ_rank`: for **every** term, also outside `OrdZ`.
* **`tapeZ_in`**: for a normal term with `InZ`, `tapeZ t` lies in `OrdZ`.
* **`ordZ_ranks`**: `x` is the rank of a tape of `OrdZ` exactly if `x` is the value of a normal term with `InZ`.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor_domain Clear)
variable {U V W P Q : Pat} {D E : Desc} {x y a b : O} {n k : ℕ} {t s e r : Te Ix}

/-! ## The writer -/

/-- Rows of rank ω^(value). -/
def powB : Te Ix → Pat
  | .z => []
  | .pw e r => product (layer 1 atomRows (powB e)) (powB r)
  | .ep D r => product (tapeW D.d) (powB r)

/-- The rows after the base. -/
def partsZ : Te Ix → Pat
  | .z => []
  | .pw e r => stack (Above.leaf ++ powB e) (partsZ r)
  | .ep D r => stack (Above.leaf ++ tapeW D.d) (partsZ r)

/-- **The tape of a term.** -/
def tapeZ (t : Te Ix) : Pat := base ++ partsZ t

theorem powB_block : ∀ t : Te Ix, Block (powB t) ((ω:O)^vl t)
  | .z => by
    change Block [] ((ω:O)^(0:O))
    rw [opow_zero]; exact Product.unit
  | .pw e r => by
    have b := (Block.opow atom_block (powB_block e) (by decide)).mul (powB_block r)
    rw [vl,Te.val,opow_add]
    exact b
  | .ep D r => by
    have b := (tapeW_reads D.ok).block.mul (powB_block r)
    rw [vl_ep,opow_add,D.d.rank_eps]
    exact b

theorem stack_opsNil (X : Pat) : stack X [] = X := by simp [stack,Lift]

theorem partsZ_solid : ∀ t : Te Ix, t = .z ∨ Solid (partsZ t) (vl t)
  | .z => .inl rfl
  | .pw e r => by
    refine .inr ?_
    have b : Solid (Above.leaf ++ powB e) ((ω:O)^vl e) := (powB_block e).powered
    rw [partsZ,vl,Te.val]
    rcases partsZ_solid r with rfl|h
    · rw [partsZ,stack_opsNil,Te.val,add_zero]; exact b
    · exact b.sum h
  | .ep D r => by
    refine .inr ?_
    have b : Solid (Above.leaf ++ tapeW D.d) D.d.rank := (tapeW_reads D.ok).block.powered
    rw [partsZ,vl_ep]
    rcases partsZ_solid r with rfl|h
    · rw [partsZ,stack_opsNil,vl,Te.val,add_zero]; exact b
    · exact b.sum h

theorem start_valid : Valid base := valid_iff_syntax.mpr (by decide)

/-- **The tape of a term is valid and has the value as its rank**, for every term. -/
theorem tapeZ_rank (t : Te Ix) : Valid (tapeZ t) ∧ HasRankRaw (tapeZ t) (vl t) := by
  rcases partsZ_solid t with rfl|h
  · rw [tapeZ,partsZ,List.append_nil]
    exact ⟨start_valid,.zero (by decide)⟩
  · exact ⟨h.ok,h.rank⟩

/-! ## The blocks are assembled below `powerLimit` -/

theorem atom_asm : Assembled atomRows ω :=
  .pure atom_block.linked atom_block.root.valid (by unfold RawNodeProjection.Pure; decide) atom_block.rank

theorem unit_asm : Assembled [] 1 :=
  .pure Product.unit.linked Product.unit.root.valid (by unfold RawNodeProjection.Pure; decide) Product.unit.rank

theorem asm_cast (h : Assembled U x) (e : x = y) : Assembled U y := e ▸ h

theorem copies_asm (h : Assembled U x) : ∀ n : ℕ, ∃ y, Assembled (RawTransientClosure.copies 4 U n) y
  | 0 => ⟨1,unit_asm⟩
  | n+1 => by
    obtain ⟨y,k⟩ := copies_asm h n
    rw [Compose.Tm.copies_step]
    exact ⟨_,k.mul h⟩

theorem cutW_asm : ∀ f : ONote, f.NF → Assembled (cutW f) ((ω:O)^f.repr)
  | .zero, _ => asm_cast unit_asm (opow_zero _).symm
  | .oadd g m r, h => by
    have b := atom_asm.pow (cutW_asm g h.fst) (by decide)
    obtain ⟨y,c⟩ := copies_asm b m
    have q := c.mul (cutW_asm r h.snd)
    have e := hasRankRaw_unique q.block.rank (cutW_block (.oadd g m r) h).rank
    exact asm_cast q e

theorem first_asm : Assembled (Product.advance atomRows) (ε_ (0:O)) := by
  have h := atom_asm.next (by decide)
  exact asm_cast h (hasRankRaw_unique h.block.rank firstEpsilon_block.rank)

theorem word_asm : ∀ (c : Cnf) {U : Pat} {a : O}, (∀ d ∈ c, d.1 = none ∧ d.2.repr < ω) → Assembled U (ε_ a) →
    Assembled (blkWS epsStep U c) (ε_ (a + cnfVal εF c))
  | [], U, a, _, h => by rw [blkWS]; exact asm_cast h (by rw [cnfVal,add_zero])
  | (none,e)::t, U, a, k, h => by
    have q := h.index (cutW_asm e.1 e.2)
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (k _ List.mem_cons_self).2)
    rw [blkWS]
    refine asm_cast (word_asm t (fun d m => k d (List.mem_cons_of_mem _ m)) q) ?_
    rw [cnfVal,← add_assoc]; rfl
  | (some w,e)::t, U, a, k, h => by cases (k _ List.mem_cons_self).1

theorem tapeW_asm (ok : D.Ok) (h : D.rank < powerLimit) : Assembled (tapeW D) D.rank := by
  obtain ⟨f,rfl,hf⟩ := att_of_low ok h
  have v := noteC_val f.1 f.2
  refine asm_cast (word_asm (noteC f.1) (a:=0) ?_ first_asm) (by rw [v,zero_add]; rfl)
  rintro ⟨o,e⟩ m
  have hn := noteC_none f.1 _ m
  obtain rfl : o = none := hn
  refine ⟨rfl,?_⟩
  have l := (mem_le m).trans_lt (v.trans_lt hf)
  exact (opow_lt_opow_iff_right one_lt_omega0).mp l

theorem powB_asm : ∀ {t : Te Ix}, vl t < powerLimit → Assembled (powB t) ((ω:O)^vl t)
  | .z, _ => asm_cast unit_asm (opow_zero _).symm
  | .pw e r, h => by
    have a := powB_asm (t:=e) (lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans le_self_add) h)
    have b := powB_asm (t:=r) (lt_of_le_of_lt le_add_self h)
    have q := (atom_asm.pow a (by decide)).mul b
    exact asm_cast q (hasRankRaw_unique q.block.rank (powB_block (.pw e r)).rank)
  | .ep D r, h => by
    rw [vl_ep] at h
    have q := (tapeW_asm D.ok (lt_of_le_of_lt le_self_add h)).mul (powB_asm (t:=r) (lt_of_le_of_lt le_add_self h))
    exact asm_cast q (hasRankRaw_unique q.block.rank (powB_block (.ep D r)).rank)

/-! ## An epsilon number and a number: iterated ω-pointers -/

/-- The term of a number. -/
def numT : ℕ → Te Ix
  | 0 => .z
  | n+1 => .pw .z (numT n)

theorem numT_spec : ∀ n : ℕ, Nz (numT n) ∧ vl (numT n) = n
  | 0 => ⟨trivial,Nat.cast_zero.symm⟩
  | n+1 => by
    obtain ⟨a,b⟩ := numT_spec n
    have z1 : (ω:O)^(0:O) = 1 := opow_zero _
    refine ⟨⟨trivial,a,?_,?_⟩,?_⟩
    · rw [vl] at b
      rw [b,Te.val,zero_add,opow_one]; exact natCast_lt_omega0 n
    · rw [Te.val,z1]; exact one_ne_zero
    · rw [numT,vl,Te.val,Te.val,z1]
      rw [vl] at b
      rw [b]; exact_mod_cast (Nat.add_comm 1 n)

theorem omega_rows (U : Pat) : omegaPointer (Above.leaf ++ U) = stem ++ product U atomRows := by
  simp [omegaPointer,stem,product,liftAt,atomRows,nodeRow,mapRow,sh,Above.leaf,base]
  omega

theorem ordZ_times (h : OrdZ (stem ++ U)) (b : Block U x) : OrdZ (stem ++ product U atomRows) := by
  have p : Solid (Above.leaf ++ U) x := b.powered
  have e : base ++ (Above.leaf ++ U) = stem ++ U := (List.append_assoc ..).symm
  rw [← omega_rows]
  exact .times (e ▸ h) p.st p.iso p.pos

theorem ordZ_num : ∀ (n : ℕ) {U : Pat} {x : O}, OrdZ (stem ++ U) → Block U x →
    OrdZ (stem ++ product U (powB (numT n)))
  | 0, U, _, h, _ => by
    rw [numT,powB]; simpa [product,liftAt] using h
  | n+1, U, x, h, b => by
    have e : product U (powB (numT (n+1))) = product (product U atomRows) (powB (numT n)) := by
      rw [numT,powB,powB,Compose.Tm.layer_nil,Compose.Tm.product_assoc]
    rw [e]
    exact ordZ_num n (ordZ_times h b) (b.mul atom_block)

theorem tapeW_ordZ (ok : D.Ok) (h : Att D) : OrdZ (stem ++ tapeW D) :=
  .base ⟨treeW D,treeW_rows D,by rw [treeW_desc ok h]; rfl⟩

theorem nz_rank_add (D : Ix) (n : ℕ) : Nz (.ep D (numT n)) := by
  refine ⟨(numT_spec n).1,?_⟩
  have := (numT_spec n).2
  rw [vl] at this
  rw [this,opow_add_one,← Compose.Tm.eps_fix]
  exact (natCast_lt_omega0 n).trans_le (le_mul_right _ (opow_pos _ omega0_pos))

/-- **A digit that occurs has its tape in `OrdZ`.** -/
theorem powB_in (n : Nz e) (h : Dig (vl e)) : OrdZ (stem ++ powB e) := by
  rcases h with h|⟨D,ok,h,m,q⟩
  · exact .block (powB_asm h)
  · have c : e = .ep ⟨D,ok⟩ (numT m) := by
      refine Te.val_inj n (nz_rank_add ⟨D,ok⟩ m) ?_
      change vl e = vl _
      rw [vl_ep,(numT_spec m).2]; exact q
    subst c
    exact ordZ_num m (tapeW_ordZ ok h) (tapeW_reads ok).block

/-! ## The whole tape -/

theorem start_in : OrdZ base := .clear start_valid ((noteFor_domain base).mp (by decide)).2

theorem piece_in (h : OrdZ (stem ++ U)) (b : Block U x) (k : OrdZ (tapeZ r)) :
    OrdZ (base ++ stack (Above.leaf ++ U) (partsZ r)) := by
  have p : Solid (Above.leaf ++ U) x := b.powered
  have e : base ++ (Above.leaf ++ U) = stem ++ U := (List.append_assoc ..).symm
  rcases partsZ_solid r with rfl|q
  · rw [partsZ,stack_opsNil,e]; exact h
  · rw [stack_eq]
    exact .add (e ▸ h) k p.st q.iso

/-- **The tape of a normal term with `InZ` lies in `OrdZ`.** -/
theorem tapeZ_in : ∀ {t : Te Ix}, Nz t → InZ t → OrdZ (tapeZ t)
  | .z, _, _ => by rw [tapeZ,partsZ,List.append_nil]; exact start_in
  | .pw e r, n, h => piece_in (powB_in n.1 h.1) (powB_block e) (tapeZ_in n.2.1 h.2)
  | .ep D r, n, h => piece_in (tapeW_ordZ D.ok (inz_ep.mp h).1) (tapeW_reads D.ok).block (tapeZ_in n.1 h.2)

/-- A normal term has `InZ` exactly if its value is a rank in `OrdZ`. -/
theorem inz_iff (n : Nz t) : InZ t ↔ ∃ P, OrdZ P ∧ HasRankRaw P (vl t) := by
  constructor
  · exact fun h => ⟨_,tapeZ_in n h,(tapeZ_rank t).2⟩
  · rintro ⟨P,h,r⟩
    obtain ⟨s,a,b,q⟩ := h.good
    rwa [Te.val_inj n a (hasRankRaw_unique r q)]

/-- **Its own tape decides**: `tapeZ t` lies in `OrdZ` exactly if some tape of `OrdZ` has this rank. -/
theorem tapeZ_iff (n : Nz t) : OrdZ (tapeZ t) ↔ InZ t :=
  ⟨fun h => (inz_iff n).mpr ⟨_,h,(tapeZ_rank t).2⟩,tapeZ_in n⟩

/-- **The ranks of `OrdZ`.** -/
theorem ordZ_ranks : (∃ P, OrdZ P ∧ HasRankRaw P x) ↔ ∃ t : Te Ix, Nz t ∧ InZ t ∧ vl t = x := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨t,a,b,q⟩ := h.good
    exact ⟨t,a,b,hasRankRaw_unique q r⟩
  · rintro ⟨t,a,b,rfl⟩
    exact (inz_iff a).mp b

/-- **For the terms `Ot`**: a normal term is the rank of a tape of `OrdZ` exactly if its normal form has `InZ`. -/
theorem ot_ranks {t : Ot} (h : t.Nf) : (∃ P, OrdZ P ∧ HasRankRaw P t.val) ↔ InZ (toTe t h) := by
  obtain ⟨a,b⟩ := toTe_spec t h
  rw [inz_iff a,b]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordZ_ranks
