import LogicUnity.CrossRepo.RoadCrossRootOpsCountLoose
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
/-!
# CROSS-ROOT: how the classes of tapes lie to each other

The classes: the recursive class `TreeIn`, `OrdZ`, `OrdP`, `OrdW`, `OrdK`, `OrdC`, `OrdA`.
* **`class_map`**: the full table. `a.sub b` says whether the class `a` is contained in `b`; every "no" has a literal tape (`sep`, `sep_spec`).
* **`regions`**, **`region_occurs`**: the inclusions leave eleven regions, and there is a literal tape in each of them. In particular `union_c`: a tape of `OrdC` in none of
  `OrdP`, `OrdW`, `OrdK`; `union_a`: a tape of `OrdA` in none of `OrdW`, `OrdC`.
* `tree_least`: the recursive class has no tape with less than six rows. `diff_small`: a tape of `OrdA` outside `OrdZ` has at least four rows, and with four rows it is one of 14.
* `wideKB`, `leafWS`, `leafAT`: tests for the leaves of `OrdW` and `OrdA` that the kernel can run also over the stem.

Membership only; nothing on ranks. That the tapes are the shortest in their regions is not claimed here.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q U : Pat} {k n : ℕ}

/-! ## Tests that the kernel can run -/

/-- The test for wide blocks, without sorting. -/
def wideKB (U : Pat) : Bool := (Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U).isEmpty.not
theorem wideKB_iff : wideKB U = true ↔ Wide.WideT U := by
  obtain ⟨p,q⟩ := Wide.blk_spec (Wide.btab_ok (Wide.allS (2^(U.length+8)) [U] []).reverse) U
  unfold wideKB
  constructor
  · intro h
    cases hl : Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U with
    | nil => rw [hl] at h; cases h
    | cons u l =>
      obtain ⟨A,e,x⟩ := (p u (by rw [hl]; exact List.mem_cons_self)).1
      exact ⟨A,e,by rw [x]; rfl⟩
  · rintro ⟨B,e,x⟩
    obtain ⟨t,x⟩ := Option.isSome_iff_exists.mp x
    obtain ⟨L,m,_⟩ := q B t e x
    cases hl : Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U with
    | nil => rw [hl] at m; cases m
    | cons u l => rfl
theorem wideKB_eq : wideKB = fun U => (Wide.rdF U).isSome := funext fun _ => Bool.eq_iff_iff.mpr (wideKB_iff.trans Wide.wideT_rdF.symm)

def leafWS (P : Pat) : Bool := (noteFor P).isSome || (decide (P = stem ++ P.drop 3) && wideKB (P.drop 3))
theorem leafWS_eq : leafWS = Wide.leafWB := by
  funext P
  refine Bool.eq_iff_iff.mpr ?_
  rw [Wide.leafWB,Wide.leafW_iff,leafWS,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,noteFor_domain,wideKB_iff]
  exact or_congr Iff.rfl ⟨fun h => ⟨_,h⟩,fun ⟨_,e,h⟩ => ⟨by rw [e]; rfl,by rw [e]; exact h⟩⟩
theorem inW_no (h : askB leafWS k P = some false) : ¬ Wide.OrdW P := fun c => askB_cls (Wide.clsW_iff.mpr c) k (leafWS_eq ▸ h)
theorem inW_yes (h : askB leafWS k P = some true) : Wide.OrdW P := Wide.clsW_iff.mp (askB_in k (leafWS_eq ▸ h))

def leafPS (P : Pat) : Bool := (Tool.leafPR Tool.reader P).isSome
theorem inP_no (h : askB leafPS k P = some false) : ¬ OrdP P := fun c => askB_cls (clsP_iff.mpr c) k ((show leafPS = leafPB from Tool.leafPR_B) ▸ h)
theorem inP_yes (h : askB leafPS k P = some true) : OrdP P := clsP_iff.mp (askB_in k ((show leafPS = leafPB from Tool.leafPR_B) ▸ h))

/-- `leafAS` with the test above. -/
def leafAT (P : Pat) : Bool := Tool.leafKR Tool.reader P ||
  (decide (P = stem ++ P.drop 3) && blkS (fun U => Wide.leafBF U || wideKB U) ((P.drop 3).length+1) (P.drop 3))
theorem leafAT_eq : leafAT = leafAS := by unfold leafAT leafAS; rw [wideKB_eq]; rfl
theorem inA_none (h : askB leafAT k P = some false) : ¬ Wide.OrdA P := inA_no (leafAT_eq ▸ h)
theorem inA_yes (h : askB leafAT k P = some true) : Wide.OrdA P := Wide.clsA_iff.mp (askB_in k (leafAS_eq ▸ leafAT_eq ▸ h))

/-! ## The table -/

/-- The seven classes. -/
inductive Cla | tree | ordZ | ordP | ordW | ordK | ordC | ordA
  deriving DecidableEq, Fintype
def Cla.In : Cla → Pat → Prop
  | .tree => TreeIn
  | .ordZ => OrdZ
  | .ordP => OrdP
  | .ordW => Wide.OrdW
  | .ordK => OrdK
  | .ordC => OrdC
  | .ordA => Wide.OrdA
/-- The table: is the first contained in the second? -/
def Cla.sub : Cla → Cla → Bool
  | .tree, _ => true
  | _, .tree => false
  | .ordZ, _ => true
  | .ordP, .ordP | .ordP, .ordW | .ordP, .ordC | .ordP, .ordA => true
  | .ordW, .ordW | .ordW, .ordA => true
  | .ordK, .ordK | .ordK, .ordC | .ordK, .ordA => true
  | .ordC, .ordC | .ordC, .ordA => true
  | .ordA, .ordA => true
  | _, _ => false

theorem tree_in (h : TreeIn P) : OrdZ P := by
  obtain ⟨U,rfl,h⟩ := h
  exact .base h
theorem base_no_tree : ¬ TreeIn base := by
  rintro ⟨U,e,_⟩
  have := congrArg List.length e
  rw [List.length_append] at this
  have : stem.length = 3 := rfl
  have : base.length = 2 := rfl
  omega

/-- **Every yes of the table.** -/
theorem sub_in : ∀ a b : Cla, a.sub b = true → a.In P → b.In P := by
  have za : OrdZ P → OrdP P := OrdZ.toP
  have pw : OrdP P → Wide.OrdW P := Wide.ordP_ordW
  have pc : OrdP P → OrdC P := OrdP.toC
  have zk : OrdZ P → OrdK P := OrdZ.toK
  have kc : OrdK P → OrdC P := OrdK.toC
  have wa : Wide.OrdW P → Wide.OrdA P := Wide.OrdW.toA
  have ca : OrdC P → Wide.OrdA P := Wide.OrdC.toA
  have tz : TreeIn P → OrdZ P := tree_in
  intro a b s h
  cases a <;> cases b <;> first | (cases s; done) | (simp only [Cla.In] at h ⊢; solve_by_elim (maxDepth := 6))

/-! ## The regions -/

/-- The regions that the inclusions leave: in which classes is the tape? -/
inductive Reg | tree | ordZ | pk | p | wk | k | wc | w | c | a | out
  deriving DecidableEq, Fintype
/-- Is a tape of the region in the class? -/
def Reg.has : Reg → Cla → Bool
  | .tree, _ => true
  | _, .tree => false
  | .ordZ, _ => true
  | _, .ordZ => false
  | .pk, _ => true
  | .p, x => decide (x ≠ .ordK)
  | .wk, x => decide (x ≠ .ordP)
  | .k, x => decide (x = .ordK ∨ x = .ordC ∨ x = .ordA)
  | .wc, x => decide (x = .ordW ∨ x = .ordC ∨ x = .ordA)
  | .w, x => decide (x = .ordW ∨ x = .ordA)
  | .c, x => decide (x = .ordC ∨ x = .ordA)
  | .a, x => decide (x = .ordA)
  | .out, _ => false

/-- A tape in each region. -/
def Reg.tape : Reg → Pat
  | .tree => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3)]
  | .ordZ => base
  | .pk => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([0,1,2,4,9,10],3)]
  | .p => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3)]
  | .wk => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3),([3,4,7,8],1),([0,1,2,7,8,9],3),([0,1,2,7,9,10],3),([5,6,9,10,11],2)]
  | .k => base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([3,5,6],1)]
  | .wc => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([0,1,2,3,9,10],3),([3,9,10,11],1),([0,1,2,10,11,12],3),([3,9,12,13],1),([0,1,2,12,13,14],3),([0,1,2,12,14,15],3),([10,11,14,15,16],2)]
  | .w => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3),([3,4,10,11],1),([3,4,6,10,11,12],3)]
  | .c => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([0,1,2,3,5,6,7,8],3)]
  | .a => base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3),([3,4,10,11],1),([0,1,2,10,11,12],3),([0,1,2,10,12,13],3),([0,1,2,3,4,5,9,10,13,14],4)]
  | .out => base ++ [([1,3,4],1),([0,1,2,3,4,5],3)]

/-- The inclusions in one place. -/
theorem chain_in : (TreeIn P → OrdZ P) ∧ (OrdZ P → OrdP P) ∧ (OrdZ P → OrdK P) ∧ (OrdP P → Wide.OrdW P) ∧ (OrdP P → OrdC P) ∧ (OrdK P → OrdC P) ∧
    (Wide.OrdW P → Wide.OrdA P) ∧ (OrdC P → Wide.OrdA P) := ⟨tree_in,OrdZ.toP,OrdZ.toK,Wide.ordP_ordW,OrdP.toC,OrdK.toC,Wide.OrdW.toA,Wide.OrdC.toA⟩

/-- **Every tape is in one of the eleven regions.** -/
theorem regions (P : Pat) : ∃ r : Reg, ∀ c : Cla, c.In P ↔ r.has c = true := by
  obtain ⟨tz,zp,zk,pw,pc,kc,wa,ca⟩ := chain_in (P:=P)
  have go : ∀ r : Reg, (TreeIn P ↔ r.has .tree = true) → (OrdZ P ↔ r.has .ordZ = true) → (OrdP P ↔ r.has .ordP = true) → (Wide.OrdW P ↔ r.has .ordW = true) →
      (OrdK P ↔ r.has .ordK = true) → (OrdC P ↔ r.has .ordC = true) → (Wide.OrdA P ↔ r.has .ordA = true) → ∃ r : Reg, ∀ c : Cla, c.In P ↔ r.has c = true :=
    fun r a b c d e f g => ⟨r,fun x => by cases x; exacts [a,b,c,d,e,f,g]⟩
  have y : ∀ {A : Prop} {b : Bool}, A → b = true → (A ↔ b = true) := fun h e => iff_of_true h e
  have o : ∀ {A : Prop} {b : Bool}, ¬ A → b = false → (A ↔ b = true) := fun h e => iff_of_false h (by rw [e]; exact Bool.false_ne_true)
  by_cases a : Wide.OrdA P
  swap
  · exact go .out (o (fun h => a (wa (pw (zp (tz h))))) rfl) (o (fun h => a (wa (pw (zp h)))) rfl) (o (fun h => a (wa (pw h))) rfl) (o (fun h => a (wa h)) rfl)
      (o (fun h => a (ca (kc h))) rfl) (o (fun h => a (ca h)) rfl) (o a rfl)
  by_cases z : OrdZ P
  · by_cases t : TreeIn P
    · exact go .tree (y t rfl) (y z rfl) (y (zp z) rfl) (y (pw (zp z)) rfl) (y (zk z) rfl) (y (pc (zp z)) rfl) (y a rfl)
    · exact go .ordZ (o t rfl) (y z rfl) (y (zp z) rfl) (y (pw (zp z)) rfl) (y (zk z) rfl) (y (pc (zp z)) rfl) (y a rfl)
  have t : ¬ TreeIn P := fun h => z (tz h)
  by_cases p : OrdP P
  · by_cases k : OrdK P
    · exact go .pk (o t rfl) (o z rfl) (y p rfl) (y (pw p) rfl) (y k rfl) (y (pc p) rfl) (y a rfl)
    · exact go .p (o t rfl) (o z rfl) (y p rfl) (y (pw p) rfl) (o k rfl) (y (pc p) rfl) (y a rfl)
  by_cases w : Wide.OrdW P
  · by_cases c : OrdC P
    · by_cases k : OrdK P
      · exact go .wk (o t rfl) (o z rfl) (o p rfl) (y w rfl) (y k rfl) (y c rfl) (y a rfl)
      · exact go .wc (o t rfl) (o z rfl) (o p rfl) (y w rfl) (o k rfl) (y c rfl) (y a rfl)
    · exact go .w (o t rfl) (o z rfl) (o p rfl) (y w rfl) (o (fun h => c (kc h)) rfl) (o c rfl) (y a rfl)
  · by_cases c : OrdC P
    · by_cases k : OrdK P
      · exact go .k (o t rfl) (o z rfl) (o p rfl) (o w rfl) (y k rfl) (y c rfl) (y a rfl)
      · exact go .c (o t rfl) (o z rfl) (o p rfl) (o w rfl) (o k rfl) (y c rfl) (y a rfl)
    · exact go .a (o t rfl) (o z rfl) (o p rfl) (o w rfl) (o (fun h => c (kc h)) rfl) (o c rfl) (y a rfl)

/-- The region is determined by its answers. -/
theorem has_inj : ∀ r s : Reg, (∀ c, r.has c = s.has c) → r = s := by decide

/-! ## The tapes -/

/-- The proofs below are finished searches of the proved programs, run in the kernel. -/
theorem in_tree : TreeIn (Reg.tape .tree) := ⟨(Reg.tape .tree).drop 3,rfl,(readD_class _).mp (by decide +kernel)⟩
theorem in_z : OrdZ (Reg.tape .ordZ) := base_in
theorem out_z : ¬ TreeIn (Reg.tape .ordZ) := base_no_tree
theorem in_pk : OrdP (Reg.tape .pk) ∧ OrdK (Reg.tape .pk) := ⟨inP_yes (k:=1) (by decide +kernel),Tool.inK_yes (k:=1) (by decide +kernel)⟩
theorem out_pk : ¬ OrdZ (Reg.tape .pk) := by
  have a : ((Tool.wide 1 (Reg.tape .pk)).map fun o => o.isNone) = some true := by decide +kernel
  obtain ⟨o,e,h⟩ := Option.map_eq_some_iff.mp a
  exact Tool.wide_no (k:=1) (e.trans (congrArg some (Option.isNone_iff_eq_none.mp h)))
theorem in_p : OrdP (Reg.tape .p) := inP_yes (k:=1) (by decide +kernel)
theorem out_p : ¬ OrdK (Reg.tape .p) := Tool.inK_no (k:=1) (by decide +kernel)
theorem in_wk : Wide.OrdW (Reg.tape .wk) ∧ OrdK (Reg.tape .wk) := ⟨inW_yes (k:=2) (by decide +kernel),Tool.inK_yes (k:=2) (by decide +kernel)⟩
theorem out_wk : ¬ OrdP (Reg.tape .wk) := inP_no (k:=2) (by decide +kernel)
theorem in_k : OrdK (Reg.tape .k) := Tool.inK_yes (k:=5) (by decide +kernel)
theorem out_k : ¬ Wide.OrdW (Reg.tape .k) := inW_no (k:=8) (by decide +kernel)
theorem in_wc : Wide.OrdW (Reg.tape .wc) ∧ OrdC (Reg.tape .wc) := ⟨inW_yes (k:=2) (by decide +kernel),inC_yes (k:=2) (by decide +kernel)⟩
theorem out_wc : ¬ OrdP (Reg.tape .wc) ∧ ¬ OrdK (Reg.tape .wc) := ⟨inP_no (k:=2) (by decide +kernel),Tool.inK_no (k:=2) (by decide +kernel)⟩
theorem in_w : Wide.OrdW (Reg.tape .w) := inW_yes (k:=2) (by decide +kernel)
theorem out_w : ¬ OrdC (Reg.tape .w) := inC_no (k:=2) (by decide +kernel)
/-- **A tape of `OrdC` in none of `OrdP`, `OrdW`, `OrdK`.** -/
theorem union_c : OrdC (Reg.tape .c) ∧ ¬ OrdP (Reg.tape .c) ∧ ¬ Wide.OrdW (Reg.tape .c) ∧ ¬ OrdK (Reg.tape .c) := by
  have w : ¬ Wide.OrdW (Reg.tape .c) := inW_no (k:=3) (by decide +kernel)
  exact ⟨inC_yes (k:=2) (by decide +kernel),fun h => w (Wide.ordP_ordW h),w,Tool.inK_no (k:=3) (by decide +kernel)⟩
/-- **A tape of `OrdA` in none of `OrdW`, `OrdC`.** -/
theorem union_a : Wide.OrdA (Reg.tape .a) ∧ ¬ Wide.OrdW (Reg.tape .a) ∧ ¬ OrdC (Reg.tape .a) :=
  ⟨inA_yes (k:=3) (by decide +kernel),inW_no (k:=7) (by decide +kernel),inC_no (k:=7) (by decide +kernel)⟩
theorem out_out : ¬ Wide.OrdA (Reg.tape .out) := (four_out (by decide)).2.2

/-- **No region is empty**: the tape `r.tape` is in the region `r`. -/
theorem region_occurs (r : Reg) : ∀ c : Cla, c.In r.tape ↔ r.has c = true := by
  -- a yes for some classes and a no for others decide the region
  have fit : ∀ (Y N : List Cla), (∀ c ∈ Y, c.In r.tape) → (∀ c ∈ N, ¬ c.In r.tape) →
      (∀ s : Reg, (∀ c ∈ Y, s.has c = true) → (∀ c ∈ N, s.has c = false) → s = r) → ∀ c : Cla, c.In r.tape ↔ r.has c = true := fun Y N y n u => by
    obtain ⟨s,h⟩ := regions r.tape
    obtain rfl := u s (fun c m => (h c).mp (y c m)) fun c m => Bool.eq_false_iff.mpr fun e => n c m ((h c).mpr e)
    exact h
  cases r with
  | tree => exact fit [.tree] [] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_tree) (by simp) (by decide)
  | ordZ => exact fit [.ordZ] [.tree] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_z) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_z) (by decide)
  | pk => exact fit [.ordP,.ordK] [.ordZ] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_pk) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_pk) (by decide)
  | p => exact fit [.ordP] [.ordK] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_p) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_p) (by decide)
  | wk => exact fit [.ordW,.ordK] [.ordP] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_wk) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_wk) (by decide)
  | k => exact fit [.ordK] [.ordW] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_k) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_k) (by decide)
  | wc => exact fit [.ordW,.ordC] [.ordP,.ordK] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_wc) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_wc) (by decide)
  | w => exact fit [.ordW] [.ordC] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using in_w) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_w) (by decide)
  | c => exact fit [.ordC] [.ordW,.ordK] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using union_c.1) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using ⟨union_c.2.2.1,union_c.2.2.2⟩) (by decide)
  | a => exact fit [.ordA] [.ordW,.ordC] (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using union_a.1) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using union_a.2) (by decide)
  | out => exact fit [] [.ordA] (by simp) (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true,Cla.In] using out_out) (by decide)

/-- Valid, and the number of rows. -/
theorem region_rows : ∀ r : Reg, Valid r.tape ∧ r.tape.length = match r with
    | .tree => 6 | .ordZ => 2 | .pk => 9 | .p => 9 | .wk => 10 | .k => 5 | .wc => 15 | .w => 11 | .c => 7 | .a => 13 | .out => 4 := fun r =>
  ⟨valid_iff_syntax.mpr (by revert r; decide +kernel),by cases r <;> rfl⟩

/-- The region whose tape shows a "no" of the table. -/
def sep : Cla → Cla → Reg
  | _, .tree => .ordZ
  | .ordP, .ordK => .p
  | .ordP, _ => .pk
  | .ordW, .ordZ => .pk
  | .ordW, .ordP => .wk
  | .ordW, .ordK => .p
  | .ordW, _ => .w
  | .ordC, .ordK => .c
  | .ordA, .ordK => .c
  | .ordA, .ordC => .w
  | _, _ => .k
theorem sep_has : ∀ a b : Cla, a.sub b = false → (sep a b).has a = true ∧ (sep a b).has b = false := by decide
/-- **Every no of the table, with its tape.** -/
theorem sep_spec {a b : Cla} (h : a.sub b = false) : a.In (sep a b).tape ∧ ¬ b.In (sep a b).tape := by
  obtain ⟨x,y⟩ := sep_has a b h
  exact ⟨(region_occurs _ a).mpr x,fun i => by rw [(region_occurs _ b).mp i] at y; cases y⟩

/-- **The table of the classes.** -/
theorem class_map (a b : Cla) : (∀ P, a.In P → b.In P) ↔ a.sub b = true :=
  ⟨fun h => by
    by_contra n
    obtain ⟨x,y⟩ := sep_spec (Bool.eq_false_iff.mpr n)
    exact y (h _ x),fun h _ => sub_in a b h⟩

/-! ## Small tapes -/

/-- **The recursive class has no tape with less than six rows.** -/
theorem tree_least (h : TreeIn P) : 6 ≤ P.length := by
  have v : Valid P := (tree_in h).valid
  by_contra l
  have two := v.base_len
  have no : ∀ k < 4, (tapes k).all (fun P => !(decide (P = stem ++ P.drop 3) && (readD (P.drop 3)).isSome)) = true := by decide +kernel
  have m := List.all_eq_true.mp (no (P.length-2) (by omega)) P ((tapes_iff _ P).mpr ⟨v,by omega⟩)
  obtain ⟨U,rfl,u⟩ := h
  have e : (stem ++ U).drop 3 = U := rfl
  rw [e,(readD_class U).mpr u,decide_eq_true rfl] at m
  cases m

/-- **A tape of `OrdA` outside `OrdZ` has at least four rows**, and with four rows it is one of the 14 for which nothing is proved. -/
theorem diff_small (h : Wide.OrdA P) (n : ¬ OrdZ P) : 4 ≤ P.length ∧ (P.length = 4 → P ∈ long4 ++ open4) := by
  have v : Valid P := h.valid
  refine ⟨?_,fun l => ?_⟩
  · by_contra l
    exact n (three_in v (by omega))
  · rcases four_rows v l with z|o|m
    · exact absurd z n
    · exact absurd h (four_out o).2.2
    · exact m

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
