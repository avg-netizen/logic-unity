import LogicUnity.CrossRepo.RoadCrossRootPlainMain
import LogicUnity.CrossRepo.RoadCrossRootPlainMainTreesFrom
import LogicUnity.CrossRepo.RoadCrossRootPlainMainWideProof
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap

/-! # The statements of `RoadCrossRootPlainMain` are proved, and its main question is that of the library -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain

open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw)
open RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk (CutAddr Step denotesE)
open PointerCover.Stack (height)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (JointInput)
open BOPath.Above.Product (epsStep)
open scoped Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q U : Tape} {x y : O}

/-! ## The classes -/

theorem ordP_eq : OrdP = Gen.OrdP := by unfold OrdP; rw [recBlock_eq]; exact funext fun _ => propext classP_iff
theorem ordK_eq : OrdK = Gen.OrdK := by unfold OrdK; rw [recBlock_eq]; exact funext fun _ => propext classK_iff
theorem ordC_eq : OrdC = Gen.OrdC := by unfold OrdC; rw [recBlock_eq]; exact funext fun _ => propext classC_iff

theorem ordW_iff : OrdW P ↔ Wide.OrdW P := by
  unfold OrdW
  rw [wideBlock_eq]
  constructor
  · intro h
    induction h with
    | block h => rw [stem_eq]; exact .block h
    | tape h => exact h.elim
    | without5 v h => exact .clear (valid_iff.mp v) ((without5_iff v).mp h)
    | sum _ _ s i p q => rw [sum_eq]; exact .add p q ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i)
    | pointer _ s i l p =>
      rw [pointer_eq]
      exact .times p ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i) (List.length_pos_iff.mpr l)
    | back v l _ q => exact .back q (valid_iff.mp v) ((leads_iff (valid_iff.mp v)).mp l)
  · intro h
    induction h with
    | block h => rw [← stem_eq]; exact .block h
    | clear v c => exact .without5 (valid_iff.mpr v) ((without5_iff (valid_iff.mpr v)).mpr c)
    | add u v s i p q => rw [← sum_eq]; exact .sum p q ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i)
    | times u s i l p =>
      rw [← pointer_eq]
      exact .pointer p ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i) (List.length_pos_iff.mp l)
    | back _ v w q => exact .back (valid_iff.mpr v) ((leads_iff v).mpr w) q
theorem ordW_eq : OrdW = Wide.OrdW := funext fun _ => propext ordW_iff

theorem ordA_iff : OrdA P ↔ Wide.OrdA P := by
  unfold OrdA
  rw [recBlock_eq,wideBlock_eq]
  have e : ∀ U, (BlocksC TreeBase U ∨ Wide.WideT U) ↔ Wide.LeafA U := fun U => or_congr_left (blocksC_leaf U)
  refine ⟨over_joint ?_ fun _ c => .inl (.inr (.inl c)),joint_over (fun _ h => .basic (.inl (.inl (.inl h)))) ?_⟩
  · intro U h
    rw [stem_eq]; exact Wide.BlkA.ordA ((composed_iff e).mp h)
  · rintro P v (h|⟨U,rfl,h⟩)
    · exact wide_over (fun _ h => .basic (.inl (.inl h))) v h
    · rw [← stem_eq]; exact .block ((composed_iff e).mpr h)
theorem ordA_eq : OrdA = Wide.OrdA := funext fun _ => propext ordA_iff

theorem classMap : ClassMap := by
  unfold ClassMap
  rw [ordP_eq,ordK_eq,ordC_eq,ordW_eq,ordA_eq]
  exact ⟨fun _ => Wide.ordP_ordW,fun _ h => h.toC,fun _ h => h.toC,fun _ => Wide.OrdC.toA,fun _ => Wide.OrdW.toA,
    ⟨_,Count.sep_spec (a:=.ordP) (b:=.ordK) rfl⟩,⟨_,Count.sep_spec (a:=.ordK) (b:=.ordW) rfl⟩,⟨_,Count.sep_spec (a:=.ordW) (b:=.ordC) rfl⟩⟩

theorem rank_iff (v : RawBLPWellFormed.Valid P) : PlainRank P x ↔ HasRankRaw P x := plainRank_iff (valid_iff.mpr v)

theorem classRanked : ClassRanked := by
  unfold ClassRanked
  rw [ordA_eq,H_eq]
  intro P h
  obtain ⟨x,r,l⟩ := Wide.OrdA.low h
  have v : RawBLPWellFormed.Valid P := JointInput.valid h
  exact ⟨valid_iff.mpr v,x,l,(rank_iff v).mpr r⟩

theorem ranks_of {K : Tape → Prop} (hv : ∀ P, K P → RawBLPWellFormed.Valid P) (h : (∃ P, K P ∧ HasRankRaw P x) ↔ x < H) : (∃ P, K P ∧ PlainRank P x) ↔ x < H := by
  rw [← h]
  exact exists_congr fun P => and_congr_right fun k => rank_iff (hv P k)
theorem ranksAll : RanksAll := by
  unfold RanksAll
  rw [ordK_eq,ordC_eq,ordA_eq]
  intro x
  exact ⟨ranks_of (fun _ h => h.valid) (by rw [H_eq]; exact ordK_ranks),ranks_of (fun _ h => h.valid) (by rw [H_eq]; exact ordC_ranks),
    ranks_of (fun _ h => h.valid) (by rw [H_eq]; exact Wide.ordA_ranks)⟩

/-! ## Names -/

theorem toMove_step : ∀ s : ℕ ⊕ ℕ, (toMove s).step = Open.stepSum.symm s
  | .inl _ => rfl
  | .inr _ => rfl
/-- A name as data, as a name of the library. -/
def toAddr (i : Name) : CutAddr := (i.1,i.2.map Open.stepSum.symm)
def ofAddr (i : CutAddr) : Name := (i.1,i.2.map Open.stepSum)
theorem to_of (i : CutAddr) : toAddr (ofAddr i) = i := by
  obtain ⟨n,l⟩ := i
  simp [toAddr,ofAddr,List.map_map,Function.comp_def]
theorem isName_iff (i : Name) : IsName i x ↔ denotesE epsStep (toAddr i) x := by
  rw [IsName,names_eq,List.map_map]
  have : (Move.step ∘ toMove) = Open.stepSum.symm := funext toMove_step
  rw [this]; rfl
theorem isName_of (i : CutAddr) : IsName (ofAddr i) x ↔ denotesE epsStep i x := by rw [isName_iff,to_of]

theorem stepSum_computable : Computable Open.stepSum := (Primrec.of_equiv (e:=Open.stepSum)).to_comp
theorem stepSum_symm_computable : Computable Open.stepSum.symm := (Primrec.of_equiv_symm (e:=Open.stepSum)).to_comp
theorem ofAddr_computable : Computable ofAddr :=
  (Primrec.pair Primrec.fst (Primrec.list_map Primrec.snd ((Primrec.of_equiv (e:=Open.stepSum)).comp Primrec.snd).to₂)).to_comp
theorem toAddr_computable : Computable toAddr :=
  (Primrec.pair Primrec.fst (Primrec.list_map Primrec.snd ((Primrec.of_equiv_symm (e:=Open.stepSum)).comp Primrec.snd).to₂)).to_comp

theorem namesAll : NamesAll := fun x => by
  rw [← names_iff]
  constructor
  · rintro ⟨i,h⟩; exact ⟨_,_,h⟩
  · rintro ⟨n,ms,h⟩
    exact ⟨ofAddr (n,ms.map Move.step),(isName_of _).mpr ((names_eq n ms x).mp h)⟩

/-- **The main question is that of the library**, `Open.MainQuestion`. Both are open. -/
theorem mainQuestion_iff : MainQuestion ↔ Open.MainQuestion := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨fun P => (f P).map toAddr,hf.map (toAddr_computable.comp Computable.snd).to₂,fun P x _ v r l => ?_⟩
    obtain ⟨i,m,d⟩ := h P x (valid_iff.mpr v) ((rank_iff v).mpr r) (by rw [H_eq]; exact l)
    exact ⟨_,Part.mem_map _ m,(isName_iff i).mp d⟩
  · rintro ⟨f,hf,h⟩
    refine ⟨fun P => (f P).map ofAddr,hf.map (ofAddr_computable.comp Computable.snd).to₂,fun P x v r l => ?_⟩
    have v' := valid_iff.mp v
    obtain ⟨i,m,d⟩ := h P x trivial v' ((rank_iff v').mp r) (by rw [← H_eq]; exact l)
    exact ⟨_,Part.mem_map _ m,(isName_of i).mpr d⟩

/-- The naming function of the library, with names as data. -/
def nameF : Tape →. Name := fun P => (Open.run (nameCl tabS) P).map ofAddr

theorem nameF_dom : (nameF P).Dom ↔ HasN tabS P := by
  change (Open.run (nameCl tabS) P).Dom ↔ _
  refine Nat.rfindOpt_dom.trans ⟨fun ⟨k,o,h⟩ => ⟨k,Option.isSome_iff_exists.mpr ⟨o,h⟩⟩,fun ⟨k,h⟩ => ?_⟩
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
  exact ⟨k,o,h⟩

theorem nameF_well : NamesWell nameF := by
  refine ⟨(Open.run_partrec Comp.nameCl_computable).map (ofAddr_computable.comp Computable.snd).to₂,fun P k => ?_,fun P i m => ?_⟩
  · rw [ordK_eq] at k
    obtain ⟨x,r,l⟩ := k.low
    obtain ⟨i,m,d⟩ := Open.ordK_known P x k k.valid r l
    exact ⟨x,(rank_iff k.valid).mpr r,_,Part.mem_map _ m,(isName_of i).mpr d⟩
  · obtain ⟨j,m',rfl⟩ := (Part.mem_map_iff _).mp m
    obtain ⟨_,h⟩ := Nat.rfindOpt_spec m'
    obtain ⟨v,x,r,d⟩ := nameCl_sound tabS_ok h
    exact ⟨valid_iff.mpr v,x,(rank_iff v).mpr r,(isName_of j).mpr d⟩
theorem namesKnown : NamesKnown := ⟨_,nameF_well⟩

/-! ## Tests -/

theorem tested_of {K : Tape → Prop} (h : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, RawBLPWellFormed.Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ K P)
    (yes : ∃ P, K P ∧ Wide.OrdA P) (no : ∃ P, Wide.OrdA P ∧ ¬ K P) : Tested K := by
  obtain ⟨f,hf,d,r⟩ := h
  have halt : ∀ {P}, Wide.OrdA P → RawBLPWellFormed.Valid P ∧ ∃ b, b ∈ f P := fun {P} a =>
    have v : RawBLPWellFormed.Valid P := JointInput.valid a
    ⟨v,Part.dom_iff_mem.mp (d P v ((Wide.OrdA.low a).imp fun _ h => h.1))⟩
  refine ⟨f,hf,fun P x v q => ?_,r,?_,?_⟩
  · have v := valid_iff.mp v
    exact d P v ⟨x,(rank_iff v).mp q⟩
  · obtain ⟨P,k,a⟩ := yes
    obtain ⟨v,b,m⟩ := halt a
    exact ⟨P,valid_iff.mpr v,by rwa [(r P b m).mpr k] at m⟩
  · obtain ⟨P,a,k⟩ := no
    obtain ⟨v,b,m⟩ := halt a
    refine ⟨P,valid_iff.mpr v,?_⟩
    cases b with
    | false => exact m
    | true => exact absurd ((r P true m).mp rfl) k

theorem testsKnown : TestsKnown := by
  unfold TestsKnown
  rw [ordP_eq,ordK_eq,ordC_eq,ordW_eq,ordA_eq]
  have pk := Count.sep_spec (a:=.ordP) (b:=.ordK) rfl
  have kw := Count.sep_spec (a:=.ordK) (b:=.ordW) rfl
  have wc := Count.sep_spec (a:=.ordW) (b:=.ordC) rfl
  have pa : ∀ {P}, Gen.OrdP P → Wide.OrdA P := fun h => Wide.OrdC.toA h.toC
  have ka : ∀ {P}, Gen.OrdK P → Wide.OrdA P := fun h => Wide.OrdC.toA h.toC
  refine ⟨tested_of Comp.ordP_test ⟨_,pk.1,pa pk.1⟩ ⟨_,ka kw.1,fun h => kw.2 (Wide.ordP_ordW h)⟩,
    tested_of Comp.ordK_test ⟨_,kw.1,ka kw.1⟩ ⟨_,pa pk.1,pk.2⟩,
    tested_of Comp.ordC_test ⟨_,OrdK.toC kw.1,ka kw.1⟩ ⟨_,Wide.OrdW.toA wc.1,wc.2⟩,
    tested_of Comp.ordW_test ⟨_,wc.1,Wide.OrdW.toA wc.1⟩ ⟨_,ka kw.1,kw.2⟩,?_⟩
  obtain ⟨hf,r,y,n⟩ := Comp.ordA_answers
  have h : ∀ P, RawBLPWellFormed.Valid P → Ranked P → (Open.run (askB Wide.leafA) P).Dom := fun P v q => by
    obtain ⟨N,a⟩ := Open.search_known v q
    obtain ⟨b,m,_⟩ := Open.run_spec (p:=askB Wide.leafA) ⟨N,a N le_rfl⟩
    exact Part.dom_iff_mem.mpr ⟨b,m⟩
  exact ⟨_,hf,fun P x v q => h P (valid_iff.mp v) ⟨x,(rank_iff (valid_iff.mp v)).mp q⟩,r,
    ⟨_,valid_iff.mpr (JointInput.valid Wide.newA_in),y⟩,_,valid_iff.mpr (RawBLPWellFormed.valid_iff_syntax.mpr (by decide +kernel)),n⟩

/-! ## The comparison -/

theorem between_mid : Between nameF P Q ↔ MidT tabS P Q := by
  unfold Between MidT
  rw [ordP_eq,nameF_dom,Comp.hasT_iff_ordP]
  refine and_congr_right fun p => and_congr_right fun q => exists_congr fun R => ?_
  rw [nameF_dom,Comp.hasT_iff_ordP]
  refine and_congr_right fun r => and_congr_right fun _ => ?_
  have vq : RawBLPWellFormed.Valid Q := by
    obtain ⟨m,h⟩ := q
    obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
    exact (nameCl_sound tabS_ok h).1
  exact exists_congr fun x => exists_congr fun y => exists_congr fun z => by rw [rank_iff p.valid,rank_iff vq,rank_iff r.valid]

theorem compared_iff : Compared nameF P Q ↔ Comp.Comparable P Q := by
  unfold Compared Comp.Comparable
  rw [ordW_eq,nameF_dom,nameF_dom,between_mid,between_mid]

theorem rank_valid {P : Pat} : Comp.Comparable P Q → RawBLPWellFormed.Valid P ∧ RawBLPWellFormed.Valid Q := by
  have n : ∀ {P}, HasN tabS P → RawBLPWellFormed.Valid P := fun ⟨_,h⟩ => by
    obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
    exact (nameCl_sound tabS_ok h).1
  have t : ∀ {P}, HasT P → RawBLPWellFormed.Valid P := fun h => (Comp.hasT_iff_ordP.mp h).valid
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b,_⟩|⟨a,b,_⟩)
  exacts [⟨a.valid,b.valid⟩,⟨n a,n b⟩,⟨t a,n b⟩,⟨n b,t a⟩]

def ordN : Ordering → ℕ
  | .lt => 0
  | .eq => 1
  | .gt => 2
theorem compareKnown : CompareKnown := by
  obtain ⟨g,hg,d,r⟩ := Comp.compare_ranks
  have cn : Computable ordN := (Primrec.dom_finite ordN).to_comp
  refine ⟨nameF,nameF_well,fun p => (g p).map ordN,hg.map (cn.comp Computable.snd).to₂,fun P Q => (d P Q).trans compared_iff.symm,fun P Q a m => ?_⟩
  obtain ⟨o,m',rfl⟩ := (Part.mem_map_iff _).mp m
  obtain ⟨vp,vq⟩ := rank_valid ((d P Q).mp (Part.dom_iff_mem.mpr ⟨o,m'⟩))
  obtain ⟨x,y,p,q,c⟩ := r P Q o m'
  exact ⟨x,y,(rank_iff vp).mpr p,(rank_iff vq).mpr q,by cases o <;> [exact .inl ⟨rfl,c⟩; exact .inr (.inl ⟨rfl,c⟩); exact .inr (.inr ⟨rfl,c⟩)]⟩

/-- For two tapes of `OrdK` and for two of `OrdW` the comparison answers. -/
theorem compared_known {f : Tape →. Name} (h : NamesWell f) : (OrdK P → OrdK Q → Compared f P Q) ∧ (OrdW P → OrdW Q → Compared f P Q) := by
  have n : ∀ {P}, OrdK P → (f P).Dom := fun k => let ⟨_,_,i,m,_⟩ := h.2.1 _ k; Part.dom_iff_mem.mpr ⟨i,m⟩
  exact ⟨fun p q => .inr (.inl ⟨n p,n q⟩),fun p q => .inl ⟨p,q⟩⟩

/-- **All statements of `RoadCrossRootPlainMain`, but the main question.** -/
theorem mainResults : MainResults := ⟨classMap,classRanked,ranksAll,namesAll,namesKnown,testsKnown,compareKnown⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain.mainResults
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain.mainQuestion_iff
