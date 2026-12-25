import LogicUnity.CrossRepo.RoadCrossRootMain
import Mathlib.Computability.PartrecCode
import LogicUnity.CrossRepo.SubtleOmegaMeasurable
/-!
# CROSS-ROOT: the open points as exact statements

Section 7 of `lanes/main/cross-root/EXPOSITION.md` lists what is not known. Here each point that has an exact form is a definition of type `Prop`. The word **OPEN** in a docstring says that this project has neither a proof nor a refutation. Where a later module has settled a point, wholly or in part, the docstring says so and names the theorem (state of 24 December 2026). Nothing in this file proves or refutes one, and nothing is assumed: the theorems only say which statement implies which, and which cases are known.

A program is a partial recursive function, `Partrec` of mathlib. The programs of the library are Lean functions with a budget; `run` makes a partial function of such a program, and `run_partrec`, `run_onto` say that `run` of the computable ones gives exactly the partial recursive functions. Known cases are stated here for `run` of the program. That the programs are `Computable` is proved in `RoadCrossRootMainComp`, which imports this file: there `names_named : Names (NamedC tabS)` and `names_ordK : Names OrdK`.

The points on sequences at epsilon numbers are in `RoadCrossRootWqoOpen`, which does not need `RoadCrossRootMain`; the two files can be imported together.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Open
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.Lanes.AstraA2 (Stable)
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Calc.Gen
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {K K' : Pat → Prop} {P Q : Pat} {x y z : O} {n m k : ℕ}

/-! ## Programs -/

/-- A step of a name as a number or a number. -/
def stepSum : Step ≃ ℕ ⊕ ℕ where
  toFun | .call i => .inl i | .cut k => .inr k
  invFun | .inl i => .call i | .inr k => .cut k
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl
instance : Primcodable Step := Primcodable.ofEquiv _ stepSum

/-- The program that tries the budgets `0, 1, 2, …` of `p` and returns the first answer. -/
def run {α σ : Type} (p : ℕ → α → Option σ) : α →. σ := fun a => Nat.rfindOpt fun k => p k a

theorem run_partrec {α σ : Type} [Primcodable α] [Primcodable σ] {p : ℕ → α → Option σ} (h : Computable₂ p) : Partrec (run p) :=
  Partrec.rfindOpt (Computable₂.comp h Computable.snd Computable.fst)

theorem run_spec {α σ : Type} {p : ℕ → α → Option σ} {a : α} (h : ∃ k, (p k a).isSome = true) : ∃ s ∈ run p a, ∃ k, p k a = some s := by
  obtain ⟨k,h⟩ := h
  obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp h
  have d : (run p a).Dom := Nat.rfindOpt_dom.mpr ⟨k,s,h⟩
  exact ⟨_,Part.get_mem d,(Nat.rfindOpt_spec (Part.get_mem d)).imp fun _ h => h⟩

/-- Every partial recursive function is `run` of a computable program with a budget. -/
theorem run_onto {α σ : Type} [Primcodable α] [Primcodable σ] {f : α →. σ} (h : Partrec f) : ∃ p : ℕ → α → Option σ, Computable₂ p ∧ run p = f := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  have key : ∀ (a : α) (s : σ), Encodable.encode s ∈ c.eval (Encodable.encode a) ↔ s ∈ f a := fun a s => by
    rw [hc]; simp [Encodable.encodek]
  have key' : ∀ (a : α) (m : ℕ), m ∈ c.eval (Encodable.encode a) → ∃ s ∈ f a, Encodable.encode s = m := fun a m hm => by
    rw [hc] at hm; simpa [Encodable.encodek] using hm
  refine ⟨fun k a => (c.evaln k (Encodable.encode a)).bind fun m => Encodable.decode m,?_,?_⟩
  · have e : Primrec fun q : ℕ × α => c.evaln q.1 (Encodable.encode q.2) :=
      Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const c)) (Primrec.encode.comp Primrec.snd))
    exact (Primrec.option_bind e (Primrec.decode.comp Primrec.snd).to₂).to_comp
  · funext a
    refine Part.ext fun s => ?_
    have mono : ∀ {t : σ} {m n : ℕ}, m ≤ n → t ∈ ((c.evaln m (Encodable.encode a)).bind fun m => (Encodable.decode m : Option σ)) →
        t ∈ ((c.evaln n (Encodable.encode a)).bind fun m => (Encodable.decode m : Option σ)) := fun l h => by
      obtain ⟨v,hv,h⟩ := Option.mem_bind_iff.mp h
      exact Option.mem_bind_iff.mpr ⟨v,Nat.Partrec.Code.evaln_mono l hv,h⟩
    refine (Nat.rfindOpt_mono mono).trans ⟨fun ⟨k,h⟩ => ?_,fun h => ?_⟩
    · obtain ⟨v,hv,h⟩ := Option.mem_bind_iff.mp h
      obtain ⟨t,ht,rfl⟩ := key' a v (Nat.Partrec.Code.evaln_sound hv)
      rw [Encodable.encodek] at h
      exact Option.some.inj h ▸ ht
    · obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp ((key a s).mpr h)
      exact ⟨k,Option.mem_bind_iff.mpr ⟨_,hk,Encodable.encodek s⟩⟩

/-! ## 1. The main question -/

/-- The program `f` names the ranks on the tapes of `K`: on every valid tape of `K` with a rank below H it halts with a name of the rank. Nothing is asked for other tapes. -/
def NamesBy (K : Pat → Prop) (f : Pat →. CutAddr) : Prop :=
  ∀ P x, K P → Valid P → HasRankRaw P x → x < height εF → ∃ i ∈ f P, denotesE epsStep i x

/-- Some partial recursive function (`Partrec` of mathlib) names the ranks on `K`. -/
def Names (K : Pat → Prop) : Prop := ∃ f : Pat →. CutAddr, Partrec f ∧ NamesBy K f

/-- **OPEN: the main question.** One partial recursive function takes a tape alone, halts on every valid tape with a rank below H, and returns a name of this rank. -/
def MainQuestion : Prop := Names fun _ => True

/-- **OPEN**: such a function for the tapes of `OrdC`. -/
def NamesC : Prop := Names OrdC
/-- **OPEN**: such a function for the tapes of `OrdA`. -/
def NamesA : Prop := Names Wide.OrdA

theorem Names.mono (h : Names K') (l : ∀ P, K P → K' P) : Names K := h.imp fun _ h => ⟨h.1,fun P x k => h.2 P x (l P k)⟩
theorem main_namesA (h : MainQuestion) : NamesA := h.mono fun _ _ => trivial
theorem namesA_namesC (h : NamesA) : NamesC := h.mono fun _ h => Wide.OrdC.toA h

/-- **The same with budgets**, as the programs of the library are written: a computable `p` with a budget, whose first answer is a name. -/
theorem names_iff : Names K ↔ ∃ p : ℕ → Pat → Option CutAddr, Computable₂ p ∧ NamesBy K (run p) :=
  ⟨fun ⟨_,h,n⟩ => let ⟨p,c,e⟩ := run_onto h; ⟨p,c,e.symm ▸ n⟩,fun ⟨_,h,n⟩ => ⟨_,run_partrec h,n⟩⟩

/-- **Known**: the program `nameCl tabS` of the library names the ranks on the class `NamedC tabS`. (`Names (NamedC tabS)` is `Comp.names_named` in `RoadCrossRootMainComp`.) -/
theorem named_known : NamesBy (NamedC tabS) (run (nameCl tabS)) := fun P x k _ r _ => by
  obtain ⟨N,a⟩ := nameCl_halts tabS_ok k
  obtain ⟨i,m,j,e⟩ := run_spec ⟨N,a N le_rfl⟩
  obtain ⟨_,y,s,d⟩ := nameCl_sound tabS_ok e
  exact ⟨i,m,hasRankRaw_unique s r ▸ d⟩
/-- **Known**: so it does on `OrdK`. -/
theorem ordK_known : NamesBy OrdK (run (nameCl tabS)) := fun P x k => named_known P x k.named

/-- **Without "partial recursive" the question is empty**: some function names the ranks on all tapes. -/
theorem names_trivial : ∃ f : Pat →. CutAddr, NamesBy (fun _ => True) f := by
  classical
  refine ⟨fun P => if h : ∃ i x, HasRankRaw P x ∧ denotesE epsStep i x then Part.some h.choose else Part.none,fun P x _ _ r l => ?_⟩
  obtain ⟨i,d⟩ := (Compose.named_iff epsilon_jump).mpr l
  have h : ∃ i x, HasRankRaw P x ∧ denotesE epsStep i x := ⟨i,x,r,d⟩
  obtain ⟨y,s,e⟩ := h.choose_spec
  exact ⟨h.choose,by simp only [dif_pos h]; exact Part.mem_some _,hasRankRaw_unique s r ▸ e⟩

/-! ## 2. Tapes without a rank -/

/-- All valid tapes of `K` have a rank. -/
def RankedOn (K : Pat → Prop) : Prop := ∀ P, K P → Valid P → Ranked P
/-- **OPEN: every valid tape has a rank.** Known under a strong hypothesis: `allRanked_measure`. -/
def AllRanked : Prop := RankedOn fun _ => True
/-- **OPEN**: a computable test tells the valid tapes with a rank from those without. -/
def RankTest : Prop := ∃ f : Pat → Bool, Computable f ∧ ∀ P, Valid P → (f P = true ↔ Ranked P)

theorem allRanked_iff : AllRanked ↔ ¬ ∃ P, Valid P ∧ ¬ Ranked P := by
  simp only [AllRanked,RankedOn,true_implies,not_exists,not_and,not_not]
theorem AllRanked.test (h : AllRanked) : RankTest := ⟨fun _ => true,Computable.const true,fun P v => ⟨fun _ => h P trivial v,fun _ => rfl⟩⟩
/-- **Known under a hypothesis**: if there is a normal measure on a well-order (as on a measurable cardinal), every valid tape has a rank. -/
theorem allRanked_measure {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (M : SubtleOmega.NormalMeasure Ω) : AllRanked := fun P _ => SubtleOmega.ranked_of_normalMeasure M P
/-- **Known**: the tapes of `OrdA`. -/
theorem ranked_ordA : RankedOn Wide.OrdA := fun _ h _ => (Wide.OrdA.low h).imp fun _ h => h.1
/-- **Known**: at most three rows. -/
theorem ranked_three : RankedOn fun P => P.length ≤ 3 := fun P l v => ranked_ordA P (Wide.OrdC.toA (Count.three_in v l).toK.toC) v

/-! ## 3. Tapes outside the classes -/

/-- The four valid tapes with four rows outside `OrdA` have ranks. **Proved** later: `GeminiCrossRootFourRanked.fourRanked`, by Gemini, second reader N:check-gemini-1; they have rank 0. See also `four_ranks` in `RoadCrossRootLeastFour`. -/
def FourRanked : Prop := RankedOn fun P => P ∈ Count.out4
/-- **OPEN**: among the valid tapes with four rows these four are the only ones outside `OrdA`. -/
def FourExact : Prop := ∀ P, Valid P → P.length = 4 → (¬ Wide.OrdA P ↔ P ∈ Count.out4)
/-- **OPEN**: the search for `OrdA` ends on every valid tape, whether it has a rank or not. -/
def SearchEnds : Prop := ∀ P, Valid P → ∃ N, ∀ k, N ≤ k → (askB Wide.leafA k P).isSome = true

theorem AllRanked.four (h : AllRanked) : FourRanked := fun P _ => h P trivial
theorem AllRanked.search (h : AllRanked) : SearchEnds := fun P v => (askB_halts v (h P trivial v)).up
/-- **Known**: it ends on every valid tape with a rank, and an answer is right. -/
theorem search_known (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askB Wide.leafA k P).isSome = true := (askB_halts v r).up
theorem search_right {b : Bool} (h : askB Wide.leafA k P = some b) : b = true ↔ Wide.OrdA P := by
  cases b with
  | true => exact ⟨fun _ => Wide.clsA_iff.mp (askB_in k h),fun _ => rfl⟩
  | false => exact ⟨(fun c => Bool.noConfusion c),fun c => absurd h (askB_cls (Wide.clsA_iff.mpr c) k)⟩
/-- **What is left of `FourExact`**: 14 listed tapes. -/
theorem fourExact_iff : FourExact ↔ ∀ P ∈ Count.long4++Count.open4, Wide.OrdA P := by
  have d : (Count.long4++Count.open4).all (fun P => OmegaLinedSeeds.patternSyntax P && decide (P.length = 4) && decide (P ∉ Count.out4)) = true := by decide +kernel
  constructor
  · intro h P m
    have a := List.all_eq_true.mp d P m
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    by_contra c
    exact a.2 ((h P (valid_iff_syntax.mpr a.1.1) a.1.2).mp c)
  · intro h P v l
    refine ⟨fun c => ?_,fun m => (Count.four_out m).2.2⟩
    rcases Count.four_rows v l with o|m|m
    · exact absurd (Wide.OrdC.toA o.toK.toC) c
    · exact m
    · exact absurd (h P m) c

/-! ## 4. Comparison in the largest classes -/

/-- The comparison `cmpC` answers for all pairs of tapes of `K`. -/
def CompareOn (K : Pat → Prop) : Prop := ∀ P Q, K P → K Q → ∃ f, (cmpC tabS f P Q).isSome = true
/-- It answers for all pairs of tapes of `OrdC`. **Refuted** later: `GeminiCrossRootCompareGap.not_compareC`, by Gemini, second reader N:check-compare-gap. So a theorem with this hypothesis says nothing, as `compareC_implies_namesC` in `GeminiCrossRootNamesBridge`. The refutation is about this program with the table `tabS`; whether another program compares all pairs is the same question as `NamesC` (`namesC_iff_comparesOn` there), and open. -/
def CompareC : Prop := CompareOn OrdC
/-- The comparison `cmpJ` answers for all pairs of tapes of `OrdA`. **Refuted** later: `GeminiCrossRootCompareGap.not_compareA`, by Gemini, second reader N:check-compare-gap. So `compareA_implies_namesA` and `compareA_implies_names_ordW` in `GeminiCrossRootNamesBridge` have a false hypothesis. For other programs see `CompareC`; the question is `NamesA`. -/
def CompareA : Prop := ∀ P Q, Wide.OrdA P → Wide.OrdA Q → ∃ f, (Wide.cmpJ tabS f P Q).isSome = true

/-- **Known**: `OrdP`, and the tapes with a name (so `OrdK`). -/
theorem compare_ordP : CompareOn OrdP := fun _ _ p q => (cmpC_iff tabS_ok).mpr (.inr (.inl ⟨p.hasT,q.hasT⟩))
theorem compare_named : CompareOn (NamedC tabS) := fun _ _ p q => (cmpC_iff tabS_ok).mpr (.inl ⟨p.hasN tabS_ok,q.hasN tabS_ok⟩)
theorem compare_ordK : CompareOn OrdK := fun P Q p q => compare_named P Q p.named q.named
/-- **Known**: `cmpJ` answers for all pairs of tapes of `OrdW`. -/
theorem compare_ordW (p : Wide.OrdW P) (q : Wide.OrdW Q) : ∃ f, (Wide.cmpJ tabS f P Q).isSome = true := Wide.cmpJ_iff.mpr (.inl ⟨p,q⟩)
/-- What `CompareC` needs beyond the known cases: a tape without a name against one without a term, and no tape with both between them. This fails, see `CompareC`. -/
theorem compareC_iff : CompareC ↔ ∀ P Q, OrdC P → OrdC Q → (HasN tabS P ∧ HasN tabS Q) ∨ (HasT P ∧ HasT Q) ∨ MidT tabS P Q ∨ MidT tabS Q P :=
  forall₄_congr fun _ _ _ _ => cmpC_iff tabS_ok

/-! ## 5. The class `RestK` -/

/-- A computable test decides `RestK` on the valid tapes of `K` with a rank. -/
def RestTest (K : Pat → Prop) : Prop := ∃ f : Pat → Bool, Computable f ∧ ∀ P, K P → Valid P → Ranked P → (f P = true ↔ RestK P)
/-- **PROVED** (`GeminiCrossRootRestDecided.restDecided`, by Gemini, statement checked, N:integrate-gemini-1; for all tapes: `restK_computable`): a computable test decides `RestK` on the valid tapes with a rank. (A program in Lean that decides `RestK` is `GeminiCrossRootRestDecide3.decRestK`, by Gemini, statement read by N:rest-computable.) -/
def RestDecided : Prop := RestTest fun _ => True
/-- **Known**, by definition of `RestK`: on the tapes that do not fall under rule 4 the answer is no. -/
theorem rest_known : RestTest fun P => Raw.case P ≠ .limit := ⟨fun _ => false,Computable.const false,fun _ c _ _ => ⟨(fun h => Bool.noConfusion h),fun h => absurd h.1 c⟩⟩
/-- `RestK` is not empty. -/
theorem rest_some : ∃ P, RestK P := ⟨_,innT_rest⟩

/-! ## 6. Epsilon numbers -/

/-- Every epsilon number of `K` is the rank of a block. -/
def EpsBlocks (K : O → Prop) : Prop := ∀ a, K (ε_ a) → ∃ U, Block U (ε_ a)
/-- Every epsilon number from C on and below H is the rank of a block. **Proved** later: `GeminiCrossRootEpsBlocks.blocksAbove`, by Gemini, second reader N:eps-block-next. A computable list of such blocks: `epsTab_spec` in `RoadCrossRootEpsTabComp`. -/
def BlocksAbove : Prop := EpsBlocks fun e => coreBound ≤ e ∧ e < height εF
/-- **Known**: the ranks of the well-formed descriptions. -/
theorem blocks_desc : EpsBlocks fun e => ∃ D : Desc, D.Ok ∧ D.rank = e := fun _ ⟨_,ok,e⟩ => ⟨_,e ▸ (tapeW_reads ok).block⟩
/-- **Known**: the ranks of the tapes `T_n` of the chain. -/
theorem blocks_chain : EpsBlocks fun e => ∃ n, Calc.zr εF (n+1) = e := fun _ ⟨n,e⟩ => ⟨_,e ▸ Calc.pb_block epsilon_jump n⟩

/-! ## 7. Running time -/

/-- **OPEN**: a computable function of the number of rows bounds the depth that the search for `OrdZ` needs on valid tapes with a rank. (Not a question about size only: if all valid tapes have ranks, a search finds such a bound, `Comp.depth_ranked` in `RoadCrossRootMainComp`. A bound in closed form is not known either.) -/
def DepthByRows : Prop := ∃ b : ℕ → ℕ, Computable b ∧ ∀ P, Valid P → Ranked P → ∀ k, b P.length ≤ k → (askF k P).isSome = true
/-- **OPEN**: a computable function of the tape does. -/
def DepthByTape : Prop := ∃ b : Pat → ℕ, Computable b ∧ ∀ P, Valid P → Ranked P → ∀ k, b P ≤ k → (askF k P).isSome = true
theorem DepthByRows.tape (h : DepthByRows) : DepthByTape := by
  obtain ⟨b,c,h⟩ := h
  exact ⟨fun P => b P.length,c.comp Computable.list_length,h⟩
/-- **Without "computable" there is such a bound.** -/
theorem depth_trivial : ∃ b : Pat → ℕ, ∀ P, Valid P → Ranked P → ∀ k, b P ≤ k → (askF k P).isSome = true := by
  classical
  refine ⟨fun P => if h : Valid P ∧ Ranked P then (askF_halts h.1 h.2).up.choose else 0,fun P v r k l => ?_⟩
  simp only [dif_pos (And.intro v r)] at l
  exact (askF_halts v r).up.choose_spec k l

/-! ## 8. Least numbers of rows -/

/-- `m` is the least number of rows of a tape of `C` with the rank `x`. -/
def Least (C : Pat → Prop) (x : O) (m : ℕ) : Prop := IsLeast {m | ∃ P, C P ∧ HasRankRaw P x ∧ P.length = m} m
/-- `f` returns, on a tape of `C` with a rank, the least number of rows of a tape of `C` with this rank. -/
def LeastBy (C : Pat → Prop) (f : Pat →. ℕ) : Prop := ∀ P x, C P → HasRankRaw P x → ∃ m ∈ f P, Least C x m
/-- **OPEN**: a partial recursive function computes least numbers of rows in the joint class. -/
def LeastJoint : Prop := ∃ f, Partrec f ∧ LeastBy OrdZ f
/-- **OPEN**: a partial recursive function computes them among all valid tapes. -/
def LeastAll : Prop := ∃ f, Partrec f ∧ LeastBy Valid f
/-- **Known**: in the recursive class the program `canonS` gives a shortest tape. -/
theorem least_class : LeastBy TreeIn fun P => Part.ofOption ((canonS P).map List.length) := fun P x t r => by
  obtain ⟨Q,h⟩ := Option.isSome_iff_exists.mp ((Main.shortest_total P).mpr t)
  obtain ⟨q,y,a,b⟩ := Main.shortest_sound h
  refine ⟨Q.length,by simp [h],⟨Q,q,hasRankRaw_unique a r ▸ b,rfl⟩,?_⟩
  rintro _ ⟨R,c,s,rfl⟩
  exact Main.shortest_in_class h c r s
/-- **Known**: among the tapes of the chain cones the least number is `rowsC`, at every rank below H. -/
theorem least_cone (u : CNam) : Least (fun P => ∃ i, Reaches (family epsStep i) P) u.ord (CNam.rowsC u) := by
  obtain ⟨⟨c,r,l⟩,h⟩ := Main.rows_least_name u
  exact ⟨⟨_,c,r,l⟩,by rintro _ ⟨P,⟨i,w⟩,s,rfl⟩; exact h i P w s⟩

/-- 5 is the least number of rows for the rank `ε₀`, among all valid tapes. **Proved** later: `leastEps0` in `RoadCrossRootLeastFour`. -/
def LeastEps0 : Prop := Least Valid ε₀ 5
/-- 5 is the least number for `ε₀` in the joint class. **Proved** later: `jointEps0` in `RoadCrossRootLeastFour`. -/
def JointEps0 : Prop := Least OrdZ ε₀ 5
theorem leastEps0_iff : LeastEps0 ↔ ∀ P, Valid P → P.length ≤ 4 → ¬ HasRankRaw P ε₀ :=
  ⟨fun h P v l r => by have := h.2 ⟨P,v,r,rfl⟩; omega,
    fun h => ⟨⟨_,seed_shorter.1,seed_shorter.2.2.1,seed_shorter.2.2.2.2.1⟩,by rintro _ ⟨P,v,r,rfl⟩; by_contra c; exact h P v (by omega) r⟩⟩
theorem LeastEps0.joint (h : LeastEps0) : JointEps0 :=
  ⟨⟨_,seed_joint.1,seed_joint.2.1,seed_joint.2.2.1⟩,by rintro _ ⟨P,z,r,rfl⟩; exact h.2 ⟨P,z.valid,r,rfl⟩⟩

/-- A lower bound on `K`: at a rank `ε_f` of the recursive class with least number `L = 6 + wN eC f ≥ 14` there, every valid tape of `K` has at least `(L+16)/3` rows. -/
def ThirdOn (K : Pat → Prop) : Prop := ∀ f : NONote, Att (.low f) → 8 ≤ wN eC f.1 → ∀ P, K P → Valid P → HasRankRaw P (ε_ f.repr) → 6+wN eC f.1+16 ≤ 3*P.length
/-- **OPEN**: this bound holds in the joint class. Settled later with a weaker constant for one call: if one call with one result leads from a valid tape with `p` rows and rank `ε_f` to a tape of the recursive class,
flat or not, then `L+7 ≤ 3p` (`one_call` in `RoadCrossRootThirdCallRows`). For one call the exact form `L+16 ≤ 3p` is proved for every `L ≥ 14` but `L = 15`
(Gemini, `third_one_call_ge_14_ne_15` in `GeminiCrossRootThirdCallExact`); open are one call for `L = 15`, and two or more calls to a tape that is not flat. -/
def ThirdJoint : Prop := ThirdOn OrdZ
/-- **OPEN**: it holds for all valid tapes. Nothing here speaks for or against it. -/
def ThirdAll : Prop := ThirdOn fun _ => True
theorem ThirdAll.joint (h : ThirdAll) : ThirdJoint := fun f a b P _ => h f a b P trivial
/-- **Known** (`calls_third`): tapes that are stable without their last row and lead by calls with one result to a flat tape of the recursive class. -/
theorem third_calls : ThirdOn fun P => Stable P.dropLast ∧ ∃ Q, Relation.ReflTransGen Calc.Unary P Q ∧ TreeIn Q ∧ FlatTape Q :=
  fun _ a b _ ⟨s,_,c,t,fl⟩ v r => calls_third a b v s r c t fl
/-- **Known**: the recursive class itself. -/
theorem third_class : ThirdOn TreeIn := fun f a b P t _ r => by
  obtain ⟨Q,_,_,_,l,h⟩ := class_flat a
  have := h P t r
  omega
/-- **Known**: the tapes of the chain cones, for `f < ω^ω`; there even the bound `L`. -/
theorem least_low {f : NONote} (l : f.repr < (ω:O)^(ω:O)) (w : Reaches (family epsStep n) P) (r : HasRankRaw P (ε_ f.repr)) : 6+wN eC f.1 ≤ P.length := by
  obtain ⟨Q,_,_,_,e,h⟩ := class_flat (f:=f) (.inl l)
  obtain ⟨a,b,_⟩ := class_least l
  exact e ▸ (h _ a b).trans (family_eps epsilon_jump l w r)
end LogicUnity.CrossRepo.RoadCrossRoot.Open
