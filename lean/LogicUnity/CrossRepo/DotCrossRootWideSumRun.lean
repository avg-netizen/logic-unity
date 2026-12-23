import LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
import LogicUnity.CrossRepo.DotCrossRootWideSeamRun
import R1Calculator.Ordinal
import LogicUnity.CrossRepo.DotCrossRootZetaNames
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSumRun
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}

abbrev U := DotCrossRootWideSeamRun.B

def D : Pat := [([0,2,3,4],1),nodeRow 0 4,nodeRow 4 5]
def P : Pat := inflate U D
theorem vD : Valid (base++D) := valid_iff_syntax.mpr (by decide)
theorem clD : Clear (base++D) := (noMOK_iff _ vD).mp (by decide)
theorem outsideWide : ¬WideBody D := by
  intro w
  have e := w ([0,2,3,4],1) (by decide)
  cases e with
  | active h => exact (by decide : ¬ 3≤cutLo ([0,2,3,4],1)) h.cut

theorem selectedU : prefixFor U D=U := by simp [prefixFor,(noMOK_iff _ vD).mpr clD]

theorem P_in : JointInput (Level 1) P := by
  have b : JointInput (Level 0) (prefixFor U D) := selectedU.symm ▸ DotCrossRootWideSeamRun.raw_in
  have d : JointInput (Level 0) (base++D) := .extra vD (.inr (.inl clD))
  exact .extra (inflate_valid DotCrossRootWideSeamRun.vB vD)
    (.inr (.inr ⟨U,D,rfl,DotCrossRootWideSeamRun.vB,vD,.inl clD,by decide,by decide,b,d⟩))

theorem epsilon_add_bound {a b : O} (p : a<ε₀) (q : b<ε₀) : a+b<ε₀ := by
  have h := isPrincipal_add_omega0_opow ε₀
  rw [omega0_opow_epsilon] at h
  exact h p q

theorem P_target : ∃ x,Target P x := by
  have vx : Valid DotCrossRootWideSeamRun.X := valid_iff_syntax.mpr (by decide)
  have cx : Clear DotCrossRootWideSeamRun.X := (noMOK_iff _ vx).mp (by decide)
  have hr := rawNote_exact vx cx
  have hb : HasRankRaw U (rawNote DotCrossRootWideSeamRun.X).repr :=
    .trans (by decide) (by decide) hr
  have q := rawNote_exact vD clD
  have r := clear_context_rank DotCrossRootWideSeamRun.vB vD clD hb q
  have l := epsilon_add_bound (clear_below_epsilon vx cx hr) (clear_below_epsilon vD clD q)
  exact ⟨_,P_in.valid,r,(l.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem P_total : ∃ N,∀ f,N≤f→(nameSum f P).isSome=true := by
  obtain ⟨x,t⟩ := P_target
  obtain ⟨N,h⟩ := nameSumWith_total allC_sound allC_settles P_in t
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

-- The old sum guard rejects exactly this cut, while the new clause
-- executes on a non-Wide clear body over an unstable prefix.
theorem old_sum_reject (rec : Pat→Option CutAddr) (f : ℕ) :
    sumAt rec f P U.length=none := by
  unfold sumAt
  dsimp only
  split
  · rename_i h
    have q := h.2.2.1
    rw [show stableOK (P.take U.length)=false by decide] at q
    contradiction
  · rfl

#eval (sumNew (compJ allC 16 5) 16 P U.length).isSome
#eval (nameSum 16 P).isSome

/-! The M-bearing side must choose the completed-prefix rank.
This example uses an earlier exact rank-shift witness; the suffix
has positive finite rank and really includes non-isolated rows. -/
def pre : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,nodeRow 5 7,nodeRow 0 8,nodeRow 6 9]
def V : Pat := pre++[([3,4,9,10,11],2)]
def Vcanon : Pat := pre++[([3,4,6,9,10,11],3),([3,4,6,9,10,11,12],3)]
def Veven : Pat := Vcanon.dropLast
def Vout : Pat := pre++[nodeRow 0 10,nodeRow 0 11,nodeRow 0 12,nodeRow 11 13,nodeRow 0 14]
def COut : Pat := pre++[nodeRow 0 10,nodeRow 0 11]
theorem vV : Valid V := valid_iff_syntax.mpr (by decide)

def E : Pat := [nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,([1,2,3,5,6,7,8],3)]
def F : Pat := base++E
def G : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,
  ([0,5,6,7,8],2),([0,5,6,8,9],2)]
def Q : Pat := inflate V E

theorem vF : Valid F := valid_iff_syntax.mpr (by decide)
theorem nonclearF : ¬Clear F := fun h=>h F (.refl _) (by decide)
theorem wE : WideBody E := (wideOK_iff vF).mp (by decide)
theorem vc : canonical V=Vcanon := by decide

theorem prefixQ : prefixFor V E=Vcanon := by
  have n : noMOK F=false := by decide
  simp only [prefixFor,show base++E=F from rfl,n,Bool.false_eq_true,if_false,vc]

theorem rank_skew : ∃ a b : O,HasRankRaw Vcanon a∧HasRankRaw V b∧a<b := by
  have vx : Valid Vout := valid_iff_syntax.mpr (by decide)
  have vy : Valid COut := valid_iff_syntax.mpr (by decide)
  have cx : Clear Vout := (noMOK_iff _ vx).mp (by decide)
  have cy : Clear COut := (noMOK_iff _ vy).mp (by decide)
  have rx := rawNote_exact vx cx
  have ry := rawNote_exact vy cy
  have rb : HasRankRaw V (rawNote Vout).repr := .trans (by decide) (by decide) rx
  have ra : HasRankRaw Vcanon (rawNote COut).repr :=
    .del (by decide) (.trans (by decide) (by decide) ry)
  have h := NONote.cmp_compares (rawNote COut) (rawNote Vout)
  rw [show NONote.cmp (rawNote COut) (rawNote Vout)=.lt by decide] at h
  exact ⟨_,_,ra,rb,h⟩

theorem finite4_endpoint : R1Calculator.endpoint (NONote.ofNat 4).val=(NONote.ofNat 4).val := by decide
theorem finite4_reject5 : R1Calculator.intervalCheck (NONote.ofNat 4) (NONote.ofNat 5)=false := by decide

theorem finite_suffix : ∃ n : ℕ,HasRankRaw F (n:O) := by
  have vg : Valid G := valid_iff_syntax.mpr (by decide)
  have cg : Clear G := (noMOK_iff _ vg).mp (by decide)
  have rg := rawNote_exact vg cg
  have eq : rawNote G=NONote.ofNat 4 := by decide
  have e : (NONote.ofNat 4).repr=(4:O) := by change (ONote.ofNat 4).repr=(4:O);exact ONote.repr_ofNat 4
  have r : HasRankRaw G (4:O) := by rwa [eq,e] at rg
  have m : M F=some G := by decide
  exact ⟨4,.trans (by decide) m (by simpa using r)⟩

/-- The old raw-prefix additive prediction really is false, even
though the suffix is closed under the enlarged seam transport. -/
theorem raw_prefix_addition_fails :
    ∃ a b : O,∃ n : ℕ,HasRankRaw V b ∧ HasRankRaw (canonical V) a ∧
      HasRankRaw F (n:O) ∧ HasRankRaw Q (a+(n:O)) ∧
      a+(n:O)<b+(n:O) := by
  obtain ⟨a,b,ha,hb,lt⟩ := rank_skew
  obtain ⟨n,hn⟩ := finite_suffix
  have e : ∀ m : ℕ,a+(m:O)<b+(m:O) := by
    intro m
    induction m with
    | zero => simpa using lt
    | succ m ih => rw [Nat.cast_succ,←add_assoc,←add_assoc];exact (Order.add_one_le_iff.mpr ih).trans_lt (lt_add_one _)
  exact ⟨a,b,n,hb,vc.symm ▸ ha,hn,
    sum_rank_new vV vF (.inr wE) (prefixQ.symm ▸ ha) hn,e n⟩

theorem Q_in : JointInput (Level 1) Q := by
  have y : JointInput WideG COut :=
    .extra (valid_iff_syntax.mpr (by decide)) (.inr (.inl ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide))))
  have z := JointInput.back y (valid_iff_syntax.mpr (by decide)) (by decide : Unary Veven COut)
  have c := JointInput.back z (valid_iff_syntax.mpr (by decide)) (by decide : Unary Vcanon Veven)
  have g : JointInput WideG G :=
    .extra (valid_iff_syntax.mpr (by decide)) (.inr (.inl ((noMOK_iff _ (valid_iff_syntax.mpr (by decide))).mp (by decide))))
  have f := JointInput.back g vF (by decide : Unary F G)
  exact .extra (inflate_valid vV vF) (.inr (.inr ⟨V,E,rfl,vV,vF,.inr wE,by decide,by decide,prefixQ.symm ▸ c,f⟩))

theorem Q_target : ∃ x,Target Q x := by
  have vy : Valid COut := valid_iff_syntax.mpr (by decide)
  have cy : Clear COut := (noMOK_iff _ vy).mp (by decide)
  have ry := rawNote_exact vy cy
  have ra : HasRankRaw Vcanon (rawNote COut).repr :=
    .del (by decide) (.trans (by decide) (by decide) ry)
  obtain ⟨n,hn⟩ := finite_suffix
  have hr := sum_rank_new vV vF (.inr wE) (prefixQ.symm ▸ ra) hn
  have l := epsilon_add_bound (clear_below_epsilon vy cy ry) ((natCast_lt_omega0 n).trans (omega0_lt_epsilon _))
  exact ⟨_,Q_in.valid,hr,(l.trans (a_lt_zeta 1)).trans (denotesE_lt epsilon_jump zetaAddr_sound)⟩

theorem Q_total : ∃ N,∀ f,N≤f→(nameSum f Q).isSome=true := by
  obtain ⟨x,t⟩ := Q_target
  obtain ⟨N,h⟩ := nameSumWith_total allC_sound allC_settles Q_in t
  exact ⟨N,fun f hf=>Option.isSome_iff_exists.mpr (by obtain ⟨i,e,d⟩ := h f hf;exact ⟨i,e⟩)⟩

#eval (sumNew (compJ allC 16 6) 16 Q V.length).isSome

#print axioms Q_target
#print axioms Q_total
#print axioms finite4_endpoint
#print axioms finite4_reject5
#print axioms outsideWide
#print axioms P_target
#print axioms P_total
#print axioms raw_prefix_addition_fails
end LogicUnity.CrossRepo.DotCrossRootWideSumRun
