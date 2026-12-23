import LogicUnity.CrossRepo.RoadCrossRootLeafNamed

/-!
# CROSS-ROOT: the budget-free class is the old class

* **`expo_assembled`**: a block that the exponent reader accepts at any depth is `Assembled`, if the
  leaf reader accepts only assembled blocks. `none_assembled`, `path_assembled`: the two leaf
  readers do. The rank of a digit read without leaves is below `powerLimit`, hence so is the rank
  of a block read by `pathLeaf`.
* `expo_iff`: with `pathLeaf` at a computed budget it accepts exactly the assembled blocks.
  `decAssembled`: so `∃ x, Assembled U x` is decidable, for every `U`.
* `leafF_iff`: the leaf reader accepts `P` iff `P` is `Clear`, or over a tree, or over an assembled
  block.
* **`ordL_iff : OrdL P ↔ OrdZ P`**. Hence `readF_iffZ`, `cmpF_classZ`, **`decRankedZ`**, `cmpZL`,
  `cmpZL_spec` for `OrdZ`.
* `ordZ_iff`: the old reader `ordZ` answers at some budget and depth exactly on `OrdZ`.
  `OrdZ.joint`: `OrdZ` lies in the class `JointInput WideZ` of the names; `OrdZ.name`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo pathLeaf readName cutAt pureAlt selfAlt nextAlt
  indexTm eps_fix val_atom nat_val orElse_cases scoreTm_reads expo_reads none_sound readName_sound)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain Clear)
variable {U V W P Q : Pat} {x y : O} {k n : ℕ}

/-- `U` is an assembled block. -/
def Asm (U : Pat) : Prop := ∃ x, Assembled U x

theorem Asm.nil : Asm [] :=
  ⟨1,.pure Product.unit.linked Product.unit.root.valid
    (by unfold RawNodeProjection.Pure; decide) Product.unit.rank⟩

theorem Asm.zero : Asm rootZero := by
  refine ⟨_,.path (n:=0) rootZero_block.linked ?_ rootZero_block.rank
    (base_step.normal.strictMono indexLimit.pos)⟩
  exact reach_pre (rootAt epsilon_jump 0).1
    (show stem++rootZero <+: stem++(factorRows++_) from
      ⟨[([5,6,7,8],1),nodeRow 6 8]++largeRows (lifted epsStep 0) (slot factorRows),rfl⟩)
    (by decide)

theorem cutAt_asm {rec : Pat → Option Compose.Tm} {A : Compose.Tm}
    (r : ∀ {U A}, rec U = some A → Compose.Tm.Reads U A) (s : ∀ {U A}, rec U = some A → Asm U)
    {i : ℕ} (h : cutAt rec U i = some A) : Asm U := by
  unfold Compose.Tm.cutAt at h
  dsimp only at h
  split at h
  next c =>
    have vp : 0 < (U.take i).length := by rw [List.length_take]; omega
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · split at h
        next e =>
          obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B,q,_⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,a⟩ := s p
          obtain ⟨_,b⟩ := s q
          rw [e]; exact ⟨_,a.mul b⟩
        next => cases h
      · split at h
        next e =>
          obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B,q,_⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,a⟩ := s p
          obtain ⟨_,b⟩ := s q
          rw [e]; exact ⟨_,a.pow b vp⟩
        next => cases h
    · split at h
      next e =>
        obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B,q,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x,a⟩ := s p
        obtain ⟨y,b⟩ := s q
        have ra := r p
        have rb := r q
        unfold Compose.Tm.indexTm at h
        split at h
        next f m hn _ =>
          have hx := hasRankRaw_unique a.block.rank ra.2.rank
          rw [val_atom,eps_fix] at hx
          have hy := hasRankRaw_unique b.block.rank rb.2.rank
          rw [nat_val hn] at hy
          subst hx
          rw [e]
          refine ⟨_,a.index b ?_⟩
          rw [hy]
          exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)
        next => cases h
      next => cases h
  next => cases h

/-- **A block that is read is assembled**, if this holds for the leaves. -/
theorem expo_assembled {leaf : Pat → Option Compose.Tm}
    (r : ∀ {U A}, leaf U = some A → Compose.Tm.Reads U A) (s : ∀ {U A}, leaf U = some A → Asm U) :
    ∀ k {U A}, expo leaf k U = some A → Asm U
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @expo_assembled leaf r s k
    unfold Compose.Tm.expo at h
    split at h
    next e => subst e; exact .nil
    split at h
    next e => subst e; exact .zero
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold Compose.Tm.pureAlt at h
            split at h
            next e =>
              obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
              obtain ⟨v,p⟩ := pureOK_iff.mp b
              obtain ⟨B,_,w⟩ := scoreTm_reads (links_iff.mp a) v p
              exact ⟨_,.pure (links_iff.mp a) v p w.2.rank⟩
            next => cases h
          · unfold Compose.Tm.selfAlt at h
            split at h
            next e =>
              obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨_,a⟩ := ih p
              rw [e.2]; exact ⟨_,a.diag (List.length_pos_iff.mpr e.1)⟩
            next => cases h
        · unfold Compose.Tm.nextAlt at h
          split at h
          next e =>
            obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨_,a⟩ := ih p
            rw [e.2]; exact ⟨_,a.next (List.length_pos_iff.mpr e.1)⟩
          next => cases h
      · obtain ⟨i,h⟩ := firstSome_some h
        exact cutAt_asm (fun h => expo_reads r k h) (fun h => ih h) h
    · exact s h

theorem none_assembled {A : Compose.Tm} (h : expo (fun _ => none) k U = some A) : Asm U :=
  expo_assembled (fun h => none_sound h) (fun h => by cases h) k h

/-- The exponent read from a name is below `powerLimit`, with its power of ω. -/
theorem readName_low {i : CutAddr} {A : Compose.Tm} (h : readName epsStep n i = some A) :
    (ω:O)^A.val < powerLimit := by
  unfold Compose.Tm.readName at h
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next X _ _ _ =>
    obtain ⟨x,a⟩ := none_assembled h
    have rd := expo_reads (fun h => none_sound h) _ h
    rw [hasRankRaw_unique rd.2.rank a.block.rank]
    exact a.bound

/-- **A block read by `pathLeaf` is assembled.** -/
theorem path_assembled {A : Compose.Tm} (h : pathLeaf epsStep n U = some A) : Asm U := by
  have rd := Compose.Tm.pathLeaf_sound epsilon_jump n h
  unfold Compose.Tm.pathLeaf at h
  split at h
  next a =>
    obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,q⟩ := (endpointE_iff epsilon_jump).mp ⟨n,i,e⟩
    exact ⟨_,.path (links_iff.mp a) q rd.2.rank (readName_low h)⟩
  next => cases h

/-- **The exponent reader accepts exactly the assembled blocks**, at a computed budget. -/
theorem expo_iff (U : Pat) :
    (expo (pathLeaf epsStep (rowsFuel U.length)) (U.length+1) U).isSome = true ↔
      ∃ x, Assembled U x := by
  constructor
  · intro h
    obtain ⟨A,h⟩ := Option.isSome_iff_exists.mp h
    exact expo_assembled (fun h => Compose.Tm.pathLeaf_sound epsilon_jump _ h)
      (fun h => path_assembled h) _ h
  · rintro ⟨x,_,hb,_⟩
    obtain ⟨N,f⟩ := Compose.Tm.builds_ex hb
    obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (f N le_rfl _ (Nat.lt_succ_self _))
    rw [expo_enough N U.length _ _ _ le_rfl e]
    rfl

/-- **Assembled blocks are decidable**, by one run without a budget. -/
def decAssembled (U : Pat) : Decidable (∃ x, Assembled U x) :=
  decidable_of_iff ((expo (pathQ (rowsFuel U.length)) (U.length+1) U).isSome = true)
    (by rw [pathQ_eq]; exact expo_iff U)

/-! ## The two classes -/

/-- **What the leaf reader accepts.** -/
theorem leafF_iff : (leafF P).isSome = true ↔
    (Valid P ∧ Clear P) ∨ ∃ U, P = stem ++ U ∧ (TreeBase U ∨ ∃ x, Assembled U x) := by
  constructor
  · intro h
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    unfold leafF at h
    rcases orElse_split h with h|h
    · obtain ⟨m,e,_⟩ := Option.map_eq_some_iff.mp h
      exact .inl ((noteFor_domain P).mp (by rw [e]; rfl))
    · split at h
      next c =>
        refine .inr ⟨P.drop 3,c,?_⟩
        rcases orElse_split h with h|h
        · obtain ⟨D,e,_⟩ := Option.map_eq_some_iff.mp h
          exact .inl ((descT_class _).mp (by rw [e]; rfl))
        · obtain ⟨A,e,_⟩ := Option.map_eq_some_iff.mp h
          rw [pathQ_eq] at e
          exact .inr ((expo_iff _).mp (by rw [e]; rfl))
      next => cases h
  · rintro (⟨v,c⟩|⟨U,rfl,h|⟨x,h⟩⟩)
    · exact leafF_clear v c
    · exact leafF_base h
    · exact leafF_block h

theorem OrdL.toZ (h : OrdL P) : OrdZ P := by
  induction h with
  | leaf h =>
    rcases leafF_iff.mp h with ⟨v,c⟩|⟨U,rfl,h|⟨x,h⟩⟩
    · exact .clear v c
    · exact .base h
    · exact .block h
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-- **The class of the budget-free reader is `OrdZ`.** -/
theorem ordL_iff : OrdL P ↔ OrdZ P := ⟨OrdL.toZ,OrdZ.toL⟩

/-- The search says yes exactly on `OrdZ`. -/
theorem readF_iffZ (h : Ends P) : (readF P h).isSome = true ↔ OrdZ P := (readF_iff h).trans ordL_iff

theorem cmpF_classZ (h : Ends P) (k : Ends Q) : (cmpF P Q h k).isSome = true ↔ OrdZ P ∧ OrdZ Q := by
  rw [cmpF_class,ordL_iff,ordL_iff]

/-- `OrdZ` is decided wherever the search ends. -/
def decOrdZ (h : Ends P) : Decidable (OrdZ P) := decidable_of_iff _ (readF_iffZ h)

/-- **`OrdZ` is decidable on valid ranked tapes.** -/
def decRankedZ (v : Valid P) (r : Ranked P) : Decidable (OrdZ P) := decOrdZ (ends_ranked v r)

/-- The total comparison on `OrdZ`, without a budget. -/
def cmpZL (P Q : Pat) (p : OrdZ P) (q : OrdZ Q) : Ordering := cmpL P Q p.toL q.toL

theorem cmpZL_spec (p : OrdZ P) (q : OrdZ Q) :
    ∃ a b, HasRankRaw P a ∧ HasRankRaw Q b ∧ (cmpZL P Q p q).Compares a b := cmpL_spec _ _

/-! ## The old reader and the names -/

theorem treeG_base {D : Desc} (h : treeG n U = some D) : TreeBase U := by
  rcases orElse_split h with h|h
  · obtain ⟨s,e,h⟩ := treeF_tree h
    exact ⟨s,e,by rw [h]; rfl⟩
  · obtain ⟨s,_,e,h⟩ := (treeD_iff _ _ _).mp h
    exact ⟨s,e,by rw [h]; rfl⟩

theorem leafZ_in {t : Ot} (h : leafZ n P = some t) : OrdZ P := by
  unfold leafZ at h
  rcases orElse_split h with h|h
  · obtain ⟨m,e,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,c⟩ := (noteFor_domain P).mp (by rw [e]; rfl)
    exact .clear v c
  · split at h
    next c =>
      rw [c]
      rcases orElse_split h with h|h
      · obtain ⟨D,e,_⟩ := Option.map_eq_some_iff.mp h
        exact .base (treeG_base e)
      · obtain ⟨A,e,_⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨x,a⟩ := expo_assembled (fun h => Compose.Tm.pathLeaf_sound epsilon_jump _ h)
          (fun h => path_assembled h) _ e
        exact .block a
    next => cases h

/-- The old reader answers only in its class, at every budget and depth. -/
theorem ordZ_in : ∀ (k : ℕ) {P : Pat} {t : Ot}, ordZ n k P = some t → OrdZ P
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have ih := @ordZ_in k
    have V := (ordZ_sound _ h).valid
    unfold ordZ at h
    rw [if_pos (valid_iff_syntax.mp V)] at h
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · exact leafZ_in h
        · unfold omegaO at h
          dsimp only at h
          split at h
          next c =>
            obtain ⟨e,s,d,l⟩ := c
            obtain ⟨u,p,_⟩ := Option.map_eq_some_iff.mp h
            have i := ih p
            rw [e]
            exact .times i ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d) l
          next => cases h
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumO at h
        dsimp only at h
        split at h
        next c =>
          obtain ⟨_,e,s,d⟩ := c
          obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨v,q,_⟩ := Option.map_eq_some_iff.mp h
          have i := ih p
          rw [e]
          exact .add i (ih q) ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d)
        next => cases h
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,p,_⟩ := Option.map_eq_some_iff.mp h
      exact .back (ih p) V (Compose.childOf_iff.mp c)

/-- **The old reader answers at some budget and depth exactly on `OrdZ`.** -/
theorem ordZ_iff : (∃ n k, (ordZ n k P).isSome = true) ↔ OrdZ P := by
  constructor
  · rintro ⟨n,k,h⟩
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    exact ordZ_in k h
  · intro h
    obtain ⟨N,h⟩ := h.ready
    exact ⟨N,N,h N le_rfl N le_rfl⟩

/-- **`OrdZ` lies in the class of the names**, `JointInput WideZ`. -/
theorem OrdZ.joint (h : OrdZ P) : Joint.JointInput Joint.WideZ P := by
  induction h with
  | base h => exact .extra (OrdZ.base h).valid (.inr ⟨_,rfl,h⟩)
  | block h => exact .block h
  | clear v c => exact .extra v (.inl (.inl (.inl (.inr (.inl c)))))
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-- **A name of the rank of every tape of `OrdZ` below the height**, without a budget. -/
theorem OrdZ.name (h : OrdZ P) (t : Calc.Target P x) :
    denotesE epsStep (Joint.nameL P (Joint.nameZ_some h.joint t)) x := Joint.nameL_spec h.joint t

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expo_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordL_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.expo_assembled
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.path_assembled
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decAssembled
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafF_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readF_iffZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpF_classZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decRankedZ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpZL_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordZ_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ordZ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdZ.name
