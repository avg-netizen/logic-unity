import LogicUnity.CrossRepo.RoadCrossRootSymName
import LogicUnity.CrossRepo.RoadCrossRootSymCode

/-!
# CROSS-ROOT: the joint translator over iterated closings, and a tape that needs it

* `AllW.sym`, `EpsG.sym`, `InnerG.sym`, `InnerW.sym`: the older classes lie in `SymIn`.
* `nameS`: the joint recursion over `symC` and the thirteen older clauses.
* `twice`: a closing row over a closing row. It is outside the closure of `AllW`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

/-! ## The older classes -/

theorem sym_tail {w : Expr} {s : Cnf} (h : SymBase U) (r : Calc.Reads U (.tail w s)) :
    SymIn (stem ++ U) :=
  ⟨U,rfl,h,_,r.block.rank,.inr (tail_ge w s)⟩

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.AllW.sym (h : AllW P) : SymIn P := by
  obtain ⟨U,p,q,e,lp,lq,rfl,r⟩ := h
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp r
  exact sym_tail (.close (.mixed r) e lp lq) ((reads_described k).close e lp lq)

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.EpsG.sym (h : EpsG P) : SymIn P := by
  obtain ⟨U,e,w,rfl,k⟩ := h
  have r : recognized epsStep (stem ++ U) = true := Option.isSome_iff_exists.mpr ⟨w,k⟩
  exact sym_tail (.eps (.mixed r) e) ((reads_described k).eps e)

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.InnerG.sym (h : InnerG P) : SymIn P := by
  obtain ⟨U,w,rfl,k⟩ := h
  have r : recognized epsStep (stem ++ U) = true := Option.isSome_iff_exists.mpr ⟨w,k⟩
  exact sym_tail (U:=innRows U) (.epsInner (.mixed r)) (reads_described k).epsInner

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.InnerW.sym (h : InnerW P) : SymIn P := by
  obtain ⟨U,p,q,lp,lq,rfl,r⟩ := h
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp r
  exact sym_tail (U:=innGRows U p q) (.inner (.mixed r) lp lq) ((reads_described k).inner lp lq)

/-! ## The translator -/

/-- The new clause first, then the thirteen older ones. -/
def bothC : Clause := fun n P => (symC n P).orElse fun _ => ofCode allCode13 n P

theorem bothC_sound : SoundOn Low bothC := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact symC_sound h
  · exact ofCode_sound all_law13 l h

/-- The class of extra leaves. -/
def Wide (P : Pat) : Prop := SymIn P ∨ (Raw.case P = .limit ∧ Covered13 P)

theorem bothC_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ Wide P) bothC := by
  rintro P ⟨v,l,h|⟨c,h⟩⟩
  · obtain ⟨N,a⟩ := symC_settles h
    exact ⟨N,fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N,a⟩ := ofCode_settles all_law13 blind13 (P:=P) ⟨v,l,c,h⟩
    exact ⟨N,fun n hn => orElse_some (a n hn)⟩

def nameS : ℕ → Pat → Option CutAddr := nameJ bothC

/-- **Sound below the height.** -/
theorem nameS_sound {f : ℕ} (l : Low P) (h : nameS f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed bothC_sound l h

/-- **It names every target in the closure of the iterated closings and the older classes.** -/
theorem nameS_total (h : JointInput Wide P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameS fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed bothC_sound bothC_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameS_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-! ## The witness -/

def oneMore (U : Pat) : Pat := closeAt U (gStep .seed .seed (slot U))

def twice : Pat := stem ++ oneMore (oneMore (mRows epsStep))

theorem oneMore_sym (h : SymBase U) : SymBase (oneMore U) :=
  .close (p:=.seed) (q:=.seed) h (.atom none) rfl rfl

theorem m0_eq : M0 = stem ++ oneMore (mRows epsStep) := rfl

theorem mRows_rec : recognized epsStep (stem ++ mRows epsStep) = true := by
  rw [mRows_tape]; decide +kernel

theorem mRows_sym : SymBase (mRows epsStep) := .mixed mRows_rec

theorem twice_sym : SymIn twice := by
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp mRows_rec
  have a := (reads_described k).close (p:=.seed) (q:=.seed) (.atom none) rfl rfl
  have b := a.close (p:=.seed) (q:=.seed) (.atom none) rfl rfl
  exact sym_tail (oneMore_sym (oneMore_sym mRows_sym)) b

theorem twice_joint : JointInput Wide twice := by
  obtain ⟨U,e,h,_⟩ := twice_sym
  obtain ⟨D,r⟩ := h.reads
  exact .extra (e ▸ r.block.root.valid) (.inl twice_sym)

theorem twice_not_all : ¬ AllW twice := by
  rintro ⟨U,p,q,e,_,_,h,r⟩
  have b := congrArg baseOf h
  rw [baseOf_close,twice,show oneMore (oneMore (mRows epsStep)) =
    closeAt (oneMore (mRows epsStep)) (gStep .seed .seed (slot (oneMore (mRows epsStep))))
    from rfl,baseOf_close] at b
  rw [← b,← m0_eq,m0_not_recognized] at r
  cases r

theorem twice_absent {n : ℕ} : ¬ Reaches (family epsStep n) twice := by
  intro r
  obtain ⟨xs,w⟩ := reach_walk r
  have ne : first.rows epsStep ≠ factorRows := by decide +kernel
  refine absent epsilon_jump first first_legal ne w ?_
  rw [← mRows_tape,twice,oneMore,oneMore,closeAt,closeAt]
  exact (List.prefix_append_right_inj stem).mpr
    (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans
      ((List.prefix_append _ _).trans (List.prefix_append _ _)))

/-- Every row after the stem points into the rows after the stem. -/
def backOK (P : Pat) : Bool :=
  (List.range P.length).all fun n => decide (n < 3) ||
    (P.getD n ([],0)).1.any fun y => decide (3 ≤ y ∧ y ≤ n)

/-- A tape with this property splits only at its ends. -/
theorem back_split {P U D : Pat} (ok : backOK P = true) (vU : Valid U) (h : inflate U D = P) :
    U = P ∨ (U = base ∧ base ++ D = P) := by
  rcases D with _|⟨d0,D'⟩
  · left
    simpa [inflate,Lift] using h
  right
  have two : base.length ≤ U.length := vU.starts.length_le
  have b2 : base.length = 2 := rfl
  by_cases n2 : U.length = 2
  · have ub : base = U := vU.starts.eq_of_length_le (by rw [n2,b2])
    subst ub
    refine ⟨rfl,?_⟩
    rw [inflate,show base.length - 2 = 0 from rfl,lift_zero'] at h
    exact h
  · exfalso
    have len : U.length < P.length := by
      have x := congrArg List.length h
      rw [inflate,List.length_append,Lift,List.length_map,List.length_cons] at x
      omega
    have a := List.all_eq_true.mp ok U.length (List.mem_range.mpr len)
    have a := (Bool.or_eq_true_iff.mp a).resolve_left (by simp; omega)
    obtain ⟨y,hy,q⟩ := List.any_eq_true.mp a
    obtain ⟨y3,yn⟩ := of_decide_eq_true q
    have row : P.getD U.length ([],0) = mapRow (sh 3 (U.length - 2)) d0 := by
      rw [← h,inflate,Lift,List.map_cons,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      rfl
    rw [row] at hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    unfold sh at y3 yn
    split_ifs at y3 yn <;> omega

theorem twice_back : backOK twice = true := by decide +kernel
theorem twice_unrec : recognized epsStep twice = false := by decide +kernel
theorem twice_limit : Raw.case twice = .limit := by decide +kernel
theorem twice_unpure : ¬ RawNodeProjection.Pure twice := by
  unfold RawNodeProjection.Pure; decide +kernel
theorem twice_pointer : ((twice.getLast?.map fun r => r.1.getD 3 0) == some 3) = false := by
  decide +kernel

/-- **The tape is outside the closure of the one-function clause.** -/
theorem twice_outside (h : JointInput AllW P) : P ≠ twice := by
  induction h with
  | mixed r => rintro rfl; rw [twice_unrec] at r; cases r
  | path r => rintro rfl; exact twice_absent r
  | pure v q => rintro rfl; exact twice_unpure q
  | @block U x p =>
    intro h
    obtain ⟨V,e,s,z,rz,far⟩ := twice_sym
    obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp mRows_rec
    have a := (reads_described k).close (p:=.seed) (q:=.seed) (.atom none) rfl rfl
    have b := a.close (p:=.seed) (q:=.seed) (.atom none) rfl rfl
    have eq := hasRankRaw_unique (h ▸ p.block.rank) b.block.rank
    exact absurd ((eq ▸ p.bound).trans power_lt_core) (not_lt.mpr (tail_ge _ _))
  | extra _ k => rintro rfl; exact twice_not_all k
  | add u v _ _ p q =>
    intro e
    rcases back_split twice_back u.valid e with h|⟨_,h⟩
    · exact p h
    · exact q h
  | times u _ _ _ p =>
    intro e
    have t := twice_pointer
    rw [← e] at t
    simp [omegaPointer,nodeRow] at t
  | back _ _ w _ =>
    rintro rfl
    rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [twice_limit] at c <;> cases c

/-- **The closure is strictly larger**, on a target below the height. -/
theorem iterated_larger :
    ∃ P x, Target P x ∧ JointInput Wide P ∧ ¬ JointInput AllW P := by
  obtain ⟨N,h⟩ := symC_settles twice_sym
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
  obtain ⟨x,r,d⟩ := symC_sound e
  exact ⟨twice,x,⟨twice_joint.valid,r,denotesE_lt epsilon_jump d⟩,twice_joint,
    fun h => twice_outside h rfl⟩

/-! ## A small base -/

def overZero : Pat := stem ++ oneMore rootZero

theorem zero_small : SymBase rootZero := by
  have p : InPlace (ceilingRows epsStep 0) rootZero :=
    .pre (List.prefix_append ..) (.pre ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩ (.refl _))
  exact .small (.path (n:=0) rootZero_block.linked
    (p.reaches (ceiling_block (support epsilon_jump 0))) rootZero_block.rank
    (epsilon_jump.normal.strictMono (opow_pos _ omega0_pos))) (eps_range _)

/-- **A closing row over the block of rank `ε₀`**: in the class, and not over a Mixed base. -/
theorem overZero_new : SymIn overZero ∧ ¬ AllW overZero := by
  constructor
  · have z : (Desc.low 0).rank = ε₀ := by
      change ε_ (0:NONote).repr = ε_ 0
      rw [show (0:NONote).repr = 0 from ONote.repr_zero]
    have r : Calc.Reads rootZero (.low 0) := ⟨by rw [z]; exact rootZero_block,trivial,by decide⟩
    exact sym_tail (oneMore_sym zero_small)
      (r.close (p:=.seed) (q:=.seed) (.atom none) rfl rfl)
  · rintro ⟨U,p,q,e,_,_,h,r⟩
    have b := congrArg baseOf h
    rw [baseOf_close,overZero,show oneMore rootZero =
      closeAt rootZero (gStep .seed .seed (slot rootZero)) from rfl,baseOf_close] at b
    rw [← b,show recognized epsStep (stem ++ rootZero) = false by decide +kernel] at r
    cases r

/-- `AllW` leaves are covered by the new clause at every depth. -/
theorem allW_wide (h : JointInput AllW P) : JointInput Wide P := h.mono fun _ k => .inl k.sym

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
