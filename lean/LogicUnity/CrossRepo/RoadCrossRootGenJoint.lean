import LogicUnity.CrossRepo.RoadCrossRootGenRead
import LogicUnity.CrossRepo.DotCrossRootJunkNamedClear

/-!
# CROSS-ROOT: the joint translator with general closings and with deletions

* `allC`: general closings, Dot's names for tapes without transient calls, the thirteen older
  clauses. `nameT` runs the joint recursion over them.
* `translator_rest`: a valid tape below the height gets a name unless one of its prime parts
  is outside `WideG`; such a part reaches a transient call.
* `deep`: a closing whose step has a closing as its position, outside the class of `symC`.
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

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (clearName clearName_sound clearName_halts Clear)

/-! ## The translator -/

/-- The fast clauses first, the complete search last. -/
def allC : Clause := fun n P => (fastC n P).orElse fun _ => (clearName n P).orElse fun _ =>
  (ofCode allCode13 n P).orElse fun _ => genC n P

theorem allC_sound : SoundOn Low allC := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact fastC_sound h
  rcases orElse_split h with h|h
  · exact (clearName_sound h).2
  rcases orElse_split h with h|h
  · exact ofCode_sound all_law13 l h
  · exact genC_sound h

/-- The class of extra leaves. -/
def WideG (P : Pat) : Prop := GenIn P ∨ Clear P ∨ (Raw.case P = .limit ∧ Covered13 P)

theorem allC_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ WideG P) allC := by
  rintro P ⟨v,l,h|h|⟨c,h⟩⟩
  · obtain ⟨N,a⟩ := genC_settles h
    exact ⟨N,fun n hn => orElse_some (orElse_some (orElse_some (a n hn)))⟩
  · obtain ⟨N,a⟩ := clearName_halts v h
    exact ⟨N,fun n hn => orElse_some (orElse_some' (a n hn))⟩
  · obtain ⟨N,a⟩ := ofCode_settles all_law13 blind13 (P:=P) ⟨v,l,c,h⟩
    exact ⟨N,fun n hn => orElse_some (orElse_some (orElse_some' (a n hn)))⟩

def nameT : ℕ → Pat → Option CutAddr := nameJ allC

/-- **Sound below the height.** -/
theorem nameT_sound {f : ℕ} (l : Low P) (h : nameT f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed allC_sound l h

/-- **It names every target in the closure.** -/
theorem nameT_total (h : JointInput WideG P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameT fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed allC_sound allC_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameT_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-- The class of the earlier translator is included. -/
theorem wide_gen (h : JointInput Wide P) : JointInput WideG P :=
  h.mono fun _ k => k.elim (fun k => .inl k.gen) fun k => .inr (.inr k)

/-! ## What is left -/

/-- **The rest.** A valid ranked tape is in the closure, or it has a prime part outside
`WideG`. That part reaches a transient call. -/
theorem translator_rest (v : Valid P) (r : Ranked P) (h : ¬ JointInput WideG P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ WideG Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q,p,q,k,?_⟩
  by_contra m
  exact k (.inr (.inl fun R hR e => m ⟨R,hR,e⟩))

/-! ## The witness -/

def seedS : Syn := .leaf factorRows 0
def baseS : Syn := .leaf (mRows epsStep) 0
/-- The position of the step: a closing row over the seed. -/
def posS : Syn := .step 0 .cls seedS seedS seedS .one
def deepS : Syn := .step 0 .cls baseS posS seedS .one
def deep : Pat := stem ++ deepS.rows

theorem deep_desc : (deepS.desc.bind Calc.Gen.asExpr).isSome = true := by decide +kernel

theorem deep_gen : GenIn deep ∧ ∃ x, HasRankRaw deep x ∧ coreBound ≤ x := by
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp deep_desc
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  have r := deepS.reads hD
  obtain ⟨_,e⟩ := r.ok.expr h
  have g : coreBound ≤ D.rank := by rw [e]; exact Expr.val_ge_coreBound epsilon_jump w
  exact ⟨⟨_,rfl,⟨deepS,rfl,by rw [hD]; rfl⟩⟩,_,r.block.rank,g⟩

theorem node_head (a b : ℕ) : (nodeRow a b).1.getD 0 9 = 0 := by
  unfold nodeRow; split <;> rfl

/-- Rows of a word in the base step start with 0 or have four entries. -/
theorem eps_rows : ∀ (e : SegE Unit) (j : ℕ), ∀ r ∈ e.den (fun _ => epsStep) j, (r.1.getD 0 9 = 0 ∨ r.1.length = 4)
  | .atom _, j, r, h => by
    have h : r ∈ [BOGainMultiplication.stub j,nodeRow j (j+1)] := h
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr rfl
    · obtain rfl := List.mem_singleton.mp h
      exact .inl (node_head _ _)
  | .cat a b, j, r, h => (List.mem_append.mp h).elim (eps_rows a _ r) (eps_rows b _ r)
  | .rep a 0, j, r, h => eps_rows a j r h
  | .rep a (m+1), j, r, h =>
    (List.mem_append.mp h).elim (eps_rows (.rep a m) _ r) (eps_rows a _ r)
  | .cap a, j, r, h => by
    rcases List.mem_append.mp h with h|h
    · exact eps_rows a _ r h
    · obtain rfl := List.mem_singleton.mp h
      exact .inl (node_head _ _)

theorem deep_rec : recognized epsStep deep = false := by decide +kernel
theorem deep_step : stepS (segOf deep) = none := by decide +kernel
theorem deep_step' : stepS (segOf deep.dropLast) = none := by decide +kernel
theorem deep_wide : ((segOf deep).all fun r => decide (r.1.getD 0 9 = 0 ∨ r.1.length = 4)) = false := by
  decide +kernel
theorem deep_stub : ¬ deepS.rows = innRows (baseOf deep).dropLast := by decide +kernel
theorem deep_back : backOK deep = true := by decide +kernel
theorem deep_limit : Raw.case deep = .limit := by decide +kernel
theorem deep_unpure : ¬ RawNodeProjection.Pure deep := by
  unfold RawNodeProjection.Pure; decide +kernel
theorem deep_pointer : ((deep.getLast?.map fun r => r.1.getD 3 0) == some 3) = false := by
  decide +kernel

theorem deep_not_sym : ¬ SymIn deep := by
  rintro ⟨U,e,h,_⟩
  have e := List.append_cancel_left e
  have st : stem ++ U = deep := by rw [← e]; rfl
  cases h with
  | mixed r => rw [st,deep_rec] at r; cases r
  | small a _ =>
    obtain ⟨_,x,rx,ge⟩ := deep_gen
    have b := a.block.rank
    rw [st] at b
    exact absurd (a.bound.trans power_lt_core) (not_lt.mpr (hasRankRaw_unique rx b ▸ ge))
  | @close V p q h w lp lq =>
    have s := segOf_close V (w.den (advAtoms (gStep p q) LX) (slot V))
    rw [st] at s
    have k := deep_step
    rw [s,stepS_complete] at k
    cases k
  | @eps V h w =>
    have s := segOf_close V (w.den (fun _ => epsStep) (slot V))
    rw [st] at s
    have k := deep_wide
    rw [s,List.all_eq_true.mpr fun r m => decide_eq_true (eps_rows w _ r m)] at k
    cases k
  | @epsInner V h =>
    refine deep_stub ?_
    rw [← st,baseOf_innRows]
    exact e
  | @inner V p q h lp lq =>
    have k := deep_step'
    rw [← st,drop_innG,segOf_close] at k
    have s : stepS (gStep p q (slot V)) = some (p,q) := stepS_complete p q (.atom none) _
    rw [s] at k
    cases k

theorem deep_absent {n : ℕ} : ¬ Reaches (family epsStep n) deep := by
  intro r
  obtain ⟨xs,w⟩ := reach_walk r
  have ne : first.rows epsStep ≠ factorRows := by decide +kernel
  refine absent epsilon_jump first first_legal ne w ?_
  rw [← mRows_tape]
  exact (List.prefix_append_right_inj stem).mpr
    ((List.prefix_append _ _).trans (List.prefix_append _ _))

/-- **The tape is outside the closure of the earlier closing-row class.** -/
theorem deep_outside (h : JointInput SymIn P) : P ≠ deep := by
  induction h with
  | mixed r => rintro rfl; rw [deep_rec] at r; cases r
  | path r => rintro rfl; exact deep_absent r
  | pure v q => rintro rfl; exact deep_unpure q
  | @block U x p =>
    intro h
    obtain ⟨_,z,rz,ge⟩ := deep_gen
    exact absurd (p.bound.trans power_lt_core)
      (not_lt.mpr (hasRankRaw_unique rz (h ▸ p.block.rank) ▸ ge))
  | extra _ k => rintro rfl; exact deep_not_sym k
  | add u v _ _ p q =>
    intro e
    rcases back_split deep_back u.valid e with h|⟨_,h⟩
    · exact p h
    · exact q h
  | times u _ _ _ p =>
    intro e
    have t := deep_pointer
    rw [← e] at t
    simp [omegaPointer,nodeRow] at t
  | back _ _ w _ =>
    rintro rfl
    rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [deep_limit] at c <;> cases c

/-- **The new closure is strictly larger**, on a target below the height. -/
theorem general_larger :
    ∃ P x, Target P x ∧ JointInput WideG P ∧ ¬ JointInput SymIn P := by
  obtain ⟨g,_⟩ := deep_gen
  obtain ⟨N,h⟩ := genC_settles g
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h N le_rfl)
  obtain ⟨x,r,d⟩ := genC_sound e
  obtain ⟨U,e',b⟩ := g
  obtain ⟨D,rd⟩ := b.reads
  have v : Valid deep := e' ▸ rd.block.root.valid
  exact ⟨deep,x,⟨v,r,denotesE_lt epsilon_jump d⟩,.extra v (.inl deep_gen.1),
    fun h => deep_outside h rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
