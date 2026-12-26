import LogicUnity.CrossRepo.CodexCrossRootDigits
import LogicUnity.CrossRepo.RoadCrossRootWqoOpen

/-!
# CROSS-ROOT. The successor rule above and below C

The literal advance in the full table gives the fundamental sequence
of every successor epsilon. For the fixed points below C we first
locate an actual paired limit row carrying each such rank.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack BOPath.Above.Product
open RoadCrossRoot.Calc (reach_pre)
open RoadCrossRoot.Calc.Gen (pairK pairK_F pairK_K pair_core pairR pair_cover pairR_in pair_nest prefix_lt)
open RoadCrossRoot (family rootAt)
open RoadCrossRoot.Walk
open RoadCrossRoot.Calc.Gen.Shape RoadCrossRoot.Calc.Gen.Shape.Kd
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open DotCrossRootIterEpsLibrary (feed2)
open GeminiCrossRootFreeBaseVeblen (step_feed_rank)
open RoadCrossRoot.Jump (Start StartTab start_of_feed)
open RoadCrossRoot.Calc.Gen (pairK_good pair_low zet zet_fix zet_next zet_between zet_mono FreeBase CNam InCone)
open RoadCrossRoot.Compose (feedTwo)
open RoadCrossRoot.Open (FixedBelow SuccAll BasesBelow)
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

theorem succAll : RoadCrossRoot.Open.SuccAll := by
  intro y _ u n e
  have l := u.ord_lt
  rw [e] at l
  obtain ⟨k,b⟩ := fullTable_spec.2.2 y ((epsilon_jump.normal.strictMono (lt_add_one _)).trans l)
  obtain ⟨_,m,_,r⟩ := fullTable_spec.2.1 k
  apply RoadCrossRoot.Calc.Gen.letter_one (U:=fullTable k) _ b (RoadCrossRoot.Jump.len_pos b) e
  rw [RoadCrossRoot.Calc.Gen.placed_nil,← RoadCrossRoot.Compose.advance_step]
  exact ⟨m,r⟩

/-- Every actual call of the seed is fixed by the epsilon function. -/
theorem pair_fixed (l : 1 ≤ b) (r : HasRankRaw (pairR b) x) : ε_ x = x := by
  obtain ⟨j,w⟩ := pairR_in b
  have p := (rootAt epsilon_jump j).1.reached w
  apply (pairPaired b l).zeta (pair_core b) p r (by omega)
  rw [pairK_F (by omega) (by omega)]
  simp

theorem next_zet_core (l : zet x < coreBound) : zet (x+1) < coreBound := by
  obtain ⟨b,y,r,t⟩ := pair_cover (succ_lt_core (by rwa [zet_fix] : ε_ (zet x) < coreBound))
  have s := source_covers b
  rw [source_eq] at s
  obtain ⟨j,w⟩ := pairR_in (2^(b+1))
  obtain ⟨z,q⟩ := ((rootAt epsilon_jump j).1.reached w).ranked
  obtain ⟨_,v,r'⟩ := RoadCrossRoot.Calc.reach_rank s q
  have lt : zet x < z :=
    ((zet_fix x).symm.trans_lt (epsilon_jump.normal.strictMono (lt_add_one _))).trans_le
      (t.trans ((hasRankRaw_unique r r').trans_le v))
  have f := pair_fixed Nat.one_le_two_pow q
  have zc := pair_low q
  exact lt_of_le_of_lt (le_of_not_gt fun h => zet_between h z lt le_rfl f) zc

theorem framed_at_fixed (f : ε_ x = x) (l : x < coreBound) :
    ∃ U, Framed U ∧ Block U x := by
  obtain ⟨U,d,s,a,t,h⟩ := framed_below (f.trans_lt l)
  have e : d = x := a.eq_of_not_lt fun b => t.not_ge
    ((RoadCrossRoot.Jump.add_eps (b.trans_eq f.symm) (epsilon_jump.normal.strictMono b)).trans_eq f).le
  subst d
  exact ⟨U,h,by rw [← f]; exact s.1⟩

def PairedHit (x : O) : Prop :=
  ∃ b g n a, Reaches (pairR b) (tape g (n+1)) ∧ Paired g (n+1) ∧
    TameL (b+1) g (n+1) ∧ 4 ≤ n ∧ g (n+1) = N a ∧ HasRankRaw (tape g (n+1)) x

private theorem fixed_hit_aux (f : ε_ x = x) (acc : Acc (StepR rawStep) P) :
    ∀ ⦃b g n⦄, P = tape g n → Reaches (pairR b) P → Paired g n →
      TameL (b+1) g n → 5 ≤ n → HasRankRaw P x → PairedHit x := by
  induction acc with
  | intro P _ ih =>
    intro b g n e w H T l r
    subst P
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have l4 : 4 ≤ n := by omega
    obtain ⟨j,v⟩ := pairR_in b
    have p := (rootAt epsilon_jump j).1.reached (v.trans w)
    have k : g n ≠ K 4 := fun q =>
      f.symm.not_lt (H.strict T p (by rw [f]; exact r) l (by simpa using q))
    by_cases c : ∃ a, g (n+1) = N a
    · obtain ⟨a,e⟩ := c
      exact ⟨b,g,n,a,w,H,T,l4,e,r⟩
    push Not at c
    obtain ⟨h,m,s,t,L,a,e,q,_,z⟩ := H.transient_strong T l4 (H.notK l) c r
    have h' := (H.pre l4 (Nat.le_succ n) k).extends_high (.inl T.drop) L a e q z
    exact ih _ ⟨0,s⟩ rfl (w.trans (.single ⟨0,s⟩)) h' L (by omega) t

theorem paired_hit (f : ε_ x = x) (l : x < coreBound) : PairedHit x := by
  obtain ⟨U,h,b⟩ := framed_at_fixed f l
  obtain ⟨_,_,_,w,e,H,a,T⟩ := h.full
  have r := b.rank
  rw [e] at r
  exact fixed_hit_aux f (raw_calls_accessible r) rfl w H T a r


theorem count_before (ha : 5 ≤ a) (an : a ≤ n) (k : g n ≠ K 4) (j : ℕ)
    (e : repL g a (n+1-a) (count a n j-1) = K 4) : a < n ∧ g (n-1) = K 4 := by
  have z := count_gt (by omega : 1 ≤ a) an j
  have pull (i d : ℕ) (l : a ≤ i) (h : i ≤ n) (q : count a n j - 1 = i + d*(n+1-a)) :
      g i = K 4 := by
    rw [q,rep_add (by omega) l,rep_old (by omega)] at e
    obtain ⟨b,t,u⟩ := up_K e
    unfold RoadCrossRoot.Calc.Gen.Shape.up at u
    have eq : b = 4 := by split at u <;> omega
    rwa [eq] at t
  rcases an.eq_or_lt with rfl|lt
  · exact (k (pull _ (count a a j-1-a) le_rfl le_rfl (by
      rw [show a+1-a=1 by omega,Nat.mul_one]
      omega))).elim
  exact ⟨lt,pull _ (2^(j+1)-1) (by omega) (by omega) (by rw [count_end (by omega) an]; omega)⟩

/-- At a successor fixed point the only possible repeated unit is a
single pair. Any other final unit would force the children to be fixed
points as well, although they are cofinal below a successor. -/
theorem Paired.fixed_shape (H : Paired g (n+1)) (T : TameL W g (n+1))
    (p : Root (tape g (n+1))) (r : HasRankRaw (tape g (n+1)) (zet (x+1)))
    (l : 4 ≤ n) (e : g (n+1) = N a) :
    a+1 = n ∧ g a = K 4 ∧ g n = F a := by
  obtain ⟨ha,an,_,f,eq,hf⟩ := H.limit_case T p r l e
  have t := zet_next x
  rw [eq] at t
  obtain ⟨j,lt⟩ := Ordinal.lt_iSup_iff.mp t
  obtain ⟨s,u,v,z,d⟩ := hf j
  have rag := H.repeat e ha an j v
  have last : repL g a (n+1-a) (count a n j-1) = K 4 := by
    by_contra bad
    have := count_gt (by omega : 1 ≤ a) an j
    exact zet_between d _ lt le_rfl (rag.zeta (.inl z) (p.child s) u (by omega) bad)
  obtain ⟨q,k⟩ := count_before ha an (H.before (by omega) (by simp [e])) j last
  have h : a+1 = n := by
    by_contra c
    have C := Tall.tameCore T (by simp [e])
    have hz := C.refs (n+1) a (by omega) le_rfl (by rw [e]; rfl) (n-1) (by omega) (by omega)
    rw [pt_K k] at hz
    omega
  rw [show n-1=a by omega] at k
  exact ⟨h,k,by rw [← h]; exact (H.follows _ ha (by omega) k).2⟩

end LogicUnity.CrossRepo.CodexCrossRoot
