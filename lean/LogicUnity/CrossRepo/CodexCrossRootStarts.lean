import LogicUnity.CrossRepo.CodexCrossRootTable

/-!
# CROSS-ROOT. The stronger starting tapes

Treat a copy of row 4 and its following feedback row as one unit.
The seed pairs obey this rule. The rule persists at limits and at
transient steps away from the end of such a unit. Descend while
the rank is strictly above the required epsilon number. The first
unit that takes us across it gives the required starting tape.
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
open RoadCrossRoot.Calc.Gen (pairK_good)
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

structure Paired (g : ℕ → Kd) (n : ℕ) : Prop extends Tall g n where
  follows : ∀ i, 5 ≤ i → i ≤ n → g i = K 4 → i < n ∧ g (i+1) = F i

theorem pairPaired (b : ℕ) (h : 1 ≤ b) : Paired pairK (5+2*b) := by
  refine ⟨pairTall b,fun i lo hi t => ?_⟩
  rcases lo.eq_or_lt with rfl|lo
  · exact ⟨by omega,rfl⟩
  rcases Nat.mod_two_eq_zero_or_one i with r|r
  · rw [pairK_F lo r] at t; contradiction
  · rw [pairK_K lo r] at t
    have := Kd.K.inj t
    omega

theorem Paired.pre (H : Paired g n) (l : 4 ≤ m) (u : m ≤ n) (e : g m ≠ K 4) :
    Paired g m := by
  refine ⟨H.toTall.pre l u,fun i hi k t => ?_⟩
  exact ⟨k.lt_of_ne fun eq => e (eq ▸ t),(H.follows i hi (k.trans u) t).2⟩

theorem Paired.notK (H : Paired g n) (l : 5 ≤ n) : g n ≠ K 4 := fun t =>
  lt_irrefl n (H.follows n l le_rfl t).1

theorem Paired.before (H : Paired g (n+1)) (l : 5 ≤ n) (e : g (n+1) ≠ F n) :
    g n ≠ K 4 := fun t => e (H.follows _ l (by omega) t).2

theorem Paired.repeat (H : Paired g (n+1)) (c : g (n+1) = N a) (ha : 5 ≤ a)
    (an : a ≤ n) (j : ℕ) (A : Tall (repL g a (n+1-a)) (count a n j)) :
    Paired (repL g a (n+1-a)) (count a n j) := by
  have k := H.before (by omega) (by simp [c])
  have p := H.pre (by omega) (Nat.le_succ n) k
  refine ⟨A,fun i l u e => ⟨u.lt_of_ne fun h => k (count_last ha an j (h ▸ e)),?_⟩⟩
  rcases lt_or_ge i a with v|v
  · rw [rep_old (by omega)] at e
    rw [rep_old (by omega)]
    exact (p.follows _ l (by omega) e).2
  let L := n+1-a
  let r := a+(i-a)%L
  let m := (i-a)/L
  have eL : 1 ≤ L := by unfold L; omega
  have ar : a ≤ r := Nat.le_add_right ..
  have rn : r ≤ n := by
    have := Nat.mod_lt (i-a) eL
    dsimp [r,L] at *
    omega
  have ir : i = r + m*L := by
    unfold r m
    rw [Nat.mul_comm ((i-a)/L)]
    have := Nat.mod_add_div (i-a) L
    omega
  change repL g a L i = K 4 at e
  rw [ir,rep_add eL ar,rep_old (by omega)] at e
  obtain ⟨b,t,w⟩ := up_K e
  have b4 : b = 4 := by unfold RoadCrossRoot.Calc.Gen.Shape.up at w; split at w <;> omega
  subst b
  obtain ⟨rlt,e'⟩ := p.follows r (by omega) rn t
  change repL g a L (i+1) = F i
  rw [ir,show r+m*L+1=r+1+m*L by omega,rep_add eL (by omega),rep_old (by omega),e',
     Kd.up,up_ge ar]


theorem Paired.extends_high (H : Paired g n) (T : TameL W g n) (L : TameL W h m)
    (u : n < m) (q : tape h n = tape g n) (H' : Tall h m)
    (p : ∀ i, n < i → i ≤ m → 5 ≤ pt h i) : Paired h m := by
  have eq : ∀ i, 1 ≤ i → i ≤ n → h i = g i := by
    intro i lo hi
    rw [← kdAt_tape (L.good.mono (by omega : n+1 ≤ m+1)) lo hi,q,kdAt_tape T.good lo hi]
  refine ⟨H',fun i lo hi k => ?_⟩
  rcases le_or_gt i n with l|l
  · obtain ⟨a,b⟩ := H.follows i lo l ((eq i (by omega) l).symm.trans k)
    exact ⟨a.trans u,(eq _ (by omega) a).trans b⟩
  · have := p i l hi
    rw [pt_K k] at this
    omega

theorem Paired.feed_eq (H : Paired g (n+2)) (e : tape g n = stem ++ U)
    (k : g (n+1) = K 4) (f : g (n+2) = F (n+1)) :
    tape g (n+2) = stem ++ (U ++ feed2 (slot U)) := by
  have s : slot U = n+1 := by rw [slot,← e,tape_length]
  rw [tape_succ,tape_succ,e,row_F f,row_K k,pt_K k,pt_N H.fourth,s,
      List.append_assoc,List.append_assoc]
  rfl

theorem Paired.epsilon (H : Paired g n) (T : TameL W g n)
    (p : Root (tape g n)) (r : HasRankRaw (tape g n) x) (l : 5 ≤ n) :
    ∃ d U, x = ε_ d ∧ tape g n = stem ++ U ∧ Block U (ε_ d) ∧ 0 < U.length := by
  obtain ⟨d,rfl⟩ := RoadCrossRoot.Compose.eps_index
    (H.fixed T p r (H.higher l le_rfl (H.notK l)))
  obtain ⟨U,e,b,q⟩ := H.block T p r
  exact ⟨d,U,rfl,e,b,q⟩

def Spans (a : O) : Prop := ∃ U d, Start true U d ∧ d ≤ a ∧ a < d+ε_ d

def Framed (U : Pat) : Prop :=
  ∃ b g n, Reaches (pairR b) (stem++U) ∧ tape g n = stem++U ∧ Paired g n ∧ 5 ≤ n ∧ Good g (n+1)

def FramedSpans (a : O) : Prop := ∃ U d, Start true U d ∧ d ≤ a ∧ a < d+ε_ d ∧ Framed U

theorem Paired.cross (H : Paired g (n+2)) (T : TameL W g (n+2))
    (p : Root (tape g (n+2))) (r : HasRankRaw (tape g (n+2)) x)
    (w : Reaches (family epsStep j) (tape g (n+2))) (l : 4 ≤ n)
    (k : g (n+1) = K 4) (f : g (n+2) = F (n+1))
    (u : HasRankRaw (tape g n) z) (lo : z ≤ ε_ y) (hi : ε_ y < x)
    (trace : Reaches (pairR b) (tape g n)) : FramedSpans y := by
  rcases l.eq_or_lt with rfl|l
  · rw [H.feed_eq H.base k f] at r
    have eq : x = ε_ (0:O) := hasRankRaw_unique r RoadCrossRoot.Calc.rootZero_block.rank
    exact False.elim (hi.not_ge (eq.trans_le (epsilon_jump.normal.monotone zero_le)))
  have q := H.pre (by omega) (by omega : n ≤ n+2) (fun a =>
    (by simp [k] : g (n+1) ≠ F n) (H.follows n l (by omega) a).2)
  have A : TameL W g n := .inl (T.drop.pre (by omega))
  have p' := pre_root p (by omega : n ≤ n+2) (by omega)
  obtain ⟨d,U,rfl,e,b,len⟩ := q.epsilon A p' u l
  rw [H.feed_eq e k f] at r w
  have rank : x = ε_ (d+ε_ d) := hasRankRaw_unique r (step_feed_rank 0 b len).rank
  exact ⟨U,d,start_of_feed b w,epsilon_jump.normal.strictMono.le_iff_le.mp lo,
    epsilon_jump.normal.strictMono.lt_iff_lt.mp (hi.trans_eq rank),⟨_,_,_,e ▸ trace,e,q,l,A.good⟩⟩


/-- Descend through tapes with paired rows, keeping the strict upper
bound on the requested rank. At a limit some child keeps it. -/
private theorem spans_aux (acc : Acc (StepR rawStep) P) :
    ∀ ⦃g n W x⦄, Reaches P (tape g n) → Paired g n → TameL W g n →
      Reaches (family epsStep j) (tape g n) → HasRankRaw (tape g n) x → ε_ y < x →
      Reaches (pairR b) (tape g n) → FramedSpans y := by
  induction acc with
  | intro P _ ih =>
    intro g n W x v H T w r hi trace
    cases v with
    | tail t s => exact ih _ s t H T w r hi trace
    | refl =>
    have p := (rootAt epsilon_jump j).1.reached w
    have l := H.four
    rcases l.eq_or_lt with rfl|l
    · rw [H.base] at r
      exact False.elim ((omega0_lt_epsilon y).not_ge
        (hi.trans_eq (hasRankRaw_unique r RoadCrossRoot.Calc.atom_block.rank)).le)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have l4 : 4 ≤ n := by omega
    by_cases k : g n = K 4
    · have l5 : 5 ≤ n := (ref_K T.good (by omega) (by omega) k).2
      have f := (H.follows n l5 (by omega) k).2
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have s := reach_pre p (tape_pre (by omega : n ≤ n+2)) (by simp; omega)
      obtain ⟨z,u⟩ := (p.reached s).ranked
      rcases le_or_gt z (ε_ y) with a|a
      · exact H.cross T p r w (by omega) k f u a hi (trace.trans s)
      have q := H.pre (by omega) (by omega : n ≤ n+2) (fun t => by
        have l5 : 5 ≤ n := (ref_K T.good (by omega) (by omega) t).2
        have := (H.follows n l5 (by omega) t).2
        simp [k] at this)
      obtain ⟨Q,gq,qv⟩ := (RoadCrossRoot.Calc.reach_cases s).resolve_left (by
        intro eq; have := congrArg List.length eq; simp at this; omega)
      exact ih _ gq qv q (.inl (T.drop.pre (by omega))) (w.trans s) u a (trace.trans s)
    by_cases c : ∃ a, g (n+1) = N a
    · obtain ⟨a,e⟩ := c
      obtain ⟨ha,an,_,f,eq,hf⟩ := H.limit_case T p r l4 e
      rw [eq] at hi
      obtain ⟨m,lt⟩ := Ordinal.lt_iSup_iff.mp hi
      obtain ⟨s,t,u,v,_⟩ := hf m
      exact ih _ ⟨m,s⟩ (.refl _) (H.repeat e ha an m u) (.inl v) (w.trans (.single ⟨m,s⟩)) t lt (trace.trans (.single ⟨m,s⟩))
    push Not at c
    obtain ⟨h,m,s,t,L,a,e,q,_,z⟩ := H.transient_strong T l4 (H.notK l) c r
    have pre := H.pre l4 (Nat.le_succ n) k
    have q' := pre.extends_high (.inl T.drop) L a e q z
    exact ih _ ⟨0,s⟩ (.refl _) q' L (w.trans (.single ⟨0,s⟩)) t hi (trace.trans (.single ⟨0,s⟩))

/-- A starting tape of the stronger, self-copy kind exists below C. -/
theorem framed_below (lo : ε_ x < coreBound) : FramedSpans x := by
  obtain ⟨b,y,r,l⟩ := pair_cover (succ_lt_core lo)
  have s := source_covers b
  rw [source_eq] at s
  obtain ⟨j,w⟩ := pairR_in (2^(b+1))
  obtain ⟨z,t⟩ := ((rootAt epsilon_jump j).1.reached w).ranked
  obtain ⟨u,a,q⟩ := RoadCrossRoot.Calc.reach_rank s t
  have yz : y ≤ z := (hasRankRaw_unique r q).trans_le a
  exact spans_aux (raw_calls_accessible t) (.refl _) (pairPaired _ Nat.one_le_two_pow)
    (pair_core _) w t ((epsilon_jump.normal.strictMono (lt_add_one x)).trans_le (l.trans yz)) (.refl _)

theorem start_below (lo : ε_ x < coreBound) : Spans x := by
  obtain ⟨U,d,s,l,h,_⟩ := framed_below lo
  exact ⟨U,d,s,l,h⟩

theorem startTab : RoadCrossRoot.Jump.StartTab :=
  RoadCrossRoot.Jump.startTab_iff.mpr ⟨namesC,fun _ _ hi => start_below hi⟩

theorem namesE : RoadCrossRoot.Open.Names RoadCrossRoot.Calc.Gen.OutsideFour.OrdE :=
  RoadCrossRoot.Jump.ordE_of_startTab startTab

theorem jumpP : RoadCrossRoot.NOrdE.JumpP :=
  (RoadCrossRoot.NOrdE.ordE_iff.mp namesE).2

end LogicUnity.CrossRepo.CodexCrossRoot

