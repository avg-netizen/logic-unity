import LogicUnity.CrossRepo.CodexCrossRootStarts

/-!
# CROSS-ROOT. The epsilon index of a paired tape

On paired prefixes a final feedback pair raises an epsilon index d to
d + ε_d. Every other last unit above the initial prefix has rank fixed
under epsilon. Thus the index is determined by at most the last two
units and the rank before the last unit.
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

def PairGrowth (g : ℕ → Kd) (n : ℕ) (x : O) : Prop :=
  ∀ ⦃m y⦄, 5 ≤ m → m < n → HasRankRaw (tape g m) y → (ω:O)^y = y → ε_ y ≤ x

theorem PairGrowth.parent (G : PairGrowth h i y) (l : n < i) (p : tape h n = tape g n)
    (e : y ≤ x) : PairGrowth g (n+1) x := by
  intro m z lo hi r f
  have u : tape h m = tape g m := by
    rw [← tape_take (n:=n) (m:=m) (g:=h) (by omega),p,tape_take (by omega)]
  exact (G lo (by omega) (u.symm ▸ r) f).trans e

theorem Paired.old (H : Paired g (n+2)) (T : TameL W g (n+2)) (k : g (n+1) = K 4) :
    4 ≤ n ∧ Paired g n ∧ TameL W g n ∧ g (n+2) = F (n+1) := by
  have l5 := (ref_K T.good (by omega) (by omega) k).2
  refine ⟨by omega,H.pre (by omega) (by omega) ?_,.inl (T.drop.pre (by omega)),
    (H.follows _ l5 (by omega) k).2⟩
  intro z
  have := (H.follows n (ref_K T.good (by omega) (by omega) z).2 (by omega) z).2
  simp [k] at this

theorem Paired.pair_rank (H : Paired g (n+2)) (T : TameL W g (n+2))
    (p : Root (tape g (n+2))) (r : HasRankRaw (tape g (n+2)) x)
    (k : g (n+1) = K 4) (l : 5 ≤ n) :
    ∃ d, HasRankRaw (tape g n) (ε_ d) ∧ x = ε_ (d+ε_ d) := by
  obtain ⟨_,A,B,f⟩ := H.old T k
  have p' := pre_root p (by omega : n ≤ n+2) (by omega)
  obtain ⟨y,u⟩ := p'.ranked
  obtain ⟨d,U,rfl,e,b,len⟩ := A.epsilon B p' u l
  rw [H.feed_eq e k f] at r
  exact ⟨d,u,hasRankRaw_unique r (step_feed_rank 0 b len).rank⟩

theorem Paired.pair_growth (H : Paired g (n+2)) (T : TameL W g (n+2))
    (p : Root (tape g (n+2))) (r : HasRankRaw (tape g (n+2)) x)
    (k : g (n+1) = K 4) : PairGrowth g (n+2) x := by
  intro m y lo hi s f
  have l : m ≤ n := by
    have A := H.toTall.pre (show 4 ≤ m by omega) hi.le
    have B : TameL W g m := .inl (T.drop.pre (by omega))
    have u := (A.fixed_iff B (pre_root p hi.le (by omega)) s).mp f
    by_contra! z
    rw [show m=n+1 by omega,pt_K k] at u
    omega
  obtain ⟨d,q,rfl⟩ := H.pair_rank T p r k (by omega)
  have b := (prefix_lt (pre_root p (by omega : n ≤ n+2) (by omega)) q s
    (tape_pre l) (by simp; omega)).1
  exact epsilon_jump.normal.monotone (b.trans le_add_self)

private theorem pair_fixed_aux (acc : Acc (StepR rawStep) P) :
    ∀ ⦃g n W x⦄, P = tape g n → Paired g n → TameL W g n → Root P → HasRankRaw P x →
    5 ≤ n → PairGrowth g n x ∧ (g (n-1) ≠ K 4 → ε_ x = x) := by
  induction acc with
  | intro P _ ih =>
    intro g n W x e H T p r l
    subst P
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one]
    have l4 : 4 ≤ n := by omega
    by_cases k : g n = K 4
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨H.pair_growth T p r k,fun a => absurd k a⟩
    by_cases c : ∃ a, g (n+1) = N a
    · obtain ⟨a,e⟩ := c
      let h := repL g a (n+1-a)
      obtain ⟨ha,an,pr,f,eq,hf⟩ := H.limit_case T p r l4 e
      have recg : ∀ j, PairGrowth h (count a n j) (f j) ∧ (ω:O)^(f j) = f j := fun j => by
        obtain ⟨s,t,u,v,_⟩ := hf j
        have l := count_gt (by omega : 1 ≤ a) an j
        have Q := H.repeat e ha an j u
        exact ⟨(ih _ ⟨j,s⟩ rfl Q (.inl v) (p.child s) t (by omega)).1,
          Q.fixed (.inl v) (p.child s) t (Q.higher (by omega) le_rfl (Q.notK (by omega)))⟩
      refine ⟨(recg 0).1.parent (count_gt (by omega) an 0) pr ((hf 0).2.2.2.2).le,
        fun _ => le_antisymm ?_ epsilon_jump.normal.strictMono.le_apply⟩
      rw [eq,show ε_ (⨆ j, f j) = ⨆ j, ε_ (f j) from epsilon_jump.normal.map_iSup bddAbove_of_small]
      refine Ordinal.iSup_le fun j => ?_
      have := count_gt (by omega : 1 ≤ a) an j
      exact ((recg (j+1)).1 (by omega : 5 ≤ count a n j) (count_strict an j)
        (hf j).2.1 (recg j).2).trans (Ordinal.le_iSup f (j+1))
    push Not at c
    obtain ⟨h,m,s,t,L,a,e,q,_,z⟩ := H.transient_strong T l4 (H.notK l) c r
    have pre := H.pre l4 (Nat.le_succ n) k
    have q' := pre.extends_high (.inl T.drop) L a e q z
    obtain ⟨A,B⟩ := ih _ ⟨0,s⟩ rfl q' L (p.child s) t (by omega)
    refine ⟨A.parent a e le_rfl,fun _ => B ?_⟩
    intro b
    rcases le_or_gt (m-1) n with u|u
    · rw [show m-1=n by omega] at b
      exact k (by rw [← kdAt_tape T.drop.good (by omega : 1 ≤ n) le_rfl,← e,
        kdAt_tape (L.good.mono (by omega)) (by omega) le_rfl]; exact b)
    have := z (m-1) u (by omega)
    rw [pt_K b] at this
    omega

theorem Paired.zeta (H : Paired g n) (T : TameL W g n) (p : Root (tape g n))
    (r : HasRankRaw (tape g n) x) (l : 5 ≤ n) (k : g (n-1) ≠ K 4) : ε_ x = x :=
  (pair_fixed_aux (raw_calls_accessible r) rfl H T p r l).2 k


theorem Paired.strict (H : Paired g n) (T : TameL W g n)
    (p : Root (tape g n)) (r : HasRankRaw (tape g n) (ε_ x))
    (l : 5 ≤ n) (k : g (n-1) = K 4) : x < ε_ x := by
  obtain ⟨n,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [show n+2-1=n+1 by omega] at k
  obtain ⟨b,_,_,f⟩ := H.old T k
  rcases b.eq_or_lt with rfl|b
  · rw [H.feed_eq H.base k f] at r
    obtain rfl := epsilon_jump.normal.strictMono.injective
      (hasRankRaw_unique r RoadCrossRoot.Calc.rootZero_block.rank)
    exact epsilon_pos _
  obtain ⟨d,u,a⟩ := H.pair_rank T p r k b
  have lt : ε_ d < ε_ x := (prefix_lt p r u (tape_pre (by omega)) (by simp; omega)).2
    (by intro q; have := congrArg List.length q; simp at this)
  have eq : x = d + ε_ d := epsilon_jump.normal.strictMono.injective a
  exact eq.trans_lt (RoadCrossRoot.Jump.add_eps
    (epsilon_jump.normal.strictMono.le_apply.trans_lt lt) lt)

theorem Paired.index_eq (H : Paired g n) (T : TameL W g n)
    (p : Root (tape g n)) (r : HasRankRaw (tape g n) (ε_ x))
    (l : 5 ≤ n) (k : g (n-1) ≠ K 4) : x = ε_ x :=
  epsilon_jump.normal.strictMono.injective (H.zeta T p r l k).symm


def isStub (P : Pat) (i : ℕ) : Bool := decide (P[i-1]? = some (stub i))
def pairOK (P : Pat) (i : ℕ) : Bool :=
  decide (i < 5 ∨ 5 ≤ lastRef (P.take i) ∨
    (isStub P i = true ∧ i < P.length ∧ P[i]? = some (Product.back i (i+1))))
def pairedOK (P : Pat) : Bool :=
  decide (5 ≤ P.length ∧ P.take 4 = tape pairK 4) &&
  (List.range (P.length+1)).all (pairOK P)

@[rcomp] theorem c_isStub : Computable fun p : Pat × ℕ => isStub p.1 p.2 := by
  unfold isStub; comp
@[rcomp] theorem c_pairOK : Computable fun p : Pat × ℕ => pairOK p.1 p.2 := by
  unfold pairOK; comp
@[rcomp] theorem c_pairedOK : Computable pairedOK := by unfold pairedOK; comp

theorem stub_iff (H : Tall g n) (G : Good g (n+1)) (l : 3 ≤ i) (u : i ≤ n) :
    isStub (tape g n) i = true ↔ g i = K 4 := by
  rw [isStub,decide_eq_true_eq,tape_get (by omega),show i-1+1=i by omega,Option.some.injEq]
  constructor
  · intro h
    rw [← kdAt_tape G (by omega : 1 ≤ i) u,kdAt,tape_getD (by omega),
      show i-1+1=i by omega,h,rd,if_neg (by omega)]
    rfl
  · intro k
    rw [row_K k,pt_N H.fourth]
    rfl

theorem pairedOK_of (H : Paired g n) (G : Good g (n+1)) (l : 5 ≤ n) :
    pairedOK (tape g n) = true := by
  rw [pairedOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,tape_length]
  refine ⟨⟨l,?_⟩,fun i a => ?_⟩
  · rw [tape_take (by omega)]
    exact tape_old (pairK_good 4) H.seed
  have hi := Nat.le_of_lt_succ (List.mem_range.mp a)
  rw [pairOK,decide_eq_true_eq]
  rcases lt_or_ge i 5 with u|u
  · exact .inl u
  right
  rw [tape_take hi,lastRef_tape (G.mono (by omega)) (by omega)]
  rcases H.rest i u hi with k|v
  · obtain ⟨t,f⟩ := H.follows i u hi k
    refine .inr ⟨(stub_iff H.toTall G (by omega) hi).mpr k,by simpa,?_⟩
    rw [tape_get t,row_F f,pt_K k,pt_N H.fourth]
    rfl
  · exact .inl v

theorem pairedOK_spec (G : Good g (n+1)) (b0 : g 0 = pairK 0)
    (p : pairedOK (tape g n) = true) : Paired g n ∧ 5 ≤ n := by
  rw [pairedOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,tape_length] at p
  obtain ⟨⟨l,s⟩,t⟩ := p
  rw [tape_take (by omega)] at s
  have seed : ∀ i ≤ 4, g i = pairK i := by
    intro i u
    rcases Nat.eq_zero_or_pos i with rfl|a
    · exact b0
    rw [← kdAt_tape (G.mono (by omega : 4+1 ≤ n+1)) a u,s,kdAt_tape (pairK_good 4) a u]
  have right : ∀ i, 5 ≤ i → i ≤ n → 5 ≤ pt g i ∨ (g i = K 4 ∧ i < n ∧ g (i+1) = F i) := by
    intro i a b
    have h := of_decide_eq_true (t i (List.mem_range.mpr (by omega)))
    rw [tape_take b,lastRef_tape (G.mono (by omega)) (by omega),tape_length] at h
    rcases h with low|high|⟨k,v,f⟩
    · omega
    · exact .inl high
    right
    rw [isStub,decide_eq_true_eq] at k
    refine ⟨?_,v,?_⟩
    · rw [← kdAt_tape G (by omega : 1 ≤ i) b,kdAt,List.getD_eq_getElem?_getD,k,
        Option.getD_some,rd,if_neg (by omega)]
      rfl
    · rw [← kdAt_tape G (by omega : 1 ≤ i+1) v,kdAt,Nat.add_sub_cancel,
        List.getD_eq_getElem?_getD,f,Option.getD_some,rd,if_neg (by omega)]
      simp [Product.back, show i ≠ 2 by omega]
  refine ⟨⟨⟨by omega,seed,fun i a b => ?_⟩,fun i a b k => ?_⟩,l⟩
  · exact (right i a b).elim Or.inr (fun h => .inl h.1)
  · exact ((right i a b).resolve_left (by rw [pt_K k]; omega)).2


theorem framed_iff (U : Pat) : Framed U ↔
    pairedOK (stem++U) = true ∧ ∃ b xs, RoadCrossRoot.Comp.goes (source b) xs (stem++U) = true := by
  constructor
  · rintro ⟨b,g,n,w,e,H,l,G⟩
    obtain ⟨xs,t⟩ := RoadCrossRoot.Comp.reach_goes ((source_covers b).trans w)
    exact ⟨e ▸ pairedOK_of H G l,b,xs,t⟩
  · rintro ⟨s,b,xs,t⟩
    rw [source_eq] at t
    have w := RoadCrossRoot.Comp.goes_reach t
    obtain ⟨g,n,e,T,h0⟩ := (pair_core _).reach w
    obtain ⟨p,l⟩ := pairedOK_spec T.good h0 (e ▸ s)
    exact ⟨_,g,n,w,e.symm,p,l,T.good⟩

theorem Framed.full (h : Framed U) :
    ∃ b g n, Reaches (pairR b) (tape g n) ∧ stem++U = tape g n ∧
      Paired g n ∧ 5 ≤ n ∧ TameL (b+1) g n := by
  obtain ⟨s,b,xs,t⟩ := (framed_iff U).mp h
  rw [source_eq] at t
  have w := RoadCrossRoot.Comp.goes_reach t
  obtain ⟨g,n,e,T,h0⟩ := (pair_core _).reach w
  obtain ⟨p,l⟩ := pairedOK_spec T.good h0 (e ▸ s)
  exact ⟨_,_,_,e ▸ w,e,p,l,T⟩

end LogicUnity.CrossRepo.CodexCrossRoot
