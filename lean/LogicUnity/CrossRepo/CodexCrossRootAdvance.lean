import LogicUnity.CrossRepo.CodexCrossRootFixed

/-!
# CROSS-ROOT. Every epsilon block below C has its jump in the cone

At a successor epsilon number, the child ranks of a limit row cannot
all be epsilon numbers. The restricted rows then force the repeated
segment to be just one K 4. The standard sequence law bars an extra
K 4 before this segment. What remains has precisely the preceding
epsilon rank.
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
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

theorem count_end (ha : 1 ≤ a) (an : a ≤ n) (j : ℕ) :
    count a n j = n + (2^(j+1)-1)*(n+1-a) := by
  have t := Nat.one_le_two_pow (n:=j+1)
  unfold count
  rw [Nat.one_mul,Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right (n+1-a) t
  omega

theorem count_last (ha : 5 ≤ a) (an : a ≤ n) (j : ℕ) :
    repL g a (n+1-a) (count a n j) = K 4 → g n = K 4 := by
  rw [count_end (by omega) an,rep_add (by omega) an,rep_old (by omega)]
  intro e
  obtain ⟨b,t,u⟩ := up_K e
  unfold RoadCrossRoot.Calc.Gen.Shape.up at u
  have eq : b = 4 := by split at u <;> omega
  rwa [eq] at t

theorem eps_below_succ (h : (ω:O)^y = y) (p : y < ε_ (x+1)) : y ≤ ε_ x := by
  obtain ⟨d,rfl⟩ := RoadCrossRoot.Compose.eps_index h
  exact epsilon_jump.normal.monotone (Order.lt_add_one_iff.mp (epsilon_jump.normal.strictMono.lt_iff_lt.mp p))

/-- A limit row at a successor epsilon number has only one row in
the repeated segment, and that row is K 4. -/
theorem Tall.succ_shape (H : Tall g (n+1)) (T : TameL W g (n+1))
    (p : Root (tape g (n+1))) (r : HasRankRaw (tape g (n+1)) (ε_ (x+1)))
    (l : 4 ≤ n) (e : g (n+1) = N a) : a = n ∧ g n = K 4 := by
  obtain ⟨ha,an,_,f,eq,hf⟩ := H.limit_case T p r l e
  have lt := epsilon_jump.normal.strictMono (lt_add_one x)
  change ε_ x < ε_ (x+1) at lt
  rw [eq] at lt
  obtain ⟨j,lt⟩ := Ordinal.lt_iSup_iff.mp lt
  obtain ⟨s,t,u,v,L⟩ := hf j
  have k : g n = K 4 := by
    apply count_last ha an j
    by_contra bad
    have hq := count_gt (by omega : 1 ≤ a) an j
    exact lt.not_ge (eps_below_succ (u.fixed (.inl v) (p.child s) t
      (u.higher (by omega) le_rfl bad)) L)
  refine ⟨?_,k⟩
  rcases an.eq_or_lt with h|h
  · exact h
  · have C := Tall.tameCore T (by simp [e])
    have hz := C.refs (n+1) a (by omega) le_rfl (by rw [e]; rfl) n h (by omega)
    rw [pt_K k] at hz
    omega

/-- Two consecutive copies of row 4 cannot be followed by a pointer
to the second one. This is the adjacent case of the subtree law. -/
theorem no_double (L : NestL W g (n+2)) (n4 : 4 ≤ n) (p : g n = K 4)
    (q : g (n+1) = K 4) (r : g (n+2) = N (n+1)) : False := by
  have h := ref_K L.tame.good (by omega) (by omega) p
  have ep := dep_succ (by rw [pt_K p]; omega : pt g n < n)
  have eq := dep_succ (by rw [pt_K q]; omega : pt g (n+1) < n+1)
  have er := dep_succ (by rw [pt_N r]; omega : pt g (n+2) < n+2)
  rw [pt_K p] at ep
  rw [pt_K q] at eq
  rw [pt_N r] at er
  change dep g (n+1+1) = dep g (n+1) + 1 at er
  have k := L.std.std n (n+1) 1 (by omega) (by omega) le_rfl le_rfl
    ⟨by rw [num_K p,num_K q],fun j a b => by omega,by omega,fun j a b => by omega⟩
    (fun j a b => by omega) (by omega)
  omega

theorem no_double_in_pair (w : Reaches (pairR b) (tape g (n+2)))
    (T : TameL W g (n+2)) (n4 : 4 ≤ n)
    (q : g (n+1) = K 4) (r : g (n+2) = N (n+1)) : g n ≠ K 4 := by
  intro p
  obtain ⟨h,m,e,L,_⟩ := (pair_nest b).reach w
  have eq : m = n+2 := by simpa using congrArg List.length e.symm
  subst m
  have c : ∀ i, 1 ≤ i → i ≤ n+2 → h i = g i := by
    intro i a b
    rw [← kdAt_tape L.tame.good a b,← e,kdAt_tape T.good a b]
  exact no_double L n4 ((c _ (by omega) (by omega)).trans p)
    ((c _ (by omega) (by omega)).trans q) ((c _ (by omega) (by omega)).trans r)

theorem Tall.advance_eq (H : Tall g (n+2)) (e : tape g n = stem ++ U)
    (q : g (n+1) = K 4) (r : g (n+2) = N (n+1)) :
    tape g (n+2) = stem ++ Product.advance U := by
  have sl : slot U = n+1 := by rw [slot,← e,tape_length]
  rw [tape_succ,tape_succ,e,row_K q,pt_N H.fourth,row_N r,
    RoadCrossRoot.Compose.advance_step,sl,epsStep,List.append_assoc,List.append_assoc]
  rfl

/-- The next epsilon number above an ordinal less than ε_x cannot
be beyond ε_x. -/
theorem end_le (lo : ω ≤ y) (hi : y < ε_ x) : endHeight y ≤ ε_ x := by
  rw [end_spec lo]
  exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_iff.mpr hi)
    (omega0_opow_epsilon x).le

theorem Tall.prev (H : Tall g (n+2)) (T : TameL W g (n+2))
    (w : Reaches (pairR b) (tape g (n+2))) (r : HasRankRaw (tape g (n+2)) (ε_ (x+1)))
    (l : 4 ≤ n) (q : g (n+1) = K 4) (e : g (n+2) = N (n+1)) :
    ∃ U, tape g n = stem ++ U ∧ Block U (ε_ x) ∧ 5 ≤ pt g n ∧ 5 ≤ n ∧
      tape g (n+2) = stem ++ Product.advance U := by
  obtain ⟨j,wj⟩ := pairR_in b
  have root := (rootAt epsilon_jump _).1.reached (wj.trans w)
  have p := pre_root root (show n ≤ n+2 by omega) (by omega)
  have h := H.pre l (show n ≤ n+2 by omega)
  have t : TameL W g n := .inl (T.drop.pre (Nat.le_succ n))
  obtain ⟨y,ry⟩ := p.ranked
  obtain ⟨U,eq,bU,_⟩ := h.block t p ry
  have E := H.advance_eq eq q e
  have k : endHeight y = ε_ (x+1) :=
    hasRankRaw_unique (bU.advance (h.omega p ry)).rank (E ▸ r)
  have le : ε_ x ≤ y := by
    by_contra! bad
    have v := end_le (h.omega p ry) bad
    rw [k] at v
    exact (epsilon_jump.normal.strictMono (lt_add_one x)).not_ge v
  have n5 : 5 ≤ n := by
    by_contra! z
    obtain rfl : n = 4 := by omega
    rw [h.base] at ry
    exact (omega0_lt_epsilon x).not_ge (le.trans_eq (hasRankRaw_unique ry RoadCrossRoot.Calc.atom_block.rank))
  have tail := h.higher n5 le_rfl (no_double_in_pair w T l q e)
  have lt : y < ε_ (x+1) := (over_base (one_lt_omega0.trans_le (h.omega p ry))).trans_eq k
  obtain rfl : y = ε_ x := le_antisymm (eps_below_succ (h.fixed t p ry tail) lt) le
  exact ⟨_,eq,bU,tail,n5,E⟩


def lastRef (P : Pat) : ℕ := fromEnd (P.getD (P.length-1) ([],0)).1 3

theorem lastRef_tape (G : Good g (n+1)) (l : 1 ≤ n) :
    lastRef (tape g n) = pt g n := by
  rw [lastRef,tape_length,tape_getD (by omega),show n-1+1=n by omega]
  exact row_end (G n l (by omega)) l

theorem succ_lt_core (lo : ε_ x < coreBound) : ε_ (x+1) < coreBound := by
  have l := RoadCrossRoot.Calc.Gen.core_succ (epsilon_jump.normal.strictMono.le_apply.trans_lt lo)
  exact (epsilon_jump.normal.strictMono l).trans_eq core_epsilon

/-- A block of rank ε_x with its literal jump, at a point where
the test for the epsilon rank succeeds. -/
theorem advance_below (lo : ε_ x < coreBound) :
    ∃ U b, Block U (ε_ x) ∧ Reaches (pairR b) (stem ++ Product.advance U) ∧
      5 ≤ lastRef (stem ++ U) ∧ (stem ++ U).take 4 = tape pairK 4 := by
  obtain ⟨b,g,n,a,w,H,T,l,e,r⟩ := hit_below (succ_lt_core lo)
  obtain ⟨j,wj⟩ := pairR_in b
  have p := (rootAt epsilon_jump _).1.reached (wj.trans w)
  obtain ⟨an,k⟩ := H.succ_shape T p r l e
  subst a
  have h5 := (H.close T e l).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨U,eq,bU,tail,u,E⟩ := H.prev T w r (by omega) k e
  refine ⟨U,b,bU,E ▸ w,?_,?_⟩
  · rw [← eq,lastRef_tape (T.good.mono (by omega)) (by omega)]
    exact tail
  · rw [← eq,tape_take (by omega)]
    exact tape_old (RoadCrossRoot.Calc.Gen.pairK_good 4) H.seed

theorem advance_test {b : ℕ} (w : Reaches (pairR b) (stem ++ Product.advance U))
    (l : 5 ≤ lastRef (stem ++ U)) (s : (stem ++ U).take 4 = tape pairK 4) :
    ∃ x, Block U (ε_ x) := by
  obtain ⟨j,wj⟩ := pairR_in b
  let n := (stem ++ U).length
  have len : (stem ++ Product.advance U).length = n+2 := by
    simp [n,RoadCrossRoot.Compose.advance_step,epsStep, Nat.add_assoc]
  obtain ⟨g,m,e,T,h0⟩ := (pair_core b).reach w
  have m_eq : m = n+2 := by rw [← tape_length (g:=g) (n:=m),← e,len]
  subst m
  have eq : tape g n = stem ++ U := by
    have t : tape g n ++ [row g (n+1),row g (n+2)] = stem ++ Product.advance U := by
      rw [e,tape_succ,tape_succ,List.append_assoc]
      rfl
    have a := congrArg (List.take n) t
    rw [RoadCrossRoot.Compose.advance_step,← List.append_assoc] at a
    rwa [List.take_append_of_le_length (by simp),tape_take le_rfl,List.take_left] at a
  have n4 : 4 ≤ n := by
    have u := congrArg List.length s
    simp at u
    simp [n]
    omega
  have tail : 5 ≤ pt g n := by
    rw [← eq,lastRef_tape (T.good.mono (by omega)) (by omega)] at l
    exact l
  have seed : ∀ i ≤ 4, g i = pairK i := by
    rw [← eq,tape_take n4] at s
    intro i u
    rcases Nat.eq_zero_or_pos i with rfl|a
    · exact h0
    · rw [← kdAt_tape (T.good.mono (by omega : 4+1 ≤ n+2+1)) a u,s,
        kdAt_tape (RoadCrossRoot.Calc.Gen.pairK_good 4) a u]
  have key : g (n+1) = K 4 := by
    have t : row g (n+1) = stub (slot U) := by
      rw [tape_succ,tape_succ,eq,RoadCrossRoot.Compose.advance_step,epsStep,List.append_assoc,
        ← List.append_assoc stem U] at e
      exact (List.cons.inj (List.append_cancel_left e)).1.symm
    rw [← kdAt_tape T.good (by omega : 1 ≤ n+1) (by omega),kdAt,Nat.add_sub_cancel,
      tape_getD (by omega),t,rd,if_neg (by omega)]
    rfl
  have H : Tall g n := by
    refine ⟨n4,seed,fun i hi h => ?_⟩
    have C := T.drop
    have a := C.refs (n+1) 4 (by omega) le_rfl (by rw [key]; rfl) i hi (by omega)
    rcases a.eq_or_lt with a|a
    · exact .inl (C.keyK (n+1) 4 (by omega) le_rfl key i hi (by omega) a.symm)
    · exact .inr a
  have A : TameL (b+1) g n := .inl (T.drop.pre (by omega))
  have p := pre_root ((rootAt epsilon_jump _).1.reached (wj.trans (show Reaches (pairR b)
    (tape g (n+2)) by rwa [← e]))) (by omega : n ≤ n+2) (by omega)
  obtain ⟨x,r⟩ := p.ranked
  obtain ⟨d,rfl⟩ := RoadCrossRoot.Compose.eps_index (H.fixed A p r tail)
  obtain ⟨V,v,k,_⟩ := H.block A p r
  exact ⟨d,List.append_cancel_left (v.symm.trans eq) ▸ k⟩

end LogicUnity.CrossRepo.CodexCrossRoot

