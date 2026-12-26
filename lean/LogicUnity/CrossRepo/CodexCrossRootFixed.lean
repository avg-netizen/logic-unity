import LogicUnity.CrossRepo.CodexCrossRootRows

/-!
# CROSS-ROOT. Epsilon ranks read from rows

Under the row restriction of CodexCrossRootRows a proper prefix of
rank y from row four on has room for ω^y. At every last row with
reference ≥ 5 the rank is an epsilon number. In particular, the
criterion needs no ordinal comparison or bound on the levels of the rows.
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

theorem tape_pre (h : m ≤ n) : tape g m <+: tape g n := by
  rw [← tape_take h]
  exact List.take_prefix _ _

theorem pre_root (r : Root (tape g n)) (h : m ≤ n) (l : 2 ≤ m) :
    Root (tape g m) := r.reached (reach_pre r (tape_pre h) (by simpa))

theorem Tall.base (H : Tall g n) :
    tape g 4 = stem ++ RoadCrossRoot.Calc.atomRows := by
  have eq := tape_old (RoadCrossRoot.Calc.Gen.pairK_good 4) H.seed
  rw [eq]
  rfl

theorem Tall.omega (H : Tall g n)
    (p : Root (tape g n)) (r : HasRankRaw (tape g n) x) : ω ≤ x := by
  exact (prefix_lt p r RoadCrossRoot.Calc.atom_block.rank
    (by rw [← H.base]; exact tape_pre H.four) (by decide)).1

private theorem high_of_head {t : Row} (v : RawOrderedCopy.Increasing t) (a : 3 ≤ t.headD 0) :
    RawFrozenSuffixCopy.High t := by
  intro i m
  cases t with
  | nil => simp at m
  | cons x xs =>
    change 3 ≤ x at a
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    · exact a.trans ((List.pairwise_cons.mp v).1 _ m).le

theorem Tall.form (H : Tall g (n+1)) (T : TameL W g (n+1)) (l : 4 ≤ n)
    (p : Root (tape g (n+1))) : Form (row g (n+1)) := by
  by_cases q : ∃ a, g (n+1) = N a
  · obtain ⟨a,e⟩ := q
    have := ref_N T.good (by omega) le_rfl e
    rw [row_N e]
    refine .link (w:=[a,n+1,n+1+1]) rfl ?_
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  push Not at q
  have nr := H.notR (by omega) le_rfl
  have hd := head_three' T.good (by omega) q nr
  have v := p.valid
  rw [tape_succ] at v
  refine .upper ⟨high_of_head (rowAt_last v).increasing hd, ?_⟩
  cases e : g (n+1) with
  | B => have := (law_B e).mp (T.good _ (by omega) (by omega)); omega
  | R => exact absurd e nr
  | N a => exact absurd e (q a)
  | K b => rw [row_K e]; simp
  | F b => rw [row_F e]; simp
  | S t b => rw [row_S e]; simp
  | V => rw [row_V e]; simp

/-- The rank can also be used with the substitution calculus of blocks. -/
theorem Tall.block (H : Tall g n) (T : TameL W g n)
    (p : Root (tape g n)) (r : HasRankRaw (tape g n) x) :
    ∃ U, tape g n = stem ++ U ∧ Block U x ∧ 0 < U.length := by
  have l := H.four
  induction n, l using Nat.le_induction generalizing x with
  | base =>
    have e := H.base
    rw [e] at r
    have eq := hasRankRaw_unique r RoadCrossRoot.Calc.atom_block.rank
    exact ⟨_,e,eq.symm ▸ RoadCrossRoot.Calc.atom_block,by decide⟩
  | succ n l ih =>
    have q := pre_root p (Nat.le_succ _) (by omega)
    obtain ⟨y,t⟩ := q.ranked
    obtain ⟨U,e,b,_⟩ := ih (H.pre l (by omega)) (.inl T.drop) q t
    have w : tape g (n+1) = stem ++ (U++[row g (n+1)]) := by rw [tape_succ,e,List.append_assoc]
    refine ⟨_,w,⟨Linked.cat.mpr ⟨b.linked,?_⟩,w ▸ p,w ▸ r⟩,by simp⟩
    intro i m
    rw [List.mem_singleton.mp m]
    exact H.form T l p

theorem Tall.diagonal (H : Tall g (n+1)) (T : TameL W g (n+1))
    (p : Root (tape g (n+1))) (r : HasRankRaw (tape g (n+1)) x)
    (l : 4 ≤ n) (k : g (n+1) = K 4) (q : HasRankRaw (tape g n) y) : x = y^y := by
  have root := pre_root p (Nat.le_succ _) (by omega)
  obtain ⟨U,e,b,len⟩ := (H.pre l (by omega)).block (.inl T.drop) root q
  have sl : slot U = n+1 := by rw [slot,← e,tape_length]
  have eq : tape g (n+1) = stem ++ Product.diagonal U := by
    rw [tape_succ,e,row_K k,pt_N H.fourth,Product.diagonal,sl,List.append_assoc]
    rfl
  rw [eq] at r
  exact hasRankRaw_unique r (b.diagonal_rank len).rank


theorem Tall.limit_case (H : Tall g (n+1)) (T : TameL W g (n+1))
    (p : Root (tape g (n+1))) (r : HasRankRaw (tape g (n+1)) x)
    (l : 4 ≤ n) (e : g (n+1) = N a) :
    let h := repL g a (n+1-a)
    5 ≤ a ∧ a ≤ n ∧ tape h n = tape g n ∧
    ∃ f : ℕ → O, x = ⨆ j, f j ∧
    ∀ j, rawStep (tape g (n+1)) j = some (tape h (count a n j)) ∧
       HasRankRaw (tape h (count a n j)) (f j) ∧ Tall h (count a n j) ∧
       CoreL W h (count a n j) ∧ f j < x := by
  have c := (case_of_N (by omega) e).resolve_right p.free.here
  obtain ⟨f,q,xq,eq,rq⟩ := rank_lim c r
  refine ⟨(H.close T e l).1,Nat.le_of_lt_succ (ref_N T.good (by omega) le_rfl e).2,
    (H.expand T e l 0).2.2.2,f,xq,fun j => ?_⟩
  obtain ⟨u,v,w,_⟩ := H.expand T e l j
  have rt := rq j
  rw [Option.some.inj ((eq j).symm.trans u)] at rt
  have step : rawStep (tape g (n+1)) j = some (tape (repL g a (n+1-a)) (count a n j)) := by
    simp only [rawStep,c]
    exact u
  exact ⟨step,rt,v,w,(p.strict_iff step r rt).mpr (by simp [c])⟩

/-- For every prefix from row four, the new rank dominates the
base-ω power of the old rank. -/
def Growth (g : ℕ → Kd) (n : ℕ) (x : O) : Prop :=
  ∀ ⦃m y⦄, 4 ≤ m → m < n → HasRankRaw (tape g m) y → ω^y ≤ x

theorem Growth.parent (G : Growth h i y) (l : n < i) (p : tape h n = tape g n)
    (e : y ≤ x) : Growth g (n+1) x := by
  intro m z lo hi r
  have u : tape h m = tape g m := by rw [← tape_take (n:=n) (m:=m) (g:=h) (by omega),p,tape_take (by omega)]
  exact (G lo (by omega) (u.symm ▸ r)).trans e

private theorem fixed_aux (acc : Acc (StepR rawStep) P) :
    ∀ ⦃g n W x⦄, P = tape g n → Tall g n → TameL W g n → Root P → HasRankRaw P x →
       Growth g n x ∧ (5 ≤ pt g n → (ω:O)^x = x) := by
  induction acc with
  | intro P _ ih =>
    intro g n W x e H T p r
    subst P
    have l := H.four
    rcases l.eq_or_lt with rfl|l
    · refine ⟨fun {_ _} lo hi _ => False.elim (by omega),fun h => ?_⟩
      rw [pt_N H.fourth] at h
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have l4 : 4 ≤ n := by omega
    by_cases k : g (n+1) = K 4
    · have root := pre_root p (Nat.le_succ _) (by omega)
      obtain ⟨z,q⟩ := root.ranked
      rw [H.diagonal T p r l4 k q]
      refine ⟨?_,fun h => ?_⟩
      · intro m y lo hi u
        have yz := (prefix_lt root q u (tape_pre (by omega)) (by simp; omega)).1
        exact ((isNormal_opow one_lt_omega0).monotone yz).trans
          (opow_le_opow_left _ ((H.pre l4 (by omega)).omega root q))
      · rw [pt_K k] at h
        omega
    by_cases c : ∃ a, g (n+1) = N a
    · obtain ⟨a,aN⟩ := c
      let h := repL g a (n+1-a)
      obtain ⟨ha,an,pr,f,eq,hf⟩ := H.limit_case T p r l4 aN
      have recg : ∀ j, Growth h (count a n j) (f j) := fun j => by
        obtain ⟨s,t,u,v,_⟩ := hf j
        exact (ih _ ⟨j,s⟩ rfl u (.inl v) (p.child s) t).1
      refine ⟨(recg 0).parent (count_gt (by omega) an 0) pr ((hf 0).2.2.2.2).le,
        fun _ => le_antisymm ?_ (right_le_opow _ one_lt_omega0)⟩
      rw [eq,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
      refine Ordinal.iSup_le fun j => ?_
      exact (recg (j+1) (hf j).2.2.1.four (count_strict an j)
        (hf j).2.1).trans (Ordinal.le_iSup f (j+1))
    push Not at c
    obtain ⟨h,m,s,t,L,hi,eq,Q,last⟩ := H.transient T l4 k c r
    obtain ⟨A,B⟩ := ih _ ⟨0,s⟩ rfl Q L (p.child s) t
    exact ⟨A.parent hi eq le_rfl,fun _ => B last⟩

/-- A pointer above row four at the last row forces epsilon rank. -/
theorem Tall.fixed (H : Tall g n) (T : TameL W g n) (p : Root (tape g n))
    (r : HasRankRaw (tape g n) x) (v : 5 ≤ pt g n) : (ω:O)^x = x :=
  (fixed_aux (raw_calls_accessible r) rfl H T p r).2 v

theorem Tall.growth (H : Tall g n) (T : TameL W g n) (p : Root (tape g n))
    (r : HasRankRaw (tape g n) x) : Growth g n x :=
  (fixed_aux (raw_calls_accessible r) rfl H T p r).1


theorem diagonal_below {e : O} (he : (ω:O)^e = e) (hy : ω ≤ y) (h : y < e) :
    y^y < e :=
  ((isNormal_opow (one_lt_omega0.trans_le hy)).strictMono h).trans_le (at_epsilon he h)

/-- In the restricted family the pointer test is also necessary. -/
theorem Tall.fixed_iff (H : Tall g n) (T : TameL W g n) (p : Root (tape g n))
    (r : HasRankRaw (tape g n) x) : (ω:O)^x = x ↔ 5 ≤ pt g n := by
  refine ⟨fun fx => ?_,H.fixed T p r⟩
  have l := H.four
  rcases l.eq_or_lt with rfl|l
  · rw [H.base] at r
    obtain rfl := hasRankRaw_unique r RoadCrossRoot.Calc.atom_block.rank
    obtain ⟨a,e⟩ := RoadCrossRoot.Compose.eps_index fx
    exact absurd e (omega0_lt_epsilon a).ne
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply H.higher (by omega) le_rfl
  intro k
  have root := pre_root p (Nat.le_succ _) (by omega)
  obtain ⟨z,q⟩ := root.ranked
  have lo := (H.pre (by omega) (Nat.le_succ n)).omega root q
  have lt := (prefix_lt p r q (tape_pre (Nat.le_succ _)) (by simp; omega)).2
    (by intro eq; have := congrArg List.length eq; simp at this)
  exact (diagonal_below fx lo lt).ne (H.diagonal T p r (by omega) k q).symm

/-- A genuine limit row in the restricted family with the given rank. -/
def Hit (P : Pat) (W : ℕ) (x : O) : Prop :=
  ∃ g n a, Reaches P (tape g (n+1)) ∧ Tall g (n+1) ∧ TameL W g (n+1) ∧
    4 ≤ n ∧ g (n+1) = N a ∧ HasRankRaw (tape g (n+1)) x

theorem Hit.lift {Q : Pat} (w : Reaches P Q) (h : Hit Q W x) : Hit P W x := by
  obtain ⟨g,n,a,p,t⟩ := h
  exact ⟨_,_,_,w.trans p,t⟩

private theorem hit_aux {e : O} (he : (ω:O)^e = e)
    (acc : Acc (StepR rawStep) P) :
    ∀ ⦃g n W x⦄, Reaches P (tape g n) → Tall g n → TameL W g n →
      Root (tape g n) → HasRankRaw (tape g n) x → e ≤ x → Hit (tape g n) W e := by
  induction acc with
  | intro P _ ih =>
    intro g n W x w H T p r le
    cases w with
    | tail t s => exact ih _ s t H T p r le
    | refl =>
    have l := H.four
    rcases l.eq_or_lt with rfl|l
    · rw [H.base] at r
      obtain rfl := hasRankRaw_unique r RoadCrossRoot.Calc.atom_block.rank
      obtain ⟨a,rfl⟩ := RoadCrossRoot.Compose.eps_index he
      exact False.elim ((omega0_lt_epsilon a).not_ge le)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have l4 : 4 ≤ n := by omega
    by_cases k : g (n+1) = K 4
    · have s := reach_pre p (tape_pre (Nat.le_succ n)) (by simp; omega)
      have root := p.reached s
      obtain ⟨z,q⟩ := root.ranked
      have A := H.pre l4 (Nat.le_succ n)
      have ez : e ≤ z := by
        by_contra! bad
        exact (diagonal_below he (A.omega root q) bad).not_ge (le.trans_eq (H.diagonal T p r l4 k q))
      obtain ⟨Q,v,u⟩ := (RoadCrossRoot.Calc.reach_cases s).resolve_left (by
        intro eq
        have := congrArg List.length eq
        simp at this)
      exact (ih _ v u A (.inl T.drop) root q ez).lift s
    by_cases c : ∃ a, g (n+1) = N a
    · obtain ⟨a,aN⟩ := c
      rcases le.eq_or_lt with rfl|lt
      · exact ⟨g,n,a,.refl _,H,T,l4,aN,r⟩
      obtain ⟨_,_,_,f,eq,hf⟩ := H.limit_case T p r l4 aN
      rw [eq] at lt
      obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp lt
      obtain ⟨s,t,u,v,_⟩ := hf j
      exact (ih _ ⟨j,s⟩ (.refl _) u (.inl v) (p.child s) t hj.le).lift (.single ⟨j,s⟩)
    push Not at c
    obtain ⟨h,m,s,t,L,_,_,Q,_⟩ := H.transient T l4 k c r
    exact (ih _ ⟨0,s⟩ (.refl _) Q L (p.child s) t le).lift (.single ⟨0,s⟩)

/-- No epsilon number can be skipped on the descent to the four-row prefix. -/
theorem Tall.hit (H : Tall g n) (T : TameL W g n) (p : Root (tape g n))
    (r : HasRankRaw (tape g n) x) (fy : (ω:O)^y = y) (le : y ≤ x) :
    Hit (tape g n) W y :=
  hit_aux fy (raw_calls_accessible r) (.refl _) H T p r le

/-- Every epsilon number below C occurs in this one family. -/
theorem hit_below (h : ε_ x < coreBound) : ∃ b, Hit (pairR b) (b+1) (ε_ x) := by
  obtain ⟨b,y,r,l⟩ := pair_cover h
  obtain ⟨j,w⟩ := pairR_in b
  exact ⟨b,(pairTall b).hit (pair_core b) ((rootAt epsilon_jump _).1.reached w) r (omega0_opow_epsilon x) l⟩

end LogicUnity.CrossRepo.CodexCrossRoot

