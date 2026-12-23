import LogicUnity.CrossRepo.RoadCrossRootOpsNestEmb
import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeMain
/-!
# CROSS-ROOT: a structural well-quasi-order on the tapes of the chain cones below `C`

The relation `NestEmb` (`OpsNestEmb`) on the tapes of the chain cones, that is, the tapes reached from a base `family epsStep i`.
* **`nest_rank`**: `NestEmb P Q` implies `rank P ≤ rank Q`, for ranks below `C`.
* **`nest_wqo`**: in every sequence of such tapes with ranks below one `θ < C` an earlier tape embeds in a later one. The proof uses Kruskal's theorem with the gap condition for finitely many labels, not the ranks.
* `nest_refl`, `nest_trans`; `nest_names`: the same on names, by their least tapes.
* `row_order`: for ranks below `C`, the tape of smaller rank is smaller in the lexicographic order of (depth, number) of the rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd TameL NestL NestEmb dep num)
open Shape.Kd
open Nest (Cd Mat SL Lx)
variable {x y z θ : O} {i j k m n b c s t W : ℕ} {P Q U : Pat} {u v : CNam} {g h : ℕ → Kd}

theorem pair_dep : dep pairK 2 = 2 ∧ dep pairK 3 = 3 ∧ dep pairK 4 = 4 ∧ dep pairK 5 = 5 ∧ (∀ i, 6 ≤ i → i % 2 = 0 → dep pairK i = 6) ∧ ∀ i, 6 ≤ i → i % 2 = 1 → dep pairK i = 7 := by
  have d2 := Shape.dep_two (pairK_good 2) le_rfl
  have d3 : dep pairK 3 = 3 := by rw [Shape.dep_succ (by decide),show Shape.pt pairK 3 = 2 from rfl,d2]
  have d4 : dep pairK 4 = 4 := by rw [Shape.dep_succ (by decide),show Shape.pt pairK 4 = 3 from rfl,d3]
  have d5 : dep pairK 5 = 5 := by rw [Shape.dep_succ (by decide),show Shape.pt pairK 5 = 4 from rfl,d4]
  have de : ∀ i, 6 ≤ i → i % 2 = 0 → dep pairK i = 6 := fun i a b => by
    have p := Shape.pt_F (pairK_F a b)
    rw [Shape.dep_succ (by omega),p,d5]
  refine ⟨d2,d3,d4,d5,de,fun i a b => ?_⟩
  have p := Shape.pt_K (pairK_K a b)
  rw [Shape.dep_succ (by omega),p,de (i-1) (by omega) (by omega)]
theorem pair_num (i5 : 5 ≤ i) : num W pairK i = W+2 := by
  rcases i5.eq_or_lt with rfl|i5
  · exact Shape.num_K (a:=4) rfl
  rcases Nat.mod_two_eq_zero_or_one i with e|e
  · exact Shape.num_F (pairK_F i5 e)
  · exact Shape.num_K (pairK_K i5 e)
/-- **The tapes `pairR b` satisfy the laws.** -/
theorem pair_nest (b : ℕ) : NestL (b+1) pairK (5+2*b) := by
  obtain ⟨d2,d3,d4,d5,de,dd⟩ := pair_dep
  have n3 : num (b+1) pairK 3 = 0 := Shape.num_R rfl
  have n4 : num (b+1) pairK 4 = 1 := Shape.num_N (a:=3) rfl
  have np : ∀ i, 5 ≤ i → num (b+1) pairK i = b+1+2 := fun i a => pair_num a
  have cs : ∀ i, 3 ≤ i → i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i ∧ i % 2 = 0 ∨ 6 ≤ i ∧ i % 2 = 1 := fun i a => by omega
  refine ⟨by omega,pair_core b,⟨fun p q p3 pq _ _ e => ?_,fun p q i p3 pq i1 _ C M gt => ?_⟩,fun m t z m1 _ e => ?_⟩
  · have q5 : 5 ≤ p := by
      by_contra c
      rcases cs p p3 with rfl|rfl|rfl|⟨u,_⟩|⟨u,_⟩ <;> rcases cs q (by omega) with rfl|rfl|rfl|⟨v,w⟩|⟨v,w⟩ <;>
        first | omega | (rw [de _ v w] at e; omega) | (rw [dd _ v w] at e; omega)
    rw [np p q5,np q (by omega)]
  · have nn := C.num
    have q5 : 5 ≤ p := by
      by_contra c
      have h4 : num (b+1) pairK p ≤ 1 := by rcases (show p = 3 ∨ p = 4 by omega) with rfl|rfl <;> omega
      rcases (show q = 4 ∨ 5 ≤ q by omega) with rfl|h
      · obtain rfl : p = 3 := by omega
        omega
      · rw [np q h] at nn; omega
    rw [np (p+i) (by omega),np (q+i) (by omega)]
    -- `q` is a row `F 5` and `i = 1`
    have qe : q % 2 = 0 := by
      by_contra c
      rw [dd q (by omega) (by omega)] at gt
      rcases Nat.mod_two_eq_zero_or_one (q+i) with w|w
      · rw [de _ (by omega) w] at gt; omega
      · rw [dd _ (by omega) w] at gt; omega
    have dq := de q (by omega) qe
    have i1' : i = 1 := by
      by_contra c
      rcases (show i = 2 ∨ 2 < i by omega) with rfl|c
      · rw [de (q+2) (by omega) (by omega)] at gt; omega
      · have := (M 2 (by omega) c).2.2
        rw [de (q+2) (by omega) (by omega)] at this; omega
    subst i1'
    rw [dq,dd (q+1) (by omega) (by omega)]
    have le := C.le
    rcases q5.eq_or_lt with rfl|q6
    · rw [d5,de 6 le_rfl rfl]; omega
    · rcases Nat.mod_two_eq_zero_or_one p with w|w
      · rw [de p q6 w,dd (p+1) (by omega) (by omega)]; omega
      · rw [dd p q6 w,dq] at le; omega
  · exfalso
    rcases Nat.lt_or_ge m 6 with c|c
    · have : ∀ m, m < 6 → ∀ x ∈ [pairK m], (match x with | S _ _ => false | _ => true) = true := by decide
      have := this m c _ (List.mem_singleton.mpr rfl)
      rw [e] at this; cases this
    · rcases Nat.mod_two_eq_zero_or_one m with w|w
      · rw [pairK_F c w] at e; cases e
      · rw [pairK_K c w] at e; cases e

/-- `P` is a tape of a chain cone. -/
def InCh (P : Pat) : Prop := ∃ i, Reaches (family epsStep i) P

theorem nest_of (ry : HasRankRaw (pairR b) y) (hP : InCh P) (r : HasRankRaw P x) (l : x < y) : ∃ g n, P = Shape.tape g n ∧ NestL (b+1) g n := by
  obtain ⟨N,wP,wu⟩ := CNam.cone_two (pairR_in b) hP
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨g,n,e,T,_⟩ := (pair_nest b).reach (cone_chain (raw_calls_accessible rN) hN wu wP r ry l)
  exact ⟨g,n,e,T⟩
theorem cover_lt (h : x < coreBound) : ∃ b y, HasRankRaw (pairR b) y ∧ x < y := by
  obtain ⟨b,y,r,l⟩ := pair_cover (core_succ h)
  exact ⟨b,y,r,(lt_add_one x).trans_le l⟩
/-- **Ranks and rows.** The tape of smaller rank is smaller in the lexicographic order of depth and number. -/
theorem row_order (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : z < x) (ry : HasRankRaw (pairR b) y) (ly : x < y) :
    ∃ g n h m, P = Shape.tape g n ∧ Q = Shape.tape h m ∧ NestL (b+1) g n ∧ NestL (b+1) h m ∧ Lx (dep h) (num (b+1) h) m (dep g) (num (b+1) g) n := by
  obtain ⟨g,n,rfl,T⟩ := nest_of ry hP r ly
  obtain ⟨N,wP,wu⟩ := CNam.cone_two hP hQ
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨h,m,rfl,T',q⟩ := T.reach (cone_chain (raw_calls_accessible rN) hN wu wP r' r l)
  rcases q with ⟨rfl,rfl⟩|q
  · exact absurd (hasRankRaw_unique r r') l.ne'
  · exact ⟨g,n,h,m,rfl,rfl,T,T',q⟩

/-- **The relation is monotone for the rank.** -/
theorem nest_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : x < coreBound) (H : NestEmb P Q) : x ≤ z := by
  by_contra! c
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,h,m,rfl,rfl,T,T',q⟩ := row_order hP hQ r r' c ry ly
  exact T.not_lx T' H q
/-- **It is a well-quasi-order below every `θ < C`.** -/
theorem nest_wqo (l : θ < coreBound) (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) (r : ∀ i, ∃ x < θ, HasRankRaw (P i) x) : ∃ i j, i < j ∧ NestEmb (P i) (P j) := by
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  have q : ∀ i, ∃ g n, P i = Shape.tape g n ∧ NestL (b+1) g n := fun i => by
    obtain ⟨x,lx,rx⟩ := r i
    exact nest_of ry (hP i) rx (lx.trans ly)
  choose g n e T using q
  obtain ⟨i,j,ij,H⟩ := Shape.nestL_wqo g n T
  exact ⟨i,j,ij,by rw [e i,e j]; exact H⟩
theorem nest_refl (hP : InCh P) (r : HasRankRaw P x) (l : x < coreBound) : NestEmb P P := by
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := nest_of ry hP r ly
  exact T.refl
theorem nest_trans (hP : InCh P) (hQ : InCh Q) (hU : InCh U) (r : HasRankRaw P x) (r' : HasRankRaw Q y) (r'' : HasRankRaw U z) (l : z < coreBound) (ly : y < coreBound)
    (lx : x < coreBound) (A : NestEmb P Q) (A' : NestEmb Q U) : NestEmb P U := by
  have xy := nest_rank hP hQ r r' lx A
  have yz := nest_rank hQ hU r' r'' ly A'
  obtain ⟨b,w,rw,lw⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := nest_of rw hP r ((xy.trans yz).trans_lt lw)
  obtain ⟨h,m,rfl,T'⟩ := nest_of rw hQ r' (yz.trans_lt lw)
  obtain ⟨g',k,rfl,T''⟩ := nest_of rw hU r'' lw
  exact T.trans T' T'' A A'

/-! ## Names -/

/-- The relation on names: the least tape of `u` embeds in the least tape of `v`. -/
def nestC (u v : CNam) : Prop := NestEmb (CNam.leastT u) (CNam.leastT v)
instance : DecidableRel nestC := fun _ _ => inferInstanceAs (Decidable (NestEmb _ _))
theorem nestC_ord (l : u.ord < coreBound) (H : nestC u v) : u.ord ≤ v.ord :=
  nest_rank (CNam.leastT_early u).cone (CNam.leastT_early v).cone (CNam.leastT_rank u) (CNam.leastT_rank v) l H
/-- **Names below `θ < C`**: a well-quasi-order, and a partial order. -/
theorem nest_names (l : θ < coreBound) : WellQuasiOrdered fun u v : {u : CNam // u.ord < θ} => nestC u.1 v.1 := fun f => by
  obtain ⟨i,j,ij,H⟩ := nest_wqo l (fun i => CNam.leastT (f i).1) (fun i => (CNam.leastT_early _).cone) fun i => ⟨_,(f i).2,CNam.leastT_rank _⟩
  exact ⟨i,j,ij,H⟩
theorem nestC_antisymm (l : u.ord < coreBound) (l' : v.ord < coreBound) (H : nestC u v) (H' : nestC v u) : u = v :=
  CNam.ord_inj ((nestC_ord l H).antisymm (nestC_ord l' H'))
theorem nestC_refl (l : u.ord < coreBound) : nestC u u := nest_refl (CNam.leastT_early u).cone (CNam.leastT_rank u) l
theorem nestC_trans {w : CNam} (l : u.ord < coreBound) (l' : v.ord < coreBound) (l'' : w.ord < coreBound) (H : nestC u v) (H' : nestC v w) : nestC u w :=
  nest_trans (CNam.leastT_early u).cone (CNam.leastT_early v).cone (CNam.leastT_early w).cone (CNam.leastT_rank u) (CNam.leastT_rank v) (CNam.leastT_rank w) l'' l' l H H'
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nest_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nest_wqo
