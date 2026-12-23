import LogicUnity.CrossRepo.RoadCrossRootOpsHighRel
/-!
# CROSS-ROOT: the order of the tapes of all chain cones by their rows

* `Dl Q P` (decidable): the rows of `Q` come before those of `P`: at the first difference `Q` has ended, or its row has smaller depth, or the same depth and a smaller kind and level.
* **`dl_iff`**: for tapes of the chain cones `Dl Q P` holds exactly if `P` reaches `Q` and is not equal to it. **`dl_rank`**: then the rank of `Q` is at most that of `P`. `rank_dl`: a smaller rank gives `Dl`. No bound for the rank.
* `LiftOrd`: a definition, not a theorem: `LiftEmb` does not go against `Dl` except for `VStep`. **`lift_rank_all`**: under `LiftOrd` maps of rows are monotone for the rank on all chain cones. `lift_ord_below`: below `C` it holds.
* `RelA`: a map of rows that does not go against `Dl`. Decidable, **`relA_rank`** monotone for the rank, **`relA_wqo`** a well-quasi-order, on all chain cones.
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
open Shape (Kd NestL LiftEmb kdAt dep kno kle Dn)
variable {x y z : O} {P Q U N : Pat} {i k n : ℕ}

/-- **The order by rows.** -/
def Dl (Q P : Pat) : Prop := Dn (kdAt Q) Q.length (kdAt P) P.length
instance : DecidableRel Dl := fun Q P => decidable_of_iff (∃ k < P.length+1, 3 ≤ k ∧ (∀ i < k, kdAt Q i = kdAt P i) ∧ (Q.length < k ∨ k ≤ Q.length ∧ (dep (kdAt Q) k < dep (kdAt P) k ∨ dep (kdAt Q) k = dep (kdAt P) k ∧ ¬ kle (kno (kdAt P) k) (kno (kdAt Q) k))))
  ⟨fun ⟨k,a,b,c⟩ => ⟨k,b,by omega,c⟩,fun ⟨k,b,a,c⟩ => ⟨k,by omega,b,c⟩⟩
theorem kd_low (l : i < 3) : kdAt P i = .B := by unfold Shape.kdAt Shape.rd; rw [if_pos (by omega)]
theorem dep_kd {g : ℕ → Kd} (G : Shape.Good g (n+1)) : ∀ i, 1 ≤ i → i ≤ n → dep (kdAt (Shape.tape g n)) i = dep g i := by
  have zero : ∀ f : ℕ → Kd, dep f 0 = 0 := fun f => by rw [Shape.dep,dif_neg (by omega)]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a b
    have p : Shape.pt (kdAt (Shape.tape g n)) i = Shape.pt g i := Shape.pt_congr (Shape.kdAt_tape G a b)
    have l := Shape.pt_lt (G i a (by omega)) a
    rw [Shape.dep_succ (p.trans_lt l),Shape.dep_succ l,p]
    rcases Nat.eq_zero_or_pos (Shape.pt g i) with c|c
    · rw [c,zero,zero]
    · rw [ih _ l c (by omega)]
theorem kno_kd {g : ℕ → Kd} (G : Shape.Good g (n+1)) (a : 1 ≤ i) (b : i ≤ n) : kno (kdAt (Shape.tape g n)) i = kno g i :=
  (Shape.kno_congr G (g':=kdAt (Shape.tape g n)) (fun i a b => Shape.kdAt_tape G a b) a b).1
theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.Dn.dl {g h : ℕ → Kd} {n m : ℕ} (G : Shape.Good g (n+1)) (H : Shape.Good h (m+1)) (D : Dn h m g n) : Dl (Shape.tape h m) (Shape.tape g n) := by
  obtain ⟨k,k3,kn,E,D⟩ := D
  unfold Dl; rw [Shape.tape_length,Shape.tape_length]
  have E' : ∀ k ≤ m+1, k ≤ n+1 → (∀ i < k, h i = g i) → ∀ i < k, kdAt (Shape.tape h m) i = kdAt (Shape.tape g n) i := fun k a b E i l => by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · rw [kd_low (by omega),kd_low (by omega)]
    · rw [Shape.kdAt_tape H p (by omega),Shape.kdAt_tape G p (by omega)]; exact E i l
  by_cases c : k ≤ m+1
  · refine ⟨k,k3,kn,E' k c (by omega) E,D.imp_right fun ⟨a,b⟩ => ⟨a,?_⟩⟩
    rwa [dep_kd G k (by omega) kn,dep_kd H k (by omega) a,kno_kd G (by omega) kn,kno_kd H (by omega) a]
  by_cases m2 : 2 ≤ m
  · exact ⟨m+1,by omega,by omega,E' _ le_rfl (by omega) fun i l => E i (by omega),.inl (by omega)⟩
  · exact ⟨3,le_rfl,by omega,fun i l => by rw [kd_low l,kd_low l],.inl (by omega)⟩
/-- Equal rows up to `k` give equal depth, kind and level. -/
theorem same_row (hP : InCh P) (hQ : InCh Q) (E : ∀ i ≤ k, kdAt P i = kdAt Q i) (k1 : 1 ≤ k) (kp : k ≤ P.length) (kq : k ≤ Q.length) :
    dep (kdAt P) k = dep (kdAt Q) k ∧ kno (kdAt P) k = kno (kdAt Q) k := by
  refine ⟨Shape.dep_old E k le_rfl,?_⟩
  obtain ⟨i,u⟩ := hP
  obtain ⟨g,n,rfl,T⟩ := Shape.cone_lw u
  obtain ⟨j,u'⟩ := hQ
  obtain ⟨h,m,rfl,T'⟩ := Shape.cone_lw u'
  rw [Shape.tape_length] at kp kq
  rw [kno_kd T.good k1 kp,kno_kd T'.good k1 kq]
  refine (Shape.kno_congr (T'.good.mono (show k+1 ≤ m+1 by omega)) (fun i a b => ?_) k1 le_rfl).1
  rw [← Shape.kdAt_tape T.good a (by omega),← Shape.kdAt_tape T'.good a (by omega)]; exact E i b
/-- The order is strict. -/
theorem Dl.asymm (hP : InCh P) (hQ : InCh Q) (A : Dl P Q) (B : Dl Q P) : False := by
  obtain ⟨k,k3,kn,E,D⟩ := A
  obtain ⟨k',k3',kn',E',D'⟩ := B
  rcases Nat.lt_trichotomy k k' with c|rfl|c
  · have := same_row hP hQ (k:=k) (fun i l => (E' i (by omega)).symm) (by omega) (by omega) (by omega)
    rw [this.1,this.2] at D; unfold Shape.kle at D; omega
  · unfold Shape.kle at D D'; omega
  · have := same_row hP hQ (k:=k') (fun i l => E i (by omega)) (by omega) (by omega) (by omega)
    rw [this.1,this.2] at D'; unfold Shape.kle at D'; omega
/-- **A tape that is reached comes before.** -/
theorem reach_dl (hP : InCh P) (w : Reaches P Q) (ne : P ≠ Q) : Dl Q P := by
  obtain ⟨i,u⟩ := hP
  obtain ⟨g,n,rfl,T⟩ := Shape.cone_lw u
  obtain ⟨h,m,rfl,T',H⟩ := T.reach ((rootAt epsilon_jump i).1.reached u) w
  rcases H with ⟨rfl,rfl⟩|H
  · exact absurd rfl ne
  · exact H.dl T.good T'.good
theorem reach_total (hP : InCh P) (hQ : InCh Q) : Reaches P Q ∨ Reaches Q P := by
  obtain ⟨N,w,w'⟩ := CNam.cone_two hP hQ
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  exact cone_total (raw_calls_accessible rN) hN w w'
/-- **The order by rows is the order of the cones.** -/
theorem dl_iff (hP : InCh P) (hQ : InCh Q) : Dl Q P ↔ Reaches P Q ∧ P ≠ Q := by
  refine ⟨fun D => ?_,fun ⟨w,ne⟩ => reach_dl hP w ne⟩
  have ne : P ≠ Q := fun e => by subst e; exact D.asymm hP hP D
  exact ⟨(reach_total hP hQ).resolve_right fun w => D.asymm hQ hP (reach_dl hQ w ne.symm),ne⟩
theorem dl_total (hP : InCh P) (hQ : InCh Q) (ne : P ≠ Q) : Dl P Q ∨ Dl Q P :=
  (reach_total hP hQ).symm.imp (fun w => reach_dl hQ w ne.symm) fun w => reach_dl hP w ne
/-- **Monotone for the rank**, with no bound. -/
theorem dl_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (D : Dl Q P) : z ≤ x := by
  obtain ⟨u,l,ru⟩ := reach_rank ((dl_iff hP hQ).mp D).1 r
  exact hasRankRaw_unique r' ru ▸ l
theorem rank_dl (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : z < x) : Dl Q P := by
  have ne : P ≠ Q := fun e => by subst e; exact l.ne' (hasRankRaw_unique r r')
  exact (dl_total hP hQ ne).resolve_left fun D => (dl_rank hQ hP r' r D).not_gt l
/-- **What is open from `C` on, as a statement on rows only**: no tape has a map of rows into a tape that comes before it, except for `VStep`. A definition, not a theorem. -/
def LiftOrd : Prop := ∀ P Q : Pat, InCh P → InCh Q → LiftEmb P Q → Dl Q P → Shape.VStep P Q
/-- **Under `LiftOrd` maps of rows are monotone for the rank on all chain cones.** -/
theorem lift_rank_all (H : LiftOrd) (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (M : LiftEmb P Q) (v : ¬ Shape.VStep P Q) : x ≤ z := by
  by_contra! c
  exact v (H P Q hP hQ M (rank_dl hP hQ r r' c))
/-- **Below `C` it holds**, also for tapes of equal rank. -/
theorem lift_ord_below (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (l : x < coreBound) (M : LiftEmb P Q) (D : Dl Q P) : Shape.VStep P Q := by
  obtain ⟨w,ne⟩ := (dl_iff hP hQ).mp D
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := lift_of ry hP r ly
  obtain ⟨h,m,rfl,T',q⟩ := T.reach w
  rcases q with ⟨rfl,rfl⟩|q
  · exact absurd rfl ne
  · rcases Shape.LiftL.lx_cases T.nest T'.nest q with q|q
    · exact absurd q (T'.not_liftc T.nest M)
    · exact (Shape.vstep_iff T.nest.tame.good T'.nest.tame.good).mpr q

/-! ## A relation on all chain cones -/

/-- A map of rows that does not go against the order by rows. -/
def RelA (P Q : Pat) : Prop := LiftEmb P Q ∧ ¬ Dl Q P
instance : DecidableRel RelA := fun _ _ => inferInstanceAs (Decidable (_ ∧ ¬ _))
/-- **Monotone for the rank on all chain cones**, with no hypothesis. -/
theorem relA_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (H : RelA P Q) : x ≤ z := by
  by_contra! c
  exact H.2 (rank_dl hP hQ r r' c)
/-- It is the largest part of `LiftEmb` that is monotone for reaching. -/
theorem relA_iff (hP : InCh P) (hQ : InCh Q) : RelA P Q ↔ LiftEmb P Q ∧ Reaches Q P := by
  refine and_congr_right fun _ => ⟨fun h => ?_,fun w D => ?_⟩
  · by_cases e : P = Q
    · subst e; exact Reaches.refl _
    · exact ((dl_iff hQ hP).mp ((dl_total hP hQ e).resolve_right h)).1
  · obtain ⟨w',ne⟩ := (dl_iff hP hQ).mp D
    exact D.asymm hQ hP (reach_dl hQ w ne.symm)
/-- **It is a well-quasi-order on the tapes of all chain cones.** -/
theorem relA_wqo (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) : ∃ i j, i < j ∧ RelA (P i) (P j) := by
  obtain ⟨s,hs⟩ := reach_wqo.exists_monotone_subseq fun i => ⟨P i,hP i⟩
  obtain ⟨i,j,ij,H⟩ := lift_wqo_all (fun i => P (s i)) fun i => hP _
  exact ⟨s i,s j,s.strictMono ij,(relA_iff (hP _) (hP _)).mpr ⟨H,hs i j ij.le⟩⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dl_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dl_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_rank_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_ord_below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.relA_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.relA_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.relA_wqo
