import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMain
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftStat
/-!
# CROSS-ROOT: the well-quasi-order for growing levels, reduced to `GapLaw` (which holds: `gap_thm` in `WqoGapMap`, with `gap_law`)

* **`lift_wqo`**, **`lift_names`**: `GapLaw` implies that `LiftEmb` is a well-quasi-order on the tapes of the chain cones with rank below `C` and no row `V`, and `liftC` on the names below `C`.
* **`level_wqo`**: no hypothesis: for tapes below `C` whose levels have a common bound, already `NestEmb` is a well-quasi-order.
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
open Shape (Kd NestL LiftL NestEmb LiftEmb NoV CoreL dep num kno kle kdAt Bd)
open Shape.Kd
open Nest (GapThm GapLaw Tl tp Gr)
variable {x y z θ : O} {i j k m n b c s t r W W' L : ℕ} {P Q U : Pat} {u v : CNam} {g h : ℕ → Kd}

theorem Shape.LiftL.tl (T : LiftL W g n) (C : CoreL W g n) : Tl (dep g) (num W g) n (W+2) :=
  ⟨T.nest.two,T.nest.dp.gr,T.nest.std,fun p q a b c d => T.su C a q b c d,T.nest.rt,fun r a b => C.num_le (by omega) b,fun p c a b d l => T.nest.rise C a b d l⟩
theorem Shape.tp_kle (C : CoreL W g n) (C' : CoreL W' h m) : ∀ i r, 3 ≤ i → i ≤ n → 3 ≤ r → r ≤ m → (tp (W+2) (num W g) i ≤ tp (W'+2) (num W' h) r ↔ kle (kno g i) (kno h r)) := by
  have key : ∀ {W : ℕ} {g : ℕ → Kd} {n i : ℕ}, CoreL W g n → 3 ≤ i → i ≤ n → ((kno g i).1 = 0 ∧ tp (W+2) (num W g) i = ((kno g i).2 : ℕ∞)) ∨ kno g i = (1,0) ∧ tp (W+2) (num W g) i = ⊤ := by
    intro W g n i C a b
    have nk := Shape.num_kno (W:=W) (g:=g) (i:=i)
    unfold tp
    rcases Shape.kno_sh (g:=g) (i:=i) with c|c|c
    · have := C.bd i a b c
      rw [if_pos c] at nk
      exact .inl ⟨c,by rw [if_neg (by omega),nk]⟩
    · rw [c] at nk; exact .inr ⟨c,if_pos nk⟩
    · exfalso
      have := C.num_le (i:=i) (by omega) b
      rw [c] at nk; simp at nk; omega
  intro i r a b c d
  unfold kle
  rcases key C a b with ⟨q,e⟩|⟨q,e⟩ <;> rcases key C' c d with ⟨q',e'⟩|⟨q',e'⟩ <;> rw [e,e',q,q']
  · simp
  · simp
  · simp
  · simp

/-- A tape below `C` without a row `V`, with its laws. -/
theorem lift_tape (hP : InCh P) (r : HasRankRaw P x) (l : x < coreBound) (v : NoV P) : ∃ W g n, P = Shape.tape g n ∧ LiftL W g n ∧ CoreL W g n := by
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := lift_of ry hP r ly
  exact ⟨b+1,g,n,rfl,T,T.nest.core v⟩
/-- **The reduction for tapes.** -/
theorem lift_wqo (H : GapLaw) (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) (r : ∀ i, ∃ x < coreBound, HasRankRaw (P i) x) (v : ∀ i, NoV (P i)) : ∃ i j, i < j ∧ LiftEmb (P i) (P j) := by
  have q : ∀ i, ∃ W g n, P i = Shape.tape g n ∧ LiftL W g n ∧ CoreL W g n := fun i => by
    obtain ⟨x,lx,rx⟩ := r i; exact lift_tape (hP i) rx lx (v i)
  choose W g n e T C using q
  obtain ⟨i,j,f,ij,M⟩ := H (fun i => dep (g i)) (fun i => num (W i) (g i)) n (fun i => W i+2) fun i => (T i).tl (C i)
  refine ⟨i,j,ij,?_⟩
  rw [e i,e j]
  exact (Shape.lift_iff (T i).nest.tame.good (T j).nest.tame.good).mpr ⟨f,.of_umap M (T i).nest.dp (T j).nest.dp (Shape.tp_kle (C i) (C j))⟩
/-- **The reduction for names**: under the gap statement `liftC` is a well-quasi-order on the names below `C`. -/
theorem lift_names (H : GapLaw) : WellQuasiOrdered fun u v : {u : CNam // u.ord < coreBound} => liftC u.1 v.1 := fun f =>
  lift_wqo H (fun i => CNam.leastT (f i).1) (fun i => (CNam.leastT_early _).cone) (fun i => ⟨_,(f i).2,CNam.leastT_rank _⟩) fun i => least_noV (f i).2
theorem lift_names' (H : GapThm) : WellQuasiOrdered fun u v : {u : CNam // u.ord < coreBound} => liftC u.1 v.1 := lift_names (Nest.gap_law H)

/-- **Bounded levels, with no hypothesis**: `NestEmb` is a well-quasi-order on the tapes below `C` in which all rows `S` have number at most `L+1`. -/
theorem level_wqo (L : ℕ) (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) (r : ∀ i, ∃ x < coreBound, HasRankRaw (P i) x)
    (bd : ∀ i a, 3 ≤ a → a ≤ (P i).length → (kno (kdAt (P i)) a).2 ≤ L+1) : ∃ i j, i < j ∧ NestEmb (P i) (P j) := by
  have q : ∀ i, ∃ W g n, P i = Shape.tape g n ∧ NestL W g n := fun i => by
    obtain ⟨x,lx,rx⟩ := r i
    obtain ⟨b,y,ry,ly⟩ := cover_lt lx
    obtain ⟨g,n,e,T⟩ := nest_of ry (hP i) rx ly
    exact ⟨_,g,n,e,T⟩
  choose W g n e T using q
  have B : ∀ i, Bd L (g i) (n i) := fun i a a3 b _ => by
    have q := bd i a a3 (by rw [e i,Shape.tape_length]; exact b)
    rw [e i] at q
    rwa [(Shape.kno_congr (T i).tame.good (fun a a1 b => Shape.kdAt_tape (T i).tame.good a1 b) (by omega) b).1] at q
  obtain ⟨i,j,f,⟨ij,M,_⟩|⟨i,c⟩⟩ := Nest.rmap_wqo (K:=L+4) (fun i => dep (g i)) (fun i => num L (g i)) n (fun i => (T i).dp.gr) (fun i r a b => Shape.num_lt (B i) a b)
  · exact ⟨i,j,ij,by rw [e i,e j]; exact (Shape.emb_iff (T i).tame.good (T j).tame.good).mpr ⟨f,.of_rmap M (T i).dp (T j).dp (B i) (B j)⟩⟩
  · exact absurd (T i).two (by omega)
/-- So in a sequence of names below `C` without `liftC (f i) (f j)`, `i < j`, the levels are unbounded. -/
theorem bad_levels (f : ℕ → CNam) (l : ∀ i, (f i).ord < coreBound) (bad : ∀ i j, i < j → ¬ liftC (f i) (f j)) (L : ℕ) :
    ∃ i a, 3 ≤ a ∧ a ≤ (CNam.leastT (f i)).length ∧ L+1 < (kno (kdAt (CNam.leastT (f i))) a).2 := by
  by_contra! c
  obtain ⟨i,j,ij,H⟩ := level_wqo L (fun i => CNam.leastT (f i)) (fun i => (CNam.leastT_early _).cone) (fun i => ⟨_,l i,CNam.leastT_rank _⟩) c
  exact bad i j ij (nestC_lift H)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_names'
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.bad_levels
