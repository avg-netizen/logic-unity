import LogicUnity.CrossRepo.AppRank
import LogicUnity.CrossRepo.RawTransientClosure

/-! A top label separate from the critical point restores genuine same-top
application descent. Finite table coordinates nevertheless force finite
height. This does not rule out a limit top or a richer ordinal valuation. -/
namespace LogicUnity.CrossRepo.AppTopFinite

open Ordinal LogicUnity.CrossRepo.LaverFBridge LogicUnity.CrossRepo.AppRank

/-- A separately chosen top stage together with a term active at that stage. -/
structure Label (S : LevelSystem) where
  top : ℕ
  term : S.T
  active : S.val top term ≠ 0

variable {S : LevelSystem}

/-- Compare top stages first. At equal stage, move downward by genuine
application, with equality read in the entire family of tables. -/
def Below (x y : Label S) : Prop :=
  x.top < y.top ∨
    (x.top = y.top ∧ ∃ c, ∀ n, S.val n x.term = S.val n (S.dot y.term c))

def key (x : Label S) : ℕ :=
  2 ^ x.top + (2 ^ x.top - 1 - S.val x.top x.term)

private theorem key_lo (x : Label S) : 2 ^ x.top ≤ key x := by
  unfold key; omega

private theorem key_hi (x : Label S) : key x < 2 ^ (x.top+1) := by
  unfold key
  rw [pow_succ]
  have h : 0 < (2:ℕ)^x.top := by positivity
  omega

theorem value_lt_of_same_top {x y : Label S} (ht : x.top = y.top) {c : S.T}
    (h : ∀ n, S.val n x.term = S.val n (S.dot y.term c)) :
    S.val y.top y.term < S.val x.top x.term := by
  have eq := h y.top
  rw [S.val_dot] at eq
  rcases S.fls y.top _ (S.val y.top c) y.active (S.bound _ _) (S.bound _ _) with z | lt
  · exact (x.active (ht.symm ▸ eq.trans z)).elim
  · rw [← eq, ← ht] at lt
    exact ht ▸ lt

theorem key_lt {x y : Label S} (h : Below x y) : key x < key y := by
  rcases h with h | ⟨ht,c,h⟩
  · have hp : (2:ℕ)^(x.top+1) ≤ 2^y.top :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (key_hi x).trans_le (hp.trans (key_lo y))
  · have hv := value_lt_of_same_top ht h
    have hx := S.bound x.top x.term
    have hy := S.bound y.top y.term
    unfold key
    rw [ht] at hx hv ⊢
    omega

theorem wellFounded (S : LevelSystem) : WellFounded (@Below S) :=
  (measure key).wf.mono (fun _ _ h => key_lt h)

instance (S : LevelSystem) : IsWellFounded (Label S) Below := ⟨wellFounded S⟩

noncomputable def height (x : Label S) : Ordinal.{0} :=
  IsWellFounded.rank Below x

theorem height_le_key (x : Label S) : height x ≤ (key x : Ordinal.{0}) := by
  induction x using (wellFounded S).induction with
  | h x ih =>
    show IsWellFounded.rank Below x ≤ _
    rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    intro y
    rw [Order.succ_le_iff]
    exact (ih _ y.property).trans_lt (by exact_mod_cast key_lt y.property)

theorem height_lt_omega (x : Label S) : height x < Ordinal.omega0 :=
  (height_le_key x).trans_lt (Ordinal.natCast_lt_omega0 _)

theorem no_omega_chain_below (f : ℕ → Label S) (y : Label S)
    (hs : ∀ n, Below (f n) (f (n+1))) (hb : ∀ n, Below (f n) y) : False := by
  have h : ∀ n, n ≤ key (f n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hlt := key_lt (hs n)
      omega
  exact (not_lt_of_ge (h (key y))) (key_lt (hb (key y)))

/-- The equal-top clause is not dead: at stage 2, the generator and
its self-application represent 1 and 2 in the finite table. -/
theorem actual_same_top :
    ∃ x y : Label laverLevels, x.top = y.top ∧ Below x y := by
  let g : LTerm := .gen
  have vy : laverLevels.val 2 g ≠ 0 := by
    change evalL 2 (rT 0) % 4 ≠ 0
    rw [evalL_rT 2 0 (by decide)]
    decide
  have vx : laverLevels.val 2 (rT 1) ≠ 0 := by
    change evalL 2 (rT 1) % 4 ≠ 0
    rw [evalL_rT 2 1 (by decide)]
    decide
  exact ⟨⟨2,rT 1,vx⟩,⟨2,g,vy⟩,rfl,Or.inr ⟨rfl,g,fun _ => rfl⟩⟩

end LogicUnity.CrossRepo.AppTopFinite

#print axioms LogicUnity.CrossRepo.AppTopFinite.value_lt_of_same_top
#print axioms LogicUnity.CrossRepo.AppTopFinite.height_le_key
#print axioms LogicUnity.CrossRepo.AppTopFinite.height_lt_omega
#print axioms LogicUnity.CrossRepo.AppTopFinite.no_omega_chain_below
#print axioms LogicUnity.CrossRepo.AppTopFinite.actual_same_top
namespace LogicUnity.CrossRepo.AppTopFinite
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.AppRank
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder RawTransientClosure

/-- The first nested forest pattern: one child below a single root. -/
def firstLimit : Pat := succPat 1 ++ [nodeRow 3 4]

theorem firstLimit_kind : LogicUnity.TrackA.Raw.case firstLimit = .limit := by decide

private theorem copies_single_root : ∀ n,
    base ++ copies 3 [nodeRow 0 3] n = succPat n
  | 0 => rfl
  | n+1 => by
    rw [copies, ← List.append_assoc, copies_single_root n, succPat_succ]
    have h3 : 3+n=n+3 := by omega
    have h4 : 4+n=n+3+1 := by omega
    simp [LogicUnity.TrackA.Raw.nodeRow, LogicUnity.TrackA.Raw.mapRow,
      LogicUnity.TrackA.Raw.sh, succPat, List.append_assoc, h3, h4]

/-- Qi's actual positive-input limit call, not an artificial limit label. -/
theorem firstLimit_child (m : ℕ) :
    rawStep firstLimit m = some (succPat (2^(m+1))) := by
  have hv : Valid firstLimit := valid_iff_syntax.mpr (by decide)
  have h := node_step (Y := succPat 1) (a := 3) hv (by decide) (by decide) m
  change rawStep firstLimit m =
    some ((succPat 1).take (3-1) ++ copies 3 ((succPat 1).drop (3-1)) (2^(m+1))) at h
  change rawStep firstLimit m = some (base ++ copies 3 [nodeRow 0 3] (2^(m+1))) at h
  rwa [copies_single_root] at h

theorem firstLimit_rank : HasRankRaw firstLimit Ordinal.omega0 := by
  have r := HasRankRaw.lim (fun m : ℕ => ((2^(m+1) : ℕ) : Ordinal.{0}))
    (fun m => succPat (2^(m+1))) firstLimit_kind firstLimit_child
    (fun m => rank_succPat _)
  have sup : (⨆ m : ℕ, ((2^(m+1) : ℕ) : Ordinal.{0})) = Ordinal.omega0 := by
    apply le_antisymm (Ordinal.iSup_le (fun _ => (Ordinal.natCast_lt_omega0 _).le))
    apply le_of_forall_lt
    intro o ho
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
    have h : n < 2^(n+1) := by
      have h := Nat.lt_two_pow_self (n := n+1)
      omega
    exact (show (n : Ordinal.{0}) < ((2^(n+1) : ℕ) : Ordinal.{0}) by exact_mod_cast h).trans_le
      (Ordinal.le_iSup (fun m : ℕ => ((2^(m+1) : ℕ) : Ordinal.{0})) n)
  exact sup ▸ r

/-- Even a one-way strict comparison on the actual children and their
parent cannot be preserved by the repaired finite-top application order. -/
theorem no_firstLimit_representation (f : Pat → Label S)
    (h : ∀ P Q, RankLtA P Q → Below (f P) (f Q)) : False := by
  apply no_omega_chain_below (fun m => f (succPat (2^(m+1)))) (f firstLimit)
  · intro m
    apply h
    apply (rankLtA_succPat _ _).2
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · intro m
    exact h _ _ ⟨_, _, rank_succPat _, firstLimit_rank, Ordinal.natCast_lt_omega0 _⟩

/-- All root-chain raw successor calls, including the ones between
successive dyadic children of the first limit. -/
theorem successor_call (n : ℕ) :
    rawStep (succPat (n+1)) 0 = some (succPat n) := by
  have hc : LogicUnity.TrackA.Raw.case (succPat (n+1)) = .successor := by
    rw [succPat_succ, case_node, if_pos rfl]
  rw [rawStep, hc, if_pos rfl, succPat_succ, List.dropLast_concat]
  rfl

/-- A stronger obstruction: preserving individual literal calls is
already impossible. No assumption about preserving ordinal ranks,
reflecting order, or injectivity of the labels is needed. -/
theorem no_firstLimit_call_simulation (f : Pat → Label S)
    (hroot : ∀ n, Below (f (succPat n)) (f (succPat (n+1))))
    (hlim : ∀ m, Below (f (succPat (2^(m+1)))) (f firstLimit)) : False := by
  have grow : ∀ n, n ≤ key (f (succPat n)) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have step := key_lt (hroot n)
      omega
  let m := key (f firstLimit)
  have below := key_lt (hlim m)
  have many := grow (2^(m+1))
  have big := Nat.lt_two_pow_self (n := m+1)
  change key (f (succPat (2^(m+1)))) < m at below
  omega

theorem no_raw_call_simulation (f : Pat → Label S)
    (h : ∀ {P Q : Pat} {j : ℕ}, rawStep P j = some Q → Below (f Q) (f P)) :
    False :=
  no_firstLimit_call_simulation f (fun n => h (successor_call n))
    (fun n => h (firstLimit_child n))

end LogicUnity.CrossRepo.AppTopFinite

#print axioms LogicUnity.CrossRepo.AppTopFinite.firstLimit_child
#print axioms LogicUnity.CrossRepo.AppTopFinite.firstLimit_rank
#print axioms LogicUnity.CrossRepo.AppTopFinite.no_firstLimit_representation
#print axioms LogicUnity.CrossRepo.AppTopFinite.successor_call
#print axioms LogicUnity.CrossRepo.AppTopFinite.no_firstLimit_call_simulation
#print axioms LogicUnity.CrossRepo.AppTopFinite.no_raw_call_simulation
