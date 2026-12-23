import LogicUnity.CrossRepo.RoadCrossRootOpsSys
import LogicUnity.CrossRepo.RoadCrossRootOpsRun

/-!
# CROSS-ROOT: sequences, Hardy functions and runs in the cone of any root

* `coneSeq R x n`: the rank of call `n` of the limit tape of rank `x` in the cone of `R`; `coneSeq_eq`: any such tape gives it. **`cone_system`**: for every `Root R` of rank `ρ` this is a system `FSys` for all limits `≤ ρ`.
* `seqT P r n`: the sequence as a program on tapes, without names: call `n` after the calls of rules 2 and 5. `seqT_limit`, `seqT_succ`: its ranks. **`seqT_same`**: in one cone it depends on the rank only, as a tape.
* **`run_hardy`**: for `P` in the cone of a root `R`, `runK 0 d P n` is `hO d` of the rank of `P` along the sequences `coneSeq R`. So with only rule 3 raising the counter the run ends exactly at the Hardy function.
* **`run_between`**: if rules 3 and 4 raise the counter, `H n ≤ run < H (n+1)`. `run_low`: raising it under rules 2 and 5 as well gives at least as much.
* **`run_strict`**: strictly increasing in the counter, for all `t`, `d`; `run_prefix`: a tape runs at least as long as its prefixes. **`run_lt`**: of two tapes in one cone the one of larger rank has the larger run from some counter on (`t = 0`).
* `fastT`: the fast-growing functions on tapes, total by recursion on the calls; **`fastT_eq`**, `fastT_strict`, `fastT_lt`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open Order (IsSuccLimit)
variable {A B N P Q R : Pat} {x y a b ρ : O} {t d i j k m n : ℕ}

/-! ## The sequences of a cone -/

open Classical in
/-- The rank of call `n` of the limit tape of rank `x` in the cone of `R`. -/
noncomputable def coneSeq (R : Pat) (x : O) (n : ℕ) : O :=
  if h : ∃ a N A, Reaches R N ∧ Raw.case N = .limit ∧ HasRankRaw N x ∧ rawStep N n = some A ∧ HasRankRaw A a then h.choose else 0

/-- **Every limit tape of rank `x` in the cone gives it.** -/
theorem coneSeq_eq (h : Root R) (w : Reaches R N) (c : Raw.case N = .limit) (r : HasRankRaw N x) (e : rawStep N n = some A) (ra : HasRankRaw A a) :
    coneSeq R x n = a := by
  have p : ∃ a N A, Reaches R N ∧ Raw.case N = .limit ∧ HasRankRaw N x ∧ rawStep N n = some A ∧ HasRankRaw A a := ⟨a,N,A,w,c,r,e,ra⟩
  rw [coneSeq,dif_pos p]
  obtain ⟨N',A',w',c',r',e',ra'⟩ := p.choose_spec
  obtain rfl := limit_unique h w w' c c' r r'
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact hasRankRaw_unique ra' ra

/-- A limit tape of a cone has limit rank. -/
theorem limit_rank (h : Root N) (c : Raw.case N = .limit) (r : HasRankRaw N x) : IsSuccLimit x := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨fun z => ?_,Order.isSuccPrelimit_of_succ_lt fun b l => ?_⟩
  · obtain ⟨A,e⟩ := lim_call c r 0
    obtain ⟨_,rA⟩ := (h.child e).ranked
    have := (h.strict_iff e r rA).mpr (by rw [c]; decide)
    rw [z] at this; exact absurd this (not_lt.mpr zero_le)
  · obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c r l
    exact (Order.succ_le_of_lt l).trans_lt ((h.strict_iff e r ra).mpr (by rw [c]; decide))

/-- A cone has a limit tape of every limit rank up to that of the root. -/
theorem cone_limit (rR : HasRankRaw R ρ) (l : x ≤ ρ) (hx : IsSuccLimit x) : ∃ N, Reaches R N ∧ Raw.case N = .limit ∧ HasRankRaw N x := by
  obtain ⟨P,w,r⟩ := realize_of_le_rank rR l
  obtain ⟨k,g⟩ := limAt_tie r hx
  exact ⟨_,w.trans g.path,g.tag,g.rank⟩

theorem cone_call (h : Root R) (w : Reaches R N) (c : Raw.case N = .limit) (r : HasRankRaw N x) (n : ℕ) :
    ∃ A, rawStep N n = some A ∧ HasRankRaw A (coneSeq R x n) ∧ coneSeq R x n < x := by
  obtain ⟨A,e⟩ := lim_call c r n
  obtain ⟨a,ra⟩ := ((h.reached w).child e).ranked
  rw [coneSeq_eq h w c r e ra]
  exact ⟨A,e,ra,((h.reached w).strict_iff e r ra).mpr (by rw [c]; decide)⟩

/-- **The sequences of the cone of any root**: for all limits up to the rank of the root they are below, strictly increasing, cofinal and have Bachmann's property. -/
theorem cone_system (h : Root R) (rR : HasRankRaw R ρ) : FSys {x | x ≤ ρ} (coneSeq R) where
  down hx l := le_trans l hx
  lt hx l n := by
    obtain ⟨N,w,c,r⟩ := cone_limit rR hx l
    exact (cone_call h w c r n).choose_spec.2.2
  mono hx l := by
    obtain ⟨N,w,c,r⟩ := cone_limit rR hx l
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨A,e,ra,_⟩ := cone_call h w c r n
    obtain ⟨B,f,rb,_⟩ := cone_call h w c r (n+1)
    exact calls_strict (h.reached w) c e f ra rb
  sup hx l lt := by
    obtain ⟨N,w,c,r⟩ := cone_limit rR hx l
    obtain ⟨n,A,a,e,ra,g⟩ := calls_sup c r lt
    exact ⟨n,by rwa [coneSeq_eq h w c r e ra]⟩
  bach := by
    intro x y n hx lx ly lo hi
    obtain ⟨N,w,c,r⟩ := cone_limit rR hx lx
    obtain ⟨Y,wy,cy,ry⟩ := cone_limit rR (hi.le.trans hx) ly
    obtain ⟨A,e,ra,_⟩ := cone_call h w c r n
    obtain ⟨B,f,rb,_⟩ := cone_call h wy cy ry 0
    exact bach_tape h w wy c cy r ry e ra f rb lo hi

/-! ## The sequence as a program on tapes -/

theorem tie_stop (r : HasRankRaw P x) : ∃ k, (Raw.case (tie k P) ≠ .M ∧ Raw.case (tie k P) ≠ .del) ∧ Reaches P (tie k P) ∧ HasRankRaw (tie k P) x := by
  induction r with
  | zero c => exact ⟨0,by rw [tie,c]; decide,.refl _,.zero c⟩
  | @del p _ c d ih =>
    obtain ⟨k,e,w,q⟩ := ih
    have t : tie1 p = p.dropLast := by simp only [tie1,c]
    exact ⟨k+1,by rwa [tie,t],by rw [tie,t]; exact (Reaches.call ⟨0,by simp [rawStep,c]⟩).trans w,by rwa [tie,t]⟩
  | succ c d _ => exact ⟨0,by rw [tie,c]; decide,.refl _,.succ c d⟩
  | @lim p f q c m s _ => exact ⟨0,by rw [tie,c]; decide,.refl _,.lim f q c m s⟩
  | @trans p q _ c m d ih =>
    obtain ⟨k,e,w,z⟩ := ih
    have t : tie1 p = q := by simp only [tie1,c,m,Option.getD_some]
    exact ⟨k+1,by rwa [tie,t],by rw [tie,t]; exact (Reaches.call ⟨0,by simp [rawStep,c,m]⟩).trans w,by rwa [tie,t]⟩

theorem tie_still (c : Raw.case P ≠ .M ∧ Raw.case P ≠ .del) : ∀ k, tie k P = P
  | 0 => rfl
  | k+1 => by
    have : tie1 P = P := by unfold tie1; split <;> simp_all
    rw [tie,this,tie_still c k]

theorem stop_ex (r : Ranked P) : ∃ k, Raw.case (tie k P) ≠ .M ∧ Raw.case (tie k P) ≠ .del := r.elim fun _ r => (tie_stop r).imp fun _ h => h.1
/-- The first tape on which rule 1, 3 or 4 applies. -/
def stopT (P : Pat) (r : Ranked P) : Pat := tie (Nat.find (stop_ex r)) P

theorem stopT_spec (r : Ranked P) (h : HasRankRaw P x) : (Raw.case (stopT P r) ≠ .M ∧ Raw.case (stopT P r) ≠ .del) ∧ Reaches P (stopT P r) ∧ HasRankRaw (stopT P r) x := by
  obtain ⟨k,c,w,q⟩ := tie_stop h
  have e : stopT P r = tie k P := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (stop_ex r) c)
    rw [e,tie_add,tie_still (Nat.find_spec (stop_ex r))]; rfl
  rw [e]; exact ⟨c,w,q⟩

/-- The next tape: call `n` under rule 4, the only call under rules 2, 3, 5, the tape itself under rule 1. -/
def callR (P : Pat) (n : ℕ) : Pat := (rstep 0 0 (P,n)).1
/-- **The sequence on tapes**: call `n` after the calls of rules 2 and 5. -/
def seqT (P : Pat) (r : Ranked P) (n : ℕ) : Pat := callR (stopT P r) n

theorem callR_lim (c : Raw.case P = .limit) (e : rawStep P n = some Q) : callR P n = Q := by rw [callR,rstep_lim c e]
theorem callR_succ (c : Raw.case P = .successor) : callR P n = P.dropLast := by rw [callR,rstep_succ c]

/-- For a limit rank the tape `seqT P n` has rank `coneSeq R x n`. -/
theorem seqT_limit (h : Root R) (w : Reaches R P) (r : HasRankRaw P x) (l : IsSuccLimit x) (n : ℕ) :
    Reaches P (seqT P ⟨x,r⟩ n) ∧ HasRankRaw (seqT P ⟨x,r⟩ n) (coneSeq R x n) := by
  obtain ⟨c,g,q⟩ := stopT_spec ⟨x,r⟩ r
  have cl : Raw.case (stopT P ⟨x,r⟩) = .limit := by
    generalize stopT P ⟨x,r⟩ = N at c q ⊢
    cases q with
    | zero _ => exact absurd rfl (lim_ne l)
    | del d _ => exact absurd d c.2
    | succ _ _ => exact absurd ⟨_,rfl⟩ (lim_nsucc l)
    | lim _ _ d _ _ => exact d
    | trans d _ _ => exact absurd d c.1
  obtain ⟨A,e,ra,_⟩ := cone_call h (w.trans g) cl q n
  rw [seqT,callR_lim cl e]
  exact ⟨g.trans (.call ⟨n,e⟩),ra⟩

/-- For rank `x+1` it has rank `x`. -/
theorem seqT_succ (h : Root P) (r : HasRankRaw P (x+1)) (n : ℕ) : Reaches P (seqT P ⟨_,r⟩ n) ∧ HasRankRaw (seqT P ⟨_,r⟩ n) x := by
  obtain ⟨c,g,q⟩ := stopT_spec ⟨_,r⟩ r
  have hN := h.reached g
  have key : Raw.case (stopT P ⟨_,r⟩) = .successor := by
    cases d : Raw.case (stopT P ⟨_,r⟩) with
    | zero => exact absurd (hasRankRaw_unique q (.zero d)) (lt_of_le_of_lt zero_le (lt_add_one x)).ne'
    | del => exact absurd d c.2
    | successor => rfl
    | limit => exact absurd ⟨x,rfl⟩ (lim_nsucc (limit_rank hN d q))
    | M => exact absurd d c.1
  have e : rawStep (stopT P ⟨_,r⟩) 0 = some (stopT P ⟨_,r⟩).dropLast := by simp [rawStep,key]
  obtain ⟨y,s⟩ := (hN.child e).ranked
  obtain rfl := one_inj (hasRankRaw_unique (.succ key s) q)
  rw [seqT,callR_succ key]
  exact ⟨g.trans (.call ⟨0,e⟩),s⟩

/-- **The sequence depends on the rank only, as tapes**, inside a cone. -/
theorem seqT_same (h : Root R) (wp : Reaches R P) (wq : Reaches R Q) (r : HasRankRaw P x) (s : HasRankRaw Q x) (l : IsSuccLimit x) (n : ℕ) :
    seqT P ⟨x,r⟩ n = seqT Q ⟨x,s⟩ n := by
  have k : ∀ {P} (r : HasRankRaw P x), Raw.case (stopT P ⟨x,r⟩) = .limit := fun {P} r => by
    obtain ⟨c,_,q⟩ := stopT_spec ⟨x,r⟩ r
    generalize stopT P ⟨x,r⟩ = N at c q ⊢
    cases q with
    | zero _ => exact absurd rfl (lim_ne l)
    | del d _ => exact absurd d c.2
    | succ _ _ => exact absurd ⟨_,rfl⟩ (lim_nsucc l)
    | lim _ _ d _ _ => exact d
    | trans d _ _ => exact absurd d c.1
  obtain ⟨_,g,q⟩ := stopT_spec ⟨x,r⟩ r
  obtain ⟨_,g',q'⟩ := stopT_spec ⟨x,s⟩ s
  rw [seqT,seqT,limit_unique h (wp.trans g) (wq.trans g') (k r) (k s) q q']

/-! ## Runs and Hardy functions -/

/-- **Runs without raising the counter under rules 2 and 5 are the Hardy functions of the cone.** -/
theorem run_hardy (h : Root R) (w : Reaches R P) (r : HasRankRaw P x) (d n : ℕ) : runK 0 d P ⟨x,r⟩ n = hO d (coneSeq R) x n := by
  induction r generalizing n with
  | zero c => rw [hO_zero]; exact (run_zero _ c n).2
  | @del p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_del c n)).2]
    exact ih (w.trans (.call ⟨0,e⟩)) n
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_succ c n)).2,hO_succ]
    exact ih (w.trans (.call ⟨0,e⟩)) (n+1)
  | @trans p q _ c m r ih =>
    have e : rawStep p 0 = some q := by simp [rawStep,c,m]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_M c m n)).2]
    exact ih (w.trans (.call ⟨0,e⟩)) n
  | @lim p f q c m r ih =>
    have e : rawStep p n = some (q n) := by simp only [rawStep,c]; exact m n
    have hp : HasRankRaw p (⨆ m, f m) := .lim f q c m r
    obtain ⟨A,e',ra,lt⟩ := cone_call h w c hp n
    obtain rfl := Option.some.inj (e.symm.trans e')
    have ef := hasRankRaw_unique ra (r n)
    have lx : IsSuccLimit (⨆ m, f m) := limit_rank (h.reached w) c hp
    rw [(run_next _ ⟨_,r n⟩ (by rw [c]; decide) (rstep_lim c e)).2,hO_limit lx lt,ef]
    exact ih n (w.trans (.call ⟨n,e⟩)) (n+d)

/-- **Every run is strictly increasing in the counter, and a longer tape of the cone runs at least as long as a tape that it starts with.** No ranks are compared. For all ways of counting. -/
theorem run_both (r : HasRankRaw P x) (h : Root P) (t d : ℕ) : ∀ A, A <+: P → 2 ≤ A.length → ∀ ra : Ranked A,
    StrictMono (runK t d A ra) ∧ ∀ n, runK t d A ra n ≤ runK t d P ⟨x,r⟩ n := by
  -- the tape itself is enough; a proper prefix passes to every call
  have go : ∀ {P Q : Pat} {x : O} (r : HasRankRaw P x) (h : Root P) {i m n : ℕ} (rq : Ranked Q), Raw.case P ≠ .zero → rawStep P i = some Q →
      rstep t d (P,n) = (Q,m) → n ≤ m → (∀ A, A <+: Q → 2 ≤ A.length → ∀ ra : Ranked A, StrictMono (runK t d A ra) ∧ ∀ n, runK t d A ra n ≤ runK t d Q rq n) →
      ∀ A, A <+: P → A ≠ P → 2 ≤ A.length → ∀ ra : Ranked A, StrictMono (runK t d A ra) ∧ runK t d A ra n ≤ runK t d P ⟨x,r⟩ n := by
    intro P Q x r h i m n rq c e w le ih A pre ne two ra
    have dp : A <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix _) (by
      rw [List.length_dropLast]; have := lt_of_le_of_ne pre.length_le fun g => ne (pre.eq_of_length g); omega)
    obtain ⟨a,b⟩ := ih A (dp.trans (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨_,e⟩)) two ra
    exact ⟨a,(a.monotone le).trans ((b m).trans (run_next ⟨x,r⟩ rq c w).2.ge)⟩
  have wrap : ∀ {P : Pat} {x : O} (r : HasRankRaw P x), StrictMono (runK t d P ⟨x,r⟩) →
      (∀ n A, A <+: P → A ≠ P → 2 ≤ A.length → ∀ ra : Ranked A, StrictMono (runK t d A ra) ∧ runK t d A ra n ≤ runK t d P ⟨x,r⟩ n) →
      ∀ A, A <+: P → 2 ≤ A.length → ∀ ra : Ranked A, StrictMono (runK t d A ra) ∧ ∀ n, runK t d A ra n ≤ runK t d P ⟨x,r⟩ n := by
    intro P x r s g A pre two ra
    by_cases e : A = P
    · subst e; exact ⟨s,fun n => le_rfl⟩
    · exact ⟨(g 0 A pre e two ra).1,fun n => (g n A pre e two ra).2⟩
  induction r with
  | @zero p c =>
    refine wrap (.zero c) (fun a b l => by rwa [(run_zero _ c a).2,(run_zero _ c b).2]) fun n A pre ne two ra => ?_
    exact absurd (pre.eq_of_length (le_antisymm pre.length_le (by rw [two_rows c]; exact two))) ne
  | @del p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    have q := ih (h.child e)
    have z : Raw.case p ≠ .zero := by rw [c]; decide
    refine wrap (.del c r) (fun a b l => ?_) fun n => go (.del c r) h ⟨_,r⟩ z e (rstep_del c n) (Nat.le_add_right n t) q
    rw [(run_next _ ⟨_,r⟩ z (rstep_del c a)).2,(run_next _ ⟨_,r⟩ z (rstep_del c b)).2]
    exact (q _ List.prefix_rfl (h.child e).valid.starts.length_le ⟨_,r⟩).1 (Nat.add_lt_add_right l t)
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    have q := ih (h.child e)
    have z : Raw.case p ≠ .zero := by rw [c]; decide
    refine wrap (.succ c r) (fun a b l => ?_) fun n => go (.succ c r) h ⟨_,r⟩ z e (rstep_succ c n) (Nat.le_succ n) q
    rw [(run_next _ ⟨_,r⟩ z (rstep_succ c a)).2,(run_next _ ⟨_,r⟩ z (rstep_succ c b)).2]
    exact (q _ List.prefix_rfl (h.child e).valid.starts.length_le ⟨_,r⟩).1 (Nat.add_lt_add_right l 1)
  | @trans p s _ c m r ih =>
    have e : rawStep p 0 = some s := by simp [rawStep,c,m]
    have q := ih (h.child e)
    have z : Raw.case p ≠ .zero := by rw [c]; decide
    refine wrap (.trans c m r) (fun a b l => ?_) fun n => go (.trans c m r) h ⟨_,r⟩ z e (rstep_M c m n) (Nat.le_add_right n t) q
    rw [(run_next _ ⟨_,r⟩ z (rstep_M c m a)).2,(run_next _ ⟨_,r⟩ z (rstep_M c m b)).2]
    exact (q _ List.prefix_rfl (h.child e).valid.starts.length_le ⟨_,r⟩).1 (Nat.add_lt_add_right l t)
  | @lim p f s c m r ih =>
    have e (n : ℕ) : rawStep p n = some (s n) := by simp only [rawStep,c]; exact m n
    have q (n : ℕ) := ih n (h.child (e n))
    have z : Raw.case p ≠ .zero := by rw [c]; decide
    refine wrap (.lim f s c m r) (strictMono_nat_of_lt_succ fun a => ?_) fun n => go (.lim f s c m r) h ⟨_,r n⟩ z (e n) (rstep_lim c (e n)) (Nat.le_add_right n d) (q n)
    rw [(run_next _ ⟨_,r a⟩ z (rstep_lim c (e a))).2,(run_next _ ⟨_,r (a+1)⟩ z (rstep_lim c (e (a+1)))).2]
    obtain ⟨u,v⟩ := q (a+1) (s a) (calls_pre c (Nat.le_succ a) (e a) (e (a+1))) (h.child (e a)).valid.starts.length_le ⟨_,r a⟩
    exact (u (by omega)).trans_le (v _)

/-- **Strictly increasing**, for all ways of counting. -/
theorem run_strict (h : Root P) (r : Ranked P) (t d : ℕ) : StrictMono (runK t d P r) :=
  (run_both r.choose_spec h t d P List.prefix_rfl h.valid.starts.length_le r).1
/-- A tape of the cone runs at least as long as each of its prefixes. -/
theorem run_prefix (h : Root P) (r : Ranked P) (ra : Ranked A) (pre : A <+: P) (two : 2 ≤ A.length) (t d n : ℕ) : runK t d A ra n ≤ runK t d P r n :=
  (run_both r.choose_spec h t d A pre two ra).2 n

/-- Raising the counter under rules 2 and 5 gives at least the Hardy value. -/
theorem run_low (h : Root P) (r : HasRankRaw P x) (t d n : ℕ) : runK 0 d P ⟨x,r⟩ n ≤ runK t d P ⟨x,r⟩ n := by
  induction r generalizing n with
  | zero c => rw [(run_zero _ c n).2,(run_zero _ c n).2]
  | @del p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_del c n)).2,(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_del c n)).2]
    exact (ih (h.child e) n).trans ((run_strict (h.child e) _ t d).monotone (Nat.le_add_right n t))
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_succ c n)).2,(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_succ c n)).2]
    exact ih (h.child e) (n+1)
  | @trans p q _ c m r ih =>
    have e : rawStep p 0 = some q := by simp [rawStep,c,m]
    rw [(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_M c m n)).2,(run_next _ ⟨_,r⟩ (by rw [c]; decide) (rstep_M c m n)).2]
    exact (ih (h.child e) n).trans ((run_strict (h.child e) _ t d).monotone (Nat.le_add_right n t))
  | @lim p f q c m r ih =>
    have e : rawStep p n = some (q n) := by simp only [rawStep,c]; exact m n
    rw [(run_next _ ⟨_,r n⟩ (by rw [c]; decide) (rstep_lim c e)).2,(run_next _ ⟨_,r n⟩ (by rw [c]; decide) (rstep_lim c e)).2]
    exact ih n (h.child e) (n+d)

/-- **The run in which rules 3 and 4 raise the counter**, against the Hardy function `H n = runK 0 0 P n`: `H n ≤ run < H (n+1)`. -/
theorem run_between (h : Root P) (r : Ranked P) (n : ℕ) : runK 0 0 P r n ≤ runK 0 1 P r n ∧ runK 0 1 P r n < runK 0 0 P r (n+1) := by
  obtain ⟨x,r⟩ := r
  rw [run_hardy h (.refl P) r,run_hardy h (.refl P) r,run_hardy h (.refl P) r]
  exact hO_bounds (cone_system h r) 1 (x:=x) (le_refl x) n

/-- **A tape of larger rank runs longer from some counter on**, for tapes in one cone. -/
theorem run_lt (h : Root R) (wp : Reaches R P) (wq : Reaches R Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : y < x) (d : ℕ) :
    ∃ N, ∀ n, N ≤ n → runK 0 d Q ⟨y,s⟩ n < runK 0 d P ⟨x,r⟩ n := by
  obtain ⟨ρ,rR⟩ := h.ranked
  have hx : x ≤ ρ := (literal_rank_spectrum rR).mp ⟨P,wp,r⟩
  obtain ⟨N,H⟩ := hO_lt (cone_system h rR) d hx l
  exact ⟨N,fun n g => by rw [run_hardy h wq s,run_hardy h wp r]; exact H n g⟩

/-! ## Fast-growing functions on tapes -/

/-- Ranked tapes. -/
def RTape := {P : Pat // Ranked P}
instance wfTapes : WellFoundedRelation RTape := ⟨fun a b => StepR rawStep a.1 b.1,⟨fun a => InvImage.accessible (f:=Subtype.val) (a.2.elim fun _ r => raw_calls_accessible r)⟩⟩

theorem callR_ok (r : Ranked P) (c : Raw.case P ≠ .zero) (n : ℕ) : ∃ i, rawStep P i = some (callR P n) := by
  obtain ⟨x,r⟩ := r
  cases r with
  | zero d => exact absurd d c
  | del d _ => exact ⟨0,by rw [callR,rstep_del d]; simp [rawStep,d]⟩
  | succ d _ => exact ⟨0,by rw [callR,rstep_succ d]; simp [rawStep,d]⟩
  | trans d m _ => exact ⟨0,by rw [callR,rstep_M d m]; simp [rawStep,d,m]⟩
  | lim f q d m _ => have e : rawStep P n = some (q n) := by simp only [rawStep,d]; exact m n
                     exact ⟨n,by rw [callR,rstep_lim d e]; exact e⟩

theorem callR_ranked (r : Ranked P) (c : Raw.case P ≠ .zero) (n : ℕ) : Ranked (callR P n) := ranked_call r (callR_ok r c n).choose_spec

/-- **The fast-growing function on tapes**: `n+1` on two rows, the `(n+1)`-th iterate under rule 3, call `n` under rule 4, the only call under rules 2 and 5. -/
def fastT (P : RTape) (n : ℕ) : ℕ :=
  if c : Raw.case P.1 = .zero then n+1
  else if Raw.case P.1 = .successor then (fun m => fastT ⟨callR P.1 n,callR_ranked P.2 c n⟩ m)^[n+1] n
  else fastT ⟨callR P.1 n,callR_ranked P.2 c n⟩ n
termination_by P
decreasing_by all_goals exact callR_ok P.2 c n

/-- **They are the fast-growing functions of the cone.** -/
theorem fastT_eq (h : Root R) (w : Reaches R P) (r : HasRankRaw P x) (n : ℕ) : fastT ⟨P,x,r⟩ n = fO (coneSeq R) x n := by
  induction r generalizing n with
  | zero c => rw [fO_zero,fastT,dif_pos c]
  | @del p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    have q : callR p n = p.dropLast := by rw [callR,rstep_del c]
    rw [fastT,dif_neg (by rw [c]; decide),if_neg (by rw [c]; decide)]
    simp only [q]; exact ih (w.trans (.call ⟨0,e⟩)) n
  | @succ p _ c r ih =>
    have e : rawStep p 0 = some p.dropLast := by simp [rawStep,c]
    rw [fastT,dif_neg (by rw [c]; decide),if_pos c,fO_succ]
    simp only [callR_succ c]
    congr 1
    exact funext fun m => ih (w.trans (.call ⟨0,e⟩)) m
  | @trans p q _ c m r ih =>
    have e : rawStep p 0 = some q := by simp [rawStep,c,m]
    have g : callR p n = q := by rw [callR,rstep_M c m]
    rw [fastT,dif_neg (by rw [c]; decide),if_neg (by rw [c]; decide)]
    simp only [g]; exact ih (w.trans (.call ⟨0,e⟩)) n
  | @lim p f q c m r ih =>
    have e : rawStep p n = some (q n) := by simp only [rawStep,c]; exact m n
    have hp : HasRankRaw p (⨆ m, f m) := .lim f q c m r
    obtain ⟨A,e',ra,lt⟩ := cone_call h w c hp n
    obtain rfl := Option.some.inj (e.symm.trans e')
    rw [fastT,dif_neg (by rw [c]; decide),if_neg (by rw [c]; decide),fO_limit (limit_rank (h.reached w) c hp) lt,hasRankRaw_unique ra (r n)]
    simp only [callR_lim c e]; exact ih n (w.trans (.call ⟨n,e⟩)) n

theorem fastT_strict (h : Root P) (r : Ranked P) : StrictMono (fastT ⟨P,r⟩) := by
  obtain ⟨x,r⟩ := r
  have := fO_strict (cone_system h r) (x:=x) (le_refl x)
  rwa [show fastT ⟨P,x,r⟩ = fO (coneSeq P) x from funext (fastT_eq h (.refl P) r)]
theorem fastT_lt (h : Root R) (wp : Reaches R P) (wq : Reaches R Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) (l : y < x) :
    ∃ N, ∀ n, N ≤ n → fastT ⟨Q,y,s⟩ n < fastT ⟨P,x,r⟩ n := by
  obtain ⟨ρ,rR⟩ := h.ranked
  obtain ⟨N,H⟩ := fO_lt (cone_system h rR) ((literal_rank_spectrum rR).mp ⟨P,wp,r⟩ : x ≤ ρ) l
  exact ⟨N,fun n g => by rw [fastT_eq h wq s,fastT_eq h wp r]; exact H n g⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cone_system
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_hardy
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_between
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_strict
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fastT_eq
