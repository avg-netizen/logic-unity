import LogicUnity.CrossRepo.RoadCrossRootBasesTameFive

/-!
# The test of `BasesUnstCone` is not necessary for the comparison by rows

* `flatT k`: four rows and `k` copies of one row that cannot be copied. `flatR`: its limit tape, six rows, not stable, rank 0.
* `Fit.snoc`: one more row that raises the rank by 1 keeps `Fit`.
* `Keeps P`: below `P` no call by rule 5 changes the rows before the last one. **`keeps_compare`**: then the comparison by rows is right, also without stability.
* `Sound P`: every limit tape below `P` is stable or `Keeps`. **`sound_compare`**: this is enough for a valid ranked root; it contains the condition `Tame` of the test.
* **`fit_not_tame`**: for every `n` there is a valid root with `n+6` rows and rank `n` that does not pass the test and `Keeps`, although the comparison by rows is right for all its names.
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
open Count
open Notation (pathOf number path_number number_path)
namespace Unst

variable {P Q : Pat} {a b : O} {n k : ℕ} {xs ys : List ℕ} {r : Row × ℕ}

theorem Fit.scan (f : Fit P) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b := by
  have := f.lt (m:=number xs) (n:=number ys) (a:=a) (b:=b) (by rw [names,path_number]; exact n) (by rw [names,path_number]; exact m)
  rwa [earlierAt,path_number,path_number] at this
theorem Fit.mk' (r : Ranked P) (h : ∀ {xs ys a b}, Names P xs a → Names P ys b → (BOPath.earlier P xs ys = true ↔ a < b)) : Fit P := ⟨r,fun n m => h n m⟩

/-- A larger limit does not change the answer of the scan. -/
theorem scan_fuel : ∀ (k : ℕ) {P Q : Pat} {xs ys : List ℕ}, xs.length+ys.length ≤ k → BOPath.scan (k+1) P Q xs ys = BOPath.scan k P Q xs ys
  | 0,P,Q,xs,ys,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    rw [BOPath.scan.eq_def]
    by_cases l : P.length < Q.length <;> simp [BOPath.scan,l]
  | k+1,P,Q,xs,ys,h => by
    rw [BOPath.scan.eq_def,BOPath.scan.eq_def (k+1)]
    dsimp only
    split
    · cases ys with
      | nil => rfl
      | cons j ys => exact scan_fuel k (by simp only [List.length_cons] at h; omega)
    split
    · cases xs with
      | nil => rfl
      | cons j xs => exact scan_fuel k (by simp only [List.length_cons] at h; omega)
    cases xs with
    | nil => rfl
    | cons i xs =>
      cases ys with
      | nil => rfl
      | cons j ys => exact scan_fuel k (by simp only [List.length_cons] at h; omega)

theorem Fit.snoc (f : Fit P) (c : Raw.case (P++[r]) = .successor) : Fit (P++[r]) := by
  obtain ⟨x,rx⟩ := f.ranked
  have rs : HasRankRaw (P++[r]) (x+1) := .succ c (by rwa [List.dropLast_concat])
  have st : ∀ {i Q}, rawStep (P++[r]) i = some Q → Q = P := fun {i Q} e => by
    simp only [rawStep,c] at e
    split at e
    · rw [List.dropLast_concat] at e; exact (Option.some.inj e).symm
    · cases e
  refine .mk' ⟨_,rs⟩ fun {xs ys a b} n m => ?_
  cases xs with
  | nil =>
    refine iff_of_false ?_ ?_
    · cases ys with
      | nil => simp [BOPath.earlier,BOPath.scan]
      | cons j ys => simp [BOPath.earlier,BOPath.scan]
    · obtain rfl := hasRankRaw_unique n.nil.2 (by rwa [List.dropLast_concat] : HasRankRaw (P++[r]).dropLast x)
      exact (Order.lt_add_one_iff.mp (m.lt rs)).not_gt
  | cons i xs =>
    obtain ⟨A,e,n'⟩ := n.tail
    obtain rfl := st e
    cases ys with
    | nil =>
      obtain rfl := hasRankRaw_unique m.nil.2 (by rwa [List.dropLast_concat] : HasRankRaw (A++[r]).dropLast x)
      exact iff_of_true (by simp [BOPath.earlier,BOPath.scan,BOPath.drops,c]) (n'.lt rx)
    | cons j ys =>
      obtain ⟨B,e',m'⟩ := m.tail
      obtain rfl := st e'
      rw [← f.scan n' m',BOPath.earlier,BOPath.earlier,show (i::xs).length+(j::ys).length = (xs.length+ys.length+1)+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
      simp only [lt_irrefl,if_false,e,e',Option.getD_some]
      rw [scan_fuel _ le_rfl]

/-! ## A weaker condition -/

/-- No call by rule 5 in the cone changes the rows before the last one. -/
def Keeps (P : Pat) : Prop := ∀ Q R, Reaches P Q → Raw.case Q = .M → M Q = some R → Q.dropLast <+: R
theorem Keeps.step {Q : Pat} (h : Keeps P) (w : Reaches P Q) : Keeps Q := fun A B u => h A B (w.trans u)
theorem stable_keeps (v : Valid P) (s : Stable P) : Keeps P := fun Q R w c m =>
  RawStablePrefixAccess.stable_step_prefix (reaches_valid v w) (stable_reaches v s w) ⟨0,by simp [rawStep,c,m]⟩
theorem Keeps.drop {Q : Pat} {i : ℕ} (h : Keeps P) (e : rawStep P i = some Q) : P.dropLast <+: Q := by
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | limit => exact NormalizedCoverings.E_prefix (by simpa [rawStep,c] using e)
  | del | successor => simp [rawStep,c] at e; rw [e.2]
  | M => simp [rawStep,c] at e; exact h _ _ (.refl _) c e.2
theorem Keeps.nested {Q R : Pat} {i : ℕ} (h : Keeps Q) (d : Nested P Q) (l : P.length < Q.length) (e : rawStep Q i = some R) : Nested P R :=
  .inl ((List.prefix_of_prefix_length_le (d.prefix l.le) (List.dropLast_prefix Q) (by rw [List.length_dropLast]; omega)).trans (h.drop e))
/-- A beginning has no larger rank. -/
theorem Keeps.le {Q : Pat} (rb : HasRankRaw Q b) : Keeps Q → ∀ {P a}, P <+: Q → 2 ≤ P.length → HasRankRaw P a → a ≤ b := by
  have cut : ∀ {P Q : Pat}, P <+: Q → P ≠ Q → P <+: Q.dropLast := fun {P Q} d n =>
    List.prefix_of_prefix_length_le d (List.dropLast_prefix Q) (by
      have := d.length_le
      have : P.length ≠ Q.length := fun e => n (d.eq_of_length e)
      rw [List.length_dropLast]; omega)
  have go : ∀ {Q R : Pat} {c b : O}, Keeps Q → (∃ i, rawStep Q i = some R) → HasRankRaw Q b → c ≤ b → (Keeps R → ∀ {P a}, P <+: R → 2 ≤ P.length → HasRankRaw P a → a ≤ c) →
      ∀ {P a}, P <+: Q → 2 ≤ P.length → HasRankRaw P a → a ≤ b := fun {Q R c b} k e rb cb ih {P a} d two ra => by
    obtain ⟨i,e⟩ := e
    by_cases n : P = Q
    · subst n; exact (hasRankRaw_unique ra rb).le
    · exact (ih (k.step (.call ⟨_,e⟩)) ((cut d n).trans (k.drop e)) two ra).trans cb
  induction rb with
  | @zero p c =>
    intro k P a d two ra
    have : p.length = 2 := by
      by_contra n
      unfold Raw.case at c; rw [if_neg n] at c
      split at c
      · cases c
      · unfold kind at c; repeat' split at c
        all_goals simp_all
    have := d.eq_of_length_le (by omega)
    subst this
    exact (hasRankRaw_unique ra (.zero c)).le
  | del c r ih => exact fun k => go k ⟨0,by simp [rawStep,c]⟩ (.del c r) le_rfl ih
  | succ c r ih => exact fun k => go k ⟨0,by simp [rawStep,c]⟩ (.succ c r) (le_add_of_nonneg_right zero_le) ih
  | lim f q c e r ih => exact fun k => go k ⟨0,by simpa [rawStep,c] using e 0⟩ (.lim f q c e r) (Ordinal.le_iSup f 0) (ih 0)
  | trans c m r ih => exact fun k => go k ⟨0,by simp [rawStep,c,m]⟩ (.trans c m r) le_rfl ih

theorem keeps_before {Q : Pat} (vp : Valid P) (rp : Ranked P) (kq : Keeps Q) (d : Nested P Q) (l : P.length < Q.length) (n : Names P xs a) (m : Names Q [] b) : a < b := by
  obtain ⟨x,rx⟩ := rp
  refine (n.lt rx).trans_le (Keeps.le m.nil.2 (kq.step (.call ⟨0,by simp [rawStep,m.nil.1]⟩)) ?_ vp.base_len rx)
  exact List.prefix_of_prefix_length_le (d.prefix l.le) (List.dropLast_prefix Q) (by rw [List.length_dropLast]; omega)

theorem keeps_scan : ∀ (k : ℕ) {P Q : Pat} {xs ys : List ℕ} {a b : O}, Valid P → Valid Q → Ranked P → Ranked Q → Keeps P → Keeps Q → Nested P Q → Names P xs a → Names Q ys b →
    xs.length+ys.length ≤ k → (BOPath.scan k P Q xs ys = true ↔ a < b)
  | 0,P,Q,xs,ys,a,b,vp,vq,rp,rq,kp,kq,d,n,m,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [BOPath.scan,decide_eq_true_eq]
    refine ⟨fun l => keeps_before vp rp kq d l n m,fun l => ?_⟩
    rcases lt_trichotomy P.length Q.length with f|f|f
    · exact f
    · obtain rfl := d.equal f; exact absurd l (n.unique m ▸ lt_irrefl _)
    · exact absurd l (keeps_before vq rq kp d.symm f m n).not_gt
  | k+1,P,Q,xs,ys,a,b,vp,vq,rp,rq,kp,kq,d,n,m,h => by
    rw [BOPath.scan.eq_def]; dsimp only
    by_cases l : P.length < Q.length
    · rw [if_pos l]
      cases ys with
      | nil => exact iff_of_true rfl (keeps_before vp rp kq d l n m)
      | cons j ys =>
        obtain ⟨R,e,u⟩ := m.tail
        have w : Reaches Q R := .call ⟨_,e⟩
        simpa [e] using keeps_scan k vp (raw_call_valid vq e) rp (w.ranked rq) kp (kq.step w) (kq.nested d l e) n u (by simp only [List.length_cons] at h; omega)
    rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => exact iff_of_false (by simp) (keeps_before vq rq kp d.symm g m n).not_gt
      | cons j xs =>
        obtain ⟨R,e,u⟩ := n.tail
        have w : Reaches P R := .call ⟨_,e⟩
        simpa [e] using keeps_scan k (raw_call_valid vp e) vq (w.ranked rp) rq (kp.step w) kq (kp.nested d.symm g e).symm u m (by simp only [List.length_cons] at h; omega)
    rw [if_neg g]
    obtain rfl := d.equal (by omega)
    cases xs with
    | nil => exact iff_of_false (by simp) (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    | cons i xs =>
      cases ys with
      | nil => exact iff_of_true (by simp [BOPath.drops,m.nil.1]) (after_step m n)
      | cons j ys =>
        obtain ⟨A,e,u⟩ := n.tail
        obtain ⟨B,f,v⟩ := m.tail
        have wa : Reaches P A := .call ⟨_,e⟩
        have wb : Reaches P B := .call ⟨_,f⟩
        simpa [e,f] using keeps_scan k (raw_call_valid vp e) (raw_call_valid vp f) (wa.ranked rp) (wb.ranked rp) (kp.step wa) (kp.step wb) (siblings e f) u v (by simp only [List.length_cons] at h; omega)
theorem keeps_compare (v : Valid P) (r : Ranked P) (h : Keeps P) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b :=
  keeps_scan _ v v r r h h (.inl List.prefix_rfl) n m le_rfl

/-- Every limit tape of the cone is stable or `Keeps`. -/
def Sound (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q = .limit → Stable Q ∨ Keeps Q
theorem Sound.step {Q : Pat} (h : Sound P) (w : Reaches P Q) : Sound Q := fun A u => h A (w.trans u)
theorem tame_sound (h : Tame P) : Sound P := fun Q w c => .inl (h Q w c)
theorem keeps_sound (h : Keeps P) : Sound P := fun _ w _ => .inr (h.step w)
theorem sound_scan : ∀ (xs : List ℕ) {P : Pat} {ys : List ℕ} {k : ℕ} {a b : O}, Valid P → Ranked P → Sound P → Names P xs a → Names P ys b → xs.length+ys.length ≤ k →
    (BOPath.scan k P P xs ys = true ↔ a < b)
  | [],P,ys,k,a,b,v,r,t,n,m,h => by
    refine iff_of_false ?_ (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    cases k with
    | zero => simp [BOPath.scan]
    | succ k => rw [BOPath.scan.eq_def]; simp
  | i::xs,P,ys,k,a,b,v,r,t,n,m,h => by
    by_cases s : Keeps P
    · exact keeps_scan k v v r r s s (.inl List.prefix_rfl) n m h
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by simp only [List.length_cons] at h; omega⟩
    rw [BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false]
    cases ys with
    | nil => exact iff_of_true (by simp [BOPath.drops,m.nil.1]) (after_step m n)
    | cons j ys =>
      obtain ⟨A,e,n'⟩ := n.tail
      obtain ⟨B,f,m'⟩ := m.tail
      have same : B = A := by
        cases c : Raw.case P with
        | zero => simp [rawStep,c] at e
        | limit => exact absurd ((t P (.refl _) c).elim (stable_keeps v) id) s
        | del | successor | M => simp [rawStep,c] at e f; simp_all
      subst same
      have w : Reaches P B := .call ⟨_,e⟩
      simpa [e,f] using sound_scan xs (raw_call_valid v e) (w.ranked r) (t.step w) n' m' (by simp only [List.length_cons] at h; omega)
theorem sound_compare (v : Valid P) (r : Ranked P) (t : Sound P) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b :=
  sound_scan xs v r t n m le_rfl
/-- With the canonical names, by `Fit.exact` and `Fit.iso`. -/
theorem sound_fit (v : Valid P) (r : Ranked P) (t : Sound P) : Fit P := .mk' r fun n m => sound_compare v r t n m

/-! ## A limit tape that is not stable and has rank 0 -/

abbrev dR (n : ℕ) : Row × ℕ := ([0,2,4,n,n+1],2)
def flatT : ℕ → Pat
  | 0 => base++[([0,3,4],1),([0,2,3,4,5],2)]
  | k+1 => flatT k++[dR (k+5)]
theorem flatT_len : ∀ k, (flatT k).length = k+4
  | 0 => rfl
  | k+1 => by rw [flatT,List.length_append,flatT_len k]; rfl
theorem flatT_base : ∀ k, base <+: flatT k
  | 0 => List.prefix_append ..
  | k+1 => (flatT_base k).trans (List.prefix_append ..)
theorem flatT_valid : ∀ k, Valid (flatT k)
  | 0 => valid_iff_syntax.mpr (by decide +kernel)
  | k+1 => valid_snoc (flatT_valid k) (by rw [flatT_len]; exact RawBLPWellFormed.rowSyntax_iff.mp (by simp [OmegaLinedSeeds.rowSyntax,fromEnd]))
theorem flatT_rank : ∀ k, HasRankRaw (flatT k) 0
  | 0 => by simpa using runRk_sound 9 (P:=flatT 0) (r:=0) (by decide +kernel)
  | k+1 => .del (del_two (j:=4) (flatT_base k) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by rw [flatT_len]; omega) (by simp) (by simp)) (by rw [flatT,List.dropLast_concat]; exact flatT_rank k)
def shD (d : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map fun x => if x < 5 then x else x+d,r.2)
theorem flatT_add (k : ℕ) : ∀ j, flatT k++((flatT j).drop 4).map (shD k) = flatT (k+j)
  | 0 => by simp [flatT,base]
  | j+1 => by
    rw [flatT,List.drop_append_of_le_length (by rw [flatT_len]; omega),List.map_append,← List.append_assoc,flatT_add k j,← Nat.add_assoc,flatT]
    congr 1
    have a0 : ¬ j+5 < 5 := by omega
    have a1 : ¬ j+5+1 < 5 := by omega
    simp [shD,a0,a1]; omega
theorem step_flat (k : ℕ) (h : 1 ≤ k) : Estep 5 (flatT k) = some (flatT (k+k)) := by
  have l := flatT_len k
  unfold Estep
  rw [last_call (i:=5) (j:=(flatT k).length+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) le_rfl]
  rw [List.take_of_length_le (by rw [List.length_drop]; omega),show 5-1 = 4 from rfl,← flatT_add k k]
  rw [optMap_eq_map (g:=shD k)]
  · rfl
  intro r m
  have key : ∀ x ∈ r.1, x ≤ (flatT k).length+1 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rw' := (flatT_valid k).rows i hi
    exact (rw'.entry_le hx).trans (by omega)
  have : ap r.1 [5,(flatT k).length+1,(flatT k).length+2] 1 = some (r.1.map fun x => if x < 5 then x else x+k) := by
    unfold ap
    rw [if_neg (by simp [fromEnd])]
    refine optMap_eq_map fun x hx => ?_
    have q := key x hx
    have n1 : ¬ (flatT k).length+1 < x := by omega
    by_cases x3 : x < 5
    · simp [apEntry,fromEnd,n1,x3]
    · simp [apEntry,fromEnd,n1,x3]; omega
  rw [this]; rfl
theorem iter_flat : ∀ m k, 1 ≤ k → Eiter 5 m (flatT k) = some (flatT (k*2^m))
  | 0,k,_ => by simp [Eiter]
  | m+1,k,h => by
    rw [Eiter,step_flat k h,Option.bind_some,iter_flat m (k+k) (by omega)]
    congr 2; rw [pow_succ]; ring
/-- Six rows; the last one has the form of rule 4. -/
def flatR : Pat := flatT 1++[([0,1,2,5,6,7],3)]
theorem flatR_rank : HasRankRaw flatR 0 := by
  have c : Raw.case flatR = .limit := by decide +kernel
  have r := HasRankRaw.lim (p:=flatR) (fun _ => (0:O)) (fun m => flatT (2^(m+1))) c
    (fun m => by have := iter_flat (m+1) 1 le_rfl; rw [one_mul] at this; rw [← this]; rfl)
    (fun m => flatT_rank _)
  simpa using r

/-- `flatR` and `n` rows of rule 3. -/
def flatS : ℕ → Pat
  | 0 => flatR
  | n+1 => flatS n++[sR (n+7)]
theorem flatS_len : ∀ n, (flatS n).length = n+6
  | 0 => rfl
  | n+1 => by rw [flatS,List.length_append,flatS_len n]; rfl
theorem flatS_base : ∀ n, base <+: flatS n
  | 0 => ⟨flatR.drop 2,rfl⟩
  | n+1 => (flatS_base n).trans (List.prefix_append ..)
theorem flatS_valid : ∀ n, Valid (flatS n)
  | 0 => valid_iff_syntax.mpr (by decide +kernel)
  | n+1 => valid_snoc (flatS_valid n) (by rw [flatS_len]; exact at_sR (by omega))
theorem flatS_case (n : ℕ) : Raw.case (flatS n++[sR (n+7)]) = .successor := case_sR (flatS_base n) (by rw [flatS_len])
theorem flatS_rank : ∀ n : ℕ, HasRankRaw (flatS n) (n : O)
  | 0 => by rw [Nat.cast_zero]; exact flatR_rank
  | n+1 => by push_cast; exact .succ (flatS_case n) (by rw [flatS,List.dropLast_concat]; exact flatS_rank n)
theorem flatS_tame : ∀ n, ¬ Tame (flatS n)
  | 0 => fun t => absurd ((tameB_spec 6 (flatS_valid 0) (by decide)).mpr t) (by decide +kernel)
  | n+1 => fun t => flatS_tame n (t.step (.call ⟨0,by simp [rawStep,flatS,flatS_case]⟩))
theorem flatS_fit : ∀ n, Fit (flatS n)
  | 0 => .mk' ⟨_,flatR_rank⟩ fun n _ => absurd (n.lt flatR_rank) (not_lt.mpr zero_le)
  | n+1 => (flatS_fit n).snoc (flatS_case n)

theorem flatT_case (k : ℕ) : Raw.case (flatT (k+1)) = .del :=
  del_two (j:=4) (flatT_base k) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by rw [flatT_len]; omega) (by simp) (by simp)
/-- The tapes below `flatR`. -/
def InFlat (P : Pat) : Prop := P = flatR ∨ (∃ k, P = flatT k) ∨ P = base ∨ P = base++[([0,3,4],1)]
theorem InFlat.step {Q : Pat} {i : ℕ} (h : InFlat P) (e : rawStep P i = some Q) : InFlat Q := by
  rcases h with rfl|⟨k,rfl⟩|rfl|rfl
  · have c : Raw.case flatR = .limit := by decide +kernel
    have := iter_flat (i+1) 1 le_rfl
    simp only [rawStep,c] at e
    have e' : Eiter 5 (i+1) (flatT 1) = some Q := by rw [← e]; rfl
    exact .inr (.inl ⟨_,(Option.some.inj (this.symm.trans e')).symm⟩)
  · cases k with
    | zero =>
      have c : Raw.case (flatT 0) = .del := by decide +kernel
      simp [rawStep,c] at e
      exact .inr (.inr (.inr (by rw [← e.2]; rfl)))
    | succ k =>
      simp [rawStep,flatT_case] at e
      exact .inr (.inl ⟨k,by rw [← e.2,flatT,List.dropLast_concat]⟩)
  · have c : Raw.case base = .zero := by decide +kernel
    simp [rawStep,c] at e
  · have c : Raw.case (base++[([0,3,4],1)]) = .del := by decide +kernel
    simp [rawStep,c] at e
    exact .inr (.inr (.inl (by rw [← e.2])))
theorem InFlat.noM (h : InFlat P) : Raw.case P ≠ .M := by
  rcases h with rfl|⟨_|k,rfl⟩|rfl|rfl
  · decide +kernel
  · decide +kernel
  · rw [flatT_case]; decide
  · decide +kernel
  · decide +kernel
theorem flatR_in {Q : Pat} (w : Reaches flatR Q) : InFlat Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | head e _ ih => obtain ⟨i,e⟩ := e; exact ih.step e
theorem flatS_keeps : ∀ n, Keeps (flatS n)
  | 0 => fun Q R w c _ => absurd c (flatR_in w).noM
  | n+1 => fun Q R w c m => by
    rcases Relation.ReflTransGen.cases_tail w with e|⟨A,w',i,e⟩
    · rw [← e] at c; exact absurd (c.symm.trans (flatS_case n)) (by decide)
    · simp [rawStep,flatS,flatS_case] at e
      exact flatS_keeps n Q R (by rw [← e.2] at w'; exact w') c m
/-- **The test is not necessary**: valid roots of every finite rank that fail it, while the comparison by rows is right for all names. -/
theorem fit_not_tame (n : ℕ) : ∃ P, Valid P ∧ P.length = n+6 ∧ HasRankRaw P (n : O) ∧ tameB P.length P = false ∧ Keeps P ∧ Fit P :=
  ⟨flatS n,flatS_valid n,flatS_len n,flatS_rank n,Bool.eq_false_iff.mpr fun h => flatS_tame n ((tameB_spec _ (flatS_valid n) (by omega)).mp h),flatS_keeps n,flatS_fit n⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
