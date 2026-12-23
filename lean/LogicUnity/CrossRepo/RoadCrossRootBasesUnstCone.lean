import LogicUnity.CrossRepo.RoadCrossRootBasesUnst

/-!
# Cones of roots that are not stable, and what remains of the comparison

* `stable_or_early`: a tape of the cone of a valid root is stable, or no call by rule 5 leads to it.
* **`tame_iff`**: the cone has finitely many unstable tapes if and only if no unstable limit tape is reached (`Tame`); then they are prefixes of the root (`Tame.prefix`). `tameB`: the test, `tameB_spec`.
* **`tame_compare`**: for a valid ranked root that passes the test the scan of A-R2022 is right, stable or not.
* **`common_compare`**: for every valid ranked root it is right for two names whose common beginning reaches a stable tape.
* **`earlier_free`**: what the scan says for a valid stable root without any rank. `free_needs_stable`: false at `limR`.
* `completed_lower`, `completed_higher`: completing the rows can lower and raise the rank; a longer valid tape can have a smaller rank.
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
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
namespace Unst

variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs : List ℕ}

/-! ## A common beginning that reaches a stable tape -/

theorem scan_common : ∀ (zs : List ℕ) {P : Pat} (k : ℕ), walk rawStep P zs = some U → BOPath.scan (zs.length+k) P P (zs++xs) (zs++ys) = BOPath.scan k U U xs ys
  | [],P,k,h => by obtain rfl := Option.some.inj h; rw [List.length_nil,Nat.zero_add]; rfl
  | i::zs,P,k,h => by
    obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h
    rw [List.length_cons,show zs.length+1+k = zs.length+k+1 by omega,BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false,List.cons_append,e,Option.getD_some]
    exact scan_common zs k h
theorem Names.after : ∀ {zs : List ℕ} {P : Pat}, walk rawStep P zs = some U → Names P (zs++xs) a → Names U xs a
  | [],P,h,n => by obtain rfl := Option.some.inj h; exact n
  | i::zs,P,h,n => by
    obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨R',e',n⟩ := Names.tail n
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact Names.after h n
/-- **What remains true for every valid ranked root**: the old comparison is right for two names if their common beginning reaches a stable tape. After a call by rule 5 this is always so. -/
theorem common_compare (v : Valid P) (r : Ranked P) (h : walk rawStep P zs = some U) (s : Stable U) (n : Names P (zs++xs) a) (m : Names P (zs++ys) b) :
    BOPath.earlier P (zs++xs) (zs++ys) = true ↔ a < b := by
  have w := walk_reaches h
  have q : Ready U := ⟨reaches_valid v w,s,w.ranked r⟩
  unfold BOPath.earlier
  rw [show (zs++xs).length+(zs++ys).length = zs.length+(zs.length+xs.length+ys.length) by simp only [List.length_append]; omega,scan_common zs _ h]
  exact BOPath.Successor.scan_iff q q (.inl List.prefix_rfl) (Names.after h n) (Names.after h m) (by omega)

/-! ## The two parts of a cone -/

/-- **Every tape of the cone is stable, or no call by rule 5 leads to it.** -/
theorem stable_or_early (v : Valid P) (w : Reaches P Q) : Stable Q ∨ Relation.ReflTransGen BeforeM Q P := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr .refl
  | @head Q R e w ih =>
    have vr := reaches_valid v w
    rcases ih with s|g
    · exact .inl (raw_stable vr s e)
    · by_cases c : Raw.case R = .M
      · obtain ⟨i,e⟩ := e
        have m := (show i = 0 ∧ M R = some Q by simpa [rawStep,c] using e).2
        exact .inl (RawStableSweep.M_stabilizes vr m)
      · exact .inr (.head ⟨e,c⟩ g)
/-- **No unstable limit tape in the cone.** -/
def Tame (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q = .limit → Stable Q
theorem Tame.step (t : Tame P) (w : Reaches P Q) : Tame Q := fun _ h => t _ (w.trans h)
theorem stable_reaches (v : Valid P) (s : Stable P) (w : Reaches P Q) : Stable Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact s
  | head e w ih => exact raw_stable (reaches_valid v w) ih e
theorem stable_tame (v : Valid P) (s : Stable P) : Tame P := fun _ w _ => stable_reaches v s w
/-- **The unstable tapes of such a cone are prefixes of the root.** -/
theorem Tame.prefix (v : Valid P) (t : Tame P) (w : Reaches P Q) (u : ¬ Stable Q) : Q <+: P := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact List.prefix_rfl
  | @head Q R e w ih =>
    have vr := reaches_valid v w
    have ur : ¬ Stable R := fun s => u (raw_stable vr s e)
    obtain ⟨i,e⟩ := e
    cases c : Raw.case R with
    | zero => simp [rawStep,c] at e
    | limit => exact absurd (t R w c) ur
    | M => exact absurd (RawStableSweep.M_stabilizes vr (show i = 0 ∧ M R = some Q by simpa [rawStep,c] using e).2) u
    | del | successor =>
      have := (show i = 0 ∧ R.dropLast = Q by simpa [rawStep,c] using e).2
      exact this ▸ (List.dropLast_prefix R).trans (ih ur)
theorem limit_last (c : Raw.case Q = .limit) : ∃ t l, Q.getLast? = some (t,l) ∧ t.length = 6 ∧ t.take 3 = [0,1,2] := by
  unfold Raw.case at c
  split at c
  · cases c
  split at c
  · cases c
  unfold kind at c
  split at c
  · cases c
  split at c
  · cases c
  · rename_i t l e
    split at c
    · rename_i h; exact ⟨t,l,e,h.2.1,h.1⟩
    · split at c <;> cases c
theorem dropLast_unstable (c : Raw.case Q = .limit) (u : ¬ Stable Q) : ¬ Stable Q.dropLast := by
  intro s
  obtain ⟨t,l,e⟩ := limit_last c
  have q : Q = Q.dropLast++[(t,l)] := (List.dropLast_append_getLast? _ (by rw [e.1]; rfl)).symm
  refine u fun D r m g => ?_
  rw [q] at m
  rcases List.mem_append.mp m with m|m
  · have := s ([(t,l)]++D) r m g
    rwa [← List.append_assoc,← q] at this
  · rw [List.mem_singleton.mp m] at g
    simp [suitable,e.2.1] at g
theorem optMap_len {α β : Type} {f : α → Option β} {l : List α} {l' : List β} (h : optMap f l = some l') : l'.length = l.length := (optMap_rel f h).length_eq.symm
theorem limit_entry {t : Row} (ra : RowAt n (t,l)) (h : t.length = 6 ∧ t.take 3 = [0,1,2]) : 1 ≤ fromEnd t 3 ∧ fromEnd t 3 + 1 ≤ n := by
  have inc := ra.increasing
  have own := ra.own
  match t,h with
  | [p,q,r,x,y,z],h =>
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at h
    simp [RawOrderedCopy.Increasing,fromEnd] at inc own ⊢
    omega
theorem Estep_grows (h : P.length ≠ 1) (a1 : 1 ≤ i) (a2 : i ≤ P.length) (e : Estep i P = some Q) : P.length < Q.length := by
  unfold Estep at e
  rw [last_call (i:=i) (j:=P.length+1) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) a1 le_rfl] at e
  obtain ⟨l,q,rfl⟩ := Option.map_eq_some_iff.mp e
  have := optMap_len q
  rw [List.length_take,List.length_drop] at this
  rw [List.length_append]; omega
/-- **One unstable limit tape in the cone gives infinitely many unstable tapes.** -/
theorem unstable_infinite (v : Valid P) (w : Reaches P Q) (c : Raw.case Q = .limit) (u : ¬ Stable Q) : {R | Reaches P R ∧ ¬ Stable R}.Infinite := by
  have vq := reaches_valid v w
  have ex : ∀ m, ∃ R, E Q (m+1) = some R := fun m => by
    obtain ⟨R,e,_⟩ := required_valid_call vq (i:=m) (.inl c)
    exact ⟨R,by simpa [rawStep,c] using e⟩
  choose f hf using ex
  have st : ∀ m, rawStep Q m = some (f m) := fun m => by simpa [rawStep,c] using hf m
  have vf := fun m => raw_call_valid vq (st m)
  have un : ∀ m, ¬ Stable (f m) := fun m s => dropLast_unstable c u (stable_prefix (vf m) s (RawPersistentPrefix.expansion_preserves (hf m)))
  have size := case_nonzero_size vq (by rw [c]; decide)
  have mono : StrictMono fun m => (f m).length := strictMono_nat_of_lt_succ fun m => by
    have e := hf (m+1)
    rw [show m+1+1 = (m+1)+1 from rfl,DotConeDescent.E_add,hf m,Option.bind_some,Eiter] at e
    obtain ⟨R,e,e'⟩ := Option.bind_eq_some_iff.mp e
    obtain rfl := Option.some.inj e'
    have big : Q.dropLast.length ≤ (f m).length := (RawPersistentPrefix.expansion_preserves (hf m)).length_le
    rw [List.length_dropLast] at big
    obtain ⟨t,l,g,g'⟩ := limit_last c
    have g2 : Q[Q.length-1]'(by omega) = (t,l) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at g; exact Option.some.inj g
    have ra := vq.rows (Q.length-1) (by omega)
    rw [g2] at ra
    have pos := limit_entry ra g'
    refine Estep_grows (by have := (vf m).base_len; omega) ?_ ?_ e
    · rw [g]; exact pos.1
    · rw [g]; have := pos.2; change fromEnd t 3 ≤ _; omega
  exact Set.infinite_of_injective_forall_mem (f:=f) (fun a b e => mono.injective (congrArg List.length e)) fun m => ⟨w.trans (.call ⟨m,st m⟩),un m⟩
/-- **Finitely many unstable tapes, or infinitely many**: which of the two holds is whether an unstable limit tape is reached. -/
theorem tame_iff (v : Valid P) : Tame P ↔ {R | Reaches P R ∧ ¬ Stable R}.Finite := by
  constructor
  · intro t
    refine Set.Finite.subset (List.finite_toSet P.inits) fun R h => ?_
    exact (List.mem_inits R P).mpr (t.prefix v h.1 h.2)
  · intro f Q w c
    by_contra u
    exact unstable_infinite v w c u f

/-- **The test**: take rows away at the rules 2 and 3 until the tape is stable or another rule applies. -/
def tameB : ℕ → Pat → Bool
  | 0,P => stableOK P
  | n+1,P => stableOK P || match Raw.case P with
    | .limit => false
    | .zero => true
    | .M => true
    | .del => tameB n P.dropLast
    | .successor => tameB n P.dropLast
theorem case_zero_stable (v : Valid P) (c : Raw.case P = .zero) : Stable P := by
  have : P.length = 2 := by
    by_contra h
    unfold Raw.case at c
    rw [if_neg h] at c
    split at c
    · cases c
    unfold kind at c
    rw [if_neg h] at c
    split at c
    · cases c
    split at c
    · cases c
    split at c <;> cases c
  have e : P = base := (v.starts.eq_of_length (by rw [this]; rfl)).symm
  exact (stableOK_iff v).mp (by rw [e]; decide)
theorem tame_drop (e : rawStep P 0 = some Q) (one : ∀ i R, rawStep P i = some R → R = Q) (nl : Raw.case P ≠ .limit) : Tame P ↔ Tame Q := by
  refine ⟨fun t => t.step (.call ⟨0,e⟩),fun t R w c => ?_⟩
  rcases Relation.ReflTransGen.cases_tail w with h|⟨S,w,i,s⟩
  · exact absurd (h ▸ c) nl
  · exact t R (one i S s ▸ w) c
theorem tameB_spec : ∀ n {P : Pat}, Valid P → P.length ≤ n+2 → (tameB n P = true ↔ Tame P)
  | 0,P,v,l => by
    have : Raw.case P = .zero := by unfold Raw.case; rw [if_pos (by have := v.base_len; omega)]
    have s := case_zero_stable v this
    exact iff_of_true ((stableOK_iff v).mpr s) (stable_tame v s)
  | n+1,P,v,l => by
    by_cases s : Stable P
    · exact iff_of_true (by rw [tameB,(stableOK_iff v).mpr s,Bool.true_or]) (stable_tame v s)
    have sb : stableOK P = false := Bool.eq_false_iff.mpr fun h => s ((stableOK_iff v).mp h)
    have down : Raw.case P = .del ∨ Raw.case P = .successor → (tameB n P.dropLast = true ↔ Tame P) := fun c => by
      have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      have nl : Raw.case P ≠ .limit := by rcases c with c|c <;> rw [c] <;> decide
      rw [tame_drop e (fun i R h => by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm) nl]
      exact tameB_spec n (raw_call_valid v e) (by rw [List.length_dropLast]; omega)
    cases c : Raw.case P with
    | zero => exact absurd (case_zero_stable v c) s
    | limit =>
      rw [tameB,sb,c]
      exact iff_of_false (by simp) fun t => s (t P (.refl _) c)
    | M =>
      rw [tameB,sb,c]
      refine iff_of_true rfl ?_
      obtain ⟨Q,m⟩ := M_exists c
      have e : rawStep P 0 = some Q := by simp [rawStep,c,m]
      exact (tame_drop e (fun i R h => by simp [rawStep,c,m] at h; exact h.2.symm) (by rw [c]; decide)).mpr
        (stable_tame (raw_call_valid v e) (RawStableSweep.M_stabilizes v m))
    | del => rw [tameB,sb,c]; exact down (.inl c)
    | successor => rw [tameB,sb,c]; exact down (.inr c)

/-- **For such roots the old comparison is right**, stable or not. -/
theorem tame_scan : ∀ (xs : List ℕ) {P : Pat} {ys : List ℕ} {k : ℕ} {a b : O}, Valid P → Ranked P → Tame P → Names P xs a → Names P ys b → xs.length+ys.length ≤ k →
    (BOPath.scan k P P xs ys = true ↔ a < b)
  | [],P,ys,k,a,b,v,r,t,n,m,h => by
    refine iff_of_false ?_ (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    cases k with
    | zero => simp [BOPath.scan]
    | succ k => rw [BOPath.scan.eq_def]; simp
  | i::xs,P,ys,k,a,b,v,r,t,n,m,h => by
    by_cases s : Stable P
    · exact BOPath.Successor.scan_iff ⟨v,s,r⟩ ⟨v,s,r⟩ (.inl List.prefix_rfl) n m h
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
        | limit => exact absurd (t P (.refl _) c) s
        | del | successor | M => simp [rawStep,c] at e f; simp_all
      subst same
      have w : Reaches P B := .call ⟨_,e⟩
      simpa [e,f] using tame_scan xs (raw_call_valid v e) (w.ranked r) (t.step w) n' m' (by simp only [List.length_cons] at h; omega)
theorem tame_compare (v : Valid P) (r : Ranked P) (t : tameB P.length P = true) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b :=
  tame_scan xs v r ((tameB_spec _ v (by omega)).mp t) n m le_rfl
theorem limR_not_tame : tameB limR.length limR = false := by decide +kernel

/-! ## Without ranks -/

/-- The walk along `xs` passes a proper prefix of `Y`, or `Y` itself before its end. -/
def Through (P : Pat) (xs : List ℕ) (Y : Pat) : Prop := ∃ us ws U, xs = us++ws ∧ walk rawStep P us = some U ∧ U <+: Y ∧ (U = Y → ws ≠ [])
theorem Through.cons (e : rawStep P i = some Q) (h : Through Q xs Y) : Through P (i::xs) Y := by
  obtain ⟨us,ws,U,rfl,w,p,q⟩ := h
  exact ⟨i::us,ws,U,rfl,by simp [RawCallOrder.walk,e,w],p,q⟩
theorem Through.here (p : P <+: Y) (l : P.length < Y.length) : Through P xs Y := ⟨[],xs,P,rfl,rfl,p,fun e => absurd (congrArg List.length e) l.ne⟩
theorem nested_move (d : Nested P Q) (l : P.length < Q.length) (v : Valid Q) (s : Stable Q) (e : rawStep Q i = some R) : Nested P R := by
  have f : P <+: Q.dropLast := List.prefix_of_prefix_length_le (d.prefix l.le) (List.dropLast_prefix Q) (by rw [List.length_dropLast]; omega)
  exact .inl (f.trans (RawStablePrefixAccess.stable_step_prefix v s ⟨_,e⟩))
/-- **What the scan says without any rank**, for two valid stable nested tapes and two addresses of successor tapes `X`, `Y`: `true`, and then the walk to `X` passes a proper prefix of `Y` (or `Y` before its end);
or `false`, and then the walk to `Y` does so for `X`, or `X = Y`. -/
theorem scan_free : ∀ (k : ℕ) {P Q : Pat} {xs ys : List ℕ}, Valid P → Stable P → Valid Q → Stable Q → Nested P Q → walk rawStep P xs = some X → Raw.case X = .successor →
    walk rawStep Q ys = some Y → Raw.case Y = .successor → xs.length+ys.length ≤ k →
    (BOPath.scan k P Q xs ys = true ∧ Through P xs Y) ∨ (BOPath.scan k P Q xs ys = false ∧ (Through Q ys X ∨ X = Y))
  | 0,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    by_cases l : P.length < Q.length
    · exact .inl ⟨by simp [BOPath.scan,l],.here (d.prefix l.le) l⟩
    · refine .inr ⟨by simp [BOPath.scan]; omega,?_⟩
      rcases (not_lt.mp l).lt_or_eq with g|g
      · exact .inl (.here (d.symm.prefix g.le) g)
      · exact .inr (d.equal g.symm)
  | k+1,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    by_cases l : P.length < Q.length
    · rw [BOPath.scan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => obtain rfl := Option.some.inj hy; exact .inl ⟨rfl,.here (d.prefix l.le) l⟩
      | cons j js =>
        obtain ⟨R,e,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k vP sP (raw_call_valid vQ e) (raw_stable vQ sQ ⟨_,e⟩) (nested_move d l vQ sQ e) hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp id fun t => ⟨t.1,t.2.imp (Through.cons e) id⟩
    rw [BOPath.scan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => obtain rfl := Option.some.inj hx; exact .inr ⟨rfl,.inl (.here (d.symm.prefix g.le) g)⟩
      | cons i is =>
        obtain ⟨R,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) vQ sQ (nested_move d.symm g vP sP e).symm hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) id
    rw [if_neg g]
    obtain rfl := d.equal (by omega)
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj hx
      refine .inr ⟨rfl,?_⟩
      cases ys with
      | nil => exact .inr (Option.some.inj hy)
      | cons j js => exact .inl ⟨[],j::js,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
    | cons i is =>
      cases ys with
      | nil =>
        obtain rfl := Option.some.inj hy
        exact .inl ⟨by simp [BOPath.drops,cy],[],i::is,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
      | cons j js =>
        obtain ⟨A,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨B,f,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) (raw_call_valid vP f) (raw_stable vP sP ⟨_,f⟩) (siblings e f) hx cx hy cy
          (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,f,Option.getD_some,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) fun t => ⟨t.1,t.2.imp (Through.cons f) id⟩
/-- **One valid stable root, ranked or not.** -/
theorem earlier_free (v : Valid P) (s : Stable P) (hx : walk rawStep P xs = some X) (cx : Raw.case X = .successor) (hy : walk rawStep P ys = some Y) (cy : Raw.case Y = .successor) :
    (BOPath.earlier P xs ys = true ∧ Through P xs Y) ∨ (BOPath.earlier P xs ys = false ∧ (Through P ys X ∨ X = Y)) :=
  scan_free _ v s v s (.inl List.prefix_rfl) hx cx hy cy le_rfl
/-- **This also needs stability**: at the root `limR` the answer is `false`, the tapes differ, and the walk to the second does not pass a prefix of the first. -/
theorem free_needs_stable : ∃ X Y, walk rawStep limR adC = some X ∧ walk rawStep limR adA = some Y ∧ Raw.case X = .successor ∧ Raw.case Y = .successor ∧
    BOPath.earlier limR adC adA = false ∧ ¬ (Through limR adA X ∨ X = Y) := by
  refine ⟨comT 1++[sR 7],comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,scan_misses.1,?_⟩
  rintro (⟨us,ws,U,e,w,p,q⟩|h)
  · have m : us ∈ adA.inits := (List.mem_inits _ _).mpr ⟨ws,e.symm⟩
    have all : ∀ us ∈ adA.inits, ∀ U ∈ walk rawStep limR us, ¬ U <+: comT 1++[sR 7] := by decide +kernel
    exact all us m U w p
  · exact absurd (congrArg List.length h) (by decide)

/-! ## The completed form and the rank -/

/-- The rank of a tape that needs no limit call, by running it. -/
def runRk : ℕ → Pat → Option ℕ
  | 0,_ => none
  | n+1,P => match Raw.case P with
    | .zero => some 0
    | .del => runRk n P.dropLast
    | .successor => (runRk n P.dropLast).map (·+1)
    | .M => (M P).bind (runRk n)
    | .limit => none
theorem runRk_sound : ∀ n {P : Pat} {r : ℕ}, runRk n P = some r → HasRankRaw P (r : O)
  | 0,_,_,h => by cases h
  | n+1,P,r,h => by
    rw [runRk] at h
    cases c : Raw.case P with
    | zero => rw [c] at h; obtain rfl := Option.some.inj h; simpa using HasRankRaw.zero c
    | del => rw [c] at h; exact .del c (runRk_sound n h)
    | successor =>
      rw [c] at h
      obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
      have := HasRankRaw.succ c (runRk_sound n e)
      push_cast; exact this
    | M =>
      rw [c] at h
      obtain ⟨Q,e,h⟩ := Option.bind_eq_some_iff.mp h
      exact .trans c e (runRk_sound n h)
    | limit => rw [c] at h; cases h
def lowP : Pat := base++[([1,3,4],1),([1,3,4,5],1),([0,2,3,4,5,6],2),([0,1,2,6,7],2),([0,1,2,5,6,7,8],3)]
def lowV : Pat := lowP++[([0,1,2,3,4,5,6,7,8,9],4)]
def risP : Pat := base++[([0,3,4],1),([1,3,4,5],1),([0,1,2,5,6],2),([0,2,4,6,7],2)]
/-- **Completing the rows can lower the rank**, from 8 to 4 here; **a longer valid tape can have a smaller rank**: one row more than `lowP`, and rank 4. -/
theorem completed_lower : Valid lowP ∧ Valid lowV ∧ HasRankRaw lowP ((8 : ℕ) : O) ∧ HasRankRaw (completed lowP) ((4 : ℕ) : O) ∧ lowP <+: lowV ∧ HasRankRaw lowV ((4 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),valid_iff_syntax.mpr (by decide +kernel),runRk_sound 50 (by decide +kernel),runRk_sound 50 (by decide +kernel),List.prefix_append ..,runRk_sound 50 (by decide +kernel)⟩
/-- **It can also raise the rank**, from 1 to 2 here. -/
theorem completed_higher : Valid risP ∧ HasRankRaw risP ((1 : ℕ) : O) ∧ HasRankRaw (completed risP) ((2 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),runRk_sound 60 (by decide +kernel),runRk_sound 60 (by decide +kernel)⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
