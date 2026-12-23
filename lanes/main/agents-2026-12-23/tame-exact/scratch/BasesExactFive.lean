import LogicUnity.CrossRepo.RoadCrossRootBasesExactNew

/-!
# How far the new comparison goes

* **`law_noLim`**: the law holds for every valid ranked root in which no further limit tape is below an unstable limit tape.
* **`four_no_answer`**: at `rootF 4` (five rows), if ranked, the new comparison gives no answer for two names, with any fuel: over a common beginning of five rows, the forced calls from one child keep a row that never stands there below the other child (`level`, `no_hit`).
* `five_answers`: with at most five rows it answers for all valid ranked roots, except possibly `rootF 3` and `rootF 4`; `least_no_answer`: five is the least number of rows without an answer, if every valid tape has a rank. `rootF 3` is not decided.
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
open Notation (pathOf number path_number number_path)
namespace Unst

variable {P Q R S U V W E F L D T A B X : Pat} {r : Row × ℕ} {a b x y : O} {i j k l m n c z : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## Where the new comparison gives no answer -/

/-- The tapes reached with call number 0 up to the first limit tape. -/
def chainT : ℕ → Pat → List Pat
  | 0,P => [P]
  | k+1,P => if Raw.case P = .limit ∨ Raw.case P = .zero then [P] else P::chainT k (next P)
def endsT : ℕ → Pat → Bool
  | 0,P => decide (Raw.case P = .limit)
  | k+1,P => if Raw.case P = .limit then true else if Raw.case P = .zero then false else endsT k (next P)
theorem chainT_head : ∀ k, P ∈ chainT k P
  | 0 => by simp [chainT]
  | k+1 => by unfold chainT; split <;> simp
theorem next_drop (c : Raw.case P = .successor) : next P = P.dropLast := by simp [next,rawStep,c]
/-- A certificate leads to a tape of the forced calls of `P` that is below `Q`. -/
theorem sameB_meet : ∀ (k : ℕ) {P Q : Pat} (n : ℕ), endsT n P = true → sameB k P Q = true → ∃ T ∈ chainT n P, Reaches Q T
  | 0,P,Q,n,_,h => ⟨P,chainT_head n,by rw [decide_eq_true_eq.mp h]; exact .refl _⟩
  | k+1,P,Q,n,en,h => by
    rw [sameB] at h
    split at h
    · rename_i e; exact ⟨P,chainT_head n,by rw [e]; exact .refl _⟩
    have down (c : Raw.case P ≠ .limit) (c' : Raw.case P ≠ .zero) : ∃ m, n = m+1 ∧ endsT m (next P) = true ∧ ∀ T ∈ chainT m (next P), T ∈ chainT n P := by
      cases n with
      | zero => exact absurd (decide_eq_true_eq.mp en) c
      | succ m =>
        rw [endsT,if_neg c,if_neg c'] at en
        exact ⟨m,rfl,en,fun T h => by rw [chainT,if_neg (by simp [c,c'])]; exact List.mem_cons_of_mem _ h⟩
    split at h
    · rename_i q
      obtain ⟨m,rfl,en',sub⟩ := down (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide) (by rcases decide_eq_true_eq.mp q with c|c <;> rw [c] <;> decide)
      obtain ⟨T,hT,w⟩ := sameB_meet k m en' h
      exact ⟨T,sub T hT,w⟩
    split at h
    · rename_i q
      obtain ⟨T,hT,w⟩ := sameB_meet k n en h
      exact ⟨T,hT,(quiet_reaches q).trans w⟩
    split at h
    · rename_i c
      obtain ⟨m,rfl,en',sub⟩ := down (by rw [c.1]; decide) (by rw [c.1]; decide)
      rw [← next_drop c.1] at h
      obtain ⟨T,hT,w⟩ := sameB_meet k m en' h
      exact ⟨T,sub T hT,(Reaches.call ⟨0,by simp [rawStep,c.2]⟩).trans w⟩
    · cases h
theorem acc_irrefl {α : Type} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun e => ih x e e
/-- A ranked tape does not come back to itself. -/
theorem no_return (v : Valid P) (r : Ranked P) (e : rawStep P i = some Q) : ¬ Reaches Q P := fun w =>
  acc_irrefl ((ranked_iff_acc v).mp r).transGen (Relation.TransGen.tail' w ⟨i,e⟩)
/-- The rows that can stand at one place over a fixed beginning: the list `S` of tapes with one row more is closed under the calls. -/
def closedB (c : ℕ) (S : List Pat) : Bool := S.all fun U => match rawStep U 0 with
  | none => true
  | some Q => if Raw.case U = .limit then decide (c < Q.length ∧ Q.take (c+1) ∈ S) else decide (Q.length ≤ c ∨ Q.take (c+1) ∈ S)
theorem take_same {A B : Pat} (p : A <+: B) (h : n ≤ A.length) : B.take n = A.take n := by
  obtain ⟨t,rfl⟩ := p
  exact List.take_append_of_le_length h
theorem closedB_step {S : List Pat} (h : closedB c S = true) (m : U ∈ S) (v : Valid U) (e : rawStep U i = some Q) : Q.length ≤ c ∨ Q.take (c+1) ∈ S := by
  have h := List.all_eq_true.mp h U m
  by_cases l : Raw.case U = .limit
  · have ch : ∀ m, ∃ K, rawStep U m = some K := fun m => (required_valid_call v (i:=m) (by simp [CheckedRawCallOrder.needs,l])).imp fun _ h => h.1
    choose K kid using ch
    obtain rfl := Option.some.inj ((kid i).symm.trans e)
    simp only [kid 0,if_pos l,decide_eq_true_eq] at h
    refine .inr ?_
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact h.2
    · rw [take_same (child_prefix l kid p) (by omega)]; exact h.2
  · obtain rfl : i = 0 := by
      cases d : Raw.case U with
      | limit => exact absurd d l
      | zero => simp [rawStep,d] at e
      | del | successor | M => simp [rawStep,d] at e; exact e.1
    simp only [e,if_neg l,decide_eq_true_eq] at h
    exact h
/-- **The rows over a fixed beginning.** -/
theorem level {S : List Pat} (cl : closedB D.length S = true) (two : 2 ≤ D.length) (v : Valid F) (s : Stable F) (r : Ranked F) (d : D <+: F) (l : D.length < F.length) (m : F.take (D.length+1) ∈ S)
    (w : Reaches F T) (dT : D <+: T) (lT : D.length < T.length) : T.take (D.length+1) ∈ S := by
  have h := (ranked_iff_acc v).mp r
  induction h with
  | intro F _ ih =>
    rcases Relation.ReflTransGen.cases_tail w with e|⟨Q,w',i,e⟩
    · exact e ▸ m
    have vQ := raw_call_valid v e
    have sQ := raw_stable v s ⟨i,e⟩
    have wQ : Reaches F Q := .call ⟨i,e⟩
    have p := RawStablePrefixAccess.stable_step_prefix v s ⟨i,e⟩
    have dd : D <+: F.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)
    have dQ := dd.trans p
    have nQ : ¬ Q.length ≤ D.length := fun h => by
      have : D = Q := dQ.eq_of_length (le_antisymm dQ.length_le h)
      subst this
      have back := reach_prefix (reaches_valid vQ w') (stable_reaches vQ sQ w') ((wQ.trans w').ranked r) dT two
      rcases Relation.ReflTransGen.cases_tail w' with q|⟨R,w2,i2,e2⟩
      · rw [q] at lT; exact lt_irrefl _ lT
      · exact no_return vQ (wQ.ranked r) e2 (Relation.ReflTransGen.trans back w2)
    refine ih Q ⟨i,e⟩ vQ sQ (wQ.ranked r) dQ (by omega) ?_ w'
    by_cases q : F.length = D.length+1
    · rw [List.take_of_length_le (by omega)] at m
      exact (closedB_step cl m v e).resolve_left nQ
    · rw [take_same p (by rw [List.length_dropLast]; omega),← take_same (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)]
      exact m
/-- Two children without a certificate, with the data that a computation gives: all tapes of the forced calls of `A` have over the beginning `D` a row that never stands there below `B`. -/
theorem no_hit {S : List Pat} (en : endsT n A = true) (cB : Raw.case B = .M) (mB : M B = some F) (vB : Valid B) (r : Ranked B) (uA : ¬ Stable A) (cl : closedB D.length S = true) (two : 2 ≤ D.length) (d : D <+: F) (l : D.length < F.length)
    (m : F.take (D.length+1) ∈ S) (ch : ((chainT n A).all fun T => decide (T ≠ B ∧ (T = A ∨ D <+: T ∧ D.length < T.length ∧ T.take (D.length+1) ∉ S))) = true) : ∀ z, hitB A B z = false := by
  intro z
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨f,W,w,h⟩ := hit_elim h
  obtain ⟨T,hT,w'⟩ := sameB_meet f n en h
  obtain ⟨ne,q⟩ := decide_eq_true_eq.mp (List.all_eq_true.mp ch T hT)
  have e : rawStep B 0 = some F := call_M cB mB
  rcases Relation.ReflTransGen.cases_tail (w.trans w') with x|⟨Q,x,i,e'⟩
  · exact ne x.symm
  obtain rfl : F = Q := by simp [rawStep,cB,mB] at e'; exact e'.2
  have v := raw_call_valid vB e
  have s := RawStableSweep.M_stabilizes vB mB
  rcases q with rfl|⟨q1,q2,q3⟩
  · exact uA (stable_reaches v s x)
  · exact q3 (level cl two v s ((Reaches.call ⟨0,e⟩).ranked r) d l m x q1 q2)
theorem ncmp_none (u : ¬ stableOK P = true) (ij : i ≠ j) (e : rawStep P i = some A) (f : rawStep P j = some B) (h1 : ∀ z, hitB A B z = false) (h2 : ∀ z, hitB B A z = false) : ∀ k, ncmp k P (i::xs) (j::ys) = none
  | 0 => rfl
  | k+1 => by
    unfold ncmp; rw [if_neg u]; dsimp only; rw [if_neg ij,e,f]
    simp only [Option.getD_some]
    rw [List.find?_eq_none.mpr fun z _ => by simp [h1 z,h2 z]]

abbrev fA : Pat := (rawStep (rootF 4) 0).getD []
abbrev fB : Pat := (rawStep (rootF 4) 1).getD []
abbrev fD : Pat := base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3)]
abbrev fS (r : Row × ℕ) : List Pat := [fD++[([0,1,2,6,7],2)],fD++[r]]
theorem four_no_hit (r : Ranked (rootF 4)) : (∀ z, hitB fA fB z = false) ∧ ∀ z, hitB fB fA z = false := by
  have eA : rawStep (rootF 4) 0 = some fA := by decide +kernel
  have eB : rawStep (rootF 4) 1 = some fB := by decide +kernel
  have vA := raw_call_valid rootF_valid.2 eA
  have vB := raw_call_valid rootF_valid.2 eB
  have rA := (Reaches.call ⟨0,eA⟩).ranked r
  have rB := (Reaches.call ⟨1,eB⟩).ranked r
  have uA : ¬ Stable fA := fun s => absurd ((stableOK_iff vA).mpr s) (by decide +kernel)
  have uB : ¬ Stable fB := fun s => absurd ((stableOK_iff vB).mpr s) (by decide +kernel)
  exact ⟨no_hit (n:=15) (D:=fD) (S:=fS ([0,1,2,3,6,7],3)) (F:=(M fB).getD []) (by decide +kernel) (by decide +kernel) (by decide +kernel) vB rB uA (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    no_hit (n:=15) (D:=fD) (S:=fS ([3,6,7],1)) (F:=(M fA).getD []) (by decide +kernel) (by decide +kernel) (by decide +kernel) vA rA uB (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
/-- **The law fails at `rootF 4`, if that root has a rank**: there are names below its first two children, and the new comparison gives no answer for them, with any fuel. -/
theorem four_no_answer (r : Ranked (rootF 4)) : ¬ Law (rootF 4) ∧ ¬ Answers (rootF 4) ∧ ∃ xs ys, ∃ a b : O, Names (rootF 4) (0::xs) a ∧ Names (rootF 4) (1::ys) b ∧ ∀ k, ncmp k (rootF 4) (0::xs) (1::ys) = none := by
  obtain ⟨h1,h2⟩ := four_no_hit r
  have eA : rawStep (rootF 4) 0 = some fA := by decide +kernel
  have eB : rawStep (rootF 4) 1 = some fB := by decide +kernel
  have u : ¬ stableOK (rootF 4) = true := by decide +kernel
  have vA := raw_call_valid rootF_valid.2 eA
  have vB := raw_call_valid rootF_valid.2 eB
  have rA := (Reaches.call ⟨0,eA⟩).ranked r
  have rB := (Reaches.call ⟨1,eB⟩).ranked r
  have go : ∀ {A F G : Pat}, Valid A → Ranked A → rawStep A 0 = some F → Raw.case A = .M → 6 ≤ F.length → rawStep (F.take 6) 0 = some G → fD++[([0,1,2,6,7],2)] <+: G → ∃ xs a, Names A xs a := fun {A F G} v r e c l g p => by
    have m : M A = some F := by simpa [rawStep,c] using e
    have wF : Reaches A F := .call ⟨0,e⟩
    have vF := raw_call_valid v e
    have sF := RawStableSweep.M_stabilizes v m
    have w1 := reach_prefix vF sF (wF.ranked r) (List.take_prefix 6 F) (by rw [List.length_take]; omega)
    have w2 : Reaches F G := w1.trans (.call ⟨0,g⟩)
    have w3 := reach_prefix (reaches_valid vF w2) (stable_reaches vF sF w2) ((wF.trans w2).ranked r) p (by decide)
    obtain ⟨xs,a,n,_⟩ := names_of_reaches r (wF.trans (w2.trans w3)) (by decide +kernel)
    exact ⟨xs,a,n⟩
  obtain ⟨xs,a,n⟩ := go (F:=(M fA).getD []) (G:=(rawStep (((M fA).getD []).take 6) 0).getD []) vA rA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ys,b,m⟩ := go (F:=(M fB).getD []) (G:=(rawStep (((M fB).getD []).take 6) 0).getD []) vB rB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have none := ncmp_none (xs:=xs) (ys:=ys) u (by omega : 0 ≠ 1) eA eB h1 h2
  have na : ¬ Answers (rootF 4) := fun h => by
    have l1 : live (rootF 4) (number (0::xs)) = true := (live_of_ranked r).mpr ⟨a,by rw [names,path_number]; exact n.cons eA⟩
    have l2 : live (rootF 4) (number (1::ys)) = true := (live_of_ranked r).mpr ⟨b,by rw [names,path_number]; exact m.cons eB⟩
    obtain ⟨k,hk⟩ := h _ _ l1 l2
    rw [path_number,path_number,none k] at hk; cases hk
  exact ⟨fun h => na (h.answers rootF_valid.2 r),na,xs,ys,a,b,n.cons eA,m.cons eB,none⟩
/-- **With at most five rows** the new comparison answers for all valid ranked roots except possibly the two of `five_not_fit`. -/
theorem five_answers (v : Valid P) (r : Ranked P) (l : P.length ≤ 5) (h3 : P ≠ rootF 3) (h4 : P ≠ rootF 4) : Answers P := by
  by_cases t : tameB P.length P = true
  · exact (law_tame ((tameB_spec _ v (by omega)).mp t)).answers v r
  · intro m n l1 _
    obtain ⟨a,x⟩ := (live_of_ranked r).mp l1
    exact absurd (((five_iff v r l).mpr ⟨h3,h4⟩)) (least_harmless v l (by simpa using t) x)
/-- With at most four rows it answers always. -/
theorem four_answers (v : Valid P) (r : Ranked P) (l : P.length ≤ 4) : Answers P :=
  five_answers v r (by omega) (fun e => by rw [e] at l; exact absurd l (by decide)) (fun e => by rw [e] at l; exact absurd l (by decide))
/-- **Five is the least number of rows without an answer**, if every valid tape has a rank. -/
theorem least_no_answer (h : ∀ P, Valid P → Ranked P) : IsLeast {n | ∃ P, Valid P ∧ Ranked P ∧ P.length = n ∧ ¬ Answers P} 5 := by
  have r := h _ rootF_valid.2
  refine ⟨⟨_,rootF_valid.2,r,by decide,(four_no_answer r).2.1⟩,?_⟩
  rintro n ⟨P,v,r,rfl,na⟩
  by_contra l
  exact na (four_answers v r (by omega))

/-! ## Children without limit tapes: the law always holds -/

/-- No limit tape is reached. Such a tape has one cursor and, if ranked, a finite rank. -/
def NoLim (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q ≠ .limit
theorem NoLim.reach (h : NoLim P) (w : Reaches P Q) : NoLim Q := fun T u => h T (w.trans u)
theorem NoLim.tame (h : NoLim P) : Tame P := fun Q w c => absurd c (h Q w)
theorem zero_base (v : Valid P) (c : Raw.case P = .zero) : P = base := (v.starts.eq_of_length (by rw [zero_two c]; rfl)).symm
theorem zero_rank (c : Raw.case P = .zero) (r : HasRankRaw P a) : a = 0 := hasRankRaw_unique r (.zero c)
/-- **Equal ranks have a certificate** between tapes without limit tapes below them. -/
theorem same_cert (vP : Valid P) (rP : HasRankRaw P a) : ∀ {Q : Pat} {a : O}, NoLim P → HasRankRaw P a → Valid Q → NoLim Q → HasRankRaw Q a → ∃ f, sameB f P Q = true := by
  have h := (ranked_iff_acc vP).mp ⟨_,rP⟩
  clear rP
  induction h with
  | intro P _ ihP =>
    intro Q a nP rP vQ nQ rQ
    have h := (ranked_iff_acc vQ).mp ⟨_,rQ⟩
    induction h with
    | intro Q _ ihQ =>
      by_cases e : P = Q
      · exact ⟨0,e ▸ sameB_refl 0⟩
      by_cases q : quiet P = true
      · have w := quiet_step q
        obtain ⟨f,h⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) ((quiet_rank q).mp rP) vQ nQ rQ
        exact sameB_quiet q h
      by_cases q' : quiet Q = true
      · have w := quiet_step q'
        obtain ⟨f,h⟩ := ihQ _ ⟨0,w⟩ (raw_call_valid vQ w) (nQ.reach (.call ⟨0,w⟩)) ((quiet_rank q').mp rQ)
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_pos q']; exact h⟩
      have two : ∀ {T : Pat}, NoLim T → ¬ quiet T = true → Raw.case T = .zero ∨ Raw.case T = .successor := fun {T} n q => by
        cases c : Raw.case T with
        | zero => exact .inl rfl
        | successor => exact .inr rfl
        | limit => exact absurd c (n T (.refl _))
        | M => exact absurd (quiet_of (.inl c)) q
        | del => exact absurd (quiet_of (.inr c)) q
      rcases two nP q with c|c <;> rcases two nQ q' with c'|c'
      · exact absurd ((zero_base vP c).trans (zero_base vQ c').symm) e
      · obtain ⟨b,_,h⟩ := succ_rank c' rQ
        rw [zero_rank c rP] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,_,h⟩ := succ_rank c rP
        rw [zero_rank c' rQ] at h; exact absurd h.symm (by simp)
      · obtain ⟨b,rb,h⟩ := succ_rank c rP
        obtain ⟨b',rb',h'⟩ := succ_rank c' rQ
        obtain rfl : b = b' := by simpa using h.symm.trans h'
        have w : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
        have w' : rawStep Q 0 = some Q.dropLast := by simp [rawStep,c']
        obtain ⟨f,hf⟩ := ihP _ ⟨0,w⟩ (raw_call_valid vP w) (nP.reach (.call ⟨0,w⟩)) rb (raw_call_valid vQ w') (nQ.reach (.call ⟨0,w'⟩)) rb'
        exact ⟨f+1,by rw [sameB,if_neg e,if_neg q,if_neg q',if_pos ⟨c,c'⟩]; exact hf⟩
/-- A ranked tape reaches the base. -/
theorem to_base (v : Valid P) (r : Ranked P) : Reaches P base := by
  have h := (ranked_iff_acc v).mp r
  clear r
  induction h with
  | intro P _ ih =>
    by_cases c : Raw.case P = .zero
    · rw [zero_base v c]; exact .refl _
    · obtain ⟨Q,e,_⟩ := required_valid_call v (i:=0) (by cases d : Raw.case P <;> simp_all [CheckedRawCallOrder.needs])
      exact (Reaches.call ⟨0,e⟩).trans (ih Q ⟨0,e⟩ (raw_call_valid v e))
/-- The tape with the smaller rank has a certificate below the other. -/
theorem noLim_hit (vA : Valid A) (vB : Valid B) (nA : NoLim A) (nB : NoLim B) (rA : HasRankRaw A a) (rB : HasRankRaw B b) (le : a ≤ b) : ∃ z, hitB A B z = true := by
  have key : ∃ W, Reaches B W ∧ HasRankRaw W a := by
    rcases le.eq_or_lt with rfl|l
    · exact ⟨B,.refl _,rB⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨c,rfl⟩|lim
    · exact ⟨base,to_base vB ⟨_,rB⟩,.zero rfl⟩
    · obtain ⟨xs,W,w,cW,rW⟩ := exists_name rB ((Order.lt_succ c).trans l)
      exact ⟨W,walk_reaches w,.succ cW rW⟩
    · exfalso
      have fin : ∀ {P : Pat} {a : O}, HasRankRaw P a → NoLim P → a < ω := fun {P a} r => by
        induction r with
        | zero _ => exact fun _ => omega0_pos
        | trans c m _ ih => exact fun n => ih (n.reach (.call ⟨0,call_M c m⟩))
        | del c _ ih => exact fun n => ih (n.reach (.call ⟨0,call_del c⟩))
        | succ c _ ih => exact fun n => isSuccLimit_omega0.succ_lt (ih (n.reach (.call ⟨0,by simp [rawStep,c]⟩)))
        | lim _ _ c _ _ _ => exact fun n => absurd c (n _ (.refl _))
      exact absurd (omega0_le_of_isSuccLimit lim) (fin rA nA).not_ge
  obtain ⟨W,w,rW⟩ := key
  obtain ⟨f,h⟩ := same_cert vA rA nA rA (reaches_valid vB w) (nB.reach w) rW
  exact hit_intro w h
/-- **The law holds at every ranked root in which no unstable limit tape has a further limit tape below it.** -/
theorem law_noLim (v : Valid P) (r : Ranked P) (h : ∀ Q, Reaches P Q → Raw.case Q = .limit → ¬ Stable Q → ∀ i A, rawStep Q i = some A → NoLim A) : Law P := by
  intro Q w c u i j A B _ e f
  have vQ := reaches_valid v w
  have rQ := w.ranked r
  obtain ⟨a,ra⟩ := (Reaches.call ⟨i,e⟩).ranked rQ
  obtain ⟨b,rb⟩ := (Reaches.call ⟨j,f⟩).ranked rQ
  rcases le_total a b with l|l
  · exact (noLim_hit (raw_call_valid vQ e) (raw_call_valid vQ f) (h Q w c u i A e) (h Q w c u j B f) ra rb l).imp fun _ => .inl
  · exact (noLim_hit (raw_call_valid vQ f) (raw_call_valid vQ e) (h Q w c u j B f) (h Q w c u i A e) rb ra l).imp fun _ => .inr

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
