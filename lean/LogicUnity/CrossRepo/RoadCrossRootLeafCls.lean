import LogicUnity.CrossRepo.RoadCrossRootLeafOut

/-!
# CROSS-ROOT: the closure of any decidable leaf clause is decidable on ranked tapes

`askB lf` searches for a tape in the closure `Cls lf` of the leaves accepted by the test `lf`, under
isolated sums, ω-pointers and unary calls, with an answer for an unfinished search. `askB_cls`,
`askB_in`: a finished answer is right. `askB_halts`: on a valid ranked tape the search ends.
**`decCls`**: the decision. `cls_joint`: `Cls lf` is `JointInput K` if `lf` tests its leaves.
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
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift unLift_lift childOf childOf_iff)
variable {U V P Q D : Pat} {x y : O} {n k : ℕ} {lf : Pat → Bool}

/-! ## Three answers -/

/-- `none`: the search did not finish. -/
abbrev Ans3 := Option Bool

def Ans3.or (r : Ans3) (s : Unit → Ans3) : Ans3 := r.bind fun b => if b = true then some true else s ()

theorem Ans3.or_yes {r : Ans3} {s : Unit → Ans3} (h : r.or s = some true) :
    r = some true ∨ s () = some true := by
  rcases r with _|_|_
  · cases h
  · exact .inr h
  · exact .inl rfl

theorem Ans3.or_no {r : Ans3} {s : Unit → Ans3} (h : r.or s = some false) :
    r = some false ∧ s () = some false := by
  rcases r with _|_|_
  · cases h
  · exact ⟨rfl,h⟩
  · cases h

theorem Ans3.or_done {r : Ans3} {s : Unit → Ans3} (h : r.isSome = true) (k : (s ()).isSome = true) :
    (r.or s).isSome = true := by
  rcases r with _|_|_
  · cases h
  · exact k
  · rfl

def Grow (r r' : Ans3) : Prop := ∀ q, r = some q → r' = some q

theorem Grow.or {r r' : Ans3} {s s' : Unit → Ans3} (h : Grow r r') (k : Grow (s ()) (s' ())) :
    Grow (r.or s) (r'.or s') := by
  intro q e
  rcases r with _|_|_
  · cases e
  · rw [h _ rfl]; exact k _ e
  · rw [h _ rfl]; exact e

def anyT (f : ℕ → Ans3) : ℕ → Ans3
  | 0 => some false
  | k+1 => (anyT f k).or fun _ => f k

theorem anyT_yes {f : ℕ → Ans3} : ∀ {n : ℕ}, anyT f n = some true → ∃ c, f c = some true
  | 0, h => by cases h
  | n+1, h => by
    rcases Ans3.or_yes h with h|h
    · exact anyT_yes h
    · exact ⟨n,h⟩

theorem anyT_no {f : ℕ → Ans3} : ∀ {n : ℕ}, anyT f n = some false → ∀ c < n, f c = some false
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | n+1, h, c, l => by
    obtain ⟨h,k⟩ := Ans3.or_no h
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact anyT_no h c l
    · exact k

theorem anyT_done {f : ℕ → Ans3} : ∀ {n : ℕ}, (∀ c < n, (f c).isSome = true) → (anyT f n).isSome = true
  | 0, _ => rfl
  | n+1, h => Ans3.or_done (anyT_done fun c l => h c (by omega)) (h n (Nat.lt_succ_self n))

theorem anyT_grow {f g : ℕ → Ans3} (h : ∀ c, Grow (f c) (g c)) : ∀ n, Grow (anyT f n) (anyT g n)
  | 0 => fun _ e => e
  | n+1 => (anyT_grow h n).or (h n)

/-! ## The search -/

def omegaB (rec : Pat → Ans3) (P : Pat) : Ans3 :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    rec (base++D) else some false

def sumB (rec : Pat → Ans3) (P : Pat) (c : ℕ) : Ans3 :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun b => if b = true then rec (base++D) else some false
  else some false

def backB (rec : Pat → Ans3) (P : Pat) : Ans3 :=
  match childOf P with
  | none => some false
  | some Q => rec Q

/-- Search for `P` in the closure of the leaves `lf`, to a given depth. -/
def askB (lf : Pat → Bool) : ℕ → Pat → Ans3
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      if lf P = true then some true else
        (omegaB (askB lf k) P).or fun _ => (anyT (sumB (askB lf k) P) P.length).or
          fun _ => backB (askB lf k) P
    else some false

theorem askB_succ : ∀ (k : ℕ) (P : Pat), Grow (askB lf k P) (askB lf (k+1) P)
  | 0, _ => fun _ h => by cases h
  | k+1, P => by
    have ih := askB_succ k
    rw [askB,askB.eq_2 lf P (k+1)]
    split
    · split
      · exact fun _ h => h
      · refine .or ?_ (.or (anyT_grow (fun c => ?_) _) ?_)
        · unfold omegaB
          dsimp only
          split
          · exact ih _
          · exact fun _ h => h
        · unfold sumB
          dsimp only
          split
          · intro q e
            obtain ⟨u,p,e⟩ := Option.bind_eq_some_iff.mp e
            rw [ih _ _ p]
            rcases u with _|_
            · exact e
            · exact ih _ _ e
          · exact fun _ h => h
        · unfold backB
          split
          · exact fun _ h => h
          · exact ih _
    · exact fun _ h => h

theorem askB_mono {j k : ℕ} (l : j ≤ k) (P : Pat) : Grow (askB lf j P) (askB lf k P) := by
  induction l with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => askB_succ _ _ _ (ih _ h)

theorem askB_unique {j k : ℕ} {r s : Bool} (h : askB lf j P = some r) (h' : askB lf k P = some s) :
    r = s := by
  have a := askB_mono (le_max_left j k) P _ h
  have b := askB_mono (le_max_right j k) P _ h'
  exact Option.some.inj (a.symm.trans b)

/-- The closure of the valid tapes accepted by `lf` under isolated sums, ω-pointers and unary
calls. -/
inductive Cls (lf : Pat → Bool) : Pat → Prop
  | leaf {P : Pat} (v : Valid P) (h : lf P = true) : Cls lf P
  | add {U D : Pat} (u : Cls lf U) (v : Cls lf (base++D)) (s : Stable U) (h : Isolated D) :
      Cls lf (inflate U D)
  | times {D : Pat} (u : Cls lf (base++D)) (s : Stable (base++D)) (h : Isolated D)
      (l : 0 < D.length) : Cls lf (omegaPointer D)
  | back {P Q : Pat} (q : Cls lf Q) (v : Valid P) (w : Unary P Q) : Cls lf P

theorem Cls.valid (h : Cls lf P) : Valid P := by
  induction h with
  | leaf v _ => exact v
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact omega_valid u l
  | back _ v _ _ => exact v

theorem askB_no (v : Valid P) (h : askB lf (k+1) P = some false) :
    lf P = false ∧ omegaB (askB lf k) P = some false ∧
      (∀ c < P.length, sumB (askB lf k) P c = some false) ∧ backB (askB lf k) P = some false := by
  rw [askB,if_pos (valid_iff_syntax.mp v)] at h
  split at h
  · cases h
  next e =>
  obtain ⟨a,h⟩ := Ans3.or_no h
  obtain ⟨b,h⟩ := Ans3.or_no h
  exact ⟨Bool.eq_false_iff.mpr e,a,fun c l => anyT_no b c l,h⟩

theorem askB_cls (h : Cls lf P) : ∀ k, askB lf k P ≠ some false := by
  induction h with
  | @leaf P v h =>
    intro k e
    rcases k with _|k
    · cases e
    rw [(askB_no v e).1] at h
    cases h
  | @add U D u v s d iu iv =>
    have vu := u.valid
    have vd := v.valid
    rcases eq_or_ne D [] with rfl|dn
    · simpa [inflate,Lift] using iu
    rcases vu.base_len.lt_or_eq with two|two
    swap
    · obtain ⟨E,e⟩ := vu.starts
      have : E = [] := by
        have := congrArg List.length e
        rw [List.length_append,show base.length = 2 from rfl] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst this
      rw [List.append_nil] at e
      subst e
      have e : inflate base D = base++D := by
        change base++Lift 0 D = base++D
        rw [Walk.lift_zero]
      rwa [e]
    have dp := List.length_pos_iff.mpr dn
    intro k e
    rcases k with _|k
    · cases e
    have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
    have h := (askB_no (inflate_valid vu vd) e).2.2.1 U.length (by omega)
    have t : (inflate U D).take U.length = U := by simp [inflate]
    have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
      rw [inflate,List.drop_left]; exact unLift_lift _ _
    unfold sumB at h
    dsimp only at h
    rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩] at h
    obtain ⟨u',p,h⟩ := Option.bind_eq_some_iff.mp h
    rcases u' with _|_
    · exact iu k p
    · exact iv k h
  | @times D u s d l iu =>
    intro k e
    rcases k with _|k
    · cases e
    have h := (askB_no (omega_valid u.valid l) e).2.1
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaB at h
    dsimp only at h
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr d,l⟩] at h
    exact iu k h
  | back q v w iq =>
    intro k e
    rcases k with _|k
    · cases e
    have h := (askB_no v e).2.2.2
    unfold backB at h
    rw [childOf_iff.mpr w] at h
    exact iq k h

theorem askB_in : ∀ (k : ℕ) {P : Pat}, askB lf k P = some true → Cls lf P
  | 0, _, h => by cases h
  | k+1, P, h => by
    have ih := @askB_in k
    unfold askB at h
    split at h
    swap; · cases h
    next V =>
    have V := valid_iff_syntax.mpr V
    split at h
    next e => exact .leaf V e
    rcases Ans3.or_yes h with h|h
    · unfold omegaB at h
      dsimp only at h
      split at h
      next c =>
        obtain ⟨e,s,d,l⟩ := c
        have i := ih h
        rw [e]
        exact .times i ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d) l
      next => cases h
    rcases Ans3.or_yes h with h|h
    · obtain ⟨c,h⟩ := anyT_yes h
      unfold sumB at h
      dsimp only at h
      split at h
      next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u',p,h⟩ := Option.bind_eq_some_iff.mp h
        rcases u' with _|_
        · cases h
        have i := ih p
        rw [e]
        exact .add i (ih h) ((stableOK_iff i.valid).mp s) (isolatedOK_iff.mp d)
      next => cases h
    · unfold backB at h
      split at h
      next => cases h
      next Q c => exact .back (ih h) V (childOf_iff.mp c)

def EndsB (lf : Pat → Bool) (P : Pat) : Prop := ∃ k, (askB lf k P).isSome = true

theorem EndsB.up (h : EndsB lf P) : ∃ N, ∀ k, N ≤ k → (askB lf k P).isSome = true := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [askB_mono l P _ e]; rfl⟩

theorem endsB_bad (v : ¬ Valid P) : askB lf 1 P = some false := by
  rw [askB,if_neg (fun h => v (valid_iff_syntax.mpr h))]

/-- **On every valid ranked tape the search ends**, for any leaf clause. -/
theorem askB_halts (v : Valid P) (r : Ranked P) : EndsB lf P := by
  refine Joint.parts_induction (C:=EndsB lf) ?_ v r
  intro P v _ back sum times
  have one : ∃ N, ∀ k, N ≤ k → (omegaB (askB lf k) P).isSome = true := by
    by_cases c : P = omegaPointer (P.dropLast.drop 2) ∧
        stableOK (base++P.dropLast.drop 2) = true ∧ isolatedOK (P.dropLast.drop 2) = true ∧
          0 < (P.dropLast.drop 2).length
    · have q : EndsB lf (base++P.dropLast.drop 2) := by
        by_cases w : Valid (base++P.dropLast.drop 2)
        · exact times _ c.1 w ((stableOK_iff w).mp c.2.1) (isolatedOK_iff.mp c.2.2.1) c.2.2.2
        · exact ⟨1,by rw [endsB_bad w]; rfl⟩
      obtain ⟨N,q⟩ := q.up
      refine ⟨N,fun k l => ?_⟩
      unfold omegaB
      dsimp only
      rw [if_pos c]
      exact q k l
    · exact ⟨0,fun k _ => by unfold omegaB; dsimp only; rw [if_neg c]; rfl⟩
  have two : ∃ N, ∀ k, N ≤ k → ∀ c < P.length, (sumB (askB lf k) P c).isSome = true := by
    refine all_up _ fun c _ => ?_
    by_cases h : (2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c-2) (P.drop c)) ∧
        stableOK (P.take c) = true ∧ isolatedOK (unLift (c-2) (P.drop c)) = true
    · have len : (P.take c).length = c := by rw [List.length_take]; omega
      have dn : unLift (c-2) (P.drop c) ≠ [] := by
        intro e
        have := congrArg List.length e
        simp only [unLift,List.length_map,List.length_drop,List.length_nil] at this
        omega
      have vu : Valid (P.take c) := by
        refine v.prefix ?_ (List.take_prefix ..)
        have := v.starts.take c
        rwa [List.take_of_length_le (by change 2 ≤ c; omega)] at this
      have vd : Valid (base++unLift (c-2) (P.drop c)) := deflate_valid vu (h.2.1 ▸ v)
      obtain ⟨p,q⟩ := sum _ _ h.2.1 dn (by omega) vu ((stableOK_iff vu).mp h.2.2.1) vd
        (isolatedOK_iff.mp h.2.2.2)
      obtain ⟨N,p⟩ := p.up
      obtain ⟨M,q⟩ := q.up
      refine ⟨max N M,fun k l => ?_⟩
      unfold sumB
      dsimp only
      rw [if_pos h]
      obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp (p k (by omega))
      rw [e]
      rcases u with _|_
      · rfl
      · exact q k (by omega)
    · exact ⟨0,fun k _ => by unfold sumB; dsimp only; rw [if_neg h]; rfl⟩
  have three : ∃ N, ∀ k, N ≤ k → (backB (askB lf k) P).isSome = true := by
    unfold backB
    cases e : childOf P with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some Q =>
      obtain ⟨N,q⟩ := (back Q (childOf_iff.mp e)).up
      exact ⟨N,fun k l => q k l⟩
  obtain ⟨N,a⟩ := one
  obtain ⟨M,b⟩ := two
  obtain ⟨K,c⟩ := three
  refine ⟨max N (max M K)+1,?_⟩
  rw [askB,if_pos (valid_iff_syntax.mp v)]
  split
  · rfl
  · exact Ans3.or_done (a _ (by omega)) (Ans3.or_done (anyT_done (b _ (by omega))) (c _ (by omega)))

/-- **The closure of a decidable leaf clause is decidable on every valid ranked tape.** -/
def decCls (lf : Pat → Bool) (v : Valid P) (r : Ranked P) : Decidable (Cls lf P) :=
  have h : EndsB lf P := askB_halts v r
  match e : askB lf (Nat.find h) P with
  | some true => .isTrue (askB_in _ e)
  | some false => .isFalse fun c => askB_cls c _ e
  | none => absurd (Nat.find_spec h) (by rw [e]; exact Bool.false_ne_true)

/-- The same for the joint class over any clause that is decidable on valid ranked tapes, given as a
test. The four leaf clauses of `JointInput` are part of the test. -/
theorem cls_joint {K : Pat → Prop} (test : ∀ P, Valid P → (lf P = true ↔
    recognized epsStep P = true ∨ (∃ n, Reaches (family epsStep n) P) ∨ RawNodeProjection.Pure P ∨
      (∃ U x, P = stem ++ U ∧ Assembled U x) ∨ K P)) : Cls lf P ↔ Joint.JointInput K P := by
  constructor
  · intro h
    induction h with
    | leaf v h =>
      rcases (test _ v).mp h with h|⟨n,h⟩|h|⟨U,x,rfl,b⟩|h
      · exact .mixed h
      · exact .path h
      · exact .pure v h
      · exact .block b
      · exact .extra v h
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w
  · intro h
    induction h with
    | mixed r => exact .leaf (Joint.JointInput.mixed (K:=K) r).valid ((test _ (Joint.JointInput.mixed (K:=K) r).valid).mpr (.inl r))
    | path r => exact .leaf (Joint.JointInput.path (K:=K) r).valid ((test _ (Joint.JointInput.path (K:=K) r).valid).mpr (.inr (.inl ⟨_,r⟩)))
    | pure v q => exact .leaf v ((test _ v).mpr (.inr (.inr (.inl q))))
    | block p => exact .leaf (Joint.JointInput.block (K:=K) p).valid ((test _ (Joint.JointInput.block (K:=K) p).valid).mpr (.inr (.inr (.inr (.inl ⟨_,_,rfl,p⟩)))))
    | extra v k => exact .leaf v ((test _ v).mpr (.inr (.inr (.inr (.inr k)))))
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askB_cls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askB_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askB_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.decCls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cls_joint
