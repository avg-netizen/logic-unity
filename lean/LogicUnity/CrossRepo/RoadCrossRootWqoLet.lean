import LogicUnity.CrossRepo.RoadCrossRootWqoAmt
/-!
# CROSS-ROOT: small blocks, letters and the largest step

`sx`, `clM`, `letG`, `keyG` and `maxK` of the amount program find exactly what the trees of the class have.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' a b : SKey} {f h : NONote}
variable {g : Rdr} {S : Pat → Option NONote}

/-! ## The order of keys -/

theorem skeyLt_iff (ga : KGoodS a) (gb : KGoodS b) : skeyLt a b = true ↔ SLt a b := by
  cases a with
  | none => cases b with
    | none => exact ⟨fun h => (by cases h),fun h => h.elim⟩
    | some b => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some a => cases b with
    | none => exact ⟨fun h => (by cases h),fun h => h.elim⟩
    | some b =>
      have ga : KGood a := ga
      have gb : KGood b := gb
      have ep := epsilon_jump
      change keyLt a b = true ↔ KLt a b
      unfold keyLt
      constructor
      · intro lex
        rcases Bool.or_eq_true_iff.mp lex with q|q
        · exact .inl (of_decide_eq_true q)
        obtain ⟨y,q⟩ := Bool.and_eq_true_iff.mp q
        rcases Bool.or_eq_true_iff.mp q with q|q
        · exact .inr (.inl ⟨of_decide_eq_true y,cmp_lt_val ep ga.pos.wf gb.pos.wf (eq_of_beq q)⟩)
        · obtain ⟨z,q⟩ := Bool.and_eq_true_iff.mp q
          exact .inr (.inr ⟨of_decide_eq_true y,cmp_eq_val ep ga.pos.wf gb.pos.wf (eq_of_beq z),
            cmp_lt_val ep ga.coef.wf gb.coef.wf (eq_of_beq q)⟩)
      · rintro (h|⟨e,h⟩|⟨e,e',h⟩)
        · rw [decide_eq_true h]; rfl
        · rw [decide_eq_true e,cmp_lt_of ga.pos gb.pos h]; simp
        · rw [decide_eq_true e,cmp_eq_of ga.pos gb.pos e',cmp_lt_of ga.coef gb.coef h]; simp

theorem slt_irrefl : ¬ SLt a a := by
  cases a with
  | none => exact id
  | some a => rintro (h|⟨_,h⟩|⟨_,_,h⟩) <;> exact lt_irrefl _ h

/-- At most, for keys. -/
def SLe (a b : SKey) : Prop := a = b ∨ SLt a b

theorem SLe.trans {a b c : SKey} (h : SLe a b) (h' : SLe b c) : SLe a c := by
  rcases h with rfl|h
  · exact h'
  · rcases h' with rfl|h'
    · exact .inr h
    · exact .inr (h.trans h')

theorem SLe.anti {a b : SKey} (h : SLe a b) (h' : SLe b a) : a = b := by
  rcases h with h|h
  · exact h
  · rcases h' with h'|h'
    · exact h'.symm
    · exact absurd (h.trans h') slt_irrefl

theorem maxK_or (a b : SKey) : maxK a b = a ∨ maxK a b = b := by
  unfold maxK; split
  · exact .inr rfl
  · exact .inl rfl

theorem maxK_good (ga : KGoodS a) (gb : KGoodS b) : KGoodS (maxK a b) := by
  rcases maxK_or a b with e|e <;> rw [e] <;> assumption

theorem maxK_ge (ga : KGoodS a) (gb : KGoodS b) : SLe a (maxK a b) ∧ SLe b (maxK a b) := by
  unfold maxK; split
  next q => exact ⟨.inr ((skeyLt_iff ga gb).mp q),.inl rfl⟩
  next q =>
    refine ⟨.inl rfl,?_⟩
    rcases slt_total ga gb with l|l|l
    · exact absurd ((skeyLt_iff ga gb).mpr l) q
    · exact .inl l.symm
    · exact .inr l

/-! ## Small blocks -/

theorem nzS_some (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) (e : nzS S X = some f) : ∃ n, smallG n X = some f ∧ f ≠ 0 := by
  obtain ⟨f',h,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨n,h⟩ := hS _ _ h
  split at e
  · cases e
  next q => obtain rfl := Option.some.inj e; exact ⟨_,h,q⟩

theorem nzS_of (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (e : smallG n X = some f) (ne : f ≠ 0) : nzS S X = some f := by
  rw [nzS,(hS _ _).mpr ⟨_,e⟩,Option.bind_some,if_neg ne]

theorem Sml.ne (s : Sml X f) : X ≠ [] ∧ f ≠ 0 := by
  induction s with
  | one h ne => exact ⟨fun e => ne (small_nil (e ▸ h)),ne⟩
  | mul h ne _ ih =>
    refine ⟨fun e => ih.1 ?_,fun e => ne ?_⟩
    · have := congrArg List.length e
      rw [prod_len,List.length_nil] at this
      exact List.length_eq_zero_iff.mp (by omega)
    · have q := congrArg NONote.repr e
      rw [NONote.repr_add,zero_repr] at q
      exact note_inj (by rw [zero_repr]; exact (Ordinal.add_eq_zero_iff.mp q).1)

theorem Sml.app (s : Sml X f) (t : Sml Y h) : ∃ r, Sml (product X Y) r := by
  induction s with
  | one h ne => exact ⟨_,.mul h ne t⟩
  | mul h ne _ ih =>
    obtain ⟨r,q⟩ := ih
    exact ⟨_,by rw [Co.product_assoc]; exact .mul h ne q⟩

theorem sxF_some (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) : ∀ {n : ℕ} {X : Pat} {f : NONote}, sxF S n X = some f → Sml X f
  | 0, _, _, e => by cases e
  | n+1, X, f, e => by
    rw [sxF] at e
    rcases orElse_split e with e|e
    · obtain ⟨n,h,ne⟩ := nzS_some hS e
      exact .one h ne
    · obtain ⟨i,_,e⟩ := List.exists_of_findSome?_eq_some e
      split at e
      next q =>
        obtain ⟨f1,h1,e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨f2,h2,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨n,h,ne⟩ := nzS_some hS h1
        rw [← cut_prod q]
        exact .mul h ne (sxF_some hS h2)
      next => cases e

theorem prod_take (X Y : Pat) : (product X Y).take X.length = X := by
  unfold Product.product; exact List.take_left
theorem prod_drop (X Y : Pat) : unlift X.length ((product X Y).drop X.length) = Y := by
  unfold Product.product; rw [List.drop_left,unlift_lift]

theorem sxF_of (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) : ∀ {X : Pat} {f : NONote}, Sml X f → ∀ n, X.length < n → (sxF S n X).isSome = true := by
  intro X f s
  induction s with
  | one h ne =>
    intro n l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt l)
    rw [Nat.zero_add,sxF]
    exact isSome_orElse' (by rw [nzS_of hS h ne]; rfl)
  | @mul n0 X Y f g h ne t ih =>
    intro n l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt l)
    rw [Nat.zero_add] at l ⊢
    have hX : X ≠ [] := fun e => ne (small_nil (e ▸ h))
    have p := List.length_pos_iff.mpr hX
    have q := List.length_pos_iff.mpr t.ne.1
    rw [prod_len] at l
    rw [sxF]
    refine isSome_orElse (range_hit (m:=X.length) (by rw [prod_len]; omega) ?_)
    rw [if_pos (cut_end hX t.ne.1),prod_take,prod_drop,nzS_of hS h ne,Option.bind_some,Option.isSome_map]
    exact ih n (by omega)

theorem sx_some (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) (e : sx S X = some f) : Sml X f := sxF_some hS e
theorem sx_of (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (s : Sml X f) : (sx S X).isSome = true := sxF_of hS s _ (Nat.lt_succ_self _)

theorem c34_small : smallG 3 c34 = some nOne := by decide +kernel
theorem nOne_ne : nOne ≠ 0 := by decide

theorem caps_sml : ∀ n, ∃ f, Sml (capsP (n+1)) f
  | 0 => ⟨_,.one c34_small nOne_ne⟩
  | n+1 => by
    obtain ⟨f,s⟩ := caps_sml n
    rw [← capsP_mul]
    exact s.app (.one c34_small nOne_ne)

/-! ## The sum after a closing -/

theorem mul_shape (h : 0 < f) (ne : c ≠ []) : ∃ o e t e', c = (o,e)::t ∧ cnfMulPow c f = [(o,e')] ∧ e' = e+f := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl ne
  · exact ⟨o,e,t,e+f,rfl,if_pos h,rfl⟩

theorem expo_ne {e : NONote} (h : f ≠ 0) : e+f ≠ 0 := fun q => h (by
  have q := congrArg NONote.repr q
  rw [NONote.repr_add,zero_repr] at q
  exact note_inj (by rw [zero_repr]; exact (Ordinal.add_eq_zero_iff.mp q).2))

/-- What a closing leaves: one digit with the same expression. -/
def Digit (c d : Cnf) : Prop := ∃ o e t e', c = (o,e)::t ∧ d = [(o,e')] ∧ e' ≠ 0

theorem mul_digit (h : f ≠ 0) (ne : c ≠ []) : Digit c (cnfMulPow c f) := by
  obtain ⟨o,e,t,e',a,b,q⟩ := mul_shape (small_pos h) ne
  exact ⟨o,e,t,e',a,b,q ▸ expo_ne h⟩

theorem iter_digit (ne : c ≠ []) : ∀ n, Digit c ((fun c => cnfMulPow c nOne)^[n+1] c)
  | 0 => mul_digit nOne_ne ne
  | n+1 => by
    obtain ⟨o,e,t,e',a,b,q⟩ := iter_digit ne n
    rw [Function.iterate_succ_apply',b]
    obtain ⟨o1,e1,t1,e1',a1,b1,q1⟩ := mul_digit nOne_ne (c:=[(o,e')]) (by simp)
    obtain ⟨a2,_⟩ := List.cons.inj a1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a2
    exact ⟨o,e,t,e1',a,b1,q1⟩

theorem clM_digit (hS : ∀ X f, S X = some f → ∃ n, smallG n X = some f) (h : clM S X c = some d) : c ≠ [] ∧ (∃ f, Sml X f) ∧ Digit c d := by
  unfold clM at h
  split_ifs at h with p q
  · obtain ⟨p1,p2⟩ := not_or.mp p
    have ne : c ≠ [] := fun e => p1 (by rw [e]; rfl)
    obtain rfl := Option.some.inj h
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr p2).ne'
    refine ⟨ne,?_,?_⟩
    · rw [q,hn]; exact caps_sml n
    · rw [hn]; exact iter_digit ne n
  · obtain ⟨p1,p2⟩ := not_or.mp p
    have ne : c ≠ [] := fun e => p1 (by rw [e]; rfl)
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    have s := sx_some hS hf
    exact ⟨ne,⟨f,s⟩,mul_digit s.ne.2 ne⟩

theorem clM_of (hS : ∀ X f, S X = some f ↔ ∃ n, smallG n X = some f) (ne : c ≠ []) (s : Sml X f) : (clM S X c).isSome = true := by
  unfold clM
  rw [if_neg (not_or.mpr ⟨by rw [List.isEmpty_iff]; exact ne,s.ne.1⟩)]
  split
  · rfl
  · rw [Option.isSome_map]; exact sx_of hS s

/-! ## Steps and letters -/

theorem keyG_some (hg : SndR g) (hj : 4 < j) (e : keyG g j T = some k) : ∃ s : Sp, s.key = some k ∧ T = s.step j := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp e
  have t := ((stepOf_iff hj).mp hs).2
  clear e hs
  rcases s with _|⟨i,P,Q⟩
  · exact ⟨.eps,by rw [Sp.key]; exact h,by rw [Sp.step]; exact t⟩
  · replace h : (((g.tp P).bind asExpr).bind fun u => ((g.tp Q).bind asExpr).map fun v => some (i,u,v)) = some k := h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨E,hE,hu'⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨F,hF,hv'⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨p,rfl,dp⟩ := hg.2 _ _ hE
    obtain ⟨q,rfl,dq⟩ := hg.2 _ _ hF
    refine ⟨.ins i p q,?_,by rw [Sp.step]; exact t⟩
    rw [Sp.key,dp,dq,Option.bind_some,hu',Option.bind_some,Option.bind_some,hv']; rfl

theorem exp_of (hg : ExaR g) {X : Tr} (h : X.desc.bind asExpr = some w) : (g.tp X.rows).bind asExpr = some w := by
  obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
  rw [(hg.2 _ _).mpr ⟨X,rfl,hE⟩]; exact h

theorem exp_some (hg : SndR g) (h : (g.tp V).bind asExpr = some w) : ∃ X : Tr, X.rows = V ∧ X.desc.bind asExpr = some w := by
  obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨X,e,d⟩ := hg.2 _ _ hE
  exact ⟨X,e,by rw [d]; exact h⟩

theorem keyG_of (hg : ExaR g) (hj : 4 < j) {s : Sp} (h : s.key = some k) : keyG g j (s.step j) = some k := by
  have q : stepOf j (s.step j) = some s.code := (stepOf_iff hj).mpr ⟨Sp.code_ok h,by rw [Sp.code_step]⟩
  rw [keyG,q,Option.bind_some]; clear q
  cases s with
  | eps => rw [Sp.key] at h; exact h
  | ins i p q =>
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    change (((g.tp p.rows).bind asExpr).bind fun u => ((g.tp q.rows).bind asExpr).map fun v => some (i,u,v)) = _
    rw [exp_of hg hu,Option.bind_some,exp_of hg hv]; rfl

/-- What a letter can be. -/
def LetOK (Z : Pat) : Prop := (∃ f, Sml Z f) ∨ ∃ (X : Tr) (w : Expr) (Y : Pat), X.desc.bind asExpr = some w ∧
  Z = product X.rows Y ∧ (Y = [] ∨ ∃ f, Sml Y f)

theorem LetOK.app (h : LetOK Z) (s : Sml Y f) : LetOK (product Z Y) := by
  rcases h with ⟨r,t⟩|⟨X,w,Y',hw,rfl,t⟩
  · exact .inl (t.app s)
  · refine .inr ⟨X,w,product Y' Y,hw,by rw [Co.product_assoc],.inr ?_⟩
    rcases t with rfl|⟨r,t⟩
    · rw [product_nil]; exact ⟨_,s⟩
    · exact t.app s

theorem letG_of (hg : ExaR g) (h : LetOK Z) : ((letG g).dig Z).isSome = true := by
  change (digG g Z).isSome = true; unfold digG
  rcases h with ⟨f,s⟩|⟨X,w,Y,hw,rfl,t⟩
  · exact isSome_orElse' (clM_of hg.1 (by simp) s)
  · refine isSome_orElse (range_hit (m:=X.rows.length) (by rw [prod_len]; omega) ?_)
    rw [prod_take,exp_of hg hw,Option.bind_some,prod_len]
    rcases t with rfl|⟨f,s⟩
    · rw [if_pos (by simp)]; rfl
    · have p := List.length_pos_iff.mpr s.ne.1
      rw [if_neg (by omega),if_pos (cut_end (expr_headed hw).2 s.ne.1),prod_drop]
      exact clM_of hg.1 (by simp) s

theorem letG_some (hg : SndR g) (h : (letG g).dig Z = some d) : clM g.sm Z [(none,0)] = some d ∨
    ∃ (X : Tr) (w : Expr), X.desc.bind asExpr = some w ∧ ((Z = X.rows ∧ d = [(some w,0)]) ∨
      ∃ Y, Z = product X.rows Y ∧ clM g.sm Y [(some w,0)] = some d) := by
  rcases orElse_split h with h|h
  · exact .inl h
  · obtain ⟨i,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨X,e,hw⟩ := exp_some hg hw
    refine .inr ⟨X,w,hw,?_⟩
    split_ifs at h with p q
    · refine .inl ⟨?_,(Option.some.inj h).symm⟩
      rw [e,p,List.take_length]
    · exact .inr ⟨_,by rw [e,cut_prod q],h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
