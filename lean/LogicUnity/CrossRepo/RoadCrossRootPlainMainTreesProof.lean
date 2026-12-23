import LogicUnity.CrossRepo.RoadCrossRootPlainMainBase

/-! # The blocks of the recursive class: `RecBlock` is `TreeBase` of the library -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open Order (IsNormal)
open BOPath.Above.Product (epsilon_jump level epsStep)
open PointerCover.Stack PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {n i j : ℕ} {x y z p q v f : O} {D E : Gen.Desc} {k k' : SKey} {c d : Cnf} {o : Op}

/-! ## Data of jumps, and what a part counts -/

noncomputable def kd (k : SKey) : JumpData := k.map fun k => (k.1,k.2.1.val εF,k.2.2.val εF)

theorem fn_eq (k : SKey) : (kd k).fn = fnS k := by
  cases k with
  | none => rfl
  | some k => exact veb_fam _ _ _
theorem fnS_normal (k : SKey) : IsNormal (fnS k) := by
  cases k with
  | none => exact epsilon_jump.normal
  | some k => exact lev_normal _ _ _

theorem kd_inj (g : KGoodS k) (g' : KGoodS k') (h : kd k' = kd k) : k' = k := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some _ => cases h
  | some k => cases k' with
    | none => cases h
    | some k' =>
      obtain ⟨i,u,v⟩ := k
      obtain ⟨i',u',v'⟩ := k'
      have h := Option.some.inj h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      obtain ⟨a,b⟩ := Prod.mk.inj h
      have g : KGood _ := g
      have g' : KGood _ := g'
      obtain rfl := expr_unique g'.pos g.pos a
      obtain rfl := expr_unique g'.coef g.coef b
      rfl

theorem lead_good {w : Expr} {e : NONote} {l : Cnf} (g : Good ((some w,e)::l)) : GoodE w :=
  ⟨g.sorted.1.1,g.clean.1,g.fine _ _ List.mem_cons_self w rfl⟩

/-- The value v in the first exponent v + f of a sum: it is the greatest epsilon number up to the sum. -/
theorem lead_iff' (gc : Good c) {r a b : O} : LeadUnder r a b c ↔ ∀ v, ω^v = v → v ≤ cnfVal εF c → Under r a b v := by
  constructor
  · intro h v hv lo
    have big : ∀ e : NONote, e.repr < v := fun e => (Gen.note_lt e).trans_le (epsilon_zero_le_of_omega0_opow_le hv.le)
    rcases c with _|⟨⟨o,e⟩,l⟩
    · have : v = 0 := nonpos_iff_eq_zero.mp lo
      rw [this,opow_zero] at hv; exact absurd hv one_ne_zero
    have up := lo.trans_lt (cnfVal_lt_opow_succ εF gc.sorted (α:=optExp εF o e) le_rfl)
    rw [← hv] at up
    have up := Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp up)
    cases o with
    | none => exact absurd up (not_le.mpr (big e))
    | some u =>
      have : v ≤ u.val εF := by
        by_contra q
        refine absurd up (not_le.mpr ?_)
        have := isPrincipal_add_omega0_opow v (not_le.mp q |>.trans_eq hv.symm) ((big e).trans_eq hv.symm)
        exact this.trans_eq hv
      rcases h u e l rfl with h|h|h
      · exact .inl (this.trans h)
      · exact .inr (.inl (this.trans_lt h))
      · exact .inr (.inr (this.trans_lt h))
  · rintro h u e l rfl
    have fx : ω^(u.val εF) = u.val εF := by rw [← expr_fixed u]; exact Compose.Tm.eps_fix _
    refine h _ fx (le_trans ?_ (mem_le List.mem_cons_self))
    conv_lhs => rw [← fx]
    exact opow_le_opow_right omega0_pos le_self_add

/-- **What a part counts** is what the library computes. -/
theorem counts_iff (ok : D.Ok) (g : KGoodS k) (g' : KGoodS k') (gc : Good c) :
    Counts D.rank (kd k) (kd k') (cnfVal εF c) y ↔ ∃ d, absorbS D k k' c = some d ∧ cnfVal εF d = y := by
  by_cases e : k' = k
  · subst e
    rw [absorb_self g]
    constructor
    · rintro (⟨_,rfl⟩|⟨_,l,_⟩)
      · exact ⟨c,rfl,rfl⟩
      · rcases k' with _|⟨n,u,v⟩
        · exact absurd l id
        · rcases l with l|⟨_,l|⟨_,l⟩⟩ <;> exact absurd l (lt_irrefl _)
    · rintro ⟨d,h,rfl⟩
      exact .inl ⟨rfl,by rw [Option.some.inj h]⟩
  have ne : kd k' ≠ kd k := fun h => e (kd_inj g g' h)
  constructor
  · rintro (⟨h,_⟩|⟨rfl,l,m⟩)
    · exact absurd h ne
    cases k with
    | none => cases k' <;> exact absurd l id
    | some k =>
    obtain ⟨n,u,v⟩ := k
    obtain ⟨m,m'⟩ := m _ _ _ rfl
    refine ⟨[],?_,rfl⟩
    cases k' with
    | none => exact (other_eps ok g gc).mpr ⟨rfl,(lead_iff' gc).mpr m'⟩
    | some k' =>
      obtain ⟨n',u',v'⟩ := k'
      obtain ⟨b,b'⟩ := m _ _ _ rfl
      exact (other_ins ok g g' (fun h => e (congrArg some h)) gc).mpr ⟨rfl,l,b,b',(lead_iff' gc).mpr m'⟩
  · rintro ⟨d,h,rfl⟩
    refine .inr ?_
    cases k with
    | none => cases k' with
      | none => exact absurd rfl e
      | some k' => cases h
    | some k =>
    obtain ⟨n,u,v⟩ := k
    cases k' with
    | none =>
      obtain ⟨rfl,l⟩ := (other_eps ok g gc).mp h
      exact ⟨rfl,trivial,fun _ _ _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h),(lead_iff' gc).mp l⟩⟩
    | some k' =>
      obtain ⟨n',u',v'⟩ := k'
      obtain ⟨rfl,a,b,b',l⟩ := (other_ins ok g g' (fun h => e (congrArg some h)) gc).mp h
      exact ⟨rfl,a,fun _ _ _ h => by cases h; exact ⟨fun _ _ _ h => by cases h; exact ⟨b,b'⟩,(lead_iff' gc).mp l⟩⟩

/-! ## Composites -/

def toE : Op → Ending
  | .opn => .none
  | .cls => .one
  | .inn => .two
def ofE : Ending → Op
  | .none => .opn
  | .one => .cls
  | .two => .inn

theorem sum_unique (a : Good c) (b : Good d) (h : cnfVal εF c = cnfVal εF d) : c = d :=
  (unique_pair epsilon_jump (cnfWt c + 1)).2 c d (Nat.lt_succ_self _) a.clean b.clean a.sorted b.sorted h

theorem sum_fine (g : Good c) (h : Pos c) : Sum n (cnfVal εF c) ↔ fineSumB n c = true := by
  constructor
  · intro s
    obtain ⟨J,gJ,_,f,e⟩ := sum_iff.mp s
    exact sum_unique gJ g e ▸ f
  · exact fun f => sum_iff.mpr ⟨c,g,h,f,rfl⟩
theorem value_fine {w : Expr} (g : GoodE w) : Value n (w.val εF) ↔ fineB n w = true := by
  constructor
  · intro s
    obtain ⟨u,gu,f,e⟩ := value_iff.mp s
    exact expr_unique gu g e ▸ f
  · exact fun f => value_iff.mpr ⟨w,g,f,rfl⟩

/-- **The rank of a composite** is what the library computes. -/
theorem closes_iff (ok : D.Ok) (g : KGoodS k) (gc : Good c) :
    Closes (toE o) (kd k) D.rank (cnfVal εF c) z ↔ ∃ E, finS o k D c = some E ∧ E.rank = z := by
  have amt : (toE o = .none → ¬ ∃ d, cnfVal εF c = d+1) ↔ ∃ d, opAmt o c = some d := by
    cases o with
    | cls => exact iff_of_true (fun h => by cases h) ⟨_,rfl⟩
    | inn => exact iff_of_true (fun h => by cases h) ⟨_,rfl⟩
    | opn =>
      rw [← limit_iff gc]
      have : Pos c ↔ c.all (fun d => d.1.isSome || decide (0 < d.2)) = true := by
        rw [List.all_eq_true]
        constructor
        · rintro h ⟨_|w,e⟩ m
          · have : (0:NONote) < e := by have := h e m; rw [← zero_repr] at this; exact this
            simpa using this
          · rfl
        · intro h e m
          have := h _ m
          simp only [Option.isSome_none,Bool.false_or,decide_eq_true_eq] at this
          have : (0:NONote).repr < e.repr := this
          rwa [zero_repr] at this
      constructor
      · intro h; exact ⟨c,if_pos (this.mp (h rfl))⟩
      · rintro ⟨d,h⟩ _
        by_contra n
        rw [opAmt,if_neg (fun q => n (this.mpr q))] at h; cases h
  have val : ∀ {d}, opAmt o c = some d → cnfVal εF c ≠ 0 → (toE o).added (cnfVal εF c) = cnfVal εF d := by
    intro d h nz
    rw [(opAmt_spec h gc (pos_iff_ne_zero.mpr nz)).2.2.2]
    cases o <;> rfl
  have fin : ∀ {d}, opAmt o c = some d → cnfVal εF c ≠ 0 → ((∀ n p q, kd k = some (n,p,q) → Value n p ∧ Value n q ∧ Sum n (cnfVal εF d)) ∧
      Nth (kd k).fn D.rank (cnfVal εF d) z ↔ ∃ E, finS o k D c = some E ∧ E.rank = z) := by
    intro d h nz
    have ne : ¬ c.isEmpty = true := fun e => nz ((amount_empty c).mp e)
    obtain ⟨gd,pd,nd,_⟩ := opAmt_spec h gc (pos_iff_ne_zero.mpr nz)
    rw [fn_eq,nth_iff (fnS_normal k)]
    unfold finS
    rw [if_neg ne]
    cases k with
    | none =>
      have om := omega_le_sum pd nd
      obtain ⟨_,α,x,y⟩ := Desc.add_spec ok gd pd
      have q : offset εF (ε_ α) = α + 1 := offset_point epsilon_jump.normal α
      have r : (D.add d).rank = fnS none (offset (fnS none) D.rank + cnfVal εF d) := by
        change _ = ε_ (offset εF D.rank + _)
        rw [x,q,add_assoc,Ordinal.one_add_of_omega0_le om,y]
      rw [← r,h]
      constructor
      · rintro ⟨_,rfl⟩; exact ⟨_,rfl,rfl⟩
      · rintro ⟨E,e,rfl⟩
        cases e
        exact ⟨fun _ _ _ h => (by cases h),rfl⟩
    | some k =>
      obtain ⟨i,u,w⟩ := k
      have g : KGood (i,u,w) := g
      have t : (∀ n p q, kd (some (i,u,w)) = some (n,p,q) → Value n p ∧ Value n q ∧ Sum n (cnfVal εF d)) ↔
          (fineB i u && fineB i w && fineSumB i d) = true := by
        rw [Bool.and_eq_true,Bool.and_eq_true,← value_fine g.pos,← value_fine g.coef,← sum_fine gd pd,and_assoc]
        constructor
        · exact fun h => h _ _ _ rfl
        · rintro h _ _ _ e; cases e; exact h
      rw [t]
      change _ ↔ ∃ E, finish o i u w D c = some E ∧ _
      unfold finish
      rw [h,Option.bind_some]
      by_cases f : (fineB i u && fineB i w && fineSumB i d) = true
      · rw [if_pos f]
        obtain ⟨f',f3⟩ := Bool.and_eq_true_iff.mp f
        obtain ⟨f1,f2⟩ := Bool.and_eq_true_iff.mp f'
        have r := (head_rankS (k:=i) (u:=u) (v:=w) g.pos g.coef (fineB_spec f1 g.pos.fine) (fineB_spec f2 g.coef.fine) ok gd (fineSumB_spec f3 gd) pd nd).1
        change _ ∧ z = level (u.val εF) (stage εF i) (w.val εF) (offset (level (u.val εF) (stage εF i) (w.val εF)) D.rank + cnfVal εF d) ↔ _
        rw [r]
        constructor
        · rintro ⟨_,rfl⟩; exact ⟨_,rfl,rfl⟩
        · rintro ⟨E,e,rfl⟩; cases e; exact ⟨f,rfl⟩
      · rw [if_neg f]
        exact ⟨fun h => absurd h.1 f,fun ⟨_,h,_⟩ => by cases h⟩
  unfold Closes
  rw [amt]
  constructor
  · rintro ⟨nz,⟨d,h⟩,r⟩
    rw [val h nz] at r
    exact (fin h nz).mp r
  · intro r
    have nz : cnfVal εF c ≠ 0 := fun e => by
      obtain ⟨E,h,_⟩ := r
      unfold finS at h
      rw [if_pos ((amount_empty c).mpr e)] at h; cases h
    obtain ⟨d,h⟩ : ∃ d, opAmt o c = some d := by
      obtain ⟨E,h,_⟩ := r
      unfold finS at h
      split at h
      · cases h
      cases k with
      | none => obtain ⟨d,hd,_⟩ := Option.map_eq_some_iff.mp h; exact ⟨d,hd⟩
      | some k => obtain ⟨d,hd,_⟩ := Option.bind_eq_some_iff.mp h; exact ⟨d,hd⟩
    refine ⟨nz,⟨d,h⟩,?_⟩
    rw [val h nz]
    exact (fin h nz).mpr r

/-! ## Descriptions whose rank is the value of an expression -/

theorem expr_of (ok : D.Ok) : Value 0 D.rank ↔ ∃ u, asExpr D = some u ∧ GoodE u ∧ u.val εF = D.rank := by
  constructor
  · intro h
    obtain ⟨u,g,e⟩ := value_zero.mp h
    have : D = pureD u := Gen.Desc.unique ok (pureD_ok g) (by rw [pureD_rank,e])
    exact ⟨u,by rw [this]; exact asExpr_pure u,g,e⟩
  · rintro ⟨u,_,g,e⟩
    exact value_zero.mpr ⟨u,g,e⟩

theorem tow_eq (y : O) : ∀ m, tow y m = twr m y
  | 0 => rfl
  | m+1 => by
    have : ∀ m (y : O), twr m (ω^y) = ω^twr m y := by
      intro m; induction m with
      | zero => exact fun _ => rfl
      | succ m ih => intro y; rw [twr,twr,ih]
    rw [tow,tow_eq y m,twr,this]

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
