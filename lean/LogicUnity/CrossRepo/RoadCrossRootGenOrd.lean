import LogicUnity.CrossRepo.RoadCrossRootGenRead
import LogicUnity.CrossRepo.DotCrossRootJunkNamedClear

/-!
# CROSS-ROOT: comparison without names on a recursive closure

`Ot` is a term for an ordinal in Cantor normal form whose epsilon numbers are descriptions.
`ordV` reads such a term from a tape: described bases, assembled blocks, tapes without
transient calls (Dot), and isolated sums, ω-pointers and unary calls of these. No name is
computed, so ranks between `ε_(ω^ω)` and `C` are allowed.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift unLift_lift childOf childOf_iff)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_sound noteFor_complete Clear)
variable {U V P Q : Pat} {D E : Desc} {x y X Y a b : O} {n k : ℕ}

inductive Ot
  | z
  | ep (D : Desc) (r : Ot)
  | pw (e r : Ot)

namespace Ot

noncomputable def val : Ot → O
  | z => 0
  | ep D r => D.rank + val r
  | pw e r => (ω:O)^val e + val r

def Nf : Ot → Prop
  | z => True
  | ep D r => D.Ok ∧ Nf r ∧ val r < (ω:O)^(D.rank+1)
  | pw e r => Nf e ∧ Nf r ∧ val r < (ω:O)^(val e+1)

def sz : Ot → ℕ
  | z => 0
  | ep _ r => sz r + 1
  | pw e r => sz e + sz r + 1

/-- The leading exponent. -/
def ex : Ot → Ot
  | z => z
  | ep D _ => ep D z
  | pw e _ => e

theorem ep_val (D : Desc) : val (ep D z) = D.rank := add_zero _

theorem ep_nf (ok : D.Ok) : Nf (ep D z) := ⟨ok,trivial,opow_pos _ omega0_pos⟩

theorem ex_nf : ∀ {t : Ot}, Nf t → Nf (ex t)
  | z, _ => trivial
  | ep _ _, h => ep_nf h.1
  | pw _ _, h => h.1

theorem ex_le : ∀ {t : Ot}, t ≠ z → (ω:O)^val (ex t) ≤ val t
  | z, h => absurd rfl h
  | ep D r, _ => by rw [ex,ep_val,D.rank_eps]; exact le_self_add
  | pw e r, _ => le_self_add

theorem digit_lt (h : y < (ω:O)^(x+1)) : (ω:O)^x + y < (ω:O)^(x+1) :=
  isPrincipal_add_omega0_opow (x+1)
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one x)) h

theorem ex_lt : ∀ {t : Ot}, Nf t → val t < (ω:O)^(val (ex t)+1)
  | z, _ => opow_pos _ omega0_pos
  | ep D r, h => by
    have l := digit_lt h.2.2
    rw [D.rank_eps] at l
    rw [ex,ep_val]
    exact l
  | pw e r, h => digit_lt h.2.2

/-! ### Comparison -/

def cmpO : ℕ → Ot → Ot → Ordering
  | 0, _, _ => .eq
  | _+1, z, z => .eq
  | _+1, z, _ => .lt
  | _+1, _, z => .gt
  | k+1, ep D r, ep E s => (cmpG D E).then (cmpO k r s)
  | k+1, ep D r, pw e s => (cmpO k (ep D z) e).then (cmpO k r s)
  | k+1, pw e r, ep E s => (cmpO k e (ep E z)).then (cmpO k r s)
  | k+1, pw e r, pw e' s => (cmpO k e e').then (cmpO k r s)

theorem lex {o o' : Ordering} (h : o.Compares X Y) (h' : o'.Compares a b)
    (l : a < (ω:O)^(X+1)) (m : b < (ω:O)^(Y+1)) :
    (o.then o').Compares ((ω:O)^X+a) ((ω:O)^Y+b) := by
  cases o with
  | lt =>
    have h : X < Y := h
    exact (digit_lt l).trans_le ((opow_le_opow_right omega0_pos
      (Order.add_one_le_of_lt h)).trans le_self_add)
  | gt =>
    have h : Y < X := h
    exact (digit_lt m).trans_le ((opow_le_opow_right omega0_pos
      (Order.add_one_le_of_lt h)).trans le_self_add)
  | eq =>
    obtain rfl : X = Y := h
    cases o' with
    | lt => exact (add_lt_add_iff_left _).mpr h'
    | gt => exact (add_lt_add_iff_left _).mpr h'
    | eq => exact congrArg _ h'

theorem val_pos : ∀ {t : Ot}, t ≠ z → 0 < val t := fun h =>
  (opow_pos _ omega0_pos).trans_le (ex_le h)

theorem cmpO_spec : ∀ (k : ℕ) {s t : Ot}, Nf s → Nf t → sz s + sz t < k →
    (cmpO k s t).Compares (val s) (val t)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _+1, z, z, _, _, _ => rfl
  | _+1, z, ep D r, _, _, _ => val_pos (t:=ep D r) (by simp)
  | _+1, z, pw e r, _, _, _ => val_pos (t:=pw e r) (by simp)
  | _+1, ep D r, z, _, _, _ => val_pos (t:=ep D r) (by simp)
  | _+1, pw e r, z, _, _, _ => val_pos (t:=pw e r) (by simp)
  | k+1, ep D r, ep E s, a, b, h => by
    simp only [sz] at h
    have q := lex (cmpG_spec a.1 b.1) (cmpO_spec k a.2.1 b.2.1 (by omega)) a.2.2 b.2.2
    rwa [D.rank_eps,E.rank_eps] at q
  | k+1, ep D r, pw e s, a, b, h => by
    simp only [sz] at h
    have q := cmpO_spec k (ep_nf a.1) b.1 (by simp only [sz]; omega)
    rw [ep_val] at q
    have q := lex q (cmpO_spec k a.2.1 b.2.1 (by omega)) a.2.2 b.2.2
    rwa [D.rank_eps] at q
  | k+1, pw e r, ep E s, a, b, h => by
    simp only [sz] at h
    have q := cmpO_spec k a.1 (ep_nf b.1) (by simp only [sz]; omega)
    rw [ep_val] at q
    have q := lex q (cmpO_spec k a.2.1 b.2.1 (by omega)) a.2.2 b.2.2
    rwa [E.rank_eps] at q
  | k+1, pw e r, pw e' s, a, b, h => by
    simp only [sz] at h
    exact lex (cmpO_spec k a.1 b.1 (by omega)) (cmpO_spec k a.2.1 b.2.1 (by omega)) a.2.2 b.2.2

def cmp (s t : Ot) : Ordering := cmpO (sz s+sz t+1) s t

/-- **Exact comparison of terms.** -/
theorem cmp_spec {s t : Ot} (a : Nf s) (b : Nf t) : (cmp s t).Compares (val s) (val t) :=
  cmpO_spec _ a b (Nat.lt_succ_self _)

/-! ### Sum and product with ω -/

/-- Whether a digit with exponent `x` is absorbed by the term `s`. -/
def eats (x : Ot) : Ot → Bool
  | z => false
  | s => cmp x (ex s) == .lt

theorem eats_yes {x' s : Ot} (a : Nf x') (b : Nf s) (h : eats x' s = true) :
    (ω:O)^val x' + val s = val s := by
  have ne : s ≠ z := by rintro rfl; cases h
  have c : cmp x' (ex s) = .lt := by
    cases s
    · exact absurd rfl ne
    all_goals exact eq_of_beq h
  have q := cmp_spec a (ex_nf b)
  rw [c] at q
  exact Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr q) (ex_le ne)

theorem eats_no {x' s : Ot} (a : Nf x') (b : Nf s) (h : ¬ eats x' s = true) :
    val s < (ω:O)^(val x'+1) := by
  by_cases ne : s = z
  · subst ne; exact opow_pos _ omega0_pos
  have c : cmp x' (ex s) ≠ .lt := by
    intro c
    apply h
    cases s
    · exact absurd rfl ne
    all_goals exact beq_iff_eq.mpr c
  have q := cmp_spec a (ex_nf b)
  have l : val (ex s) ≤ val x' := by
    cases e : cmp x' (ex s) with
    | lt => exact absurd e c
    | eq => rw [e] at q; exact (show val x' = val (ex s) from q).ge
    | gt => rw [e] at q; exact (show val (ex s) < val x' from q).le
  exact (ex_lt b).trans_le (opow_le_opow_right omega0_pos (add_le_add_left l 1))

def add : Ot → Ot → Ot
  | z, t => t
  | ep D r, t => if eats (ep D z) (add r t) = true then add r t else ep D (add r t)
  | pw e r, t => if eats e (add r t) = true then add r t else pw e (add r t)

theorem add_spec : ∀ {s t : Ot}, Nf s → Nf t → Nf (add s t) ∧ val (add s t) = val s + val t
  | z, t, _, b => ⟨b,(zero_add _).symm⟩
  | ep D r, t, a, b => by
    obtain ⟨u,v⟩ := add_spec a.2.1 b
    have nd := ep_nf a.1
    rw [add]
    split
    next h =>
      have q := eats_yes nd u h
      rw [ep_val,D.rank_eps] at q
      exact ⟨u,by rw [val,add_assoc,← v,q]⟩
    next h =>
      have q := eats_no nd u h
      rw [ep_val] at q
      exact ⟨⟨a.1,u,q⟩,by rw [val,val,v,add_assoc]⟩
  | pw e r, t, a, b => by
    obtain ⟨u,v⟩ := add_spec a.2.1 b
    rw [add]
    split
    next h => exact ⟨u,by rw [val,add_assoc,← v,eats_yes a.1 u h]⟩
    next h => exact ⟨⟨a.1,u,eats_no a.1 u h⟩,by rw [val,val,v,add_assoc]⟩

def one : Ot := pw z z

theorem one_nf : Nf one := ⟨trivial,trivial,opow_pos _ omega0_pos⟩

theorem one_val : val one = 1 := by
  change (ω:O)^(0:O) + 0 = 1
  rw [opow_zero,add_zero]

theorem mul_omega (l : (ω:O)^x ≤ y) (u : y < (ω:O)^(x+1)) : y * ω = (ω:O)^(x+1) := by
  refine le_antisymm ?_ ?_
  · rw [opow_add_one] at u
    obtain ⟨c,hc,h⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp u
    obtain ⟨m,rfl⟩ := lt_omega0.mp hc
    calc y * ω ≤ (ω:O)^x * m * ω := mul_le_mul_left h.le _
      _ ≤ (ω:O)^x * ω := by
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        rcases Nat.eq_zero_or_pos m with rfl|p
        · rw [Nat.cast_zero,zero_mul]; exact zero_le
        · exact (Ordinal.natCast_mul_omega0 p).le
      _ = (ω:O)^(x+1) := (opow_add_one _ _).symm
  · rw [opow_add_one]
    exact mul_le_mul_left l _

def times : Ot → Ot
  | z => z
  | t => pw (add (ex t) one) z

theorem times_spec {t : Ot} (a : Nf t) : Nf (times t) ∧ val (times t) = val t * ω := by
  by_cases ne : t = z
  · subst ne; exact ⟨trivial,(zero_mul _).symm⟩
  obtain ⟨u,v⟩ := add_spec (ex_nf a) one_nf
  have e : times t = pw (add (ex t) one) z := by
    cases t
    · exact absurd rfl ne
    all_goals rfl
  rw [e]
  refine ⟨⟨u,trivial,opow_pos _ omega0_pos⟩,?_⟩
  change (ω:O)^val (add (ex t) one) + 0 = _
  rw [add_zero,v,one_val,mul_omega (ex_le ne) (ex_lt a)]

def ofTm : Compose.Tm → Ot
  | .z => z
  | .pw e r => pw (ofTm e) (ofTm r)
  | .ep f r => ep (.low f) (ofTm r)

theorem ofTm_spec : ∀ {t : Compose.Tm}, t.Nf → Nf (ofTm t) ∧ val (ofTm t) = t.val
  | .z, _ => ⟨trivial,rfl⟩
  | .pw e r, h => by
    obtain ⟨u,v⟩ := ofTm_spec h.1
    obtain ⟨u',v'⟩ := ofTm_spec h.2.1
    exact ⟨⟨u,u',by rw [v,v']; exact h.2.2.1⟩,by rw [ofTm,val,v,v']; rfl⟩
  | .ep f r, h => by
    obtain ⟨u,v⟩ := ofTm_spec h.1
    exact ⟨⟨trivial,u,by rw [v]; exact h.2⟩,by rw [ofTm,val,v]; rfl⟩

end Ot

/-! ## Reading a term from a tape -/

/-- The term `t` is the rank of the valid tape `P`. -/
structure Ranks (P : Pat) (t : Ot) : Prop where
  valid : Valid P
  nf : t.Nf
  rank : HasRankRaw P t.val

def leafO (n : ℕ) (P : Pat) : Option Ot :=
  ((noteFor P).map fun m => .ofTm (Compose.Tm.ofNote m.1)).orElse fun _ =>
    if P = stem ++ P.drop 3 then
      ((genD n (P.drop 3)).map fun D => .ep D .z).orElse fun _ =>
        (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) ((P.drop 3).length+1) (P.drop 3)).map
          fun A => .pw (.ofTm A) .z
    else none

theorem leafO_sound {t : Ot} (h : leafO n P = some t) : Ranks P t := by
  unfold leafO at h
  rcases orElse_split h with h|h
  · obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,_,r⟩ := noteFor_sound e
    obtain ⟨p,q⟩ := Compose.Tm.ofNote_spec m.2
    obtain ⟨p',q'⟩ := Ot.ofTm_spec p
    refine ⟨v,p',?_⟩
    rw [q',q]
    exact r
  · split at h
    next c =>
      rcases orElse_split h with h|h
      · obtain ⟨D,e,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := genD_sound e
        rw [c]
        refine ⟨r.block.root.valid,Ot.ep_nf r.ok,?_⟩
        rw [Ot.ep_val]
        exact r.block.rank
      · obtain ⟨A,e,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := Compose.Tm.expo_reads
          (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) _ e
        obtain ⟨p,q⟩ := Ot.ofTm_spec r.1
        have b := r.2
        rw [c]
        refine ⟨b.root.valid,⟨p,trivial,opow_pos _ omega0_pos⟩,?_⟩
        rw [Ot.val,Ot.val,add_zero,q]
        exact b.rank
    next => cases h

def omegaO (rec : Pat → Option Ot) (P : Pat) : Option Ot :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base++D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base++D)).map .times else none

def sumO (rec : Pat → Option Ot) (P : Pat) (c : ℕ) : Option Ot :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun s => (rec (base++D)).map fun t => s.add t else none

def backO (rec : Pat → Option Ot) (P : Pat) : Option Ot :=
  (childOf P).bind fun Q => (rec Q).map fun t =>
    if Raw.case P = .successor then t.add .one else t

def ordV (n : ℕ) : ℕ → Pat → Option Ot
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((leafO n P).orElse fun _ => omegaO (ordV n k) P).orElse
        fun _ => firstSome (sumO (ordV n k) P) P.length).orElse fun _ => backO (ordV n k) P
    else none

/-- **Sound on every tape.** -/
theorem ordV_sound : ∀ (k : ℕ) {P : Pat} {t : Ot}, ordV n k P = some t → Ranks P t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have sound := @ordV_sound k
    unfold ordV at h
    split at h
    next V =>
      have V := valid_iff_syntax.mpr V
      rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · rcases orElse_split h with h|h
          · exact leafO_sound h
          · unfold omegaO at h
            dsimp only at h
            split at h
            next c =>
              obtain ⟨e,s,d,l⟩ := c
              obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨w,f,r⟩ := sound p
              obtain ⟨g,q⟩ := Ot.times_spec f
              refine ⟨V,g,?_⟩
              rw [q,e]
              exact omega_pointer_rank l w ((stableOK_iff w).mp s) (isolatedOK_iff.mp d) r
            next => cases h
        · obtain ⟨c,h⟩ := firstSome_some h
          unfold sumO at h
          dsimp only at h
          split at h
          next c =>
            obtain ⟨_,e,s,d⟩ := c
            obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨w,f,r⟩ := sound p
            obtain ⟨w',f',r'⟩ := sound q
            obtain ⟨g,q⟩ := Ot.add_spec f f'
            refine ⟨V,g,?_⟩
            rw [q,e]
            exact add_isolated w ((stableOK_iff w).mp s) w' (isolatedOK_iff.mp d) r r'
          next => cases h
      · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_,f,r⟩ := sound p
        have ur := unary_rank (childOf_iff.mp c) r
        split
        next h =>
          obtain ⟨g,q⟩ := Ot.add_spec f Ot.one_nf
          refine ⟨V,g,?_⟩
          rw [if_pos h] at ur
          rw [q,Ot.one_val]
          exact ur
        next h =>
          rw [if_neg h] at ur
          exact ⟨V,f,ur⟩
    next => cases h

/-! ## The closure -/

inductive OrdIn : Pat → Prop
  | base {U : Pat} (h : GenBase U) : OrdIn (stem ++ U)
  | block {U : Pat} {x : O} (h : Assembled U x) : OrdIn (stem ++ U)
  | clear {P : Pat} (v : Valid P) (c : Clear P) : OrdIn P
  | add {U D : Pat} (u : OrdIn U) (v : OrdIn (base++D)) (s : Stable U) (h : Isolated D) :
      OrdIn (inflate U D)
  | times {D : Pat} (u : OrdIn (base++D)) (s : Stable (base++D)) (h : Isolated D)
      (l : 0 < D.length) : OrdIn (omegaPointer D)
  | back {P Q : Pat} (q : OrdIn Q) (v : Valid P) (w : Unary P Q) : OrdIn P

def ReadyO (P : Pat) : Prop := ∃ N, ∀ n, N ≤ n → ∀ k, N ≤ k → (ordV n k P).isSome = true

theorem ReadyO.alt (v : Valid P) {N : ℕ} (h : ∀ n, N ≤ n → ∀ k, N ≤ k →
    ((((leafO n P).orElse fun _ => omegaO (ordV n k) P).orElse
        fun _ => firstSome (sumO (ordV n k) P) P.length).orElse
          fun _ => backO (ordV n k) P).isSome = true) : ReadyO P := by
  refine ⟨N+1,fun n hn k hk => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  rw [ordV,if_pos (valid_iff_syntax.mp v)]
  exact h n (by omega) k (by omega)

theorem ReadyO.leaf (v : Valid P) {N : ℕ} (h : ∀ n, N ≤ n → (leafO n P).isSome = true) :
    ReadyO P := .alt v (N:=N) fun n hn _ _ => orElse_some' (orElse_some' (orElse_some' (h n hn)))

theorem OrdIn.valid (h : OrdIn P) : Valid P := by
  induction h with
  | base h => obtain ⟨D,r⟩ := h.reads; exact r.block.root.valid
  | block h => exact h.block.root.valid
  | clear v _ => exact v
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact omega_valid u l
  | back _ v _ _ => exact v

theorem ReadyO.sum {U D : Pat} (eu : ReadyO U) (ed : ReadyO (base++D)) (vu : Valid U)
    (vd : Valid (base++D)) (s : Stable U) (d : Isolated D) : ReadyO (inflate U D) := by
  rcases eq_or_ne D [] with rfl|dn
  · simpa [inflate,Lift] using eu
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
  obtain ⟨N,eu⟩ := eu
  obtain ⟨M,ed⟩ := ed
  refine .alt (inflate_valid vu vd) (N:=max N M) fun n hn k hk => orElse_some' (orElse_some ?_)
  have ln : (inflate U D).length = U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length = U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length) = D := by
    rw [inflate,List.drop_left]; exact unLift_lift _ _
  unfold sumO
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (eu n (by omega) k (by omega))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ed n (by omega) k (by omega))
  rw [ha,hb]; rfl

/-- **The reader returns on the whole closure.** -/
theorem OrdIn.ready (h : OrdIn P) : ReadyO P := by
  induction h with
  | @base U h =>
    obtain ⟨N,f⟩ := h.found
    obtain ⟨D,r⟩ := h.reads
    refine .leaf r.block.root.valid (N:=N) fun n hn => orElse_some ?_
    have d : (stem ++ U).drop 3 = U := rfl
    rw [d,if_pos rfl]
    exact orElse_some' (by rw [Option.isSome_map]; exact f n hn)
  | @block U x h =>
    have v := h.block.root.valid
    obtain ⟨_,hb,_⟩ := h
    obtain ⟨N,f⟩ := Compose.Tm.builds_ex hb
    refine .leaf v (N:=N) fun n hn => orElse_some ?_
    have d : (stem ++ U).drop 3 = U := rfl
    rw [d,if_pos rfl]
    exact orElse_some (by rw [Option.isSome_map]; exact f n hn _ (Nat.lt_succ_self _))
  | clear v c =>
    exact .leaf v (N:=0) fun n _ => orElse_some'
      (by rw [Option.isSome_map,noteFor_complete v c]; rfl)
  | add u v s h iu iv => exact iu.sum iv u.valid v.valid s h
  | @times D u s h l iu =>
    obtain ⟨N,f⟩ := iu
    refine .alt (omega_valid u.valid l) (N:=N) fun n hn k hk =>
      orElse_some' (orElse_some' (orElse_some ?_))
    have e : (omegaPointer D).dropLast.drop 2 = D := by
      unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold omegaO
    dsimp only
    rw [e,if_pos ⟨rfl,(stableOK_iff u.valid).mpr s,isolatedOK_iff.mpr h,l⟩,Option.isSome_map]
    exact f n hn k hk
  | back q v w iq =>
    obtain ⟨N,f⟩ := iq
    refine .alt v (N:=N) fun n hn k hk => orElse_some ?_
    unfold backO
    rw [childOf_iff.mpr w,Option.bind_some,Option.isSome_map]
    exact f n hn k hk

/-- Compare two tapes of the closure. -/
def cmpV (n : ℕ) (P Q : Pat) : Option Ordering :=
  (ordV n n P).bind fun s => (ordV n n Q).map fun t => s.cmp t

/-- **Correct whenever it answers.** -/
theorem cmpV_sound {o : Ordering} (h : cmpV n P Q = some o) (r : HasRankRaw P x)
    (s : HasRankRaw Q y) : o.Compares x y := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  have p := ordV_sound _ ha
  have q := ordV_sound _ hb
  rw [hasRankRaw_unique r p.rank,hasRankRaw_unique s q.rank]
  exact Ot.cmp_spec p.nf q.nf

/-- **It answers on every pair of the closure.** -/
theorem cmpV_total (h : OrdIn P) (k : OrdIn Q) :
    ∃ N, ∀ n, N ≤ n → (cmpV n P Q).isSome = true := by
  obtain ⟨N,a⟩ := h.ready
  obtain ⟨M,b⟩ := k.ready
  refine ⟨max N M,fun n hn => ?_⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (a n (by omega) n (by omega))
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (b n (by omega) n (by omega))
  rw [cmpV,hs,ht]; rfl

theorem OrdIn.ranked (h : OrdIn P) : ∃ t, Ranks P t := by
  obtain ⟨N,a⟩ := h.ready
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (a N le_rfl N le_rfl)
  exact ⟨t,ordV_sound _ ht⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
