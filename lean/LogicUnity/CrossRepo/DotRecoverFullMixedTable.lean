import LogicUnity.CrossRepo.RealizeQiFactors
import LogicUnity.CrossRepo.RealizeLaverLists
import LogicUnity.CrossRepo.RealizeAbstractTables
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullMixedTable
open LogicUnity.TrackA Proofs.III25 LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeAbstractRestriction RealizeAbstractTables RealizeLaverLists
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable {E : EmbeddingAlgebra α} {C : ComposeLaws E} (L : RealizeLaverLists.Laver E C) (j : E.A)
variable {γ : α}

theorem match_comp {a a' b b' : E.A}
    (H : ∀ x,MatchAt γ (E.act a x) (E.act a' x))
    (G : ∀ x,MatchAt γ (E.act b x) (E.act b' x)) :
    ∀ x,MatchAt γ (E.act (C.comp a b) x) (E.act (C.comp a' b') x) := by
  intro x
  rw [C.act_comp,C.act_comp]
  intro Low
  have P : E.act b x≤γ∨E.act b' x≤γ := Low.elim
    (fun A=>Or.inl ((E.act_strictMono a).le_apply.trans A))
    (fun B=>Or.inr ((E.act_strictMono a').le_apply.trans B))
  have Q := G x P
  rw [Q] at Low ⊢
  exact H _ Low

include L in
theorem lift_comp (rs : List E.A) (a b : E.A) :
    lift E rs (C.comp a b)=C.comp (lift E rs a) (lift E rs b) := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs IH =>
    change lift E rs (E.app r (C.comp a b))=C.comp (lift E rs (E.app r a)) (lift E rs (E.app r b))
    rw [L.right,IH]

theorem lift_agree (rs : List E.A) {a b : E.A} (H : Agree E γ a b) :
    Agree E γ (lift E rs a) (lift E rs b) := by
  induction rs generalizing a b with
  | nil => exact H
  | cons r rs IH => exact IH (H.left r)

include L in
/-- The ordinal agreement congruence also respects composition.
This works for arbitrary embedding algebras with the Laver
laws, rather than only the actual rank models. -/
theorem agree_comp {a a' b b' : E.A} (H : Agree E γ a a') (G : Agree E γ b b') :
    Agree E γ (C.comp a b) (C.comp a' b') := by
  intro rs xs δ
  rw [lift_comp L,lift_comp L]
  cases xs with
  | nil => exact match_comp (H rs []) (G rs []) δ
  | cons c cs =>
    change MatchAt γ (E.act (chain E (E.app (C.comp (lift E rs a) (lift E rs b)) c) cs) δ)
      (E.act (chain E (E.app (C.comp (lift E rs a') (lift E rs b')) c) cs) δ)
    rw [L.left,L.left]
    exact ((lift_agree rs H).app ((lift_agree rs G).right c)) [] cs δ

include L in
/-- Above the cutoff, the high-critical top numeral is a left
identity for composition modulo agreement. -/
theorem high_comp_left {a b : E.A} (H : γ<E.crit a) :
    Agree E γ (C.comp a b) b := by
  intro rs xs δ
  rw [lift_comp L]
  have B : γ<E.crit (lift E rs a) := H.trans_le (lift_crit rs a)
  cases xs with
  | nil =>
    change MatchAt γ (E.act (C.comp (lift E rs a) (lift E rs b)) δ) (E.act (lift E rs b) δ)
    rw [C.act_comp]
    intro Low
    have P : E.act (lift E rs b) δ≤γ := Low.elim
      (fun X=>((E.act_strictMono (lift E rs a)).le_apply.trans X)) id
    exact E.crit_fix _ _ (P.trans_lt B)
  | cons c cs =>
    change MatchAt γ (E.act (chain E (E.app (C.comp (lift E rs a) (lift E rs b)) c) cs) δ)
      (E.act (chain E (E.app (lift E rs b) c) cs) δ)
    rw [L.left]
    exact strip E γ cs.length _ B _ cs le_rfl δ

/-- Braid raises the left table entry until it becomes top.
This defines the mixed composition operation directly from
the pure finite table, independent of the actual action. -/
def mergeFuel (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => b
  | k+1,a,b => if a=N then b else mergeFuel N k (value N a b) a

include L in
theorem merge_sound (N fuel a b : ℕ) (Top : γ<E.crit (num E j N))
    (A : 0<a) (AN : a≤N) (B : 0<b) (BN : b≤N) (F : N-a≤fuel) :
    let r := mergeFuel N fuel a b
    0<r ∧ r≤N ∧ Agree E γ (C.comp (num E j a) (num E j b)) (num E j r) := by
  induction fuel generalizing a b with
  | zero =>
    have Aeq : a=N := by omega
    subst a
    exact ⟨B,BN,high_comp_left L Top⟩
  | succ f IH =>
    by_cases E₀ : a=N
    · subst a
      simp only [mergeFuel,if_pos rfl]
      exact ⟨B,BN,high_comp_left L Top⟩
    · have LT : a<N := lt_of_le_of_ne AN E₀
      obtain ⟨P,Q,R⟩:=value_range A AN B BN
      have Grow : a<value N a b := R LT
      have M := IH (value N a b) a P Q A AN (by omega)
      simp only [mergeFuel,if_neg E₀]
      refine ⟨M.1,M.2.1,?_⟩
      rw [L.braid]
      exact (agree_comp L (table_mul E j N Top a b A AN B BN) (Agree.refl _ _)).trans M.2.2

def codeRep (n : ℕ) : Code → ℕ
  | .gen => 1
  | .app a b => value (2^n) (codeRep n a) (codeRep n b)
  | .comp a b => mergeFuel (2^n) (2^n) (codeRep n a) (codeRep n b)

include L in
/-- Exact bounded mixed-code action from a single higher table:
one numeral per arbitrary compiler term. All contexts of the
abstract application congruence are preserved. No list-length
bound, no path enumeration and no pointwise selection. -/
theorem mixed_table (n : ℕ) (Top : γ<gamma E j n) (w : Code) :
    0<codeRep n w ∧ codeRep n w≤2^n ∧
      Agree E γ (RealizeQiSource.eval C j w) (num E j (codeRep n w)) := by
  induction w with
  | gen => exact ⟨Nat.one_pos,Nat.one_le_two_pow,Agree.refl _ _⟩
  | app a b A B =>
    obtain ⟨P,Q,_⟩:=value_range A.1 A.2.1 B.1 B.2.1
    refine ⟨P,Q,?_⟩
    exact (A.2.2.app B.2.2).trans (table_mul E j _ Top _ _ A.1 A.2.1 B.1 B.2.1)
  | comp a b A B =>
    have M := merge_sound L j (2^n) (2^n) (codeRep n a) (codeRep n b) Top A.1 A.2.1 B.1 B.2.1 (Nat.sub_le ..)
    exact ⟨M.1,M.2.1,(agree_comp L A.2.2 B.2.2).trans M.2.2⟩

include L in
theorem mixed_action (n : ℕ) (Top : γ<gamma E j n) (w : Code) (x : α) :
    MatchAt γ (E.act (RealizeQiSource.eval C j w) x) (E.act (num E j (codeRep n w)) x) :=
  (mixed_table L j n Top w).2.2.act x

#print axioms agree_comp
#print axioms merge_sound
#print axioms mixed_table
end LogicUnity.CrossRepo.DotRecoverFullMixedTable
