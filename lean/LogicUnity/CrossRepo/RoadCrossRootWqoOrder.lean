import LogicUnity.CrossRepo.RoadCrossRootWqoSyn
/-!
# CROSS-ROOT: the embedding of trees is reflexive and transitive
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

/-! ## Leaves -/

theorem oLe_refl : ∀ a, oLe a a = true
  | .zero => by rw [oLe.eq_def]
  | .oadd e n r => by rw [oLe.eq_def]; simp [oLe_refl e,oLe_refl r]
theorem oLe_trans : ∀ {c a b}, oLe a b = true → oLe b c = true → oLe a c = true
  | .zero, a, b, h, k => by
    cases b with
    | zero => exact h
    | oadd _ _ _ => rw [oLe.eq_def] at k; cases k
  | .oadd e n r, a, b, h, k => by
    rw [oLe.eq_def] at k ⊢; dsimp only at k ⊢
    simp only [Bool.or_eq_true] at k ⊢
    rcases k with (k|k)|k
    · exact .inl (.inl (oLe_trans h k))
    · exact .inl (.inr (oLe_trans h k))
    · cases b with
      | zero =>
        cases a with
        | zero => exact .inr rfl
        | oadd _ _ _ => rw [oLe.eq_def] at h; cases h
      | oadd e' n' r' =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at k
        rw [oLe.eq_def] at h; dsimp only at h
        simp only [Bool.or_eq_true] at h
        rcases h with (h|h)|h
        · exact .inl (.inl (oLe_trans h k.1.1))
        · exact .inl (.inr (oLe_trans h k.2))
        · cases a with
          | zero => exact .inr rfl
          | oadd _ _ _ =>
            simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
            exact .inr ⟨⟨oLe_trans h.1.1 k.1.1,h.1.2.trans k.1.2⟩,oLe_trans h.2 k.2⟩

theorem tmLe_refl : ∀ a, tmLe a a = true
  | .z => by rw [tmLe.eq_def]
  | .pw e r => by rw [tmLe.eq_def]; simp [tmLe_refl e,tmLe_refl r]
  | .ep f r => by rw [tmLe.eq_def]; simp [oLe_refl f.1,tmLe_refl r]
theorem tmLe_trans : ∀ {c a b}, tmLe a b = true → tmLe b c = true → tmLe a c = true
  | .z, a, b, h, k => by
    cases b with
    | z => exact h
    | _ => rw [tmLe.eq_def] at k; cases k
  | .pw e r, a, b, h, k => by
    rw [tmLe.eq_def] at k ⊢; dsimp only at k ⊢
    simp only [Bool.or_eq_true] at k ⊢
    rcases k with (k|k)|k
    · exact .inl (.inl (tmLe_trans h k))
    · exact .inl (.inr (tmLe_trans h k))
    · cases b with
      | z => cases a with
        | z => exact .inr rfl
        | _ => rw [tmLe.eq_def] at h; cases h
      | ep _ _ => cases k
      | pw e' r' =>
        simp only [Bool.and_eq_true] at k
        rw [tmLe.eq_def] at h; dsimp only at h
        simp only [Bool.or_eq_true] at h
        rcases h with (h|h)|h
        · exact .inl (.inl (tmLe_trans h k.1))
        · exact .inl (.inr (tmLe_trans h k.2))
        · cases a with
          | z => exact .inr rfl
          | ep _ _ => cases h
          | pw _ _ =>
            simp only [Bool.and_eq_true] at h ⊢
            exact .inr ⟨tmLe_trans h.1 k.1,tmLe_trans h.2 k.2⟩
  | .ep f r, a, b, h, k => by
    rw [tmLe.eq_def] at k ⊢; dsimp only at k ⊢
    simp only [Bool.or_eq_true] at k ⊢
    rcases k with k|k
    · exact .inl (tmLe_trans h k)
    · cases b with
      | z => cases a with
        | z => exact .inr rfl
        | _ => rw [tmLe.eq_def] at h; cases h
      | pw _ _ => cases k
      | ep f' r' =>
        simp only [Bool.and_eq_true] at k
        rw [tmLe.eq_def] at h; dsimp only at h
        simp only [Bool.or_eq_true] at h
        rcases h with h|h
        · exact .inl (tmLe_trans h k.2)
        · cases a with
          | z => exact .inr rfl
          | pw _ _ => cases h
          | ep _ _ =>
            simp only [Bool.and_eq_true] at h ⊢
            exact .inr ⟨oLe_trans h.1 k.1,tmLe_trans h.2 k.2⟩

theorem smLe_refl : ∀ a, smLe a a = true
  | none => rfl
  | some A => tmLe_refl A
theorem smLe_trans : ∀ {a b c}, smLe a b = true → smLe b c = true → smLe a c = true
  | some _, some _, some _, h, k => tmLe_trans h k
  | none, none, none, _, _ => rfl
  | none, some _, _, h, _ => by cases h
  | some _, none, _, h, _ => by cases h
  | some _, some _, none, _, k => by cases k
  | none, none, some _, _, k => by cases k
theorem Bas.le_refl : ∀ a : Bas, a.le a = true
  | .mix p => Mixed.test_iff.mpr (.refl p)
  | .tm A => smLe_refl A
theorem Bas.le_trans : ∀ {a b c : Bas}, a.le b = true → b.le c = true → a.le c = true
  | .mix _, .mix _, .mix _, h, k => Mixed.test_iff.mpr ((Mixed.test_iff.mp h).trans (Mixed.test_iff.mp k))
  | .tm _, .tm _, .tm _, h, k => smLe_trans h k
  | .mix _, .tm _, _, h, _ => by cases h
  | .tm _, .mix _, _, h, _ => by cases h
  | .mix _, .mix _, .tm _, _, k => by cases k
  | .tm _, .tm _, .mix _, _, k => by cases k
theorem basLe_trans {a b : Tr} {x : Bas} (h : a.le b = true) (k : basLe b.bas x = true) :
    basLe a.bas x = true := by
  have key : ∀ y, basLe a.bas y = true → y.le x = true → basLe a.bas x = true := fun y h k => by
    cases q : a.bas with
    | none => rw [q] at h; cases h
    | some z => rw [q] at h; exact Bas.le_trans h k
  cases b with
  | leaf U n => rw [Tr.le.eq_def] at h; exact key _ h k
  | src p => rw [Tr.le.eq_def] at h; exact key _ h k
  | _ => cases k

theorem opLe_refl (o : Op) : opLe o o = true := by cases o <;> rfl
theorem opLe_trans {a b c : Op} (h : opLe a b = true) (k : opLe b c = true) : opLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [opLe]
theorem cutLe_refl (m : Option (ℕ × ℕ)) (v : ℕ) : cutLe m v m v = true := by
  cases m <;> simp [cutLe]
theorem cutLe_trans : ∀ {a b c : Option (ℕ × ℕ)} {u v w : ℕ}, cutLe a u b v = true → cutLe b v c w = true →
    cutLe a u c w = true
  | some _, some _, some _, _, _, _, h, k => by
    simp only [cutLe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h k ⊢
    omega
  | none, none, none, _, _, _, _, _ => rfl
  | none, some _, _, _, _, _, h, _ => by cases h
  | some _, none, _, _, _, _, h, _ => by cases h
  | some _, some _, none, _, _, _, _, k => by cases k
  | none, none, some _, _, _, _, _, k => by cases k

/-! ## Reflexivity -/

mutual
theorem Tr.le_refl : ∀ t : Tr, t.le t = true
  | .leaf U n => by rw [Tr.le.eq_def]; exact Bas.le_refl _
  | .src p => by rw [Tr.le.eq_def]; dsimp only; exact Bas.le_refl (.mix p.term)
  | .stub U => by rw [Tr.le.eq_def]; simp [Tr.le_refl U]
  | .row o U s w => by rw [Tr.le.eq_def]; simp [Tr.le_refl U,Wd.le_refl w,opLe_refl]
  | .big o U X s w => by rw [Tr.le.eq_def]; simp [Tr.le_refl U,Wd.le_refl w,opLe_refl]
theorem Sp.le_refl : ∀ s : Sp, s.le s = true
  | .eps => by rw [Sp.le.eq_def]
  | .ins i p q => by rw [Sp.le.eq_def]; simp [Tr.le_refl p,Tr.le_refl q]
theorem Wd.le_refl : ∀ e : Wd, e.le e = true
  | .one s => by rw [Wd.le.eq_def]; simp [Sp.le_refl s]
  | .put s X => by rw [Wd.le.eq_def]; simp [Sp.le_refl s,Tr.le_refl X]
  | .sm s X n => by rw [Wd.le.eq_def]; simp [Sp.le_refl s,smLe_refl]
  | .cat a b => by rw [Wd.le.eq_def]; simp [Wd.le_refl a,Wd.le_refl b]
  | .cap _ a => by rw [Wd.le.eq_def]; simp [Wd.le_refl a]
  | .inn _ a => by rw [Wd.le.eq_def]; simp [Wd.le_refl a]
  | .ptr _ a b => by rw [Wd.le.eq_def]; simp [Wd.le_refl a,Wd.le_refl b]
  | .ovr _ a X n => by rw [Wd.le.eq_def]; simp [Wd.le_refl a,smLe_refl]
  | .nst _ a b c => by rw [Wd.le.eq_def]; simp [Wd.le_refl a,Wd.le_refl b,Wd.le_refl c]
  | .hi _ a N => by rw [Wd.le.eq_def]; simp [Wd.le_refl a]
  | .mk _ a p v => by rw [Wd.le.eq_def]; simp [Wd.le_refl a,cutLe_refl]
end

/-! ## Transitivity -/

/-- Unfold all three relations once. -/
macro "unf" h:ident k:ident : tactic => `(tactic| try simp only [Bool.or_eq_true,Bool.and_eq_true,
  decide_eq_true_eq,Bool.false_eq_true,or_false,false_or] at $h:ident $k:ident ⊢)

set_option maxHeartbeats 4000000 in
mutual
/-- A tree below a part of the step. -/
theorem Tr.le_inS : ∀ (t : Sp) {a b : Tr}, a.le b = true → b.inS t = true → a.inS t = true
  | .eps, a, b, h, k => by rw [Tr.inS] at k; cases k
  | .ins i p q, a, b, h, k => by
    rw [Tr.inS] at k ⊢; unf h k
    exact k.imp (Tr.le_trans p h) (Tr.le_trans q h)
theorem Tr.le_inW : ∀ (e : Wd) {a b : Tr}, a.le b = true → b.inW e = true → a.inW e = true
  | .one t₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inS t₃ h k
  | .put t₃ X₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; unf h k
    exact k.imp (Tr.le_inS t₃ h) (Tr.le_trans X₃ h)
  | .sm t₃ X₃ n₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inS t₃ h k
  | .cat a₃ b₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; unf h k
    exact k.imp (Tr.le_inW a₃ h) (Tr.le_inW b₃ h)
  | .cap _ a₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inW a₃ h k
  | .inn _ a₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inW a₃ h k
  | .ptr _ a₃ b₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; unf h k
    exact k.imp (Tr.le_inW a₃ h) (Tr.le_inW b₃ h)
  | .ovr _ a₃ X₃ n₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inW a₃ h k
  | .nst _ a₃ b₃ c₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; unf h k
    exact k.imp (Or.imp (Tr.le_inW a₃ h) (Tr.le_inW b₃ h)) (Tr.le_inW c₃ h)
  | .hi _ a₃ N₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inW a₃ h k
  | .mk _ a₃ p₃ v₃, x, y, h, k => by
    rw [Tr.inW] at k ⊢; exact Tr.le_inW a₃ h k
theorem Tr.inS_le : ∀ (t : Sp) {a : Tr} {s : Sp}, a.inS s = true → s.le t = true → a.inS t = true
  | t, a, .eps, h, k => by rw [Tr.inS] at h; cases h
  | .eps, a, .ins _ _ _, h, k => by rw [Sp.le.eq_def] at k; cases k
  | .ins i p q, a, .ins i' p' q', h, k => by
    rw [Tr.inS] at h ⊢; rw [Sp.le.eq_def] at k; dsimp only at k; unf h k
    exact h.imp (fun h => Tr.le_trans p h k.1.2) (fun h => Tr.le_trans q h k.2)
theorem Tr.inW_le : ∀ (e : Wd) {a : Tr} {d : Wd}, a.inW d = true → d.le e = true → a.inW e = true
  | .one t₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    cases y with
    | one t₂ =>
      rw [Tr.inW] at h; unf h k
      exact Tr.inS_le t₃ h k
    | _ => cases k
  | .put t₃ X₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    cases y with
    | one t₂ => rw [Tr.inW] at h; exact .inl (Tr.inS_le t₃ h k)
    | put t₂ X₂ =>
      rw [Tr.inW] at h; unf h k
      rcases h with h|h
      · exact .inl (Tr.inS_le t₃ h k.1)
      · exact .inr (Tr.le_trans X₃ h k.2)
    | _ => cases k
  | .sm t₃ X₃ n₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    cases y with
    | one t₂ => rw [Tr.inW] at h; exact Tr.inS_le t₃ h k
    | sm t₂ X₂ n₂ =>
      rw [Tr.inW] at h; unf h k
      exact Tr.inS_le t₃ h k.1
    | _ => cases k
  | .cat a₃ b₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with (k|k)|k
    · exact .inl (Tr.inW_le a₃ h k)
    · exact .inr (Tr.inW_le b₃ h k)
    · cases y with
      | cat a₂ b₂ =>
        rw [Tr.inW] at h; unf h k
        rcases h with h|h
        · exact .inl (Tr.inW_le a₃ h k.1)
        · exact .inr (Tr.inW_le b₃ h k.2)
      | _ => cases k
  | .cap _ a₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with k|k
    · exact Tr.inW_le a₃ h k
    · cases y with
      | cap _ a₂ =>
        rw [Tr.inW] at h; unf h k
        exact Tr.inW_le a₃ h k
      | _ => cases k
  | .inn _ a₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with k|k
    · exact Tr.inW_le a₃ h k
    · cases y with
      | inn _ a₂ =>
        rw [Tr.inW] at h; unf h k
        exact Tr.inW_le a₃ h k
      | _ => cases k
  | .ptr _ a₃ b₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with (k|k)|k
    · exact .inl (Tr.inW_le a₃ h k)
    · exact .inr (Tr.inW_le b₃ h k)
    · cases y with
      | ptr _ a₂ b₂ =>
        rw [Tr.inW] at h; unf h k
        rcases h with h|h
        · exact .inl (Tr.inW_le a₃ h k.1)
        · exact .inr (Tr.inW_le b₃ h k.2)
      | _ => cases k
  | .ovr _ a₃ X₃ n₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with k|k
    · exact Tr.inW_le a₃ h k
    · cases y with
      | ovr _ a₂ X₂ n₂ =>
        rw [Tr.inW] at h; unf h k
        exact Tr.inW_le a₃ h k.1
      | _ => cases k
  | .nst _ a₃ b₃ c₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with ((k|k)|k)|k
    · exact .inl (.inl (Tr.inW_le a₃ h k))
    · exact .inl (.inr (Tr.inW_le b₃ h k))
    · exact .inr (Tr.inW_le c₃ h k)
    · cases y with
      | nst _ a₂ b₂ c₂ =>
        rw [Tr.inW] at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Tr.inW_le a₃ h k.1.1))
        · exact .inl (.inr (Tr.inW_le b₃ h k.1.2))
        · exact .inr (Tr.inW_le c₃ h k.2)
      | _ => cases k
  | .hi _ a₃ N₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with k|k
    · exact Tr.inW_le a₃ h k
    · cases y with
      | hi _ a₂ N₂ =>
        rw [Tr.inW] at h; unf h k
        exact Tr.inW_le a₃ h k.2
      | _ => cases k
  | .mk _ a₃ p₃ v₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k; dsimp only at k; rw [Tr.inW]; unf h k
    rcases k with k|k
    · exact Tr.inW_le a₃ h k
    · cases y with
      | mk _ a₂ p₂ v₂ =>
        rw [Tr.inW] at h; unf h k
        exact Tr.inW_le a₃ h k.2
      | _ => cases k
theorem Tr.le_trans : ∀ (c : Tr) {a b : Tr}, a.le b = true → b.le c = true → a.le c = true
  | .leaf U n, a, b, h, k => by
    rw [Tr.le.eq_def] at k ⊢; exact basLe_trans h k
  | .src p, a, b, h, k => by
    rw [Tr.le.eq_def] at k ⊢; exact basLe_trans h k
  | .stub U₃, a, b, h, k => by
    rw [Tr.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Tr.le_trans U₃ h k)
    · cases b with
      | stub U₂ =>
        rw [Tr.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Tr.le_trans U₃ h k)
        · cases a with
          | stub U₁ => exact .inr (Tr.le_trans U₃ h k)
          | _ => cases h
      | _ => cases k
  | .row o₃ U₃ s₃ w₃, a, b, h, k => by
    rw [Tr.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with (k|k)|k
    · exact .inl (.inl (Tr.le_trans U₃ h k))
    · exact .inl (.inr (Tr.le_inW w₃ h k))
    · cases b with
      | row o₂ U₂ s₂ w₂ =>
        rw [Tr.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Tr.le_trans U₃ h k.1.2))
        · exact .inl (.inr (Tr.inW_le w₃ h k.2))
        · cases a with
          | row o₁ U₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | big o₁ U₁ X₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | _ => cases h
      | big o₂ U₂ X₂ s₂ w₂ =>
        rw [Tr.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Tr.le_trans U₃ h k.1.2))
        · exact .inl (.inr (Tr.inW_le w₃ h k.2))
        · cases a with
          | row o₁ U₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | big o₁ U₁ X₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .big o₃ U₃ X₃ s₃ w₃, a, b, h, k => by
    rw [Tr.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with (k|k)|k
    · exact .inl (.inl (Tr.le_trans U₃ h k))
    · exact .inl (.inr (Tr.le_inW w₃ h k))
    · cases b with
      | row o₂ U₂ s₂ w₂ =>
        rw [Tr.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Tr.le_trans U₃ h k.1.2))
        · exact .inl (.inr (Tr.inW_le w₃ h k.2))
        · cases a with
          | row o₁ U₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | big o₁ U₁ X₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | _ => cases h
      | big o₂ U₂ X₂ s₂ w₂ =>
        rw [Tr.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Tr.le_trans U₃ h k.1.2))
        · exact .inl (.inr (Tr.inW_le w₃ h k.2))
        · cases a with
          | row o₁ U₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | big o₁ U₁ X₁ s₁ w₁ =>
            unf h k
            exact .inr ⟨⟨opLe_trans h.1.1 k.1.1,Tr.le_trans U₃ h.1.2 k.1.2⟩,Wd.le_trans w₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
theorem Sp.le_trans : ∀ (t : Sp) {r s : Sp}, r.le s = true → s.le t = true → r.le t = true
  | .eps, r, s, h, k => by
    cases s with
    | eps => exact h
    | ins _ _ _ => rw [Sp.le.eq_def] at k; cases k
  | .ins i₃ p₃ q₃, r, s, h, k => by
    rw [Sp.le.eq_def] at k ⊢; dsimp only at k ⊢
    cases r with
    | eps => rfl
    | ins i₁ p₁ q₁ =>
      cases s with
      | eps => rw [Sp.le.eq_def] at h; cases h
      | ins i₂ p₂ q₂ =>
        rw [Sp.le.eq_def] at h; dsimp only at h; unf h k
        exact ⟨⟨h.1.1.trans k.1.1,Tr.le_trans p₃ h.1.2 k.1.2⟩,Tr.le_trans q₃ h.2 k.2⟩
theorem Wd.le_trans : ∀ (e : Wd) {c d : Wd}, c.le d = true → d.le e = true → c.le e = true
  | .one t₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    cases y with
    | one t₂ =>
      rw [Wd.le.eq_def] at h; dsimp only at h
      cases x with
      | one t₁ => unf h k; exact Sp.le_trans t₃ h k
      | _ => cases h
    | _ => cases k
  | .put t₃ X₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    cases y with
    | one t₂ =>
      rw [Wd.le.eq_def] at h; dsimp only at h
      cases x with
      | one t₁ => exact Sp.le_trans t₃ h k
      | _ => cases h
    | put t₂ X₂ =>
      rw [Wd.le.eq_def] at h; dsimp only at h
      cases x with
      | one t₁ => exact Sp.le_trans t₃ h (Bool.and_eq_true_iff.mp k).1
      | put t₁ X₁ => unf h k; exact ⟨Sp.le_trans t₃ h.1 k.1,Tr.le_trans X₃ h.2 k.2⟩
      | _ => cases h
    | _ => cases k
  | .sm t₃ X₃ n₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    cases y with
    | one t₂ =>
      rw [Wd.le.eq_def] at h; dsimp only at h
      cases x with
      | one t₁ => exact Sp.le_trans t₃ h k
      | _ => cases h
    | sm t₂ X₂ n₂ =>
      rw [Wd.le.eq_def] at h; dsimp only at h
      cases x with
      | one t₁ => exact Sp.le_trans t₃ h (Bool.and_eq_true_iff.mp k).1
      | sm t₁ X₁ n₁ => unf h k; exact ⟨Sp.le_trans t₃ h.1 k.1,smLe_trans h.2 k.2⟩
      | _ => cases h
    | _ => cases k
  | .cat a₃ b₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with (k|k)|k
    · exact .inl (.inl (Wd.le_trans a₃ h k))
    · exact .inl (.inr (Wd.le_trans b₃ h k))
    · cases y with
      | cat a₂ b₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Wd.le_trans a₃ h k.1))
        · exact .inl (.inr (Wd.le_trans b₃ h k.2))
        · cases x with
          | cat a₁ b₁ => unf h k; exact .inr ⟨Wd.le_trans a₃ h.1 k.1,Wd.le_trans b₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .cap _ a₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Wd.le_trans a₃ h k)
    · cases y with
      | cap _ a₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Wd.le_trans a₃ h k)
        · cases x with
          | cap _ a₁ => unf h k; exact .inr (Wd.le_trans a₃ h k)
          | _ => cases h
      | _ => cases k
  | .inn _ a₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Wd.le_trans a₃ h k)
    · cases y with
      | inn _ a₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Wd.le_trans a₃ h k)
        · cases x with
          | inn _ a₁ => unf h k; exact .inr (Wd.le_trans a₃ h k)
          | _ => cases h
      | _ => cases k
  | .ptr _ a₃ b₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with (k|k)|k
    · exact .inl (.inl (Wd.le_trans a₃ h k))
    · exact .inl (.inr (Wd.le_trans b₃ h k))
    · cases y with
      | ptr _ a₂ b₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with (h|h)|h
        · exact .inl (.inl (Wd.le_trans a₃ h k.1))
        · exact .inl (.inr (Wd.le_trans b₃ h k.2))
        · cases x with
          | ptr _ a₁ b₁ => unf h k; exact .inr ⟨Wd.le_trans a₃ h.1 k.1,Wd.le_trans b₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .ovr _ a₃ X₃ n₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Wd.le_trans a₃ h k)
    · cases y with
      | ovr _ a₂ X₂ n₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Wd.le_trans a₃ h k.1)
        · cases x with
          | ovr _ a₁ X₁ n₁ => unf h k; exact .inr ⟨Wd.le_trans a₃ h.1 k.1,smLe_trans h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .nst _ a₃ b₃ c₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with ((k|k)|k)|k
    · exact .inl (.inl (.inl (Wd.le_trans a₃ h k)))
    · exact .inl (.inl (.inr (Wd.le_trans b₃ h k)))
    · exact .inl (.inr (Wd.le_trans c₃ h k))
    · cases y with
      | nst _ a₂ b₂ c₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with ((h|h)|h)|h
        · exact .inl (.inl (.inl (Wd.le_trans a₃ h k.1.1)))
        · exact .inl (.inl (.inr (Wd.le_trans b₃ h k.1.2)))
        · exact .inl (.inr (Wd.le_trans c₃ h k.2))
        · cases x with
          | nst _ a₁ b₁ c₁ => unf h k; exact .inr ⟨⟨Wd.le_trans a₃ h.1.1 k.1.1,Wd.le_trans b₃ h.1.2 k.1.2⟩,Wd.le_trans c₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .hi _ a₃ N₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Wd.le_trans a₃ h k)
    · cases y with
      | hi _ a₂ N₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Wd.le_trans a₃ h k.2)
        · cases x with
          | hi _ a₁ N₁ => unf h k; exact .inr ⟨h.1.trans k.1,Wd.le_trans a₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
  | .mk _ a₃ p₃ v₃, x, y, h, k => by
    rw [Wd.le.eq_def] at k ⊢; dsimp only at k ⊢; unf h k
    rcases k with k|k
    · exact .inl (Wd.le_trans a₃ h k)
    · cases y with
      | mk _ a₂ p₂ v₂ =>
        rw [Wd.le.eq_def] at h; dsimp only at h; unf h k
        rcases h with h|h
        · exact .inl (Wd.le_trans a₃ h k.2)
        · cases x with
          | mk _ a₁ p₁ v₁ => unf h k; exact .inr ⟨cutLe_trans h.1 k.1,Wd.le_trans a₃ h.2 k.2⟩
          | _ => cases h
      | _ => cases k
end

instance : IsPreorder Tr fun s t => s.le t = true where
  refl := Tr.le_refl
  trans _ _ c := Tr.le_trans c
instance : IsPreorder Wd fun s t => s.le t = true where
  refl := Wd.le_refl
  trans _ _ c := Wd.le_trans c

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_trans
