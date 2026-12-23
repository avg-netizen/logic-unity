import LogicUnity.CrossRepo.RoadCrossRootSamePlain

/-!
# CROSS-ROOT: the rewriting without `ptr`, `nst`, `hi` for words that only have an amount

`norm_ok` asks that every step of the word is fine. That is more than an amount gives. Here the predicate on the
steps is a parameter (`Wd.San A`), and the rewriting is shown to keep it together with the rows.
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

/-- The conditions on the shape of a word, and a condition `A` on each single step with its letter. -/
def Wd.San (A : Wd → Prop) : Wd → Prop
  | .one s => A (.one s)
  | .put s X => A (.put s X)
  | .sm s X n => A (.sm s X n)
  | .cat a b => a.San A ∧ b.San A
  | .cap _ a => a.San A
  | .inn _ a => a.San A
  | .ptr _ a b => a.San A ∧ b.San A
  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.San A
  | .nst _ a b c => (a.San A ∧ b.San A) ∧ c.San A
  | .hi _ w N => N+2 ≤ w.wide ∧ w.San A
  | .mk _ w p _ => (w.dS p).isSome = true ∧ w.San A

variable {A : Wd → Prop}

theorem hiW_san (s : Sp) : ∀ (m : ℕ) (w : Wd), w.San A → (hiW s m w).San A
  | 0, w, h => by cases w <;> (change Wd.San A (.cap s _); rw [Wd.San]; exact h)
  | m+1, w, h => by
    cases w with
    | cat a b =>
      rw [Wd.San] at h
      rw [hiW,Wd.San,Wd.San]
      exact ⟨h.1,hiW_san s m b h.2⟩
    | _ => change Wd.San A (.cap s _); rw [Wd.San]; exact h

theorem san_wide : ∀ e : Wd, (e.San A → e.norm.wide = e.wide)
  | .cat a b, h => by rw [Wd.San] at h; rw [Wd.norm,Wd.wide,Wd.wide,san_wide b h.2]
  | .cap _ _, _ => by rw [Wd.norm]; rfl
  | .inn _ _, _ => by rw [Wd.norm]; rfl
  | .ptr _ _ _, _ => by rw [Wd.norm]; rfl
  | .ovr _ _ _ _, _ => by rw [Wd.norm]; rfl
  | .nst _ _ _ _, _ => by rw [Wd.norm]; rfl
  | .hi s w N, h => by rw [Wd.San] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .mk s w p v, h => by rw [Wd.San] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .one _, _ => rfl
  | .put _ _, _ => rfl
  | .sm _ _ _, _ => rfl

/-- What stays the same. -/
structure SanOK (A : Wd → Prop) (e : Wd) : Prop where
  den : ∀ j, e.norm.den j = e.den j
  parts : e.norm.parts = e.parts
  dep : ∀ p o d, e.dep p o = some d → e.norm.dep p o = some d ∧ ∀ j, e.norm.mkpos p j = e.mkpos p j
  dS : ∀ p t, e.dS p = some t → e.norm.dS p = some t ∧ ∀ j, e.norm.mkpos p j = e.mkpos p j
  fine : e.norm.San A

theorem san_ok : ∀ e : Wd, e.San A → SanOK A e
  | .cat a b, h => by
    rw [Wd.San] at h
    have A := san_ok a h.1
    have B := san_ok b h.2
    refine ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,two,two,A.den,B.den],?_,?_,?_,by
      rw [Wd.norm,Wd.San]; exact ⟨A.fine,B.fine⟩⟩
    · rw [Wd.norm]
      funext m
      cases m with
      | zero => rw [Wd.parts,Wd.parts]; exact funext A.den
      | succ m => rw [Wd.parts,Wd.parts,B.parts]
    · intro p o d q
      rw [Wd.norm]
      rcases p with _|⟨_|_|_|_,p⟩
      · exact ⟨by rw [Wd.dep] at q ⊢; exact q,fun j => by rw [Wd.mkpos,Wd.mkpos,A.den]⟩
      · rw [Wd.dep] at q ⊢
        obtain ⟨x,y⟩ := A.dep p o d q
        exact ⟨x,fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩
      · rw [Wd.dep] at q ⊢
        obtain ⟨x,y⟩ := B.dep p false d q
        exact ⟨x,fun j => by rw [Wd.mkpos,Wd.mkpos,y,A.den]⟩
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
    · intro p t q
      rw [Wd.norm]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dS] at q
      · rw [Wd.dS] at q ⊢
        obtain ⟨x,y⟩ := A.dS p t q
        exact ⟨x,fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
  | .cap s a, h => by
    rw [Wd.San] at h
    have A := san_ok a h
    refine ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,capStep,capStep,A.den],by rw [Wd.norm]; rfl,?_,?_,by
      rw [Wd.norm,Wd.San]; exact A.fine⟩
    · intro p o d q
      rw [Wd.norm]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
      · rw [Wd.dep] at q ⊢
        obtain ⟨d',hd,e⟩ := Option.map_eq_some_iff.mp q
        obtain ⟨x,y⟩ := A.dep p true d' hd
        exact ⟨by rw [x]; exact congrArg some e,fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩
      · simp [Wd.dep] at q
    · intro p t q
      rw [Wd.norm]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · rcases Wd.dS_cap.mp q with ⟨q,z⟩|q
        · obtain ⟨x,y⟩ := A.dep p true _ q
          exact ⟨Wd.dS_cap.mpr (.inl ⟨x,z⟩),fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩
        · obtain ⟨x,y⟩ := A.dS p t q
          exact ⟨Wd.dS_cap.mpr (.inr x),fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩
      · simp [Wd.dS] at q
  | .inn s a, h => by
    rw [Wd.San] at h
    have A := san_ok a h
    exact ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,innStep,innStep,capStep,capStep,A.den],by rw [Wd.norm]; rfl,
      fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,by
        rw [Wd.norm,Wd.San]; exact A.fine⟩
  | .ptr s a b, h => by
    rw [Wd.San] at h
    have A := san_ok a h.1
    have B := san_ok b h.2
    refine ⟨fun j => ?_,by rw [Wd.norm]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,rep_ptr,Wd.den,Wd.den,capStep,Wd.den,two,A.den,B.den]
      simp only [ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
    · rw [Wd.norm,Wd.San,Wd.San,Wd.San]
      exact ⟨by simp [Wd.dS,Wd.dep],A.fine,B.fine⟩
  | .ovr s a X n, h => by
    rw [Wd.San] at h
    have A := san_ok a h.2
    exact ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,funext A.den],by rw [Wd.norm]; rfl,
      fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,by
        rw [Wd.norm,Wd.San]; exact ⟨h.1,A.fine⟩⟩
  | .nst s a b c, h => by
    rw [Wd.San] at h
    have A := san_ok a h.1.1
    have B := san_ok b h.1.2
    have C := san_ok c h.2
    refine ⟨fun j => ?_,by rw [Wd.norm]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,Wd.mk_den (hiW_dS s (by simp [Wd.wide])),Wd.den]
      simp only [hiW,hiD,Wd.den,Wd.mkpos,capStep,Calc.two,A.den,B.den,C.den,nestS,rowsTo,List.length_append,
        List.length_cons,List.length_nil,List.append_assoc,Nat.add_assoc,List.nil_append,List.cons_append,Nat.zero_add,
        Nat.reduceAdd]
    · rw [Wd.norm,Wd.San]
      exact ⟨by rw [hiW_dS s (by simp [Wd.wide])]; rfl,hiW_san s 1 _ (by
        rw [Wd.San,Wd.San]; exact ⟨A.fine,B.fine,C.fine⟩)⟩
  | .hi s w N, h => by
    rw [Wd.San] at h
    have W := san_ok w h.2
    have l : N+2 ≤ w.norm.wide := by rw [san_wide w h.2]; exact h.1
    refine ⟨fun j => ?_,by rw [Wd.norm,if_pos h.1]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,if_pos h.1,high_mk s _ N j l,Wd.den,if_pos h.1,high_flat,high_flat,
        Wd.spine_den (N+1) _ l,Wd.spine_den (N+1) _ h.1,W.parts,W.den]
    · rw [Wd.norm,if_pos h.1,Wd.San]
      exact ⟨by rw [hiW_dS s l]; rfl,hiW_san s _ _ W.fine⟩
  | .mk s w p v, h => by
    rw [Wd.San] at h
    have W := san_ok w h.2
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨x,y⟩ := W.dS p m hm
    refine ⟨fun j => ?_,by rw [Wd.norm,if_pos h.1]; rfl,fun p o d q => by simp [Wd.dep] at q,?_,?_⟩
    · rw [Wd.norm,if_pos h.1,Wd.mk_den x,Wd.mk_den hm,W.den,y]
    · intro q t e
      rw [Wd.norm,if_pos h.1]
      rcases q with _|⟨_|_|_|_,_|⟨r',q⟩⟩ <;> first
        | (simp [Wd.dS] at e; done)
        | (rw [Wd.dS,hm] at e
           exact ⟨by rw [Wd.dS,x]; exact e,fun j => by rw [Wd.mkpos,Wd.mkpos,y]⟩)
    · rw [Wd.norm,if_pos h.1,Wd.San]
      exact ⟨by rw [x]; rfl,W.fine⟩
  | .one s, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩
  | .put s X, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩
  | .sm s X n, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
