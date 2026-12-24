import LogicUnity.CrossRepo.RoadCrossRootSameDrop

/-!
# CROSS-ROOT: one constructor for all pointers to a cut

`Wd.norm` replaces the constructors `ptr`, `nst` and `hi` by the marked cut `mk`. The rows stay the same
(`NormOK.den`), described words stay described (`NormOK.fine`), and `norm_plain`: none of the three is left.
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
/-- Close the pieces `m, ..., 0` of a word from the inside. -/
def hiW (s : Sp) : ℕ → Wd → Wd
  | m+1, .cat a b => .cap s (.cat a (hiW s m b))
  | _, w => .cap s w
/-- The way to the innermost cut. -/
def hiD : ℕ → List Dir
  | 0 => [.c]
  | m+1 => .c::.r::hiD m

theorem zr_snoc (x : ℕ) : ∀ (l : List ℕ) (n : ℕ), zr (l ++ [x]) n = zr l n ++ [nodeRow x (n+l.length)]
  | [], n => rfl
  | y::l, n => by
    rw [List.cons_append,zr,zr_snoc x l,zr,List.length_cons,List.cons_append,
      show n+1+l.length = n+(l.length+1) by omega]

theorem zr_len : ∀ (l : List ℕ) (n : ℕ), (zr l n).length = l.length
  | [], _ => rfl
  | y::l, n => by rw [zr,List.length_cons,zr_len l,List.length_cons]

theorem parts_cat (a b : Wd) : (fun j => (Wd.cat a b).parts (j+1)) = b.parts := by funext j; rw [Wd.parts]

theorem hiW_den (s : Sp) : ∀ (m : ℕ) (w : Wd) (j : ℕ), m+1 ≤ w.wide →
    (hiW s m w).den j = w.den j ++ zr (flA w.parts m j).reverse (j+(w.den j).length) ∧
      (hiW s m w).mkpos (hiD m) j = stA w.parts (m+1) j ∧
        (hiW s m w).dep (hiD m) false = some (m+1) ∧ (hiW s m w).dep (hiD m) true = some m
  | 0, .cat a b, j, _ => by
    refine ⟨?_,?_,?_,?_⟩
    · simp only [hiW,Wd.den,capStep,two,flA,List.reverse_singleton,zr]
    · rw [hiW,hiD,Wd.mkpos,Wd.mkpos,stA,wdsS,Wd.parts]; simp
    · simp [hiW,hiD,Wd.dep]
    · simp [hiW,hiD,Wd.dep]
  | m+1, .cat a b, j, h => by
    obtain ⟨d,p,e,_⟩ := hiW_den s m b (j+(a.den j).length) (Nat.succ_le_succ_iff.mp h)
    refine ⟨?_,?_,?_,?_⟩
    · rw [flA,parts_cat,Wd.parts,List.reverse_cons,zr_snoc]
      simp only [hiW,Wd.den,capStep,two,d,List.length_append,zr_len,List.length_reverse,flA_length,List.append_assoc,Nat.add_assoc]
    · rw [hiW,hiD,Wd.mkpos,Wd.mkpos,p,stA_cons (Wd.cat a b).parts,parts_cat,Wd.parts]
    · simp only [hiW,hiD,Wd.dep,e]; rfl
    · simp only [hiW,hiD,Wd.dep,e]; rfl
  | _, .one _, _, h => absurd h (by simp [Wd.wide])
  | _, .put _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .sm _ _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .cap _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .inn _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .ptr _ _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .ovr _ _ _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .nst _ _ _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .hi _ _ _, _, h => absurd h (by simp [Wd.wide])
  | _, .mk _ _ _ _, _, h => absurd h (by simp [Wd.wide])

/-- The innermost cut is inside `m+1` closed starts. -/
theorem hiW_dS (s : Sp) {m : ℕ} {w : Wd} (h : m+1 ≤ w.wide) : (hiW s m w).dS (hiD m) = some (m,0) := by
  have t := (hiW_den s m w 0 h).2.2.2
  cases w with
  | cat a b =>
    cases m with
    | zero => simp [hiW,hiD,Wd.dS,Wd.dep]
    | succ m =>
      rw [hiW,hiD] at t ⊢
      refine Wd.dS_cap.mpr (.inl ⟨?_,rfl⟩)
      rw [Wd.dep] at t
      simpa using t
  | _ => exact absurd h (by simp [Wd.wide])

theorem high_mk (s : Sp) (w : Wd) (N j : ℕ) (h : N+2 ≤ w.wide) :
    (Wd.mk s (hiW s (N+1) w) (hiD (N+1)) 0).den j = highS w.parts (w.tl (N+1)) N j := by
  obtain ⟨d,p,_,_⟩ := hiW_den s (N+1) w j h
  rw [Wd.mk_den (hiW_dS s h),d,p,high_flat,Wd.spine_den (N+1) w h,List.length_append,zr_len,
    List.length_reverse,flA_length]
  simp only [rowsTo,Nat.add_assoc]

/-- The word without `ptr`, `nst` and `hi`. -/
def Wd.norm : Wd → Wd
  | .cat a b => .cat a.norm b.norm
  | .cap s a => .cap s a.norm
  | .inn s a => .inn s a.norm
  | .ptr s a b => .mk s (.cap s (.cat a.norm b.norm)) [.c] 0
  | .ovr s a X n => .ovr s a.norm X n
  | .nst s a b c => .mk s (hiW s 1 (.cat a.norm (.cat b.norm c.norm))) (hiD 1) 0
  | .hi s w N => if N+2 ≤ w.wide then .mk s (hiW s (N+1) w.norm) (hiD (N+1)) 0 else w.norm
  | .mk s w p v => if (w.dS p).isSome = true then .mk s w.norm p v else w.norm
  | .one s => .one s
  | .put s X => .put s X
  | .sm s X n => .sm s X n

/-- None of the three constructors. -/
def Wd.Plain : Wd → Prop
  | .cat a b => a.Plain ∧ b.Plain
  | .cap _ a => a.Plain
  | .inn _ a => a.Plain
  | .ovr _ a _ _ => a.Plain
  | .mk _ w _ _ => w.Plain
  | .ptr _ _ _ => False
  | .nst _ _ _ _ => False
  | .hi _ _ _ => False
  | _ => True

theorem hiW_plain (s : Sp) : ∀ (m : ℕ) (w : Wd), w.Plain → (hiW s m w).Plain
  | 0, w, h => by cases w <;> exact h
  | m+1, w, h => by
    cases w with
    | cat a b => exact ⟨h.1,hiW_plain s m b h.2⟩
    | _ => exact h
theorem hiW_fine (s : Sp) : ∀ (m : ℕ) (w : Wd), w.FineW → (hiW s m w).FineW
  | 0, w, h => by cases w <;> (change Wd.FineW (.cap s _); rw [Wd.FineW]; exact h)
  | m+1, w, h => by
    cases w with
    | cat a b =>
      rw [Wd.FineW] at h
      rw [hiW,Wd.FineW,Wd.FineW]
      exact ⟨h.1,hiW_fine s m b h.2⟩
    | _ => change Wd.FineW (.cap s _); rw [Wd.FineW]; exact h

theorem norm_plain : ∀ e : Wd, e.norm.Plain
  | .cat a b => by rw [Wd.norm]; exact ⟨norm_plain a,norm_plain b⟩
  | .cap s a => by rw [Wd.norm]; exact norm_plain a
  | .inn s a => by rw [Wd.norm]; exact norm_plain a
  | .ptr s a b => by rw [Wd.norm]; exact ⟨norm_plain a,norm_plain b⟩
  | .ovr s a X n => by rw [Wd.norm]; exact norm_plain a
  | .nst s a b c => by
    rw [Wd.norm]; exact hiW_plain s 1 _ ⟨norm_plain a,norm_plain b,norm_plain c⟩
  | .hi s w N => by
    rw [Wd.norm]; split
    · exact hiW_plain s _ _ (norm_plain w)
    · exact norm_plain w
  | .mk s w p v => by
    rw [Wd.norm]; split
    · exact norm_plain w
    · exact norm_plain w
  | .one s => trivial
  | .put s X => trivial
  | .sm s X n => trivial

theorem norm_wide : ∀ e : Wd, (e.FineW → e.norm.wide = e.wide)
  | .cat a b, h => by rw [Wd.FineW] at h; rw [Wd.norm,Wd.wide,Wd.wide,norm_wide b h.2]
  | .cap _ _, _ => by rw [Wd.norm]; rfl
  | .inn _ _, _ => by rw [Wd.norm]; rfl
  | .ptr _ _ _, _ => by rw [Wd.norm]; rfl
  | .ovr _ _ _ _, _ => by rw [Wd.norm]; rfl
  | .nst _ _ _ _, _ => by rw [Wd.norm]; rfl
  | .hi s w N, h => by rw [Wd.FineW] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .mk s w p v, h => by rw [Wd.FineW] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .one _, _ => rfl
  | .put _ _, _ => rfl
  | .sm _ _ _, _ => rfl

/-- What stays the same. -/
structure NormOK (e : Wd) : Prop where
  den : ∀ j, e.norm.den j = e.den j
  parts : e.norm.parts = e.parts
  dep : ∀ p o d, e.dep p o = some d → e.norm.dep p o = some d ∧ ∀ j, e.norm.mkpos p j = e.mkpos p j
  dS : ∀ p t, e.dS p = some t → e.norm.dS p = some t ∧ ∀ j, e.norm.mkpos p j = e.mkpos p j
  fine : e.norm.FineW

theorem norm_ok : ∀ e : Wd, e.FineW → NormOK e
  | .cat a b, h => by
    rw [Wd.FineW] at h
    have A := norm_ok a h.1
    have B := norm_ok b h.2
    refine ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,two,two,A.den,B.den],?_,?_,?_,by
      rw [Wd.norm,Wd.FineW]; exact ⟨A.fine,B.fine⟩⟩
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
    rw [Wd.FineW] at h
    have A := norm_ok a h
    refine ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,capStep,capStep,A.den],by rw [Wd.norm]; rfl,?_,?_,by
      rw [Wd.norm,Wd.FineW]; exact A.fine⟩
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
    rw [Wd.FineW] at h
    have A := norm_ok a h
    exact ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,innStep,innStep,capStep,capStep,A.den],by rw [Wd.norm]; rfl,
      fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,by
        rw [Wd.norm,Wd.FineW]; exact A.fine⟩
  | .ptr s a b, h => by
    rw [Wd.FineW] at h
    have A := norm_ok a h.1
    have B := norm_ok b h.2
    refine ⟨fun j => ?_,by rw [Wd.norm]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,rep_ptr,Wd.den,Wd.den,capStep,Wd.den,two,A.den,B.den]
      simp only [ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
    · rw [Wd.norm,Wd.FineW,Wd.FineW,Wd.FineW]
      exact ⟨by simp [Wd.dS,Wd.dep],A.fine,B.fine⟩
  | .ovr s a X n, h => by
    rw [Wd.FineW] at h
    have A := norm_ok a h.2
    exact ⟨fun j => by rw [Wd.norm,Wd.den,Wd.den,funext A.den],by rw [Wd.norm]; rfl,
      fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,by
        rw [Wd.norm,Wd.FineW]; exact ⟨h.1,A.fine⟩⟩
  | .nst s a b c, h => by
    rw [Wd.FineW] at h
    have A := norm_ok a h.1.1
    have B := norm_ok b h.1.2
    have C := norm_ok c h.2
    refine ⟨fun j => ?_,by rw [Wd.norm]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,Wd.mk_den (hiW_dS s (by simp [Wd.wide])),Wd.den]
      simp only [hiW,hiD,Wd.den,Wd.mkpos,capStep,Calc.two,A.den,B.den,C.den,nestS,rowsTo,List.length_append,
        List.length_cons,List.length_nil,List.append_assoc,Nat.add_assoc,List.nil_append,List.cons_append,Nat.zero_add,
        Nat.reduceAdd]
    · rw [Wd.norm,Wd.FineW]
      exact ⟨by rw [hiW_dS s (by simp [Wd.wide])]; rfl,hiW_fine s 1 _ (by
        rw [Wd.FineW,Wd.FineW]; exact ⟨A.fine,B.fine,C.fine⟩)⟩
  | .hi s w N, h => by
    rw [Wd.FineW] at h
    have W := norm_ok w h.2
    have l : N+2 ≤ w.norm.wide := by rw [norm_wide w h.2]; exact h.1
    refine ⟨fun j => ?_,by rw [Wd.norm,if_pos h.1]; rfl,fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q,?_⟩
    · rw [Wd.norm,if_pos h.1,high_mk s _ N j l,Wd.den,if_pos h.1,high_flat,high_flat,
        Wd.spine_den (N+1) _ l,Wd.spine_den (N+1) _ h.1,W.parts,W.den]
    · rw [Wd.norm,if_pos h.1,Wd.FineW]
      exact ⟨by rw [hiW_dS s l]; rfl,hiW_fine s _ _ W.fine⟩
  | .mk s w p v, h => by
    rw [Wd.FineW] at h
    have W := norm_ok w h.2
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
    · rw [Wd.norm,if_pos h.1,Wd.FineW]
      exact ⟨by rw [x]; rfl,W.fine⟩
  | .one s, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩
  | .put s X, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩
  | .sm s X n, h => ⟨fun _ => rfl,rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q,h⟩

/-- **One constructor is enough**: every described word has the rows of a described word without `ptr`,
`nst`, `hi`. -/
theorem one_pointer (e : Wd) (h : e.FineW) :
    ∃ e' : Wd, e'.Plain ∧ e'.FineW ∧ ∀ j, e'.den j = e.den j :=
  ⟨e.norm,norm_plain e,(norm_ok e h).fine,(norm_ok e h).den⟩

/-- The amount does not change, where both words have one. -/
theorem norm_inc {D : Desc} (ok : D.Ok) {e : Wd} (h : e.FineW) {k : SKey} {L : ℕ → Pat} {c d : Cnf} {j : ℕ}
    (gk : KGoodS k) (jl : Jumps L (fnS k)) (a : AtT D.rank j) (he : e.inc D k = some c)
    (hn : e.norm.inc D k = some d) : d = c :=
  Wd.inc_unique ok gk jl a he hn ((norm_ok e h).den j)

/-- After the older pointers more rows to the same cut may follow: the depth, and one row so far. -/
theorem norm_again (s : Sp) (a b c w : Wd) (N : ℕ) (h : w.FineW) (l : N+2 ≤ w.wide) :
    (Wd.ptr s a b).norm.dS [.s] = some (0,1) ∧ (Wd.nst s a b c).norm.dS [.s] = some (1,1) ∧
      (Wd.hi s w N).norm.dS [.s] = some (N+1,1) := by
  refine ⟨by simp [Wd.norm,Wd.dS,Wd.dep],?_,?_⟩
  · rw [Wd.norm,Wd.dS,hiW_dS s (by simp [Wd.wide])]; rfl
  · rw [Wd.norm,if_pos l,Wd.dS,hiW_dS s (by rw [norm_wide w h]; exact l)]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
