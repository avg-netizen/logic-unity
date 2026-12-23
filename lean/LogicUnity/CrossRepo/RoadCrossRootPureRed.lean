import LogicUnity.CrossRepo.RoadCrossRootPureEx

/-!
# CROSS-ROOT: `ptr`, `nst`, `inn`, and one of `one`, `sm`, are not needed

`Wd.red`: `ptr` is a marked cut, `nst` is `hi` with number zero, `inn` is `ovr` with a letter of two rows, and `sm` is `ovr`
over `one`, or `one` is `sm` with the empty letter. `red_ok`: the rows and the amount over every base stay the same.
`red_tree`: every described tree has such a tree with the same rows and the same description, at every depth.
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
variable {D N : Desc} {c d : Cnf} {k k' : SKey} {e : Wd} {s : Sp} {A : Wd → Prop}

/-- The names of the constructors of words. -/
inductive Con
  | one | put | sm | cat | cap | inn | ptr | ovr | nst | hi | mk
  deriving DecidableEq

/-- All constructors of the word itself are in `S`; nothing is said about parts and letters. -/
def Wd.Uses (S : Con → Prop) : Wd → Prop
  | .one _ => S .one
  | .put _ _ => S .put
  | .sm _ _ _ => S .sm
  | .cat a b => S .cat ∧ a.Uses S ∧ b.Uses S
  | .cap _ a => S .cap ∧ a.Uses S
  | .inn _ a => S .inn ∧ a.Uses S
  | .ptr _ a b => S .ptr ∧ a.Uses S ∧ b.Uses S
  | .ovr _ a _ _ => S .ovr ∧ a.Uses S
  | .nst _ a b c => S .nst ∧ a.Uses S ∧ b.Uses S ∧ c.Uses S
  | .hi _ w _ => S .hi ∧ w.Uses S
  | .mk _ w _ _ => S .mk ∧ w.Uses S

mutual
/-- All words of the tree, at every depth, are built with the constructors in `S`. -/
def Tr.Built (S : Con → Prop) : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => U.Built S
  | .row _ U s w => U.Built S ∧ s.Built S ∧ w.Built S
  | .big _ U X s w => U.Built S ∧ X.Built S ∧ s.Built S ∧ w.Built S
def Sp.Built (S : Con → Prop) : Sp → Prop
  | .eps => True
  | .ins _ p q => p.Built S ∧ q.Built S
def Wd.Built (S : Con → Prop) : Wd → Prop
  | .one s => S .one ∧ s.Built S
  | .put s X => S .put ∧ s.Built S ∧ X.Built S
  | .sm s _ _ => S .sm ∧ s.Built S
  | .cat a b => S .cat ∧ a.Built S ∧ b.Built S
  | .cap s a => S .cap ∧ s.Built S ∧ a.Built S
  | .inn s a => S .inn ∧ s.Built S ∧ a.Built S
  | .ptr s a b => S .ptr ∧ s.Built S ∧ a.Built S ∧ b.Built S
  | .ovr s a _ _ => S .ovr ∧ s.Built S ∧ a.Built S
  | .nst s a b c => S .nst ∧ s.Built S ∧ a.Built S ∧ b.Built S ∧ c.Built S
  | .hi s w _ => S .hi ∧ s.Built S ∧ w.Built S
  | .mk s w _ _ => S .mk ∧ s.Built S ∧ w.Built S
end

theorem Wd.uses_of_in {S : Con → Prop} : ∀ e : Wd, e.Built S → e.Uses S
  | .one _, h => by rw [Wd.Built] at h; exact h.1
  | .put _ _, h => by rw [Wd.Built] at h; exact h.1
  | .sm _ _ _, h => by rw [Wd.Built] at h; exact h.1
  | .cat a b, h => by rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.1,b.uses_of_in h.2.2⟩
  | .cap _ a, h => by rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.2⟩
  | .inn _ a, h => by rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.2⟩
  | .ptr _ a b, h => by rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.2.1,b.uses_of_in h.2.2.2⟩
  | .ovr _ a _ _, h => by rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.2⟩
  | .nst _ a b c, h => by
    rw [Wd.Built] at h; exact ⟨h.1,a.uses_of_in h.2.2.1,b.uses_of_in h.2.2.2.1,c.uses_of_in h.2.2.2.2⟩
  | .hi _ w _, h => by rw [Wd.Built] at h; exact ⟨h.1,w.uses_of_in h.2.2⟩
  | .mk _ w _ _, h => by rw [Wd.Built] at h; exact ⟨h.1,w.uses_of_in h.2.2⟩

theorem Wd.in_of {S : Con → Prop} : ∀ e : Wd, e.Uses S → e.Over (Sp.Built S) (Tr.Built S) → e.Built S
  | .one _, h, o => by rw [Wd.Built]; exact ⟨h,o⟩
  | .put _ _, h, o => by rw [Wd.Built]; exact ⟨h,o⟩
  | .sm _ _ _, h, o => by rw [Wd.Built]; exact ⟨h,o⟩
  | .cat a b, h, o => by rw [Wd.Built]; exact ⟨h.1,a.in_of h.2.1 o.1,b.in_of h.2.2 o.2⟩
  | .cap _ a, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,a.in_of h.2 o.2⟩
  | .inn _ a, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,a.in_of h.2 o.2⟩
  | .ptr _ a b, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,a.in_of h.2.1 o.2.1,b.in_of h.2.2 o.2.2⟩
  | .ovr _ a _ _, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,a.in_of h.2 o.2⟩
  | .nst _ a b c, h, o => by
    rw [Wd.Built]; exact ⟨h.1,o.1,a.in_of h.2.1 o.2.1,b.in_of h.2.2.1 o.2.2.1,c.in_of h.2.2.2 o.2.2.2⟩
  | .hi _ w _, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,w.in_of h.2 o.2⟩
  | .mk _ w _ _, h, o => by rw [Wd.Built]; exact ⟨h.1,o.1,w.in_of h.2 o.2⟩

/-! ## The rewriting -/

/-- The letter that stands for `inn`: a closing and a row to it. -/
def innX : Pat := [nodeRow 3 4,nodeRow 4 5]
theorem innX_small : smallG 0 innX = some omegaNote := by decide +kernel

/-- `b` chooses between `one` and `sm`. -/
def Wd.red (b : Bool) : Wd → Wd
  | .one s => if b = true then .one s else .sm s [] 0
  | .put s X => .put s X
  | .sm s X n => if b = true then (if X = [] then .one s else .ovr s (.one s) X n) else .sm s X n
  | .cat x y => .cat (x.red b) (y.red b)
  | .cap s a => .cap s (a.red b)
  | .inn s a => .ovr s (a.red b) innX 0
  | .ptr s x y => .mk s (.cap s (.cat (x.red b) (y.red b))) [.c] 0
  | .ovr s a X n => .ovr s (a.red b) X n
  | .nst s x y z => .hi s (.cat (x.red b) (.cat (y.red b) (z.red b))) 0
  | .hi s w N => .hi s (w.red b) N
  | .mk s w p v => .mk s (w.red b) p v

/-- The six constructors that stay, and `one` or `sm`. -/
def Core : Con → Prop
  | .put => True | .cat => True | .cap => True | .ovr => True | .hi => True | .mk => True
  | _ => False
def CoreOr (b : Bool) (x : Con) : Prop := Core x ∨ x = if b = true then .one else .sm

theorem red_uses (b : Bool) : ∀ e : Wd, (e.red b).Uses (CoreOr b)
  | .one s => by cases b <;> exact .inr rfl
  | .put s X => .inl trivial
  | .sm s X n => by
    cases b with
    | false => exact .inr rfl
    | true =>
      rw [Wd.red,if_pos rfl]
      split
      · exact .inr rfl
      · exact ⟨.inl trivial,.inr rfl⟩
  | .cat x y => ⟨.inl trivial,red_uses b x,red_uses b y⟩
  | .cap s a => ⟨.inl trivial,red_uses b a⟩
  | .inn s a => ⟨.inl trivial,red_uses b a⟩
  | .ptr s x y => ⟨.inl trivial,.inl trivial,.inl trivial,red_uses b x,red_uses b y⟩
  | .ovr s a X n => ⟨.inl trivial,red_uses b a⟩
  | .nst s x y z => ⟨.inl trivial,.inl trivial,red_uses b x,.inl trivial,red_uses b y,red_uses b z⟩
  | .hi s w N => ⟨.inl trivial,red_uses b w⟩
  | .mk s w p v => ⟨.inl trivial,red_uses b w⟩

theorem red_over (b : Bool) {P : Sp → Prop} {Q : Tr → Prop} : ∀ e : Wd, e.Over P Q → (e.red b).Over P Q
  | .one s, h => by cases b <;> exact h
  | .put s X, h => h
  | .sm s X n, h => by
    cases b with
    | false => exact h
    | true =>
      rw [Wd.red,if_pos rfl]
      split
      · exact h
      · exact ⟨h,h⟩
  | .cat x y, h => ⟨red_over b x h.1,red_over b y h.2⟩
  | .cap s a, h => ⟨h.1,red_over b a h.2⟩
  | .inn s a, h => ⟨h.1,red_over b a h.2⟩
  | .ptr s x y, h => ⟨h.1,h.1,red_over b x h.2.1,red_over b y h.2.2⟩
  | .ovr s a X n, h => ⟨h.1,red_over b a h.2⟩
  | .nst s x y z, h => ⟨h.1,red_over b x h.2.1,red_over b y h.2.2.1,red_over b z h.2.2.2⟩
  | .hi s w N, h => ⟨h.1,red_over b w h.2⟩
  | .mk s w p v, h => ⟨h.1,red_over b w h.2⟩

theorem red_wide (b : Bool) : ∀ e : Wd, (e.red b).wide = e.wide
  | .cat x y => by rw [Wd.red,Wd.wide,Wd.wide,red_wide b y]
  | .one s => by cases b <;> rfl
  | .put s X => rfl
  | .sm s X n => by
    cases b with
    | false => rfl
    | true => rw [Wd.red,if_pos rfl]; split <;> rfl
  | .cap _ _ => rfl
  | .inn _ _ => rfl
  | .ptr _ _ _ => rfl
  | .ovr _ _ _ _ => rfl
  | .nst _ _ _ _ => rfl
  | .hi _ _ _ => rfl
  | .mk _ _ _ _ => rfl

theorem red_shut (b : Bool) (e : Wd) (h : e.shut = true) : (e.red b).shut = true := by
  cases e with
  | one s => cases h
  | put s X => cases h
  | sm s X n => cases h
  | cat x y => cases h
  | _ => rfl

theorem red_has (b : Bool) (X : Pat) : ∀ e : Wd, (e.red b).has X = e.has X
  | .cat x y => by simp only [Wd.red,Wd.has,red_has b X x,red_has b X y]
  | .one s => by cases b <;> rfl
  | .put s X => rfl
  | .sm s X n => by
    cases b with
    | false => rfl
    | true => rw [Wd.red,if_pos rfl]; split <;> simp only [Wd.has]
  | .cap _ a => by simp only [Wd.red,Wd.has,red_has b X a]
  | .inn _ a => by simp only [Wd.red,Wd.has,red_has b X a]
  | .ptr _ x y => by simp only [Wd.red,Wd.has,red_has b X x,red_has b X y]
  | .ovr _ a _ _ => by simp only [Wd.red,Wd.has,red_has b X a]
  | .nst _ x y z => by simp only [Wd.red,Wd.has,red_has b X x,red_has b X y,red_has b X z,Bool.or_assoc]
  | .hi _ w _ => by simp only [Wd.red,Wd.has,red_has b X w]
  | .mk _ w _ _ => by simp only [Wd.red,Wd.has,red_has b X w]

theorem red_fin (b : Bool) (k : SKey) : ∀ e : Wd, (e.red b).fin k = e.fin k
  | .cat x y => by rw [Wd.red,Wd.fin,Wd.fin,red_fin b k y]
  | .one s => by cases b <;> simp only [Wd.red,Wd.fin,if_true,if_false,Bool.false_eq_true]
  | .put s X => rfl
  | .sm s X n => by
    cases b with
    | false => rfl
    | true => rw [Wd.red,if_pos rfl]; split <;> simp only [Wd.fin]
  | .cap _ _ => by simp only [Wd.red,Wd.fin]
  | .inn _ _ => by simp only [Wd.red,Wd.fin]
  | .ptr _ _ _ => by simp only [Wd.red,Wd.fin]
  | .ovr _ _ _ _ => by simp only [Wd.red,Wd.fin]
  | .nst _ _ _ _ => by simp only [Wd.red,Wd.fin]
  | .hi _ _ _ => by simp only [Wd.red,Wd.fin]
  | .mk _ _ _ _ => by simp only [Wd.red,Wd.fin]

/-! ## The rows -/

theorem placed_nil (T : ℕ → Pat) (j : ℕ) : Product.placed T [] j = T j := by
  simp [Product.placed,Product.relabel]

theorem inn_placed (S : ℕ → Pat) {j : ℕ} (h : 4 < j) (l : 0 < (S j).length) : Product.placed S innX j = innStep S j := by
  have a : jump (j-3) (j-4+(S j).length) 3 = j := by unfold jump; rw [if_pos rfl]; omega
  have b : ∀ x, 3 < x → jump (j-3) (j-4+(S j).length) x = x+(j-4+(S j).length) := fun x hx => by
    unfold jump sh
    rw [if_neg (by omega)]
    split_ifs <;> omega
  have c : ∀ x, x < 3 → jump (j-3) (j-4+(S j).length) x = x := fun x hx => by
    unfold jump sh
    rw [if_neg (by omega)]
    split_ifs <;> omega
  rw [Product.placed,innStep,capStep,innX,List.append_assoc]
  congr 1
  simp only [Product.relabel,List.map_cons,List.map_nil,mapRow,nodeRow]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [List.map_cons,List.map_nil,a,b 4 (by omega),b 5 (by omega),b 6 (by omega),c 0 (by omega),c 1 (by omega),
    c 2 (by omega),List.singleton_append]
  rw [show 4+(j-4+(S j).length) = j+(S j).length by omega,show 5+(j-4+(S j).length) = j+(S j).length+1 by omega,
    show 6+(j-4+(S j).length) = j+(S j).length+1+1 by omega]

theorem wdsS_congr {u w : ℕ → ℕ → Pat} (h : ∀ m j, 4 < j → u m j = w m j) : ∀ m j, 4 < j → wdsS u m j = wdsS w m j
  | 0, j, g => h 0 j g
  | m+1, j, g => by rw [wdsS,wdsS,Calc.two,Calc.two,wdsS_congr h m j g,h _ _ (by omega)]
theorem stA_congr {u w : ℕ → ℕ → Pat} (h : ∀ m j, 4 < j → u m j = w m j) : ∀ m j, 4 < j → stA u m j = stA w m j
  | 0, _, _ => rfl
  | m+1, j, g => by rw [stA,stA,wdsS_congr h m j g]
theorem flA_congr : ∀ (m : ℕ) {u w : ℕ → ℕ → Pat} (_ : ∀ m j, 4 < j → u m j = w m j) (j : ℕ), 4 < j →
    flA u m j = flA w m j
  | 0, _, _, _, _, _ => rfl
  | m+1, u, w, h, j, g => by
    rw [flA,flA,h 0 j g,flA_congr m (fun m j g => h (m+1) j g) _ (by omega)]

/-- What stays the same. -/
structure RedOK (b : Bool) (e : Wd) : Prop where
  den : ∀ j, 4 < j → (e.red b).den j = e.den j
  parts : ∀ m j, 4 < j → (e.red b).parts m j = e.parts m j
  dep : ∀ p o d, e.dep p o = some d → (e.red b).dep p o = some d ∧ ∀ j, 4 < j → (e.red b).mkpos p j = e.mkpos p j
  dS : ∀ p t, e.dS p = some t → (e.red b).dS p = some t ∧ ∀ j, 4 < j → (e.red b).mkpos p j = e.mkpos p j

theorem red_ok (b : Bool) : ∀ e : Wd, e.San A → RedOK b e
  | .one s, _ => ⟨fun j g => by
      cases b
      · rw [Wd.red,if_neg (by decide),Wd.den,Wd.den,placed_nil]
      · rfl,fun m j g => by cases b <;> simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,
        fun p t q => by simp [Wd.dS] at q⟩
  | .put s X, _ => ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q⟩
  | .sm s X n, _ => ⟨fun j g => by
      cases b
      · rfl
      · rw [Wd.red,if_pos rfl]
        split
        next h => rw [h,Wd.den,Wd.den,placed_nil]
        next h => rw [Wd.den,Wd.den,Wd.den],fun m j g => by
          cases b
          · rfl
          · rw [Wd.red,if_pos rfl]; split <;> simp [Wd.parts],fun p o d q => by simp [Wd.dep] at q,
        fun p t q => by simp [Wd.dS] at q⟩
  | .cat x y, h => by
    rw [Wd.San] at h
    have A := red_ok b x h.1
    have B := red_ok b y h.2
    refine ⟨fun j g => by rw [Wd.red,Wd.den,Wd.den,two,two,A.den j g,B.den _ (by omega)],?_,?_,?_⟩
    · intro m j g
      rw [Wd.red]
      cases m with
      | zero => rw [Wd.parts,Wd.parts]; exact A.den j g
      | succ m => rw [Wd.parts,Wd.parts,B.parts m j g]
    · intro p o d q
      rw [Wd.red]
      rcases p with _|⟨_|_|_|_,p⟩
      · exact ⟨by rw [Wd.dep] at q ⊢; exact q,fun j g => by rw [Wd.mkpos,Wd.mkpos,A.den j g]⟩
      · rw [Wd.dep] at q ⊢
        obtain ⟨x,y⟩ := A.dep p o d q
        exact ⟨x,fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩
      · rw [Wd.dep] at q ⊢
        obtain ⟨x,y⟩ := B.dep p false d q
        exact ⟨x,fun j g => by rw [Wd.mkpos,Wd.mkpos,A.den j g,y _ (by omega)]⟩
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
    · intro p t q
      rw [Wd.red]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dS] at q
      · rw [Wd.dS] at q ⊢
        obtain ⟨x,y⟩ := A.dS p t q
        exact ⟨x,fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
  | .cap s a, h => by
    rw [Wd.San] at h
    have A := red_ok b a h
    refine ⟨fun j g => by rw [Wd.red,Wd.den,Wd.den,capStep,capStep,A.den j g],fun _ _ _ => by simp [Wd.red,Wd.parts],?_,?_⟩
    · intro p o d q
      rw [Wd.red]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
      · simp [Wd.dep] at q
      · rw [Wd.dep] at q ⊢
        obtain ⟨d',hd,e⟩ := Option.map_eq_some_iff.mp q
        obtain ⟨x,y⟩ := A.dep p true d' hd
        exact ⟨by rw [x]; exact congrArg some e,fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩
      · simp [Wd.dep] at q
    · intro p t q
      rw [Wd.red]
      rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · simp [Wd.dS] at q
      · rcases Wd.dS_cap.mp q with ⟨q,z⟩|q
        · obtain ⟨x,y⟩ := A.dep p true _ q
          exact ⟨Wd.dS_cap.mpr (.inl ⟨x,z⟩),fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩
        · obtain ⟨x,y⟩ := A.dS p t q
          exact ⟨Wd.dS_cap.mpr (.inr x),fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩
      · simp [Wd.dS] at q
  | .inn s a, h => by
    rw [Wd.San] at h
    have A := red_ok b a h
    exact ⟨fun j g => by
        rw [Wd.red,Wd.den,Wd.den,inn_placed _ g (Wd.pos _ _)]
        simp only [innStep,capStep,A.den j g],fun _ _ _ => by simp [Wd.red,Wd.parts],
      fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q⟩
  | .ptr s x y, h => by
    rw [Wd.San] at h
    have A := red_ok b x h.1
    have B := red_ok b y h.2
    refine ⟨fun j g => ?_,fun _ _ _ => by simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q⟩
    rw [Wd.red,rep_ptr,Wd.den,Wd.den,capStep,Wd.den,two,A.den j g,B.den _ (by omega)]
    simp only [ptrStep,capStep,Calc.two,List.length_append,List.length_singleton,Nat.add_assoc]
  | .ovr s a X n, h => by
    rw [Wd.San] at h
    have A := red_ok b a h.2
    exact ⟨fun j g => by rw [Wd.red,Wd.den,Wd.den,Product.placed,Product.placed,A.den j g],
      fun _ _ _ => by simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,fun p t q => by simp [Wd.dS] at q⟩
  | .nst s x y z, h => by
    rw [Wd.San] at h
    have A := red_ok b x h.1.1
    have B := red_ok b y h.1.2
    have C := red_ok b z h.2
    refine ⟨fun j g => ?_,fun _ _ _ => by simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q⟩
    rw [Wd.red,Wd.hi_den (by simp [Wd.wide]),Wd.den]
    simp only [Wd.den,Wd.parts,Calc.two,flA,stA,wdsS,zr,List.reverse_cons,List.reverse_nil,List.nil_append,
      A.den j g,nestS,List.length_append,List.append_assoc,Nat.add_assoc,List.cons_append,Nat.zero_add,
      B.den _ (show 4 < j+((x.den j).length) by omega),C.den _ (show 4 < j+((x.den j).length+(y.den (j+(x.den j).length)).length) by omega)]
  | .hi s w N, h => by
    rw [Wd.San] at h
    have W := red_ok b w h.2
    refine ⟨fun j g => ?_,fun _ _ _ => by simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,
      fun p t q => by simp [Wd.dS] at q⟩
    rw [Wd.red,Wd.hi_den (by rw [red_wide]; exact h.1),Wd.hi_den h.1,W.den j g,flA_congr _ W.parts j g,
      stA_congr W.parts _ j g]
  | .mk s w p v, h => by
    rw [Wd.San] at h
    have W := red_ok b w h.2
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨x,y⟩ := W.dS p m hm
    refine ⟨fun j g => ?_,fun _ _ _ => by simp [Wd.red,Wd.parts],fun p o d q => by simp [Wd.dep] at q,?_⟩
    · rw [Wd.red,Wd.mk_den x,Wd.mk_den hm,W.den j g,y j g]
    · intro q t e
      rw [Wd.red]
      rcases q with _|⟨_|_|_|_,_|⟨r',q⟩⟩ <;> first
        | (simp [Wd.dS] at e; done)
        | (rw [Wd.dS,hm] at e
           exact ⟨by rw [Wd.dS,x]; exact e,fun j g => by rw [Wd.mkpos,Wd.mkpos,y j g]⟩)

/-! ## The amount -/

theorem tow_zero : towN 0 = towNote := note_inj (by rw [towN_repr,towNote_repr]; rfl)

theorem add_good (ok : D.Ok) (hk : s.key = some k) (hc : e.inc D k = some c) {e' : Wd} (hd : e'.inc D k = some d) :
    (Wd.cat e e').inc D k = some (cnfAdd c d) ∧ Good (cnfAdd c d) := by
  have h : (Wd.cat e e').inc D k = some (cnfAdd c d) := by rw [Wd.inc,hc,Option.bind_some,hd]; rfl
  exact ⟨h,inc_good ok hk h⟩

theorem sum_val {x y : Cnf} (gx : Good x) (gy : Good y) : cnfVal εF (cnfAdd x y) = cnfVal εF x + cnfVal εF y :=
  (cnfAdd_spec epsilon_jump gx.sorted gy.sorted).2

theorem small_nil {n : ℕ} {f : NONote} (h : smallG n [] = some f) : f = 0 := by
  have r := hasRankRaw_unique (smallG_sound h).rank unit.rank
  by_contra f0
  exact small_ne_one f0 r

theorem small_pos_of {n : ℕ} {f : NONote} {X : Pat} (h : smallG n X = some f) (x : X ≠ []) : f ≠ 0 := by
  rintro rfl
  have := positive_exponent (smallG_sound h) (List.length_pos_iff.mpr x)
  rw [zero_repr] at this
  exact lt_irrefl _ this

theorem one_mul_pow {f : NONote} (h : f ≠ 0) : cnfMulPow [(none,0)] f = [(none,f)] := by
  rw [cnfMulPow,if_pos (small_pos h)]
  rw [show (0:NONote)+f = f from note_inj (by rw [NONote.repr_add,zero_repr,zero_add])]

/-- **The amount stays the same over every base.** -/
theorem red_inc (b : Bool) (ok : D.Ok) : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c →
    (e.red b).inc D k = some c
  | .one s, k, c, h => by
    cases b with
    | true => exact h
    | false =>
      have z : smallG 0 [] = some 0 := by decide +kernel
      rw [Wd.inc] at h
      rw [Wd.red,if_neg (by decide),Wd.inc,z]
      exact h
  | .put _ _, _, _, h => h
  | .sm s X n, k, c, h => by
    cases b with
    | false => exact h
    | true =>
      rw [Wd.inc] at h
      obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
      rw [Wd.red,if_pos rfl]
      split
      next x =>
        subst x
        obtain rfl := small_nil hf
        rw [Wd.inc,hk]; exact h
      next x =>
        have f0 := small_pos_of hf x
        rw [Wd.inc,hk,Option.bind_some,Wd.inc,hk,Option.bind_some,absorbS_same (s.jumps hk).1,Option.bind_some,hf,
          Option.bind_some,if_neg (by simp [f0]),one_mul_pow f0]
        exact h
  | .cat x y, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.red,Wd.inc,red_inc b ok x hx,Option.bind_some,red_inc b ok y hy]; rfl
  | .cap s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.red,Wd.inc,hk,Option.bind_some,red_inc b ok a hx]; exact h
  | .inn s a, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    rw [Wd.red,Wd.inc,hk,Option.bind_some,red_inc b ok a hx,Option.bind_some,innX_small,Option.bind_some,
      if_neg (not_or.mpr ⟨ne,fun q => absurd omega_pos_note (by rw [q]; exact lt_irrefl _)⟩)]
    exact h
  | .ptr s x y, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have i : (Wd.cap s (.cat (x.red b) (y.red b))).inc D k' = some (cnfMulPow (cnfAdd u v) nOne) := by
      rw [Wd.inc,hk,Option.bind_some,Wd.inc,red_inc b ok x hx,Option.bind_some,
        red_inc b ok y hy,Option.map_some,Option.bind_some,if_neg ne,absorbS_same (s.jumps hk).1]
    have dd : (Wd.cap s (.cat (x.red b) (y.red b))).dS [.c] = some (0,0) := by simp [Wd.dS,Wd.dep]
    rw [Wd.red,Wd.inc,dd,Option.bind_some,hk,Option.bind_some,i,Option.bind_some,if_neg (ne_mul ne _),mul_ptr]
    exact h
  | .ovr s a X n, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.red,Wd.inc,hk,Option.bind_some,red_inc b ok a hx]; exact h
  | .nst s x y z, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hz,h⟩ := Option.bind_eq_some_iff.mp h
    have hx := red_inc b ok x hx
    have hy := red_inc b ok y hy
    have hz := red_inc b ok z hz
    obtain ⟨i1,g1⟩ := add_good ok hk hx hy
    obtain ⟨i2,g2⟩ := add_good ok hk i1 hz
    obtain ⟨i3,g3⟩ := add_good ok hk hy hz
    obtain ⟨i4,g4⟩ := add_good ok hk hx i3
    have as : cnfAdd u (cnfAdd v w) = cnfAdd (cnfAdd u v) w := good_unique g4 g2 (by
      rw [sum_val (inc_good ok hk hx) g3,sum_val (inc_good ok hk hy) (inc_good ok hk hz),
        sum_val g1 (inc_good ok hk hz),sum_val (inc_good ok hk hx) (inc_good ok hk hy),add_assoc])
    split at h
    · cases h
    next ne =>
    rw [Wd.red,Wd.inc,hk,Option.bind_some,i4,Option.bind_some,as,if_neg (by simp [ne,Wd.wide]),tow_zero]
    exact h
  | .hi s w N, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.red,Wd.inc,hk,Option.bind_some,red_inc b ok w hx,Option.bind_some,red_wide]; exact h
  | .mk s w p v, k, c, h => by
    have W := red_ok b w (by have := inc_san_all _ h; rw [Wd.San] at this; exact this.2)
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.red,Wd.inc,(W.dS p m hm).1,Option.bind_some,hk,Option.bind_some,red_inc b ok w hx]; exact h

/-! ## Whole trees -/

section
variable {S : Con → Prop}

/-- A tree built with the constructors in `S`, with the same rows and the same description. -/
def Like (S : Con → Prop) (X t : Tr) : Prop := t.Built S ∧ t.rows = X.rows ∧ t.desc = X.desc
def LikeS (S : Con → Prop) (s s' : Sp) : Prop := s'.Built S ∧ s'.step = s.step ∧ s'.key = s.key ∧
  (∀ X, s'.has X = s.has X) ∧ ∀ D, Bounds D s.trees → Bounds D s'.trees

open Classical in
noncomputable def likeT (S : Con → Prop) (X : Tr) : Tr := if h : ∃ t, Like S X t then h.choose else X
open Classical in
noncomputable def likeS (S : Con → Prop) (s : Sp) : Sp := if h : ∃ t, LikeS S s t then h.choose else s

theorem likeT_spec {X : Tr} (h : ∃ t, Like S X t) : Like S X (likeT S X) := by
  rw [likeT,dif_pos h]; exact h.choose_spec
theorem likeS_spec (h : ∃ t, LikeS S s t) : LikeS S s (likeS S s) := by
  rw [likeS,dif_pos h]; exact h.choose_spec

theorem like_same : SameAll (likeS S) (likeT S) := by
  have P : ∀ s, (likeS S s).step = s.step ∧ (likeS S s).key = s.key ∧ (∀ X, (likeS S s).has X = s.has X) ∧
      ∀ D, Bounds D s.trees → Bounds D (likeS S s).trees := fun s => by
    by_cases h : ∃ t, LikeS S s t
    · exact (likeS_spec h).2
    · rw [likeS,dif_neg h]; exact ⟨rfl,rfl,fun _ => rfl,fun _ => id⟩
  have T : ∀ X, (likeT S X).rows = X.rows ∧ (likeT S X).desc = X.desc := fun X => by
    by_cases h : ∃ t, Like S X t
    · exact (likeT_spec h).2
    · rw [likeT,dif_neg h]; exact ⟨rfl,rfl⟩
  exact ⟨fun s => (P s).1,fun s => (P s).2.1,fun s => (P s).2.2.1,fun s => (P s).2.2.2,fun X => (T X).1,
    fun X => (T X).2⟩

/-- What a change of words must keep, for every word with an amount. -/
def Keeps (S : Con → Prop) (F : Wd → Wd) : Prop := ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, D.Ok → e.inc D k = some c →
  (F e).Uses S ∧ (∀ P Q, e.Over P Q → (F e).Over P Q) ∧ (∀ j, 4 < j → (F e).den j = e.den j) ∧
    (F e).inc D k = some c ∧ (e.shut = true → (F e).shut = true) ∧ (∀ k', (F e).fin k' = e.fin k') ∧
      ∀ X, (F e).has X = e.has X

theorem red_keeps (b : Bool) : Keeps (CoreOr b) (Wd.red b) := fun e _ _ _ ok h =>
  ⟨red_uses b e,fun _ _ => red_over b e,(red_ok b e (inc_san_all e h)).den,red_inc b ok e h,red_shut b e,
    fun k' => red_fin b k' e,fun X => red_has b X e⟩

theorem op_den (o : Op) (U : Pat) {a b : ℕ → Pat} (l : 0 < U.length) (h : ∀ j, 4 < j → a j = b j) :
    opRows o U (a (slot U)) = opRows o U (b (slot U)) := by rw [h _ (slot_gt l)]

mutual
/-- **A change of words that keeps rows and amounts can be made at every depth.** -/
theorem like_tree {F : Wd → Wd} (K : Keeps S F) : ∀ (t : Tr) {D : Desc}, t.desc = some D → ∃ t', Like S t t'
  | .leaf U n, D, h => ⟨_,by rw [Tr.Built]; trivial,rfl,rfl⟩
  | .src p, D, h => ⟨_,by rw [Tr.Built]; trivial,rfl,rfl⟩
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨U',p,r,d⟩ := like_tree K U hE
    exact ⟨.stub U',by rw [Tr.Built]; exact p,by rw [Tr.rows,Tr.rows,r],by rw [Tr.desc,Tr.desc,d]⟩
  | .row o U s w, D, h => by
    have h0 := h
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨U',pU,rU,dU⟩ := like_tree K U hE
    obtain ⟨ps,es,ks,_,_⟩ := likeS_spec (like_step K s hk)
    have pw := like_word K w hc
    have m := like_same (S:=S)
    have den := (map_den m w).1
    have hc' := hc
    rw [← map_inc m E w k] at hc'
    obtain ⟨q1,q2,q3,q4,_,q6,_⟩ := K _ (U.reads hE).ok hc'
    refine ⟨.row o U' (likeS S s) (F (w.map (likeS S) (likeT S))),by
      rw [Tr.Built]; exact ⟨pU,ps,Wd.in_of _ q1 (q2 _ _ pw)⟩,by
      rw [Tr.rows,Tr.rows,rU,op_den o _ (U.reads hE).len q3,den],?_⟩
    rw [h0,Tr.desc,dU,hE,Option.bind_some,ks,hk,Option.bind_some,q4,Option.bind_some,q6,map_fin m]
    exact h
  | .big o U X s w, D, h => by
    have h0 := h
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨ho,hs,le⟩ := t
    obtain ⟨Dx,hX,hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨U',pU,rU,dU⟩ := like_tree K U hE
    obtain ⟨X',pX,rX,dX⟩ := like_tree K X hX
    obtain ⟨ps,es,ks,_,_⟩ := likeS_spec (like_step K s hk)
    have pw := like_word K w hc
    have m := like_same (S:=S)
    have den := (map_den m w).1
    rw [← map_inc m _ w k] at hc
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := K _ (part_good hx).2.ok hc
    refine ⟨.big o U' X' (likeS S s) (F (w.map (likeS S) (likeT S))),by
      rw [Tr.Built]; exact ⟨pU,pX,ps,Wd.in_of _ q1 (q2 _ _ pw)⟩,by
      rw [Tr.rows,Tr.rows,rU,op_den o _ (U.reads hE).len q3,den],?_⟩
    rw [h0,Tr.desc,dU,hE,Option.bind_some,dX,hx,Option.bind_some,ks,hk,Option.bind_some,q4,Option.bind_some,
      if_pos ⟨ho.imp id fun z => ⟨q5 (by rw [map_shut]; exact z.1),by rw [q6,map_fin m]; exact z.2⟩,by
        rw [q7,map_has m,rX]; exact hs,le⟩]
    exact h
theorem like_step {F : Wd → Wd} (K : Keeps S F) : ∀ (s : Sp) {k : SKey}, s.key = some k → ∃ s', LikeS S s s'
  | .eps, _, _ => ⟨.eps,by rw [Sp.Built]; trivial,rfl,rfl,fun _ => rfl,fun _ => id⟩
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,hp,_⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨_,hq,_⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨p',pp,rp,dp⟩ := like_tree K p hp
    obtain ⟨q',pq,rq,dq⟩ := like_tree K q hq
    refine ⟨.ins i p' q',by rw [Sp.Built]; exact ⟨pp,pq⟩,by rw [Sp.step,Sp.step,rp,rq],by
      rw [Sp.key,Sp.key,dp,dq],fun X => by rw [Sp.has,Sp.has,rp,rq],fun D b Y m w hw => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · rw [dp] at hw; exact b p List.mem_cons_self w hw
    · obtain rfl := List.mem_singleton.mp m
      rw [dq] at hw; exact b q (List.mem_cons_of_mem _ (List.mem_singleton_self _)) w hw
theorem like_word {F : Wd → Wd} (K : Keeps S F) : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    (e.map (likeS S) (likeT S)).Over (Sp.Built S) (Tr.Built S)
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact (likeS_spec (like_step K s hk)).1
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hX,_⟩ := Option.bind_eq_some_iff.mp hw
    exact ⟨(likeS_spec (like_step K s hk)).1,(likeT_spec (like_tree K X hX)).1⟩
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact (likeS_spec (like_step K s hk)).1
  | .cat x y, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨like_word K x hx,like_word K y hy⟩
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K a hc⟩
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K a hc⟩
  | .ptr s x y, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K x hx,like_word K y hy⟩
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K a hc⟩
  | .nst s x y z, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hz,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K x hx,like_word K y hy,like_word K z hz⟩
  | .hi s w n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K w hc⟩
  | .mk s w p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(likeS_spec (like_step K s hk)).1,like_word K w hc⟩
end
end

/-- **Seven constructors are enough**: `put`, `cat`, `cap`, `ovr`, `hi`, `mk`, and `one` or `sm`, at every depth. -/
theorem red_tree (b : Bool) (t : Tr) (h : t.desc.isSome = true) :
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc = t.desc ∧ t'.Built (CoreOr b) := by
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t',p,r,d⟩ := like_tree (red_keeps b) t h
  exact ⟨t',r,d,p⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
