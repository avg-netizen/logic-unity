import LogicUnity.CrossRepo.RoadCrossRootWqoECompOrder
import LogicUnity.CrossRepo.RoadCrossRootWqoECompBudget
/-!
# CROSS-ROOT: `covE` and `covA` are partial recursive

Terms are written in one type `G` (`encA`, `encT`), the readers are repeated with values in `G`, and the program is shown to be `Computable`. Each tape is read by itself with the least budget that gives a term.

* `cp_A`, `cp_T`: the one comparison `cp` with a large budget is `ATree.le` and `tl`.
* `parG_eq`, `rdG_eq`, `prsG_eq`: the repeated readers give the images of the terms.
* **`covE_partrec`**: one partial recursive function on pairs of tapes that halts on every pair in `OrdE` with the answer of `covE`; on every pair where it halts a yes is right for the rank. **`covA_partrec`**: the same for `covA` on `OrdA`.
* **`orderE`**: well-quasi-order, monotone for the rank, and computed by this function: one relation.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc Calc.Gen Open Encodable
open Calc.Gen.Wide (At Tm OrdA)
open Compose (childOf unLift)
open Compose.Tm (unlayer)
open OutsideFour (OrdE)
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone (ATree ALeaf parseA parseALeaf parseBlk parseBlkLeaf parseBlkCut omegaA sumA backA parseA_sound treeA covA covA_wqo covA_rank)
open LogicUnity.CrossRepo.RoadCrossRoot.WqoE (Lf rdA rdA_some rd rdB rdW rdPart rdCat rdCut omegaE sumE backE overE prsE prsE_sound treeE covE covE_wqo covE_rank)
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
namespace CE
private abbrev TE := WqoE.Tr
private abbrev SE := WqoE.Sr
private abbrev WE := WqoE.Wr

/-! ## The codes of the terms -/

def z : G := .lc []
def encA : ATree → G
  | .leaf (.wide t) => .lw t
  | .leaf (.gap A) => .lg A
  | .leaf (.cone P) => .lc P
  | .mul u v => .nd 0 (encA u) (encA v)
  | .pow u v => .nd 1 (encA u) (encA v)
  | .add u v => .nd 2 (encA u) (encA v)
  | .self u => .nd 3 (encA u) z
  | .times u => .nd 4 (encA u) z
  | .back0 u => .nd 5 (encA u) z
  | .back1 u => .nd 6 (encA u) z
mutual
def encT : TE → G
  | .leaf a => .nd 10 (encA a.1) z
  | .un i t => .nd (if i = true then 12 else 11) (encT t) z
  | .bin _ s t => .nd 13 (encT s) (encT t)
  | .app t w => .nd 14 (encT t) (encW w)
termination_by structural t => t
def encS : SE → G
  | .con _ => .nd 20 z z
  | .ar i t => .nd (if i = true then 22 else 21) (encT t) z
  | .cl i w => .nd (if i = true then 24 else 23) (encW w) z
termination_by structural s => s
def encW : WE → G
  | .nil => .nd 30 z z
  | .cons a w => .nd 31 (encS a) (encW w)
termination_by structural w => w
end

theorem dlB_eq (Q P : Pat) : (!(dlB Q P)) = decide (¬ Dl Q P) := by
  by_cases h : Dl Q P
  · rw [dlB_iff _ _ |>.mpr h]; simp [h]
  · have : dlB Q P = false := by rw [← Bool.not_eq_true,dlB_iff]; exact h
    rw [this]; simp [h]
theorem cp_A : ∀ (t s : ATree) (n : ℕ), tsz (encA t) ≤ n → cp n 0 (encA s) (encA t) = ATree.le s t := by
  have pos : ∀ (g : G) (n : ℕ), tsz g ≤ n → ∃ m, n = m+1 := fun g n h => ⟨n-1,by have := gtSz_pos g; omega⟩
  intro t
  induction t with
  | leaf b =>
    intro s n h
    obtain ⟨n,rfl⟩ := pos _ _ h
    rcases b with t|t|t <;> rcases s with (s|s|s)|_|_|_|_|_|_|_ <;> simp [cp,cpS,ca,encA,lfG,ATree.le,ALeaf.le,dlB_eq]
  | mul u v iu iv | pow u v iu iv | add u v iu iv =>
    intro s n h
    obtain ⟨n,rfl⟩ := pos _ _ h
    simp only [encA,gtSz_nd] at h
    have a := fun s => iu s n (by omega)
    have b := fun s => iv s n (by omega)
    rcases s with (s|s|s)|_|_|_|_|_|_|_ <;> simp [cp,cpS,ca,encA,ATree.le,tg,la,ra,← a,← b]
  | self u iu | times u iu | back0 u iu | back1 u iu =>
    intro s n h
    obtain ⟨n,rfl⟩ := pos _ _ h
    simp only [encA,gtSz_nd] at h
    have a := fun s => iu s n (by omega)
    rcases s with (s|s|s)|_|_|_|_|_|_|_ <;> simp [cp,cpS,ca,encA,ATree.le,tg,la,ra,← a]

theorem posT (g : G) (n : ℕ) (h : tsz g ≤ n) : ∃ m, n = m+1 := ⟨n-1,by have := gtSz_pos g; omega⟩
mutual
theorem cp_T : ∀ (t s : TE) (n : ℕ), tsz (encT t) ≤ n → cp n 1 (encT s) (encT t) = WqoE.tl Lf.le s t
  | .leaf b,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encT,gtSz_nd] at h
    have a := fun s => cp_A b.1 s n (by omega)
    cases s with
    | un i _ => cases i <;> simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,a,Lf.le]
    | _ => simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,a,Lf.le]
  | .un i t,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encT,gtSz_nd] at h
    have a := fun s => cp_T t s n (by omega)
    cases i <;> cases s with
    | un i _ => cases i <;> simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a]
    | _ => simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a]
  | .bin i t t',s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encT,gtSz_nd] at h
    have a := fun s => cp_T t s n (by omega)
    have b := fun s => cp_T t' s n (by omega)
    cases s with
    | un i _ => cases i <;> simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a,← b]
    | _ => simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a,← b]
  | .app t w,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encT,gtSz_nd] at h
    have a := fun s => cp_T t s n (by omega)
    have b := fun s => cp_W w s n (by omega)
    have c := fun v => cp_V w v n (by omega)
    cases s with
    | un i _ => cases i <;> simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a,← b,← c]
    | _ => simp [cp,cpS,ct,encT,WqoE.tl,tg,la,ra,← a,← b,← c]
termination_by structural t => t
theorem cp_W : ∀ (w : WE) (s : TE) (n : ℕ), tsz (encW w) ≤ n → cp n 2 (encT s) (encW w) = WqoE.tw Lf.le s w
  | .nil,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp [cp,cpS,cw,encW,WqoE.tw,tg]
  | .cons a w,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encW,gtSz_nd] at h
    simp [cp,cpS,cw,encW,WqoE.tw,tg,la,ra,cp_S a s n (by omega),cp_W w s n (by omega)]
termination_by structural w => w
theorem cp_S : ∀ (b : SE) (s : TE) (n : ℕ), tsz (encS b) ≤ n → cp n 3 (encT s) (encS b) = WqoE.ts Lf.le s b
  | .con i,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp [cp,cpS,cs,encS,WqoE.ts,tg]
  | .ar i t,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encS,gtSz_nd] at h
    cases i <;> simp [cp,cpS,cs,encS,WqoE.ts,tg,la,ra,cp_T t s n (by omega)]
  | .cl i w,s,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encS,gtSz_nd] at h
    cases i <;> simp [cp,cpS,cs,encS,WqoE.ts,tg,la,ra,cp_W w s n (by omega)]
termination_by structural b => b
theorem cp_L : ∀ (b a : SE) (n : ℕ), tsz (encS b) ≤ n → cp n 4 (encS a) (encS b) = WqoE.sl Lf.le a b
  | .con i,a,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    cases a with
    | con _ => simp [cp,cpS,cl,encS,WqoE.sl,tg]
    | ar i _ => cases i <;> simp [cp,cpS,cl,encS,WqoE.sl,tg]
    | cl i _ => cases i <;> simp [cp,cpS,cl,encS,WqoE.sl,tg]
  | .ar i t,a,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encS,gtSz_nd] at h
    have e := fun s => cp_T t s n (by omega)
    cases i <;> cases a with
    | con _ => simp [cp,cpS,cl,encS,WqoE.sl,tg,la,ra,← e]
    | ar i _ => cases i <;> simp [cp,cpS,cl,encS,WqoE.sl,tg,la,ra,← e]
    | cl i _ => cases i <;> simp [cp,cpS,cl,encS,WqoE.sl,tg,la,ra,← e]
  | .cl i w,a,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encS,gtSz_nd] at h
    have e := fun s => cp_V w s n (by omega)
    cases i <;> cases a with
    | con _ => simp [cp,cpS,cl,encS,encW,WqoE.sl,tg,la,ra,z,← e]
    | ar i _ => cases i <;> simp [cp,cpS,cl,encS,encW,WqoE.sl,tg,la,ra,z,← e]
    | cl i _ => cases i <;> simp [cp,cpS,cl,encS,encW,WqoE.sl,tg,la,ra,z,← e]
termination_by structural b => b
theorem cp_V : ∀ (w v : WE) (n : ℕ), tsz (encW w) ≤ n → cp n 5 (encW v) (encW w) = WqoE.wl Lf.le v w
  | .nil,v,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    cases v <;> simp [cp,cpS,cv,encW,WqoE.wl,tg]
  | .cons b w,v,n,h => by
    obtain ⟨n,rfl⟩ := posT _ _ h
    simp only [encW,gtSz_nd] at h
    have e := fun s => cp_V w s n (by omega)
    have f := fun s => cp_L b s n (by omega)
    cases v <;> simp [cp,cpS,cv,encW,WqoE.wl,tg,la,ra,← e,← f]
termination_by structural w => w
end

/-! ## The reader of `covA` with values in `G` -/

def blG (k : ℕ) (U : Pat) : Option G :=
  if (descT U).isSome || (Compose.Tm.expo (Calc.Gen.pathQ (rowsFuel U.length)) (U.length+1) U).isSome || (rdP U).isSome then (valG lfW k (stem ++ U)).map fun t => .lw t
  else (gapT U).elim (if U.all formOK && (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome then some (.lc (stem ++ U)) else none) fun A => some (.lg A)
def cuG (rec : Pat → Option G) (U : Pat) (i : ℕ) : Option G :=
  if 0 < i ∧ i < U.length then
    (rec (U.take i)).bind fun u =>
      (if U = product (U.take i) (unlayer 0 i (U.drop i)) then (rec (unlayer 0 i (U.drop i))).map fun v => .nd 0 u v else none).orElse fun _ =>
      if U = layer 1 (U.take i) (unlayer 1 i (U.drop i)) then (rec (unlayer 1 i (U.drop i))).map fun v => .nd 1 u v else none
  else none
def pbG (k : ℕ) : ℕ → Pat → Option G
  | 0, _ => none
  | m + 1, U => ((blG k U).orElse fun _ => if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then (pbG k m U.dropLast).map fun u => .nd 3 u z else none).orElse fun _ =>
      firstSome (cuG (pbG k m) U) U.length
def plG (k : ℕ) (P : Pat) : Option G :=
  ((valG lfW k P).map fun t => .lw t).orElse fun _ => if (endpointQ (tapeFuel P.length) P).isSome then some (.lc P)
    else if P = stem ++ P.drop 3 then pbG k ((P.drop 3).length + 1) (P.drop 3) else none
def omg (i : ℕ) (rec : Pat → Option G) (P : Pat) : Option G :=
  if P = omegaPointer (P.dropLast.drop 2) ∧ stableOK (base ++ P.dropLast.drop 2) = true ∧ isolatedOK (P.dropLast.drop 2) = true ∧ 0 < (P.dropLast.drop 2).length then
    (rec (base ++ P.dropLast.drop 2)).map fun u => .nd i u z else none
def smg (i : ℕ) (rec : Pat → Option G) (P : Pat) (c : ℕ) : Option G :=
  if (2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c - 2) (P.drop c)) ∧ stableOK (P.take c) = true ∧ isolatedOK (unLift (c - 2) (P.drop c)) = true then
    (rec (P.take c)).bind fun u => (rec (base ++ unLift (c - 2) (P.drop c))).map fun v => .nd i u v else none
def bkA (rec : Pat → Option G) (P : Pat) : Option G := (childOf P).bind fun Q => (rec Q).map fun u => if Raw.case P = .successor then .nd 6 u z else .nd 5 u z
def bkE (rec : Pat → Option G) (P : Pat) : Option G := (childOf P).bind fun Q => (rec Q).map fun u => if Raw.case P = .successor then .nd 11 u z else u
def parG : ℕ → Pat → Option G
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      (((plG k P).orElse fun _ => omg 4 (parG k) P).orElse fun _ => firstSome (smg 2 (parG k) P) P.length).orElse fun _ => bkA (parG k) P else none

theorem bindE {α δ σ ρ : Type} {f : α → σ} {g : δ → ρ} {a : Option α} {a' : Option σ} {k : α → Option δ} {k' : σ → Option ρ} (h : a.map f = a') (e : ∀ t, (k t).map g = k' (f t)) :
    (a.bind k).map g = a'.bind k' := by subst h; cases a <;> [rfl; exact e _]
theorem mapE {α δ σ ρ : Type} {f : α → σ} {g : δ → ρ} {a : Option α} {a' : Option σ} {k : α → δ} {k' : σ → ρ} (h : a.map f = a') (e : ∀ t, g (k t) = k' (f t)) :
    (a.map k).map g = a'.map k' := by subst h; cases a <;> [rfl; exact congrArg some (e _)]
theorem iteE {α σ : Type} {f : α → σ} {c : Prop} [Decidable c] {a : Option α} {a' : Option σ} (h : a.map f = a') : (if c then a else none).map f = if c then a' else none := by
  subst h; split <;> rfl
theorem orE {α σ : Type} {f : α → σ} {a : Option α} {a' : Option σ} {b : Unit → Option α} {b' : Unit → Option σ} (h : a.map f = a') (k : (b ()).map f = b' ()) :
    (a.orElse b).map f = a'.orElse b' := by subst h; cases a <;> [exact k; rfl]
theorem fsE {α σ : Type} {f : α → σ} {g : ℕ → Option α} {g' : ℕ → Option σ} (h : ∀ n, (g n).map f = g' n) (n : ℕ) : (firstSome g n).map f = firstSome g' n := by
  rw [firstSome_map]; exact firstSome_ext h n

theorem wv (k : ℕ) (P : Pat) : (Wide.valWF k P).map Wide.back = valG lfW k P := by rw [Wide.valWF_eq]; exact valW_eq k P
theorem blG_eq (k : ℕ) (U : Pat) : (parseBlkLeaf k U).map encA = blG k U := by
  unfold parseBlkLeaf blG
  rw [rdF_plain,asmI,Option.isSome_map]
  split
  · exact mapE (wv k _) fun _ => rfl
  · cases gapT U with
    | some A => rfl
    | none => dsimp only [Option.elim]; split <;> rfl
theorem pbG_eq (k : ℕ) : ∀ m U, (parseBlk k m U).map encA = pbG k m U
  | 0, _ => rfl
  | m+1, U => by
    have ih := pbG_eq k m
    rw [parseBlk,pbG]
    refine orE (orE (blG_eq k U) (iteE (mapE (ih _) fun _ => rfl))) (fsE (fun i => ?_) _)
    unfold parseBlkCut cuG
    exact iteE (bindE (ih _) fun u => orE (iteE (mapE (ih _) fun _ => rfl)) (iteE (mapE (ih _) fun _ => rfl)))
theorem plG_eq (k : ℕ) (P : Pat) : (parseALeaf k P).map encA = plG k P := by
  unfold parseALeaf plG
  refine orE (mapE (wv k P) fun _ => rfl) ?_
  split
  · rfl
  · exact iteE (pbG_eq k _ _)
theorem parG_eq : ∀ k P, (parseA k P).map encA = parG k P
  | 0, _ => rfl
  | k+1, P => by
    have ih := parG_eq k
    rw [parseA,parG]
    refine iteE (orE (orE (orE (plG_eq k P) ?_) (fsE (fun i => ?_) _)) ?_)
    · unfold GeminiCrossRootRowOrderMonotone.omegaA omg; exact iteE (mapE (ih _) fun _ => rfl)
    · unfold GeminiCrossRootRowOrderMonotone.sumA smg; exact iteE (bindE (ih _) fun u => mapE (ih _) fun _ => rfl)
    · unfold GeminiCrossRootRowOrderMonotone.backA bkA; cases childOf P with
      | none => rfl
      | some Q => exact mapE (ih _) fun _ => by split <;> rfl

/-! ## The reader of `covE` with values in `G` -/

def adG : G → G → G
  | .nd i a b, w => if i = 31 then .nd 31 a (adG b w) else w
  | _, w => w
theorem adG_eq : ∀ v w : WE, encW (WqoE.W.add v w) = adG (encW v) (encW w)
  | .nil, w => by simp [WqoE.W.add,encW,adG]
  | .cons a v, w => by simp [WqoE.W.add,encW,adG,adG_eq v w]
section
variable (rb : Pat → Option G) (rw' : ℕ → Pat → Option G)
def ptG (q i : ℕ) (j : ℕ) (V : Pat) : Option G :=
  if V ≠ [] ∧ V = relabel q (j-4) (unlayer q (j-4) V) then (rb (unlayer q (j-4) V)).map fun t => .nd 31 (.nd i t z) (.nd 30 z z) else none
def caG (j : ℕ) (V : Pat) (i : ℕ) : Option G := (rw' j (V.take i)).bind fun v => (rw' (j+i) (V.drop i)).map fun w => adG v w
def wG (j : ℕ) (V : Pat) : Option G :=
  ((((if V = [BOGainMultiplication.stub j] then some (.nd 31 (.nd 20 z z) (.nd 30 z z)) else none : Option G).orElse fun _ => ptG rb 0 21 j V).orElse fun _ => ptG rb 1 22 j V).orElse fun _ =>
    (if V = V.dropLast ++ [nodeRow j (j + V.dropLast.length)] then (rw' j V.dropLast).map fun w => .nd 31 (.nd 23 w z) (.nd 30 z z) else none).orElse fun _ =>
    if V = V.dropLast.dropLast ++ [nodeRow j (j + V.dropLast.dropLast.length)] ++ [nodeRow (j + V.dropLast.dropLast.length) (j + V.dropLast.dropLast.length + 1)] then
      (rw' j V.dropLast.dropLast).map fun w => .nd 31 (.nd 24 w z) (.nd 30 z z) else none).orElse fun _ => firstSome (caG rw' j V) V.length
def ctG (U : Pat) (i : ℕ) : Option G := if i = 0 ∨ U = [] then none else (rb (U.take i)).bind fun t => (rw' (slot (U.take i)) (U.drop i)).map fun w => .nd 14 t w
def bG (lf : Pat → Option G) (U : Pat) : Option G := if Back.preB U = true then
    ((if blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U = true then (lf (stem++U)).map fun a => .nd 10 a z else none).orElse fun _ =>
      firstSome (ctG rb rw' U) U.length).orElse fun _ => (Back.next5 U).bind rb
  else none
end
/-- Both searches in one: `(true,_,U)` asks for a block, `(false,j,V)` for a word in slot j. -/
def rdG : ℕ → Bool × ℕ × Pat → Option G
  | 0, _ => none
  | k+1, q => if q.1 = true then bG (fun U => rdG k (true,0,U)) (fun j V => rdG k (false,j,V)) (parG k) q.2.2
      else wG (fun U => rdG k (true,0,U)) (fun j V => rdG k (false,j,V)) q.2.1 q.2.2
theorem rdA_eq (k : ℕ) (P : Pat) : (rdA k P).map (fun a => encA a.1) = parG k P := by
  rw [← parG_eq]
  cases h : rdA k P with
  | some a => rw [rdA_some h]; rfl
  | none =>
    cases e : parseA k P with
    | none => rfl
    | some t => have := WqoE.rdA_done (by rw [e]; rfl : (parseA k P).isSome = true); rw [h] at this; cases this
theorem ncE {α σ : Type} {f : α → σ} {c : Prop} [Decidable c] {a : Option α} {a' : Option σ} (h : a.map f = a') : (if c then none else a).map f = if c then none else a' := by
  subst h; split <;> rfl
theorem rdG_eq : ∀ k, (∀ U, ((WqoE.rd k).1 U).map encT = rdG k (true,0,U)) ∧ ∀ j V, ((WqoE.rd k).2 j V).map encW = rdG k (false,j,V)
  | 0 => ⟨fun _ => rfl,fun _ _ => rfl⟩
  | k+1 => by
    obtain ⟨a,b⟩ := rdG_eq k
    constructor
    · intro U
      rw [rdG,if_pos rfl]
      change (rdB _ _ _ _).map encT = _
      unfold WqoE.rdB bG
      rw [blkAQ_plain]
      refine iteE (orE (orE (iteE (mapE (rdA_eq k _) fun _ => by rw [encT])) (fsE (fun i => ?_) _)) ?_)
      · unfold rdCut ctG
        exact ncE (bindE (a _) fun t => mapE (b _ _) fun w => by rw [encT])
      · cases Back.next5 U with
        | none => rfl
        | some Q => exact a Q
    · intro j V
      rw [rdG,if_neg (by simp)]
      change (rdW _ _ _ _).map encW = _
      unfold rdW wG
      refine orE (orE (orE (orE (iteE ?_) ?_) ?_) (orE (iteE (mapE (b _ _) fun w => ?_)) (iteE (mapE (b _ _) fun w => ?_)))) (fsE (fun i => ?_) _)
      · simp [encW,encS]
      · unfold rdPart ptG
        simp only [Bool.false_eq_true,if_false]
        exact iteE (mapE (a _) fun t => by simp [encW,encS])
      · unfold rdPart ptG
        simp only [if_true]
        exact iteE (mapE (a _) fun t => by simp [encW,encS])
      · simp [encW,encS]
      · simp [encW,encS]
      · unfold rdCat caG
        exact bindE (b _ _) fun v => mapE (b _ _) fun w => adG_eq v w
def prsG : ℕ → Pat → Option G
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      ((((parG k P).map fun a => .nd 10 a z).orElse fun _ => if P = stem ++ P.drop 3 then rdG k (true,0,P.drop 3) else none).orElse fun _ => omg 12 (prsG k) P).orElse fun _ =>
        (firstSome (smg 13 (prsG k) P) P.length).orElse fun _ => bkE (prsG k) P
    else none
theorem prsG_eq : ∀ k P, (prsE k P).map encT = prsG k P
  | 0, _ => rfl
  | k+1, P => by
    have ih := prsG_eq k
    rw [prsE,prsG]
    refine iteE (orE (orE (orE (mapE (rdA_eq k P) fun _ => by rw [encT]) ?_) ?_) (orE (fsE (fun i => ?_) _) ?_))
    · unfold overE; exact iteE ((rdG_eq k).1 _)
    · unfold omegaE omg; exact iteE (mapE (ih _) fun _ => by simp [encT])
    · unfold sumE smg; exact iteE (bindE (ih _) fun u => mapE (ih _) fun _ => by rw [encT])
    · unfold backE bkE; cases childOf P with
      | none => rfl
      | some Q => exact mapE (ih _) fun _ => by split <;> simp [encT]

/-! ## The programs are computable -/
end CE
section
@[rcomp] theorem c_CE_z : Computable fun p : Unit => CE.z := by comp
@[rcomp] theorem c_CE_blG : Computable fun p : ℕ × Pat => CE.blG p.1 p.2 := by comp
@[rcomb] theorem r_CE_cuG {f0 : γ → Pat → Option G} {a0 : γ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) :
    RC F I R fun c => CE.cuG (f0 c) (a0 c) (a1 c) := by rel
@[rcomp] theorem c_CE_pbG : Computable fun p : ℕ × ℕ × Pat => CE.pbG p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_CE_plG : Computable fun p : ℕ × Pat => CE.plG p.1 p.2 := by comp
@[rcomb] theorem r_CE_omg {f0 : γ → Pat → Option G} {a0 : γ → ℕ} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) :
    RC F I R fun c => CE.omg (a0 c) (f0 c) (a1 c) := by rel
@[rcomb] theorem r_CE_smg {f0 : γ → Pat → Option G} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) :
    RC F I R fun c => CE.smg (a0 c) (f0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_CE_bkA {f0 : γ → Pat → Option G} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k1 : RC F I R a1) :
    RC F I R fun c => CE.bkA (f0 c) (a1 c) := by rel
@[rcomb] theorem r_CE_bkE {f0 : γ → Pat → Option G} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k1 : RC F I R a1) :
    RC F I R fun c => CE.bkE (f0 c) (a1 c) := by rel
@[rcomp] theorem c_CE_parG : Computable fun p : ℕ × Pat => CE.parG p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_CE_adG : Computable fun p : G × G => CE.adG p.1 p.2 := by comp_rec fun p => tsz p.1
@[rcomb] theorem r_CE_ptG {f0 : γ → Pat → Option G} {a0 a1 a2 : γ → ℕ} {a3 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) (k3 : RC F I R a3) :
    RC F I R fun c => CE.ptG (f0 c) (a0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_CE_caG {f2 : γ → ℕ → Pat → Option G} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → ℕ} (h2 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) :
    RC F I R fun c => CE.caG (f2 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_CE_wG {f0 : γ → Pat → Option G} {f2 : γ → ℕ → Pat → Option G} {a0 : γ → ℕ} {a1 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h2 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => CE.wG (f0 c) (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_CE_ctG {f0 : γ → Pat → Option G} {f2 : γ → ℕ → Pat → Option G} {a0 : γ → Pat} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h2 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => CE.ctG (f0 c) (f2 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_CE_bG {f0 : γ → Pat → Option G} {f2 : γ → ℕ → Pat → Option G} {f3 : γ → Pat → Option G} {a0 : γ → Pat} (h0 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h2 : RC F (fun p : γ × (ℕ × Pat) => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) (h3 : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f3 p.1 p.2) (k0 : RC F I R a0) :
    RC F I R fun c => CE.bG (f0 c) (f2 c) (f3 c) (a0 c) := by rel
@[rcomp] theorem c_CE_rdG : Computable fun p : ℕ × Bool × ℕ × Pat => CE.rdG p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_CE_prsG : Computable fun p : ℕ × Pat => CE.prsG p.1 p.2 := by comp_rec fun p => p.1
end

/-! ## The functions -/

/-- `run` gives the first answer. -/
theorem run_first {α σ : Type} {p : ℕ → α → Option σ} {a : α} {n : ℕ} {s : σ} (h : p n a = some s) (m : ∀ i, i < n → p i a = none) : run p a = Part.some s := by
  obtain ⟨t,ht,_⟩ := run_spec (p:=p) (a:=a) ⟨n,by rw [h]; rfl⟩
  obtain ⟨k,hk,e⟩ := Part.mem_bind_iff.mp ht
  have g := Nat.mem_rfind.mp hk
  have : k = n := by
    rcases lt_trichotomy k n with l|l|l
    · have := g.1; dsimp only at this; rw [m k l] at this; simp at this
    · exact l
    · have := g.2 l; dsimp only at this; rw [h] at this; simp at this
  subst this
  dsimp only at e
  rw [h] at e
  have e : t = s := by simpa using e
  exact Part.eq_some_iff.mpr (e ▸ ht)
/-- The comparison of two tapes with mode `m`, after the first terms are found by the reader `p`. -/
def two (m : ℕ) (p : ℕ → Pat → Option G) : Pat × Pat →. Bool := fun q => (run p q.1).bind fun s => (run p q.2).map fun t => cp (tsz t) m s t
theorem two_partrec (m : ℕ) {p : ℕ → Pat → Option G} (h : Computable₂ p) : Partrec (two m p) := by
  have r := run_partrec h
  have c' : Computable fun q : ((Pat × Pat) × G) × G => cp (tsz q.2) m q.1.2 q.2 := by comp
  exact (r.comp .fst).bind ((r.comp (Computable.snd.comp .fst)).map (g:=fun (q : (Pat × Pat) × G) (t : G) => cp (tsz t) m q.2 t) c')

/-- The program for `covE`. -/
def prE : Pat × Pat →. Bool := two 1 CE.prsG
/-- The program for `covA`. -/
def prA : Pat × Pat →. Bool := two 0 CE.parG

/-- **`covE` as one partial recursive function.** It halts on every pair of tapes in `OrdE`, with the answer of `covE`. On every pair of tapes where it halts, a yes is right for the rank. -/
theorem covE_partrec : Partrec prE ∧ (∀ P Q (p : OrdE P) (q : OrdE Q), prE (P,Q) = Part.some (covE P Q p q)) ∧
    ∀ P Q (x y : Ordinal.{0}), true ∈ prE (P,Q) → HasRankRaw P x → HasRankRaw Q y → x ≤ y := by
  refine ⟨two_partrec 1 c_CE_prsG,fun P Q p q => ?_,fun P Q x y h hx hy => ?_⟩
  · have r : ∀ {P} (p : OrdE P), run CE.prsG P = Part.some (CE.encT (treeE P p)) := fun {P} p => by
      refine run_first (n:=Nat.find (WqoE.prsE_ex p)) ?_ fun i l => ?_
      · rw [← CE.prsG_eq,show prsE _ P = some (treeE P p) from (Option.some_get _).symm]; rfl
      · rw [← CE.prsG_eq,show prsE i P = none by simpa using Nat.find_min (WqoE.prsE_ex p) l]; rfl
    unfold prE two
    simp only [r p,r q,Part.bind_some,Part.map_some,CE.cp_T _ _ _ le_rfl]; rfl
  · obtain ⟨s,hs,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨t,ht,h⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨k,hs⟩ := Nat.rfindOpt_spec hs
    obtain ⟨l,ht⟩ := Nat.rfindOpt_spec ht
    dsimp only at hs ht
    have hs : CE.prsG k P = some s := hs
    have ht : CE.prsG l Q = some t := ht
    rw [← CE.prsG_eq] at hs ht
    obtain ⟨s,hs',rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨t,ht',rfl⟩ := Option.map_eq_some_iff.mp ht
    rw [CE.cp_T _ _ _ le_rfl] at h
    obtain ⟨_,r,o⟩ := prsE_sound k hs'
    obtain ⟨_,r',o'⟩ := prsE_sound l ht'
    rw [hasRankRaw_unique hx r,hasRankRaw_unique hy r']
    exact WqoE.tl_val WqoE.mon _ _ o o' h
/-- **The same for `covA` on `OrdA`.** -/
theorem covA_partrec : Partrec prA ∧ (∀ P Q (p : OrdA P) (q : OrdA Q), prA (P,Q) = Part.some (covA P Q p q)) ∧
    ∀ P Q (x y : Ordinal.{0}), true ∈ prA (P,Q) → HasRankRaw P x → HasRankRaw Q y → x ≤ y := by
  refine ⟨two_partrec 0 c_CE_parG,fun P Q p q => ?_,fun P Q x y h hx hy => ?_⟩
  · have r : ∀ {P} (p : OrdA P), run CE.parG P = Part.some (CE.encA (treeA P p)) := fun {P} p => by
      refine run_first (n:=Nat.find (WqoE.parseA_ex p)) ?_ fun i l => ?_
      · rw [← CE.parG_eq,WqoE.treeA_at p]; rfl
      · rw [← CE.parG_eq,WqoE.treeA_low p l]; rfl
    unfold prA two
    simp only [r p,r q,Part.bind_some,Part.map_some,CE.cp_A _ _ _ le_rfl]; rfl
  · obtain ⟨s,hs,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨t,ht,h⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨k,hs⟩ := Nat.rfindOpt_spec hs
    obtain ⟨l,ht⟩ := Nat.rfindOpt_spec ht
    have hs : CE.parG k P = some s := hs
    have ht : CE.parG l Q = some t := ht
    rw [← CE.parG_eq] at hs ht
    obtain ⟨s,hs',rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨t,ht',rfl⟩ := Option.map_eq_some_iff.mp ht
    rw [CE.cp_A _ _ _ le_rfl] at h
    obtain ⟨_,x',r,e⟩ := parseA_sound k hs'
    obtain ⟨_,y',r',e'⟩ := parseA_sound l ht'
    rw [hasRankRaw_unique hx r,hasRankRaw_unique hy r']
    exact ATree.le_eval e e' h
/-- **One relation on `OrdE`**, the one computed by `prE`: decided on every pair, a well-quasi-order, and monotone for the rank. -/
theorem orderE : Partrec prE ∧ (∀ P Q, OrdE P → OrdE Q → (prE (P,Q)).Dom) ∧
    (∀ f : ℕ → Pat, (∀ n, OrdE (f n)) → ∃ i j, i < j ∧ true ∈ prE (f i,f j)) ∧
    ∀ P Q (x y : Ordinal.{0}), true ∈ prE (P,Q) → HasRankRaw P x → HasRankRaw Q y → x ≤ y := by
  obtain ⟨a,b,c⟩ := covE_partrec
  refine ⟨a,fun P Q p q => by rw [b P Q p q]; trivial,fun f h => ?_,c⟩
  obtain ⟨i,j,l,e⟩ := covE_wqo f h
  exact ⟨i,j,l,by rw [b _ _ (h i) (h j),e]; exact Part.mem_some _⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.covE_partrec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.covA_partrec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.orderE
