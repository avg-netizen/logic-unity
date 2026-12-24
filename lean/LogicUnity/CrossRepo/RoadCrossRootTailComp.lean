import LogicUnity.CrossRepo.RoadCrossRootTailTest
import LogicUnity.CrossRepo.RoadCrossRootOrdETestComp
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 4: the test for `OrdG` as one partial recursive function

* `blk_computable`: the search for the stand-in of a block.
* **`ordG_test`**: a partial recursive function that halts on every valid tape with a rank and answers rightly whether the tape is in `OrdG`, on every tape where it halts.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open RawMacroLeaves (Ranked)
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open
open Compose.Tm (unlayer)
open Tail (An TC orA biA ifA anyA fst? ent)
open StandIns (four)

namespace TTp
/-! Plain forms of the programs of `RoadCrossRootTailTest`. -/
def isCapB (j : ℕ) (V : Pat) : Bool := decide (V.dropLast ≠ [] ∧ V = V.dropLast ++ [nodeRow j (j + V.dropLast.length)])
def isLapB (j : ℕ) (V : Pat) : Bool := decide (V.dropLast.dropLast ≠ [] ∧ V = V.dropLast.dropLast ++ [nodeRow j (j + V.dropLast.dropLast.length)] ++
  [nodeRow (j + V.dropLast.dropLast.length) (j + V.dropLast.dropLast.length + 1)])
def mulC (q r : TC) : TC := match r.1 with
  | none => (q.1,q.2+r.2)
  | some V => (some (q.1.elim V fun U => product U V),r.2)
def capC (q : TC) : TC := (some (q.1.elim OutsideFour.oneRow fun U => layer 1 U OutsideFour.oneRow),0)
def lapC (q : TC) : TC := (some (q.1.elim (layer 1 OutsideFour.oneRow Tail.oo) fun U => layer 1 U Tail.oo),0)
def tl (h j : ℕ) : ℕ → ℕ × Pat → Option TC
  | 0, _ => none
  | n+1, q => if q.2 = [four h j q.1] then some (none,1) else
    (if isCapB q.1 q.2 = true then (tl h j n (q.1,q.2.dropLast)).map capC else none).orElse fun _ =>
    (if isLapB q.1 q.2 = true then (tl h j n (q.1,q.2.dropLast.dropLast)).map lapC else none).orElse fun _ =>
      fst? (fun m => if 0 < m then (tl h j n (q.1,q.2.take m)).bind fun a => (tl h j n (q.1+m,q.2.drop m)).map (mulC a) else none) q.2.length
theorem tl_eq (h j : ℕ) : ∀ n i V, tl h j n (i,V) = Tail.tl h j n i V
  | 0, _, _ => rfl
  | n+1, i, V => by
    have c : ∀ q : TC, capC q = q.cap := fun q => by obtain ⟨_|_,_⟩ := q <;> rfl
    have l : ∀ q : TC, lapC q = q.lap := fun q => by obtain ⟨_|_,_⟩ := q <;> rfl
    have m : ∀ q r : TC, mulC q r = q.mul r := fun q r => by obtain ⟨_|_,_⟩ := q <;> obtain ⟨_|_,_⟩ := r <;> rfl
    unfold tl Tail.tl
    simp only [tl_eq h j n,isCapB,isLapB,decide_eq_true_eq,show capC = TC.cap from funext c,show lapC = TC.lap from funext l,show ∀ a, mulC a = a.mul from fun a => funext (m a)]
    rfl
def spotOK (X Y : Pat) (j : ℕ) : Bool := (List.range X.length).any fun p => [false,true].any fun s =>
  decide (p < X.length ∧ X.getD p ([],0) = four (ent X p false) (ent X p true) (j+p) ∧ 3 ≤ ent X p false ∧ ent X p false < ent X p true ∧ ent X p true < j+p ∧ (s = true → p+1 = X.length)) &&
    (tl (ent X p s) (j+p) Y.length (j+X.length,Y)).isSome
theorem spotOK_eq (X Y : Pat) (j : ℕ) : spotOK X Y j = Tail.spotOK X Y j := by unfold spotOK Tail.spotOK; simp only [tl_eq]; rfl
def sqC (lo hi j : ℕ) (V : Pat) : Option TC :=
  if V.take 1 = [nodeRow 3 j] ∧ lo ≤ ent V 1 false ∧ ent V 1 false < hi then tl (ent V 1 false) j V.length (j+1,V.drop 1) else none
theorem sqC_eq (lo hi j : ℕ) (V : Pat) : sqC lo hi j V = Tail.sqC lo hi j V := by unfold sqC Tail.sqC; simp only [tl_eq]
def dblN : ℕ → Pat → Pat | 0, V => V | k+1, V => Tail.dbl (dblN k V)
theorem dblN_eq : ∀ k V, dblN k V = Tail.dbl^[k] V | 0, _ => rfl | k+1, V => by rw [dblN,dblN_eq k V,Function.iterate_succ_apply']
def fac (q : TC) : Pat := dblN q.2 (q.1.elim OutsideFour.oneRow fun U => layer 1 OutsideFour.oneRow U)
theorem fac_eq (q : TC) : fac q = Tail.fac q := by unfold fac; rw [dblN_eq]; obtain ⟨_|_,_⟩ := q <;> rfl

variable (rb : Pat → An Pat) (rw' : ℕ → Pat → Pat → An Pat)
def capA (s : ℕ) (A V : Pat) : An Pat := ifA (isCapB (slot A) V = true) (biA (rw' s A V.dropLast) fun W => some (some (W ++ [nodeRow 5 (5+W.length)])))
def lapA (s : ℕ) (A V : Pat) : An Pat := ifA (isLapB (slot A) V = true) (biA (rw' s A V.dropLast.dropLast) fun W => some (some (W ++ [nodeRow 5 (5+W.length)] ++ [nodeRow (5+W.length) (5+W.length+1)])))
def idleA (s : ℕ) (A V : Pat) (i : ℕ) : An Pat := biA (rw' s A (V.take i)) fun W => ifA (spotOK (V.take i) (V.drop i) (slot A) = true) (some (some W))
def sqrA (s : ℕ) (A V : Pat) (i : ℕ) : An Pat := biA (rw' s A (V.take i)) fun W => some ((sqC (slot A) (slot A+i) (slot A+i) (V.drop i)).map fun q => Tail.glue W (relabel 0 1 (fac q)))
def sqA (s : ℕ) (A V : Pat) : An Pat := some ((sqC 4 s (slot A) V).map fun q => relabel 0 1 (fac q))
def stepW (s : ℕ) (A V : Pat) : An Pat :=
  if V = [BOGainMultiplication.stub (slot A)] then some (some [BOGainMultiplication.stub 5]) else
    orA (Tail.partA rb 0 A V) fun _ => orA (Tail.partA rb 1 A V) fun _ => orA (capA rw' s A V) fun _ => orA (lapA rw' s A V) fun _ => orA (sqA s A V) fun _ =>
    orA (anyA (fun i => Tail.catA rw' s A V i) V.length) fun _ => orA (anyA (fun i => idleA rw' s A V i) V.length) fun _ => anyA (fun i => sqrA rw' s A V i) V.length
def tailA (U : Pat) (i : ℕ) : An Pat := biA (rb (U.take i)) fun W => ifA (spotOK (U.take i) (U.drop i) 4 = true) (some (some W))
def fiveA (U : Pat) : An Pat := (Back.next5 U).elim (some none) rb
def stepB (lf : Pat → Bool) (U : Pat) : An Pat :=
  if Back.preB U = true then if lf U = true then some (some U) else
    orA (anyA (fun i => Tail.cutA rb rw' U i) U.length) fun _ => orA (fiveA rb U) fun _ => orA (Tail.dropA rb U) fun _ => anyA (fun i => tailA rb U i) U.length else some none
/-- Both searches in one. -/
def uni (lf : Pat → Bool) : ℕ → Bool × ℕ × Pat × Pat → An Pat
  | 0, _ => none
  | k+1, q => if q.1 = true then stepB (fun U => uni lf k (true,0,[],U)) (fun s A V => uni lf k (false,s,A,V)) lf q.2.2.2
      else stepW (fun U => uni lf k (true,0,[],U)) (fun s A V => uni lf k (false,s,A,V)) q.2.1 q.2.2.1 q.2.2.2
theorem stepW_eq (s : ℕ) (A V : Pat) : stepW rb rw' s A V = Tail.stepW rb rw' s A V := by
  unfold stepW Tail.stepW capA lapA sqA Tail.idleA Tail.sqrA idleA sqrA
  simp only [spotOK_eq,sqC_eq,fac_eq,isCapB,isLapB,ifA,decide_eq_true_eq]
  rfl
theorem stepB_eq (lf : Pat → Bool) (U : Pat) : stepB rb rw' lf U = Tail.stepB rb rw' lf U := by
  have f : fiveA rb U = Tail.fiveA rb U := by unfold fiveA Tail.fiveA; cases Back.next5 U <;> rfl
  unfold stepB Tail.stepB tailA
  simp only [f,spotOK_eq]
  rfl
theorem uni_eq (lf : Pat → Bool) : ∀ k, (fun U => uni lf k (true,0,[],U)) = Tail.blk lf k ∧ (fun s A V => uni lf k (false,s,A,V)) = Tail.wrd lf k
  | 0 => ⟨rfl,rfl⟩
  | k+1 => by
    obtain ⟨a,b⟩ := uni_eq lf k
    constructor
    · funext U
      rw [uni,if_pos rfl,a,b,stepB_eq]; rfl
    · funext s A V
      rw [uni,if_neg (by simp),a,b,stepW_eq]; rfl
end TTp

section
variable {β γ τ σ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] [Primcodable σ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomb] theorem r_T_fst {f0 : γ → ℕ → Option σ} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Tail.fst? σ (f0 c) (a1 c) := by
  have k : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => @Tail.fst? σ (f0 p.1) p.2 := by rel_rec fun p => p.2
  exact k.sub (RC.id.pair h1) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_T_orA {a : γ → An σ} {b : γ → Unit → An σ} (h : RC F I R a) (k : RC F I R fun c => b c ()) : RC F I R fun c => @Tail.orA σ (a c) (b c) := by
  have e : ∀ c, Tail.orA (a c) (b c) = (a c).elim none fun x => x.elim (b c ()) fun y => some (some y) := fun c => by unfold Tail.orA; rcases a c with _|_|_ <;> rfl
  have : RC F I R fun c => (a c).elim none fun x => x.elim (b c ()) fun y => some (some y) := by rel
  exact this.congr fun c _ => e c
@[rcomb] theorem r_T_biA {a : γ → An σ} {f : γ → σ → An ρ} (h : RC F I R a) (k : RC F (fun p : γ × σ => I p.1) (fun p => R p.1) fun p => f p.1 p.2) : RC F I R fun c => @Tail.biA σ ρ (a c) (f c) := by unfold Tail.biA; rel
@[rcomb] theorem r_T_anyA {f0 : γ → ℕ → An σ} {a1 : γ → ℕ} (h0 : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (h1 : RC F I R a1) : RC F I R fun c => @Tail.anyA σ (f0 c) (a1 c) := by
  have k : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => @Tail.anyA σ (f0 p.1) p.2 := by rel_rec fun p => p.2
  exact k.sub (RC.id.pair h1) (fun _ h => h) fun _ _ _ h => h
end
@[rcomp] theorem c_T_isCapB : Computable fun p : ℕ × Pat => TTp.isCapB p.1 p.2 := by comp
@[rcomp] theorem c_T_isLapB : Computable fun p : ℕ × Pat => TTp.isLapB p.1 p.2 := by comp
@[rcomp] theorem c_T_mulC : Computable fun p : TC × TC => TTp.mulC p.1 p.2 := by comp
@[rcomp] theorem c_T_capC : Computable fun p : TC => TTp.capC p := by comp
@[rcomp] theorem c_T_lapC : Computable fun p : TC => TTp.lapC p := by comp
@[rcomp] theorem c_T_ent : Computable fun p : Pat × ℕ × Bool => Tail.ent p.1 p.2.1 p.2.2 := by comp
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomb] theorem r_T_ifA {p : γ → Prop} {i : ∀ c, Decidable (p c)} {a : γ → An Pat} (h : RC F I R fun c => @decide (p c) (i c)) (k : RC F I R a) : RC F I R fun c => @Tail.ifA Pat (p c) (i c) (a c) := by
  have k' : RC F (fun c => I c ∧ p c) R a := k.sub RC.id (fun _ h => h.1) fun _ _ _ h => h
  unfold Tail.ifA; exact RC.ite h k' (RC.const _)
@[rcomb] theorem r_T_tl {a0 a1 a2 : γ → ℕ} {a3 : γ → ℕ × Pat} (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) (k3 : RC F I R a3) : RC F I R fun c => TTp.tl (a0 c) (a1 c) (a2 c) (a3 c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ × Pat) => I p.1) (fun p => R p.1) fun p => TTp.tl (a0 p.1) (a1 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (k2.pair k3)) (fun _ h => h) fun _ _ _ h => h
end
@[rcomp] theorem c_T_spotOK : Computable fun p : Pat × Pat × ℕ => TTp.spotOK p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_T_sqC : Computable fun p : ℕ × ℕ × ℕ × Pat => TTp.sqC p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_T_dbl : Computable fun p : ℕ × Pat => TTp.dblN p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_T_fac : Computable fun p : TC => TTp.fac p := by comp
@[rcomp] theorem c_T_glue : Computable fun p : Pat × Pat => Tail.glue p.1 p.2 := by comp
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomb] theorem r_T_Tail_partA {f0 : γ → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @Tail.partA (f0 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_T_Tail_catA {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → ℕ} (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) (k3 : RC F I R a3) : RC F I R fun c => @Tail.catA (f1 c) (a0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_T_TTp_capA {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @TTp.capA (f1 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_T_TTp_lapA {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @TTp.lapA (f1 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_T_TTp_idleA {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → ℕ} (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) (k3 : RC F I R a3) : RC F I R fun c => @TTp.idleA (f1 c) (a0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_T_TTp_sqrA {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} {a3 : γ → ℕ} (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) (k3 : RC F I R a3) : RC F I R fun c => @TTp.sqrA (f1 c) (a0 c) (a1 c) (a2 c) (a3 c) := by rel
@[rcomb] theorem r_T_sqA {a0 : γ → ℕ} {a1 a2 : γ → Pat} (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => TTp.sqA (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_T_TTp_stepW {f0 : γ → Pat → An Pat} {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → ℕ} {a1 : γ → Pat} {a2 : γ → Pat} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) (k2 : RC F I R a2) : RC F I R fun c => @TTp.stepW (f0 c) (f1 c) (a0 c) (a1 c) (a2 c) := by rel
@[rcomb] theorem r_T_TTp_tailA {f0 : γ → Pat → An Pat} {a0 : γ → Pat} {a1 : γ → ℕ} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @TTp.tailA (f0 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_T_TTp_fiveA {f0 : γ → Pat → An Pat} {a0 : γ → Pat} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) : RC F I R fun c => @TTp.fiveA (f0 c) (a0 c) := by rel
@[rcomb] theorem r_T_Tail_dropA {f0 : γ → Pat → An Pat} {a0 : γ → Pat} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (k0 : RC F I R a0) : RC F I R fun c => @Tail.dropA (f0 c) (a0 c) := by rel
@[rcomb] theorem r_T_Tail_cutA {f0 : γ → Pat → An Pat} {f1 : γ → ℕ → Pat → Pat → An Pat} {a0 : γ → Pat} {a1 : γ → ℕ} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (k0 : RC F I R a0) (k1 : RC F I R a1) : RC F I R fun c => @Tail.cutA (f0 c) (f1 c) (a0 c) (a1 c) := by rel
@[rcomb] theorem r_T_TTp_stepB {f0 : γ → Pat → An Pat} {f1 : γ → ℕ → Pat → Pat → An Pat} {f2 : γ → Pat → Bool} {a0 : γ → Pat} (hb : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f0 p.1 p.2) (hw : RC F (fun p : γ × (ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2.1 p.2.2.2) (hl : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (k0 : RC F I R a0) : RC F I R fun c => @TTp.stepB (f0 c) (f1 c) (f2 c) (a0 c) := by rel
@[rcomb] theorem r_T_uni {f2 : γ → Pat → Bool} {a1 : γ → ℕ} {a2 : γ → Bool × ℕ × Pat × Pat} (hl : RC F (fun p : γ × Pat => I p.1) (fun p => R p.1) fun p => f2 p.1 p.2) (h1 : RC F I R a1) (h2 : RC F I R a2) : RC F I R fun c => TTp.uni (f2 c) (a1 c) (a2 c) := by
  have k : RC F (fun p : γ × (ℕ × Bool × ℕ × Pat × Pat) => I p.1) (fun p => R p.1) fun p => TTp.uni (f2 p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (h1.pair h2)) (fun _ h => h) fun _ _ _ h => h
end
theorem blk_computable : Computable₂ (Tail.blk Wide.blkAQ) := by
  have h : Computable fun p : ℕ × Pat => TTp.uni (fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U) p.1 (true,0,[],p.2) := by comp
  refine h.of_eq fun p => ?_
  rw [← blkAQ_plain,← (TTp.uni_eq _ p.1).1]
theorem inG_computable : Computable₂ Tail.inG := by
  have h : Computable fun p : ℕ × Pat => Back.askP (fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then
      (TTp.uni (fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U) k (true,0,[],P.drop 3)).map Option.isSome else some false) p.1 p.2 := by comp
  have e : Tail.leafP Wide.blkAQ = fun k P => if leafK P = true then some true else if P = stem ++ P.drop 3 then
      (TTp.uni (fun U => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U) k (true,0,[],P.drop 3)).map Option.isSome else some false := by
    funext k P
    rw [Tail.leafP,Tool.leafKR_eq,← blkAQ_plain,← (TTp.uni_eq _ k).1]
  unfold Tail.inG
  rw [e]
  exact h
/-- **One partial recursive test for `OrdG`**: it halts on every valid tape with a rank, and its answer is right on every tape. -/
theorem ordG_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ Tail.OrdG P := by
  refine ⟨run Tail.inG,run_partrec inG_computable,fun P v r => ?_,fun P b m => ?_⟩
  · obtain ⟨N,h⟩ := Tail.inG_halts v r
    obtain ⟨_,m,_⟩ := run_spec ⟨N,h N le_rfl⟩
    exact Part.dom_iff_mem.mpr ⟨_,m⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    cases b with
    | true => exact ⟨fun _ => Tail.inG_yes h,fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h),fun c => absurd c (Tail.inG_no h)⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.blk_computable
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Comp.ordG_test
