import LogicUnity.CrossRepo.RoadCrossRootAddition

/-!
# Naming every endpoint reached in the chain, including roots themselves
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}

variable {ys₀ zs : List ℕ}

theorem child_result (u : denotes T ij x) :
    BOPath.Result (family T ij.1) (pathOf ij.2++[0]) x := by
  obtain ⟨Q,w,c,p⟩ := u
  exact ⟨Q.dropLast,by rw [walk_append,w];simp [walk,rawStep,c],p⟩

def sameWalk (U : Pat) (ys zs : List ℕ) : Bool :=
  !BOPath.earlier U ys zs && !BOPath.earlier U zs ys

theorem sameWalk_iff (h : Root U) (p : BOPath.Result U ys₀ x) (q : BOPath.Result U zs y) :
    sameWalk U ys₀ zs=true ↔ x=y := by
  unfold sameWalk
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',
    ←Bool.not_eq_true,←Bool.not_eq_true,BOPath.earlier_iff h p q,BOPath.earlier_iff h q p]
  exact ⟨fun ⟨a,b⟩=>le_antisymm (le_of_not_gt b) (le_of_not_gt a),by rintro rfl;simp⟩

def endsHere (T : ℕ → Pat) (P : Pat) (r : ℕ×ℕ) : Bool :=
  let n := r.1.unpair.1
  let ys := pathOf r.1.unpair.2
  accepts T (n,r.2) && decide (walk rawStep (family T n) ys=some P) &&
    sameWalk (family T n) ys (pathOf r.2++[0])

def endpoint (T : ℕ → Pat) (P : Pat) : Trial (ℕ×ℕ) :=
  (⟨search (endsHere T P),fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo
    fun p=>ret (p.1.unpair.1,p.2)

theorem endpoint_sound (g : Jumps T F) (k : Hits (endpoint T P) ij) :
    Reaches (family T ij.1) P ∧ Root P ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x := by
  obtain ⟨n,e⟩ := k
  obtain ⟨p,s,t⟩ := Option.bind_eq_some_iff.mp e
  obtain rfl := (Option.some.inj (show some (p.1.unpair.1,p.2)=some ij from t)).symm
  have c := search_some (p:=endsHere T P) s
  simp only [endsHere,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨a,w⟩,l⟩ := c
  obtain ⟨x,v⟩ := (domain g _).mp a
  have u := (rootAt g p.1.unpair.1).1
  have d := root_walk u w
  obtain ⟨y,r⟩ := d.ranked
  have eq := (sameWalk_iff u ⟨_,w,r⟩ (child_result (ij:=(p.1.unpair.1,p.2)) v)).mp l
  exact ⟨walk_reach w,d,y,r,eq.symm ▸ v⟩

theorem endpoint_at (g : Jumps T F) (q : Reaches (family T n) P) (r : HasRankRaw P x)
    (l : x<ceilingAt (stage F n)) : ∃ ij, Hits (endpoint T P) ij := by
  obtain ⟨ys,w⟩ := reach_walk q
  obtain ⟨c,p⟩ := (named (dataAt g n).2).mpr l
  have v : denotes T (n,c) x := p
  have a := (domain g _).mpr ⟨x,v⟩
  have b := (sameWalk_iff (rootAt g n).1 ⟨_,w,r⟩ (child_result v)).mpr rfl
  have t : endsHere T P (Nat.pair n (number ys),c)=true := by
    simp only [endsHere,Nat.unpair_pair,path_number,a,w,decide_true,b,Bool.and_self]
  obtain ⟨f,i,h⟩ := search_halts t
  exact ⟨(i.1.unpair.1,i.2),f,by simp [endpoint,thenDo,ret,h]⟩

theorem endpoint_iff (g : Jumps T F) :
    (∃ ij, Hits (endpoint T P) ij) ↔ ∃ n, Reaches (family T n) P := by
  constructor
  · rintro ⟨i,h⟩;exact ⟨_,(endpoint_sound g h).1⟩
  rintro ⟨n,q⟩
  have r := rootAt g (n+1)
  have u := reach_pre r.1 (grow T n) (rootAt g n).1.valid.base_len
  obtain ⟨x,m,d⟩ := reach_rank q (rootAt g n).2
  exact endpoint_at g (u.trans q) d (m.trans_lt (ceiling_strict g (Nat.lt_succ_self n)))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.child_result
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sameWalk_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.endpoint_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.endpoint_at
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.endpoint_iff
