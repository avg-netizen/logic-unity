import LogicUnity.CrossRepo.RoadCrossRootWindow

/-!
# Arbitrary finite index words in one reading interval

The bound uses the executed script, with no restriction on the order
of letters or the way pointers cross.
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

theorem script_lt (e : (ω:O)^z=z) (s : Script) :
    ∀ ⦃r : ℕ → O⦄, (∀ i, r i < z) → Script.eval r s < z := by
  have a : IsPrincipal (·+·) z := e ▸ isPrincipal_add_omega0_opow z
  have m : IsPrincipal (·*·) z := by
    have v := isPrincipal_mul_omega0_opow_opow z
    rwa [e,e] at v
  have one := one_lt_omega0.trans_le (epsilon_ge e)
  induction s with
  | nil => exact fun _ _=>zero_lt_one.trans one
  | say p => exact fun _ h=>h p
  | seq s t ih jh => exact fun _ h=>a (ih h) (jh h)
  | loop s t ih jh =>
    intro r h
    have k := jh (r:=fun _=>1) (fun _=>one)
    rw [Script.eval_one] at k
    rw [Script.eval,up,rep_ord]
    exact m (ih h) (((isNormal_opow one_lt_omega0).strictMono k).trans_eq e)

theorem amount_lt (e : (ω:O)^z=z) {r : ℕ → O} (h : ∀ i<d, r i<z) (w : Word) :
    amount r d w < z := by
  apply script_lt e (Script.read d w)
  intro i
  rw [rates]
  split
  · exact h i (by assumption)
  exact one_lt_omega0.trans_le (epsilon_ge e)

theorem window_ready (g : Jumps T F) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (ha : a < zr F (n+1)) (hb : b < rB F a n j)
    (hi : rB F a n j < nextOf (level a F b) a) (hx : x < rB F a n j) :
    ∃ V W ds, Block V a ∧ InPlace (pb T n) (initial V) ∧ Block W b ∧
      InPlace (seqB T V n j) (initial W) ∧ Fits (seqB T V n j) ds (1+x) ∧
      Block (windowTape T (seqB T V n j) V W ds) (sectionAfter F a b x) ∧
      InPlace (pb T (n+1)) (ready (windowTape T (seqB T V n j) V W ds)) := by
  obtain ⟨V,hV,dV⟩ := carries_eps (pb_block g n) ea ha
  obtain ⟨W,hW,dW⟩ := carries_eps (seqB_block g hV n j) eb hb
  obtain ⟨ds,r,h,d⟩ := window_exists g hV dV hW dW ha hi hx
  exact ⟨_,_,_,hV,dV,hW,dW,r,h,d⟩

theorem named_ready (g : Jumps T F) (h : Block X x) (i : InPlace (pb T n) (ready X)) :
    ∃ c, nameChild T (0,c)=some (stem++X) ∧ accepts T (0,c)=true ∧ denotes T (0,c) x := by
  obtain ⟨c,k⟩ := named_of_inplace g _ i
  obtain ⟨acc,_,y,ry,ny,_⟩ := nameChild_sound g k
  rw [hasRankRaw_unique ry h.rank] at ny
  exact ⟨_,k,acc,ny⟩

theorem indices_same_band (g : Jumps T F) (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (lo : zr F n ≤ a) (ha : a < zr F (n+1)) (hb : b < zr F (n+1)) (hx : x < zr F (n+1)) :
    ∃ V W ds, Block V a ∧ Block W b ∧ Fits (pb T n) ds (1+x) ∧
      Block (windowTape T (pb T n) V W ds) (sectionAfter F a b x) ∧
      InPlace (pb T (n+1)) (ready (windowTape T (pb T n) V W ds)) := by
  have hi : zr F (n+1) < nextOf (level a F b) a := by
    rw [zr_succ]
    exact window_lo g.normal g.eps lo (one_lt_omega0.trans_le (epsilon_ge eb))
  obtain ⟨V,W,ds,h,_,k,_,r,p,d⟩ := window_ready g (j:=0) ea eb ha hb hi hx
  rw [seqB_zero] at r p d
  exact ⟨_,_,_,h,k,r,p,d⟩

theorem mixed_indices (g : Jumps T F) {p q : Mixed} {kids : Fin d → Mixed}
    {w : Word} (h : (Mixed.move p q d kids w).legal) (lo : zr F n ≤ p.rank F)
    (ha : p.rank F < zr F (n+1)) (hb : q.rank F < zr F (n+1))
    (hk : ∀ i, (kids i).rank F < zr F (n+1)) :
    ∃ V W ds, Block V (p.rank F) ∧ Block W (q.rank F) ∧
      Block (windowTape T (pb T n) V W ds) ((Mixed.move p q d kids w).rank F) ∧
        InPlace (pb T (n+1)) (ready (windowTape T (pb T n) V W ds)) := by
  obtain ⟨u,v,l,_⟩ := h
  let r := Four.val F ∘ Diagram.fill (.atom 0) (fun i=>(kids i).shape)
  have k : ∀ i<d, r i < zr F (n+1) := by
    intro i e
    simpa only [r,Function.comp_apply,Diagram.fill,dif_pos e,Mixed.rank] using hk ⟨i,e⟩
  rw [Mixed.move_eq (Mixed.exact g q v) (fun i=>Mixed.exact g _ (l i)) w]
  obtain ⟨V,W,ds,h₁,h₂,_,m,t⟩ := indices_same_band g (Mixed.exact g p u).eps
    (Mixed.exact g q v).eps lo ha hb (amount_lt (zr_eps g _) k w)
  exact ⟨V,W,ds,h₁,h₂,m,t⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.script_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.amount_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_ready
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.named_ready
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indices_same_band
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixed_indices
