import LogicUnity.CrossRepo.RoadCrossRootSumBody

/-!
# Reaching the literal sum tape, with verifiable finite decompositions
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

theorem repeat_window (v : Block V a) (k : ℕ) :
    Reaches (stem++initial V) (base++reps (Above.leaf++V) (k+1)) := by
  let D := Above.leaf++V
  have pos : 0<D.length := by simp [D,Above.leaf]
  have b := v.powered
  have bd := valid_suffix_bounds b.ok rfl (show base.length+1=3 by decide)
  have eqN : stem ++ initial V=(base++D)++[nodeRow 3 (slot V)] := by
    simp only [stem,initial,D,List.append_assoc]
  have tag : Raw.case (stem++initial V)=.limit := by rw [eqN];exact case_node D 3 _
  have q : rawStep (stem++initial V) k=some (base++reps D (2^(k+1))) := by
    rw [rawStep,tag,eqN]
    simpa only [reps,layout_copies 3 D pos bd] using
      (E_suffix (U:=base) (B:=D) (h:=3) rfl le_rfl pos bd (slot V) (k+1))
  exact (Reaches.call ⟨_,q⟩).trans (reach_pre (v.first.root.child q)
    ((List.prefix_append_right_inj _).mpr (copies_mono (Nat.lt_two_pow_self (n:=k+1)).le 3 D))
    (by rw [List.length_append,show base.length=2 from rfl];omega))

theorem stack_prefix {N : Pat} (d : U <+: N) (lt : U.length<N.length) (V : Pat) :
    Above.stack V U <+: Above.stack V N ∧
      (Above.stack V U).length<(Above.stack V N).length := by
  obtain ⟨Y,rfl⟩ := d
  constructor
  · simp only [Above.stack,Lift,List.map_append,←List.append_assoc]
    exact List.prefix_append ..
  simp only [Above.stack,Lift,List.length_append,List.length_map] at lt ⊢
  omega

theorem Fits.room (d : Fits B ds x) (h : Block B z) :
    ∃ V, Reaches (stem++B) (base++V) ∧ sumRows ds <+: V ∧ (sumRows ds).length<V.length := by
  induction d generalizing z with
  | nil B =>
    refine ⟨Above.leaf++B,?_,List.nil_prefix,by simp [sumRows,Above.leaf]⟩
    rw [←List.append_assoc];exact .refl _
  | @cons B X x y k ds v i r ih =>
    obtain ⟨V,c,p,l⟩ := ih v
    let U := reps (Above.leaf++X) k
    have u : Body U (x*(k:O)) := (Body.ofBlock v).reps k
    refine ⟨_,?_,stack_prefix p l U⟩
    have t := (i.reaches h).trans (repeat_window v k)
    rw [reps_next] at t
    exact t.trans (lift_reach u c (D:=Above.leaf++X) (List.append_assoc ..)
      v.root.valid v.powered.iso)

theorem Fits.name (d : Fits (ceilingRows T n) ds x) (g : Jumps T F) :
    ∃ c, nameChild T (n,c)=some (base++sumRows ds) ∧ denotes T (n,c) x := by
  obtain ⟨V,t,p,l⟩ := d.room (ceiling_block (support g n))
  obtain ⟨xs,w⟩ := reach_walk t
  obtain ⟨c,r⟩ := located_at g (n:=n) w (k:=(base++sumRows ds).length)
    (by rw [List.length_append,show base.length=2 from rfl];omega)
    (by rw [List.length_append,List.length_append];omega)
  have pr := (List.prefix_append_right_inj base).mpr p
  rw [←List.prefix_iff_eq_take.mp pr] at r
  exact ⟨c,r,childAt_names r d.body.rank⟩


theorem digits_positive (b₀ : Block B b) (l : x<b) :
    ∃ ds, Fits B ds x ∧ NonemptyDigits ds := by
  induction x using WellFoundedLT.induction generalizing B b with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl|nz
    · exact ⟨[],.nil _,by simp [NonemptyDigits]⟩
    let q : O := (ω:O)^(Ordinal.log ω x)
    have e : q < b := (opow_log_le_self _ nz).trans_lt l
    obtain ⟨X,h,d⟩ := carries b₀ e
    have p : q≠0 := (opow_pos _ omega0_pos).ne'
    obtain ⟨t,a,v⟩ := ih (x%q) (mod_opow_log_lt_self _ nz) h (Ordinal.mod_lt x p)
    obtain ⟨k,r⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have eq : q * (k:O) + x%q = x := by rw [←r];exact Ordinal.div_add_mod x q
    have pos : 0<k := by
      have w := div_opow_log_pos (ω:O) nz
      rw [r] at w
      exact_mod_cast w
    exact ⟨(X,k)::t,eq ▸ Fits.cons (k:=k) h d a,by intro u g;rcases List.mem_cons.mp g with rfl|h;exact pos;exact v _ h⟩

def formOK (t : Row×ℕ) : Bool :=
  (t.1.all (3≤·) && decide (t.2+3 ≤ t.1.length)) ||
    (decide (t=([0,1,2]++t.1.drop 3,3)) && decide ((t.1.drop 3).length=3) &&
      (t.1.drop 3).all (3≤·))

theorem formOK_iff : formOK t=true ↔ Form t := by
  simp only [formOK,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h|⟨⟨a,b⟩,k⟩)
    · exact .upper h
    rw [a];exact Form.link b k
  intro h
  cases h with
  | upper a => exact .inl a
  | @link w r h => exact .inr ⟨⟨rfl,r⟩,h⟩

def testDigit (B X : Pat) (i : ℕ) : Bool :=
  X.all formOK && decide (walk rawStep (stem++B) (pathOf i)=some (stem++initial X))

theorem testDigit_ok (p : Block B b) (h : testDigit B X i=true) :
    ∃ x, Here B X x := by
  obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
  have r := walk_reach (of_decide_eq_true w)
  have q := p.root.reached r
  obtain ⟨x,d⟩ := q.ranked
  have l : Linked X := fun t h=>formOK_iff.mp (List.all_eq_true.mp u _ h)
  have e : Block (initial X) x :=
    ⟨l.node le_rfl (by rw [slot_eq];omega),q,d⟩
  obtain ⟨y,v,_⟩ := e.prefix
  exact ⟨y,v,inplace_complete _ (raw_calls_accessible p.rank) p (.refl _) e.linked r⟩

theorem testDigit_complete (p : Block B b) (d : Here B X x) :
    ∃ i, testDigit B X i=true := by
  obtain ⟨xs,w⟩ := reach_walk (d.path.reaches p)
  refine ⟨number xs,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact List.all_eq_true.mpr (fun t h=>formOK_iff.mpr (d.block.linked _ h))
  simp [path_number,w]


abbrev Evidence := List (Pat × ℕ × ℕ)

def parseTerms : Evidence → Digits
  | [] => []
  | (X,k,_)::t => (X,k)::parseTerms t

def checkTerms : Pat → Evidence → Bool
  | _,[] => true
  | B,(X,k,i)::t => decide (0<k) && testDigit B X i && checkTerms X t

theorem terms_ok (p : Block B b) {rs : Evidence} (h : checkTerms B rs=true) :
    ∃ x, Fits B (parseTerms rs) x ∧ NonemptyDigits (parseTerms rs) := by
  induction rs generalizing B b with
  | nil => exact ⟨0,.nil _,by simp [parseTerms,NonemptyDigits]⟩
  | cons hd rs ih =>
    obtain ⟨X,k,i⟩ := hd
    simp only [checkTerms,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,v,d⟩ := testDigit_ok p h.1.2
    obtain ⟨_,t,s⟩ := ih v h.2
    rw [parseTerms]
    refine ⟨_,.cons v d t,?_⟩
    intro r u
    rcases List.mem_cons.mp u with rfl|l
    · exact h.1.1
    exact s _ l

theorem terms_complete (p : Block B b) (h : Fits B ds x) (d : NonemptyDigits ds) :
    ∃ rs, checkTerms B rs=true ∧ parseTerms rs=ds := by
  induction h generalizing b with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons B X x y k ds v r t ih =>
    obtain ⟨i,w⟩ := testDigit_complete p (show Here B X x from ⟨v,r⟩)
    obtain ⟨rs,g,l⟩ := ih v (fun a h=>d a (List.mem_cons_of_mem _ h))
    have o : 0<k := d (X,k) List.mem_cons_self
    exact ⟨(X,k,i)::rs,by simp [checkTerms,o,w,g],by rw [parseTerms,l]⟩

def unpackTerms (k : ℕ) : Evidence := (Encodable.decode k : Option Evidence).getD []

theorem unpackTerms_encode (rs : Evidence) : unpackTerms (Encodable.encode rs)=rs := by
  rw [unpackTerms,Encodable.encodek];rfl

def certifies (T : ℕ → Pat) (n : ℕ) (ij p : ℕ × ℕ) : Bool :=
  let rs := unpackTerms p.1
  checkTerms (ceilingRows T n) rs &&
  decide (nameChild T (n,p.2)=some (base++sumRows (parseTerms rs))) &&
  decide (cmpName T ij (n,p.2)=.eq)

def findTerms (T : ℕ → Pat) (n : ℕ) (ij : ℕ×ℕ) : Trial Digits :=
  (⟨search (certifies T n ij),fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo
    fun p=>ret (parseTerms (unpackTerms p.1))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.repeat_window
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.stack_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.room
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.digits_positive
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.formOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.testDigit_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.testDigit_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.terms_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.terms_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.unpackTerms_encode
