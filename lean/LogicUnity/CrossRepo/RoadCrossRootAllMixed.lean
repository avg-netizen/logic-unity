import LogicUnity.CrossRepo.RoadCrossRootRecord

/-!
# A translator from any recognized Mixed tape to a name at a specified chain root

Only the input tape and the base step are needed. The recursive compiler takes
the maximum remaining stage after normalization as a sufficient root. Its
representative is available under any higher root as well.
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

def smallTrial (f : NONote) : Trial Pat := ⟨pick f,fun l h=>pick_mono l h⟩

mutual
  def writeExpr (T : ℕ → Pat) : Expr → Trial Result
    | .seed => ret (factorRows,[])
    | .move i u v s => (writeExpr T u).thenDo fun a=>
        (writeExpr T v).thenDo fun b=>
          (writeSum T s).thenDo (record T i a b)
  def writeSum (T : ℕ → Pat) : Cnf → Trial Letters
    | [] => ret ([],[])
    | (none,_)::_ => Trial.fail _
    | (some u,f)::s => (writeExpr T u).thenDo fun a=>
        (smallTrial f).thenDo fun Y=>
          (writeSum T s).thenDo fun t=>ret (putLetter a Y t)
end

mutual
  def lastStage : Expr → ℕ
    | .seed => 0
    | .move i u v s => max i (max (lastStage u) (max (lastStage v) (lastSum s)))
  def lastSum : Cnf → ℕ
    | [] => 0
    | (none,_)::s => lastSum s
    | (some u,_)::s => max (lastStage u) (lastSum s)
end

theorem write_spec_aux (g : Jumps T F) (n m : ℕ) :
    (∀ i (u : Expr), u.wt<m → lastStage u≤n → Printable i u → Clean F u →
      ∃ r, Hits (writeExpr T u) r ∧ Recorded (ceilingRows T n) T F i r (u.val F)) ∧
    (∀ i (s : Cnf), cnfWt s<m → lastSum s≤n → PrintableSum i s → CleanSum F s →
      cnfSorted F s → ∃ r, Hits (writeSum T s) r ∧
        Written (ceilingRows T n) T F i r (cnfVal F s)) := by
  induction m with
  | zero => exact ⟨fun _ _ l=>(Nat.not_lt_zero _ l).elim,fun _ _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l a b c
      cases u with
      | seed =>
        rw [writeExpr]
        exact ⟨_,ret_hits _,recorded_seed g i n⟩
      | move j u v s =>
        rw [Expr.wt] at l
        simp only [lastStage,max_le_iff] at a
        obtain ⟨d,o,e,f⟩ := b
        obtain ⟨r,w,y,t,z⟩ := c
        obtain ⟨A,h₁,g₁⟩ := p j u (by omega) a.2.1 o w
        obtain ⟨B,h₂,g₂⟩ := p j v (by omega) a.2.2.1 e y
        obtain ⟨C,h₃,g₃⟩ := q j s (by omega) a.2.2.2 f t z
        obtain ⟨Y,R,F₁⟩ := record_hits g g₁ g₂ g₃ r a.1 d
        rw [writeExpr]
        exact ⟨Y,h₁.next (h₂.next (h₃.next R)),F₁⟩
    intro i s l a b c d
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rw [writeSum];exact ⟨_,ret_hits _,Written.nil⟩
    · contradiction
    rw [cnfWt] at l
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := p i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pick_total f
    have h : Hits (smallTrial f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := q i s (by omega) a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSum]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),Written.more h₁ r h₂ d⟩

theorem write_spec (g : Jumps T F) (p : Printable i u) (d : Clean F u) :
    ∃ r, Hits (writeExpr T u) r ∧ Recorded (ceilingRows T (lastStage u)) T F i r (u.val F) :=
  (write_spec_aux g (lastStage u) (u.wt+1)).1 i u (by omega) le_rfl p d


def atRoot (T : ℕ → Pat) (n : ℕ) (X : Pat) : Trial ℕ :=
  let ok := fun p : ℕ×ℕ=>decide (nameChild T (n,p.1)=some (stem++X))
  (⟨search ok,fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo fun p=>ret p.1

theorem atRoot_hits (g : Jumps T F) (q : Here (ceilingRows T n) X x) :
    ∃ c, Hits (atRoot T n X) c ∧ nameChild T (n,c)=some (stem++X) := by
  have t : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  obtain ⟨xs,w⟩ := reach_walk (q.path.reaches t)
  have p : stem++X <+: stem++initial X :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨c,k⟩ := located_at g (n:=n) w (k:=(stem++X).length)
    (by simp;omega) (by simp [initial])
  rw [←List.prefix_iff_eq_take.mp p] at k
  have b : nameChild T (n,c)=some (stem++X) := k
  obtain ⟨m,ij,e⟩ := search_halts (p:=fun p : ℕ×ℕ=>
    decide (nameChild T (n,p.1)=some (stem++X))) (i:=(c,0)) (by simp [b])
  exact ⟨ij.1,⟨m,by simp [atRoot,thenDo,e,ret]⟩,of_decide_eq_true (search_some e)⟩

def nameAt (T : ℕ → Pat) (u : Expr) (n : ℕ) :=
  (writeExpr T u).thenDo fun r=>atRoot T n r.1

theorem nameAt_hits (g : Jumps T F) (p : Printable i u) (d : Clean F u)
    (l : lastStage u≤n) :
    ∃ c, Hits (nameAt T u n) c ∧ accepts T (n,c)=true ∧
      denotes T (n,c) (u.val F) ∧ u.val F < height F := by
  obtain ⟨out,r,b⟩ := (write_spec_aux g n (u.wt+1)).1 i u (by omega) l p d
  obtain ⟨c,q,z⟩ := atRoot_hits g b.here
  obtain ⟨a,_,x,e,m,f⟩ := nameChild_sound g z
  rw [hasRankRaw_unique e b.block.rank] at m f
  exact ⟨c,r.next q,a,m,f⟩

def translateExpr (T : ℕ → Pat) (u : Expr) : Trial (ℕ × ℕ) :=
  (nameAt T u (lastStage u)).thenDo fun c=>ret (lastStage u,c)

theorem translateExpr_hits (g : Jumps T F) (p : Printable i u) (d : Clean F u) :
    ∃ ij, Hits (translateExpr T u) ij ∧ ij.1=lastStage u ∧ accepts T ij=true ∧
      denotes T ij (u.val F) ∧ u.val F < height F := by
  obtain ⟨c,q,m,r,k⟩ := nameAt_hits g p d le_rfl
  exact ⟨(_,c),q.next (ret_hits _),rfl,m,r,k⟩


def transMixed (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  (Mixed.Normal.describe (T 5) P).bind fun u=>(translateExpr T u).run fuel

variable {ij kl : ℕ × ℕ}

theorem described_printable (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P=some u) :
    Printable 0 u := by
  obtain ⟨p,r,rfl⟩ := Option.map_eq_some_iff.mp k
  exact form_printable (Mixed.Parse.decoded g.toSegment r).1

theorem transMixed_sound (g : Jumps T F) (k : transMixed T fuel P=some ij) :
    accepts T ij=true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotes T ij x ∧ x<height F := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨v,p,d,_⟩ := Mixed.Normal.describe_in g r
  obtain ⟨j,a,_,t,b,c⟩ := translateExpr_hits g (described_printable g r) d
  obtain rfl := trial_value a m
  exact ⟨t,v,_,p,b,c⟩

theorem transMixed_mono (l : fuel≤fuel') (k : transMixed T fuel P=some ij) :
    transMixed T fuel' P=some ij := by
  obtain ⟨u,r,h⟩ := Option.bind_eq_some_iff.mp k
  exact Option.bind_eq_some_iff.mpr ⟨u,r,(translateExpr T u).stays l h⟩

theorem transMixed_described (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P=some u) :
    ∃ fuel ij, transMixed T fuel P=some ij ∧ ij.1=lastStage u ∧ denotes T ij (u.val F) := by
  obtain ⟨ij,⟨n,e⟩,a,_,v,_⟩ := translateExpr_hits g (described_printable g k)
    (Mixed.Normal.describe_in g k).2.2.1
  exact ⟨n,ij,Option.bind_eq_some_iff.mpr ⟨u,k,e⟩,a,v⟩

theorem transMixed_total (g : Jumps T F) (v : p.legal) :
    ∃ fuel ij, transMixed T fuel (p.tape T)=some ij ∧ ij.1=lastStage (form p) ∧
      denotes T ij (p.rank F) := by
  obtain ⟨k,ij,c,a,d⟩ := transMixed_described g (describe_out g v)
  rw [(form_data g p).2.2] at d
  exact ⟨k,ij,c,a,d⟩

theorem transMixed_domain (g : Jumps T F) :
    (∃ fuel ij, transMixed T fuel P=some ij) ↔ (Mixed.Normal.describe (T 5) P).isSome=true := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨u,r,_⟩ := Option.bind_eq_some_iff.mp k
    exact Option.isSome_iff_exists.mpr ⟨u,r⟩
  intro k
  obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨n,ij,c,_⟩ := transMixed_described g r
  exact ⟨n,ij,c⟩

theorem transMixed_cmp (g : Jumps T F) (t : transMixed T fuel P=some ij)
    (r : HasRankRaw P x) (k : denotes T kl y) : (cmpName T kl ij).Compares y x := by
  obtain ⟨_,_,z,s,q,_⟩ := transMixed_sound g t
  rw [←hasRankRaw_unique r s] at q
  exact cmpName_spec g q kl y k

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.write_spec_aux
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.write_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.atRoot_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nameAt_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.translateExpr_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.described_printable
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_described
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transMixed_cmp
