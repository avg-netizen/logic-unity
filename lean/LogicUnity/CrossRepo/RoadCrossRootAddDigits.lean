import LogicUnity.CrossRepo.RoadCrossRootSumNormal

/-!
# An executable decomposition of any accepted name and addition of its digits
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

theorem equal_names (g : Jumps T F) (u : denotes T ij x) (v : denotes T kl y) :
    cmpName T ij kl=.eq ↔ x=y := by
  have h := cmpName_spec g v _ _ u
  cases e : cmpName T ij kl with
  | lt =>
    rw [e] at h
    exact iff_of_false (by decide) (show x<y from h).ne
  | eq => rw [e] at h;exact iff_of_true rfl h
  | gt =>
    rw [e] at h
    exact iff_of_false (by decide) (show y<x from h).ne'

theorem certifies_ok (g : Jumps T F) (u : denotes T ij x) (h : certifies T n ij kl=true) :
    Fits (ceilingRows T n) (parseTerms (unpackTerms kl.1)) x ∧
      NonemptyDigits (parseTerms (unpackTerms kl.1)) := by
  simp only [certifies,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h,e⟩,d⟩ := h
  obtain ⟨y,r,p⟩ := terms_ok (ceiling_block (support g n)) h
  have v : denotes T (n,kl.2) y := childAt_names e r.body.rank
  rw [(equal_names g u v).mp d]
  exact ⟨r,p⟩

theorem findTerms_hits (g : Jumps T F) (v : denotes T ij x) (l : x < ceilingAt (stage F n)) :
    ∃ ds, Hits (findTerms T n ij) ds ∧ Fits (ceilingRows T n) ds x ∧ NonemptyDigits ds := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  obtain ⟨ds,d,p⟩ := digits_positive h l
  obtain ⟨rs,b,k⟩ := terms_complete h d p
  obtain ⟨c,w,u⟩ := d.name g
  have e : certifies T n ij (Encodable.encode rs,c)=true := by
    simp [certifies,unpackTerms_encode,k,b,w,(equal_names g v u).mpr rfl]
  obtain ⟨f,j,t⟩ := search_halts e
  exact ⟨_,⟨f,by simp [findTerms,thenDo,t,ret]⟩,certifies_ok g v (search_some t)⟩

theorem fits_piece (p : Block X x) (d : Fits X ds a) (k : ℕ) :
    x*(k:O)+a < x*ω := by
  have t := (isNormal_add_right (x*(k:O))).strictMono (d.lt p)
  rw [←mul_add_one,←Nat.cast_succ] at t
  exact t.trans ((isNormal_mul_right p.positive).strictMono (natCast_lt_omega0 _))

theorem cut_piece (p : Block X x) (l : z<x) (n : ℕ) (b : 0<n) (y : O) :
    z+(x*(n:O)+y)=x*(n:O)+y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have d : z+x=x := by
    obtain ⟨ξ,rfl⟩ := (RankLinked.ofBlock p).power
    exact add_omega0_opow l
  rw [show m.succ=1+m by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
    ←add_assoc,←add_assoc,d]

def joinTerms : Digits → Digits → Trial Digits
  | [],t => ret t
  | d::ds,[] => ret (d::ds)
  | (X,k)::ds,(Y,j)::t =>
    if X=Y then ret ((X,k+j)::t) else
      (lessTrial X Y).thenDo fun low=>
        if low then ret ((Y,j)::t)
        else (joinTerms ds ((Y,j)::t)).thenDo fun v=>ret ((X,k)::v)

theorem joinTerms_hits (h : Block B z) (r : Fits B ds₁ a) (s : Fits B ds₂ b)
    (pos : NonemptyDigits ds₂) :
    ∃ ds, Hits (joinTerms ds₁ ds₂) ds ∧ Fits B ds (a+b) := by
  induction r generalizing ds₂ b z with
  | nil B =>
    rw [zero_add,joinTerms]
    exact ⟨_,ret_hits _,s⟩
  | @cons B X x a k ds p i r ih =>
    cases s with
    | nil =>
      rw [add_zero,joinTerms]
      exact ⟨_,ret_hits _,.cons p i r⟩
    | @cons _ Y y b j t q l s =>
      have n : 0<j := pos (Y,j) List.mem_cons_self
      have v : Here B X x := ⟨p,i⟩
      have w : Here B Y y := ⟨q,l⟩
      rw [joinTerms]
      rcases lt_trichotomy x y with o|rfl|o
      · have ne : X≠Y := by rintro rfl;exact o.ne (hasRankRaw_unique p.rank q.rank)
        rw [if_neg ne,cut_piece q ((fits_piece p r k).trans_le (block_omega p q o)) j n]
        exact ⟨_,(less_yes h v w o).next (ret_hits _),.cons q l s⟩
      · obtain rfl := v.same h w
        rw [if_pos rfl,add_assoc,cut_piece q (r.lt p) j n,←add_assoc,←mul_add,←Nat.cast_add]
        exact ⟨_,ret_hits _,.cons q l s⟩
      have ne : X≠Y := by rintro rfl;exact o.ne (hasRankRaw_unique q.rank p.rank)
      obtain ⟨A,d,e⟩ := ih p (.cons (k:=j) q (w.below h v o) s) pos
      rw [if_neg ne,add_assoc]
      refine ⟨_,(less_no h v w o.le).next ?_,.cons p i e⟩
      exact d.next (ret_hits _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.equal_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.certifies_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.findTerms_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fits_piece
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.cut_piece
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.joinTerms_hits
