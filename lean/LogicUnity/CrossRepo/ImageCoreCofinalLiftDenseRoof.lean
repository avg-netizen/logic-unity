import LogicUnity.CrossRepo.ImageCoreCofinalLiftActiveRows

/-!
# One finite positive test forces every finite depth at one head

When pins into a roof accumulate there, their heads supply
separated active rows. Accumulation itself is forced by a single
additional triple starting at the roof with a point strictly
between its pivot and its end.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


theorem pin_lower_triple (h : Fact [a,b,z] 1) (v : Pin p z) (l : b < p) :
    Fact [a,b,p] 1 :=
  (v.terminal (F:={a,b}) (by simp [l,(triple_shape h).1.trans l])
    (xs:=[a,b]) (l:=1) ⟨by simp,h⟩).2

theorem not_sparse_later (v : ¬Sparse z) (m : x < z) :
    ∃ t, x < t ∧ t < z ∧ Pin t z := by
  obtain ⟨t,l,u,p⟩ := not_sparse_iff.mp v {x} (by simpa)
  exact ⟨t,u _ (Finset.mem_singleton_self _),l,p⟩

theorem not_sparse_no_prev (v : ¬Sparse z) (x : Ω) : ¬x ⋖ z :=
  fun e => v (sparse_covBy e)

theorem not_sparse_rows (reg : Reg Ω) (v : ¬Sparse z) (h : Fact [a,b,z] 1) (n : ℕ) :
    ∃ q < z, ActiveRows a b n q := by
  induction n with
  | zero => exact ⟨b,(triple_shape h).2,trivial⟩
  | succ n ih =>
    obtain ⟨q,l,k⟩ := ih
    obtain ⟨x,m,e,s⟩ := not_sparse_later v (max_lt (triple_shape h).2 l)
    obtain ⟨y,t,i,u⟩ := not_sparse_later v e
    have row := pin_lower_triple h s (max_lt_iff.mp m).1
    have w := cov_step reg y
    have r : stepUp reg y < z := (le_of_not_gt (fun a => w.2 i a)).lt_of_ne
      (fun a => not_sparse_no_prev v y (a ▸ w))
    obtain ⟨p,g,j,_⟩ := not_sparse_later v r
    exact ⟨p,j,x,y,_,row,(s.tree u t).at_succ w,g,k.mono (max_lt_iff.mp m).2.le⟩

theorem not_sparse_depths (reg : Reg Ω) (v : ¬Sparse z) (h : Fact [a,b,z] 1) :
    Wide reg a b ∧ AllDepths reg a := by
  refine ⟨Wide.some reg h (crest_le (run_below reg (triple_shape h).2
    (not_sparse_no_prev v))),?_⟩
  intro n
  obtain ⟨_,_,m⟩ := not_sparse_rows reg v h (n+1)
  exact m.depth reg

def DenseRoof (a b : Ω) :=
  ∃ x y z t, Fact [a,b,x] 1 ∧ Fact [x,y,z] 1 ∧ y < t ∧ t < z

theorem DenseRoof.depths (reg : Reg Ω) (h : DenseRoof a b) :
    Wide reg a b ∧ AllDepths reg a := by
  obtain ⟨x,y,z,t,u,v,l,m⟩ := h
  exact not_sparse_depths reg (fun k => (k.triple_covBy v).2 l m) u

theorem DenseRoof.test (v : DenseRoof a b) :
    ∃ F : Finset Ω, a ∈ F ∧ b ∈ F ∧ (∀ t ∈ F, a ≤ t) ∧
      ∀ f, PosCopy d F f → DenseRoof (f a) (f b) := by
  obtain ⟨x,y,z,t,u,w,l,k⟩ := v
  obtain ⟨ab,bx⟩ := triple_shape u
  obtain ⟨xy,yz⟩ := triple_shape w
  have ax := ab.trans bx
  have ay := ax.trans xy
  refine ⟨{a,b,x,y,z,t},by simp,by simp,by simp [ab.le,ax.le,ay.le,(ay.trans yz).le,
    (ay.trans l).le],?_⟩
  intro f p
  exact ⟨f x,f y,f z,f t,p.2.2 [a,b,x] 1 (by simp) u,p.2.2 [x,y,z] 1 (by simp) w,
    p.1 _ (by simp) _ (by simp) l,p.1 _ (by simp) _ (by simp) k⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.not_sparse_rows
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.not_sparse_depths
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.DenseRoof.depths
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.DenseRoof.test

