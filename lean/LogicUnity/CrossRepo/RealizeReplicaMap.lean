import LogicUnity.CrossRepo.RealizeBranchSquare

/-!
# Periodic extension of a finite comparison

Every E round doubles the length of a copied band. An old band of
length r can be replaced by one of length t. There is a unique map of
the infinite position streams agreeing through the first band and
intertwining those translations. It is executable and functorial.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

def repeatMap (a r t : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if x < a then f x else f (a + (x-a)%r) + (x-a)/r*t

structure Band (a r t : ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < r
  mono : StrictMono f
  slide : ∀ x ≥ a, f (x+r) = f x + t

theorem repeat_step (p : 0 < r) (f : ℕ → ℕ) (a t : ℕ) (x : ℕ) (h : a ≤ x) :
    repeatMap a r t f (x+r) = repeatMap a r t f x + t := by
  rw [repeatMap,repeatMap,if_neg (by omega),if_neg (by omega),
    show x+r-a = x-a+r by omega,Nat.add_mod_right,Nat.add_div_right _ p,Nat.add_mul,one_mul,
    Nat.add_assoc]

theorem repeat_initial (p : 0 < r) (e : f (a+r) = f a+t) (x : ℕ) (h : x ≤ a+r) :
    repeatMap a r t f x = f x := by
  by_cases b : x < a
  · exact if_pos b
  rw [repeatMap,if_neg b]
  rcases h.eq_or_lt with l|l
  · subst x
    rw [Nat.add_sub_cancel_left,Nat.mod_self,Nat.div_self p,one_mul,Nat.add_zero,e]
  rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega),Nat.add_sub_of_le (by omega),
    Nat.zero_mul,Nat.add_zero]

theorem repeat_band (p : 0 < r) (m : StrictMono f) (e : f (a+r) = f a+t) :
    Band a r t (repeatMap a r t f) := by
  refine ⟨p,strictMono_nat_of_lt_succ ?_,repeat_step p f a t⟩
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases z : x < a+r
    · rw [repeat_initial p e _ z.le,repeat_initial p e _ z]
      exact m (Nat.lt_succ_self _)
    have r1 := repeat_step p f a t (x-r) (by omega)
    have r2 := repeat_step p f a t (x-r+1) (by omega)
    rw [show x-r+r=x by omega] at r1
    rw [show x-r+1+r=x+1 by omega] at r2
    rw [r1,r2]
    exact Nat.add_lt_add_right (ih (x-r) (by omega)) _

namespace Band
variable (h : Band a r t f)

theorem many (h : Band a r t f) (x : ℕ) (l : a ≤ x) (q : ℕ) :
    f (x+q*r) = f x + q*t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,h.slide _ (by omega),ih,Nat.add_assoc]

theorem end_pos (h : Band a r t f) : 0 < t := by
  have e := h.slide a le_rfl
  have m := h.mono (show a < a+r by have := h.pos;omega)
  omega

theorem twice (h : Band a r t f) : Band a (r+r) (t+t) f := by
  refine ⟨by have := h.pos;omega,h.mono,fun x l => ?_⟩
  rw [←Nat.add_assoc,h.slide _ (by omega),h.slide _ l,Nat.add_assoc]

theorem unique (h : Band a r t f) (g : ℕ → ℕ) (same : ∀ i ≤ a+r, f i = g i) :
    f = repeatMap a r t g := by
  funext x
  by_cases b : x < a
  · rw [repeatMap,if_pos b,same x (by omega)]
  have p := h.pos
  have l := Nat.mod_lt (x-a) p
  have w := h.many (a+(x-a)%r) (by omega) ((x-a)/r)
  rw [show a+(x-a)%r+(x-a)/r*r = x by
    rw [Nat.add_assoc,Nat.mul_comm _ r,Nat.mod_add_div];omega] at w
  rw [repeatMap,if_neg b,w,same _ (by omega)]

theorem comp (h : Band a r t f) (k : Band (f a) t u g) :
    Band a r u (g ∘ f) :=
  ⟨h.pos,k.mono.comp h.mono,fun x l => by
    rw [Function.comp_apply,h.slide x l,k.slide _ (h.mono.monotone l),Function.comp_apply]⟩

theorem id (a r : ℕ) (p : 0 < r) : Band a r r _root_.id :=
  ⟨p,strictMono_id,fun _ _ => rfl⟩

end Band

theorem repeat_comp (p : 0 < r) (mf : StrictMono f) (mg : StrictMono g)
    (e : f (a+r) = f a+t) (w : g (f a+t) = g (f a)+u) :
    repeatMap (f a) t u g ∘ repeatMap a r t f = repeatMap a r u (g ∘ f) := by
  have b := repeat_band p mf e
  have k := repeat_band b.end_pos mg w
  have j := repeat_initial p e a (by omega)
  have c : Band (repeatMap a r t f a) t u (repeatMap (f a) t u g) := by rw [j];exact k
  apply (b.comp c).unique
  intro x l
  have le := (mf.monotone l).trans_eq e
  rw [Function.comp_apply,repeat_initial p e _ l,repeat_initial b.end_pos w _ le]
  rfl

theorem repeat_id (a r : ℕ) (p : 0 < r) : repeatMap a r r id = id :=
  ((Band.id a r p).unique id (fun _ _ => rfl)).symm


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.repeat_step
#print axioms LogicUnity.CrossRepo.RealizeReplica.repeat_initial
#print axioms LogicUnity.CrossRepo.RealizeReplica.repeat_band
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.many
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.twice
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.unique
#print axioms LogicUnity.CrossRepo.RealizeReplica.repeat_comp
#print axioms LogicUnity.CrossRepo.RealizeReplica.repeat_id
