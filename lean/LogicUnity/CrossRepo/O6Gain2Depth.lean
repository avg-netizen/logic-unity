import LogicUnity.CrossRepo.O6Gain2Cost

/-! Both depth recursions share the same rank law. The depth parameter
costs only an old coefficient at a fixed scale. -/
namespace LogicUnity.CrossRepo.O6Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep pit pdeep_zero pdeep_succ pdeep_limit)
open scoped Ordinal
variable {a b p q c : O} {F t u k : Op} {S : Transformer}

abbrev Device := Transformer → Transformer

def Local (k : Op) := ∀ {p c : O}, c ≤ p → Trace p (block k c)

def Runs (k : Op) (c : O) (D : Device) := ∀ ⦃p : O⦄ ⦃t : Op⦄ ⦃S : Transformer⦄,
    c ≤ p → Code p t → Rank p t S → Rank p (fun a => t a + block k c a) (D S)

theorem rank_sup {ι : Type*} [Small.{0} ι] {T : ι → Transformer} {U : Transformer}
    (v : Code p t) (w : Code p u) (d : ∀ i, Rank p t (T i))
    (lt : ∀ {a}, E a → p < a → t a < u a)
    (eq : ∀ g x, U g x = ⨆ i, T i g x) : Rank p u U := by
  intro q F g l f r a e qa H x xa
  rw [eq]
  exact sup_bound f r v (w.up l) d e qa (l.trans_lt qa) H (lt e (l.trans_lt qa)) x xa

theorem block_strict (k : Op) (a : O) (h : c < b) : block k c a < block k b a := by
  rw [block_eq,block_eq]
  apply (isNormal_mul_right (bpos k a)).strictMono
  simp only [←Order.succ_eq_add_one]
  exact Order.succ_lt_succ (Order.succ_lt_succ h)

theorem Runs.more {D : Device} (d : Runs k c D) (l : Local k) (h : c < b) : Runs k b D := by
  intro p t S bp v r
  exact rank_raise (v.add (l (h.le.trans bp))) (v.add (l bp)) (d (h.le.trans bp) v r)
    (fun _ _ => (isNormal_add_right _).strictMono (block_strict k _ h))

noncomputable def width (i : O) : O := ω^(i+1)+1

theorem width_small (e : E a) (h : b < a) : width b < a :=
  plus e (pow e (plus e h (big e))) (big e)

theorem coeff_lt (i : O) (n : ℕ) : (width i+1+1)*(n:O) < (ω:O)^(i+1+1) := by
  let w := (ω:O)^(i+1)
  have pos : 0 < w := opow_pos _ omega0_pos
  have one : 1 ≤ w := Order.one_le_iff_pos.mpr pos
  have j : (width i+1+1) ≤ w*(1+1+1+1) := by
    rw [mul_add,mul_add,mul_add,mul_one]
    exact add_le_add (add_le_add (add_le_add le_rfl one) one) one
  refine (mul_le_mul_left j _).trans_lt ?_
  rw [mul_assoc,opow_add_one]
  apply (isNormal_mul_right pos).strictMono
  convert natCast_lt_omega0 (4*n) using 1
  norm_num

theorem Runs.chain {D : Device} (i : O) (d : Runs k (width i) D) (l : Local k)
    (v : Code p t) (r : Rank p t S) (wp : ω^(i+1+1) ≤ p) (n : ℕ) :
    Rank p (fun a => t a + block k (ω^(i+1+1)) a) (D^[n] S) := by
  have j : width i ≤ p := by
    unfold width
    rw [←Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))).trans wp
  have chain (m : ℕ) : Code p (fun a => t a + block k (width i) a * (m:O)) ∧
      Rank p (fun a => t a + block k (width i) a * (m:O)) (D^[m] S) := by
    induction m with
    | zero => simpa using And.intro v r
    | succ m ih =>
      simp only [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
      exact ⟨ih.1.add (l j),d j ih.1 ih.2⟩
  refine rank_raise (chain n).1 (v.add (l wp)) (chain n).2 (fun {a} _ _ => ?_)
  apply (isNormal_add_right _).strictMono
  rw [block_eq,mul_assoc,block_eq]
  exact (isNormal_mul_right (bpos k a)).strictMono ((coeff_lt i n).trans_le
    (le_self_add.trans le_self_add))

theorem depth_rank (l : Local k) (D : O → Device) (zero : Runs k 0 (D 0))
    (step : ∀ i S g x, D (i+1) S g x = ⨆ n : ℕ, (D i)^[n+1] S g x)
    (lim : ∀ i, IsSuccLimit i → ∀ S g x, D i S g x = ⨆ j : Set.Iio i, D j.1 S g x)
    (i : O) : Runs k (width i) (D i) := by
  induction i using Ordinal.limitRecOn with
  | zero => exact zero.more l (zero_lt_one.trans_le le_add_self)
  | add_one i ih =>
    intro p t S wp v r
    have cp : ω^(i+1+1) ≤ p := le_self_add.trans wp
    exact rank_sup (T := fun n : ℕ => (D i)^[n+1] S) (v.add (l cp)) (v.add (l wp))
      (fun n => ih.chain i l v r cp (n+1))
      (fun _ _ => (isNormal_add_right _).strictMono (block_strict _ _ (lt_add_one _))) (step i S)
  | limit i li ih =>
    intro p t S wp v r
    have cp : ω^(i+1) ≤ p := le_self_add.trans wp
    refine rank_sup (T := fun j : Set.Iio i => D j.1 S) (v.add (l cp)) (v.add (l wp))
      (fun j => ?_) (fun _ _ => (isNormal_add_right _).strictMono (block_strict _ _ (lt_add_one _)))
      (lim i li S)
    have h : width j.1 ≤ (ω:O)^i := by
      unfold width
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (li.add_one_lt j.2))
    exact ((ih j.1 j.2).more l (h.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_add_one _)))) cp v r

theorem unitLocal : Local (fun _ => 0) := by
  intro p c cp
  have eq : block (fun _ => 0) c = fun _ => c+1+1 := by
    funext a; simp [block_eq,R]
  rw [eq]
  -- A coefficient at scale one must itself be old. Enlarge the floor for constants.
  refine ⟨fun e h => (plus e (plus e (cp.trans_lt h) (big e)) (big e)).trans (nxL _),?_⟩
  intro a e h
  exact ⟨{c+1+1},by simp,by simp,fun _ _ w _ _ =>
    (w _ (by simp) (plus e (plus e (cp.trans_lt h) (big e)) (big e))).ge⟩

theorem deep_rank (i : O) : Runs (fun _ => 0) (width i) (fun S => deepStem i S 0) := by
  apply depth_rank unitLocal (fun i S => deepStem i S 0) _ _ _ i
  · intro p t S h v r
    simp only [deepStem_zero]
    exact cp_rank v (v.add (unitLocal h)) r (fun _ _ => lt_add_of_pos_right _
      (zero_lt_one.trans_le (by simp [block,R]))) h
  · intro i S g x
    rw [deepStem_succ]
    rfl
  · intro i li S g x
    exact deepStem_limit li _ _ _ _

theorem point_rank {M : Map} (l : Local k) (h : Runs k 0 (fun S => M S (fun _ => 0)))
    (i : O) : Runs k (width i) (fun S => pdeep i M S (fun _ => 0)) := by
  apply depth_rank l (fun i S => pdeep i M S (fun _ => 0)) _ _ _ i
  · rw [pdeep_zero]; exact h
  · intro i S g x
    rw [pdeep_succ]
    rfl
  · intro i li S g x
    exact pdeep_limit li _ _ _ _ _

#print axioms depth_rank
#print axioms deep_rank
#print axioms point_rank
end LogicUnity.CrossRepo.O6Gain2
