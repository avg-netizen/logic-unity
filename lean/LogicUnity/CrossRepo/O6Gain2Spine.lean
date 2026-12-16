import LogicUnity.CrossRepo.O6Gain2Depth

/-! The cost of a spine of length j in transformer rank is bounded by
 two copies of a^(j+2). -/
namespace LogicUnity.CrossRepo.O6Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA (Delta)
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep hd)
open LogicUnity.CrossRepo.Gain2CalibNest (H H_zero H_succ sp sp_succ Z)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (incq evq)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop)
open LogicUnity.CrossRepo.TransfinitePowers (kx px)
open scoped Ordinal
variable {a b p q c : O} {F t u k : Op} {S : Transformer}

noncomputable def key (j : ℕ) (a : O) := kx a ((j:O)+1)

theorem key_small (e : E a) (j : ℕ) : (j:O)+1 < a :=
  plus e ((natCast_lt_omega0 j).trans (omega_lt_of_epsilon e)) (big e)

theorem key_scale (j : ℕ) : Scale 0 (key j) := by
  refine ⟨fun e _ => ⟨le_self_add,TransfinitePowers.kx_inside hQ e (key_small e j)⟩,?_⟩
  intro a e _
  obtain ⟨S,_,m,l,_,g⟩ := TransfinitePowers.power_trace hQ e (key_small e j)
  have one : (1:O) ≤ (j:O)+1 := le_add_self
  refine ⟨S,m,fun x hx => (l _ hx).trans (add_le_add_right ?_ _),
    fun f d w ef _ => g f d w ef (key_small ef j)⟩
  exact (TransfinitePowers.tip_lt_px e one ((powerTail_le _).trans_lt (key_small e j))).le

theorem key_local (j : ℕ) : Local (key j) := by
  intro p c cp
  exact ((key_scale j).up zero_le).trace cp

theorem key_step (e : E a) (j : ℕ) : R (key (j+1)) a = R (key j) a*a := by
  unfold R key
  rw [Nat.cast_succ]
  exact TransfinitePowers.px_succ e _

theorem key_lt (e : E a) (j : ℕ) : R (key j) a < a^ω := by
  change px a _ < _
  rw [TransfinitePowers.px_eq_opow e]
  apply (isNormal_opow (big e)).strictMono
  have ad := isPrincipal_add_omega0_opow (1:O)
  rw [opow_one] at ad
  exact ad one_lt_omega0 (ad (natCast_lt_omega0 _) one_lt_omega0)

theorem rank_point {T : O → Device} (l : Local k)
    (d : ∀ i, Runs k (width i) (T i)) (v : Code p t) (r : Rank p t S)
    (w : Code p u) (j : ∀ {a}, E a → p < a → t a + R k a*a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (spend F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    T i S g x < a := by
  let m := max q (width i)
  have qm : q ≤ m := le_max_left _ _
  have pm := pq.trans qm
  have im : width i ≤ m := le_max_right _ _
  have wi := width_small e ia
  have ma := max_lt qa wi
  have lt : t a + block k (width i) a < u a := ((isNormal_add_right _).strictMono
    (block_lt _ _ (plus e (plus e wi (big e)) (big e)))).trans_le (j e (pq.trans_lt qa))
  exact d i im (v.up pm) (r.up pm) le_rfl (f.up qm) (s.up qm) e ma (down h
    (((f.up qm).spend ((v.up pm).add (l im)) zero_le).low e ma)
    (spend_gap F w e (pq.trans_lt qa) (ep e) lt).le) x xa

theorem deep_point (v : Code p t) (r : Rank p t S) (w : Code p u)
    (j : ∀ {a}, E a → p < a → t a + a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (spend F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    deepStem i S 0 g x < a :=
  rank_point (T := fun i S => deepStem i S 0) unitLocal deep_rank v r w
    (fun e h => by simp only [R,opow_zero,one_mul]; exact j e h) pq f s e qa h xa ia

theorem sp_small (e : E a) {x : O} (xa : x < a) (j : ℕ) : incq (sp j) [] x < a := by
  induction j with
  | zero => change x + ω^x - x < a; rw [Ordinal.add_sub_cancel]; exact pow e xa
  | succ j ih =>
    rw [sp_succ]
    change ((evq (sp j) [x]).val x + ω^x) - x < a
    change (evq (sp j) [x]).val x - x < a at ih
    have le := (Gain2PtOmegaValue.exps (sp j) [x] x)
    have l : x + ((evq (sp j) [x]).val x - x) < a := plus e xa ih
    rw [Ordinal.add_sub_cancel_of_le le] at l
    exact (Ordinal.sub_le_self _ _).trans_lt (plus e l (pow e xa))

theorem head_rank (j : ℕ) : Runs (key j) 0 (fun S => H j S (fun _ => 0)) := by
  induction j with
  | zero =>
    rw [H_zero]
    intro p t S _ v r q F g pq f s a e qa h x xa
    have w := v.add (key_local 0 (p := p) zero_le)
    have le : ∀ {a}, E a → p < a → t a + a ≤ t a + block (key 0) 0 a :=
      fun e _ => add_le_add_right (((key_scale 0).low e (ep e)).trans le_add_self) _
    exact max_lt (deep_point v r w le pq f s e qa h xa (pow e xa)) (ep e)
  | succ j ih =>
    rw [H_succ]
    intro p t S _ v r q F g pq f s a e qa h x xa
    have w := v.add (key_local (j+1) (p := p) zero_le)
    have le : ∀ {a}, E a → p < a → t a + a ≤ t a + block (key (j+1)) 0 a :=
      fun e _ => add_le_add_right (((key_scale _).low e (ep e)).trans le_add_self) _
    refine max_lt (deep_point v r w le pq f s e qa h xa (sp_small e xa (j+1))) ?_
    exact rank_point (T := fun i S => pdeep i (H j) S (fun _ => 0)) (key_local j)
      (point_rank (M := H j) (key_local j) ih) v r w (fun {a} e _ =>
        add_le_add_right ((key_step e j).ge.trans le_add_self) _) pq f s e qa h xa (pow e xa)

noncomputable def root : Op := fun a => a+a
noncomputable def depth (j : ℕ) : Op := fun a => root a + block (key j) 0 a
noncomputable def fee (j : ℕ) : Op := spend root (depth j) 0
noncomputable def bill (K : ℕ) : Op := spend (fee 0) (depth (K+1)) 0

theorem depth_code (j : ℕ) : Code 0 (depth j) := (start 0).add (key_local j zero_le)
theorem fee_code (j : ℕ) : Code 0 (fee j) := (start 0).spend (depth_code j) zero_le
theorem bill_code (K : ℕ) : Code 0 (bill K) := (fee_code 0).spend (depth_code _) zero_le

theorem kf_cost : Pays 0 (fee 0) kfop := by
  intro a e pa h x xa
  have d : Pays 0 root (action 0) := fun e _ _ _ u => plus e u (pow e u)
  have m : H 0 Delta (fun _ => 0) (action 0) x < a :=
    head_rank 0 zero_le (start 0) (delta_rank (start 0)) le_rfl (start 0) d e pa h x xa
  rw [H_zero] at m
  exact (le_max_left _ _).trans_lt m

theorem Z_cost (K : ℕ) : Pays 0 (bill K) (Z K kfop) :=
  head_rank (K+1) zero_le (start 0) (delta_rank (start 0)) le_rfl (fee_code 0) kf_cost

#print axioms key_scale
#print axioms rank_point
#print axioms deep_point
#print axioms head_rank
#print axioms Z_cost
end LogicUnity.CrossRepo.O6Gain2
