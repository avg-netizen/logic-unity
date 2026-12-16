import LogicUnity.CrossRepo.O8Gain2Head

/-! A uniform finite rate for the complete point valuation of every term.
No reachability, scoping or monotonicity hypothesis on terms is required. -/
namespace LogicUnity.CrossRepo.O8Gain2
open Ordinal Order Filter Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.Lanes.AstraA
private abbrev O := Ordinal.{0}
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer Zone)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)
open LogicUnity.CrossRepo.DeepRequestsValue (look)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq incq exq hq)
open LogicUnity.CrossRepo.Gain2CalibNest (H H_zero)
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O7Gain2
open scoped Ordinal
variable {a p : O} {g : Op} {S : Transformer} {j : ℕ} {ρ : List O}

private theorem app (r : Rate p (d j) S) (s : Pays p (cost j) g) :
    Pays p (cost (j+1)) (S g) := by
  intro a e pa h
  have w : Code p (cost j) := credit (ds j)
  exact r le_rfl w s e pa (down h ((code w (ds _) zero_le).low e pa) (funds e (ep e) j))

private theorem act : Pays p (cost j) (action 0) := fun e _ _ _ h => plus e h (pow e h)

theorem kf (h : 3 ≤ j) : Pays p (cost j) kfop := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  have u : Pays p (cost (n+3)) (H 0 Delta (fun _ => 0) (action 0)) := app (applyLive (liveH (p := p) 0 (n+1) (Nat.succ_pos _))
    (delta (ds _)) (V := fun _ => 0) (fun e _ _ _ _ => ep e)) act
  rw [Gain2CalibNest.H_zero] at u
  intro a e l w x xa
  exact (le_max_left _ _).trans_lt (u e l w x xa)

private theorem hier (s : Pays p (cost j) g) (e : E a) (pa : p < a)
    (h : Hit a (cost (j+1) a)) {x y : O} (xa : x < a) (ya : y < a) :
    Hier g y x < a := by
  have w : Code p (cost j) := credit (ds j)
  apply hier_bound w s e pa _ ya _ _ xa
  rw [add_assoc]
  exact down h ((w.low e pa).trans le_self_add) ((add_le_add_right
    ((plus e ya (big e)).le.trans (w.low e pa)) _).trans (funds e (ep e) j))

private def Env (ρ : List O) (p : O) := ∀ y ∈ ρ, y ≤ p
private theorem env (h : Env ρ p) (x : O) : Env (ρ++[x]) (max p x) := by
  intro y m
  simp only [List.mem_append,List.mem_singleton] at m
  rcases m with m|rfl
  · exact (h y m).trans (le_max_left _ _)
  · exact le_max_right _ _

private theorem lookup (h : Env ρ p) (pa : p < a) (c : ℕ) : look ρ c < a := by
  by_cases l : c < ρ.length
  · simpa [look,List.getD,l] using (h ρ[c] (List.getElem_mem l)).trans_lt pa
  · simpa [look,List.getD,List.getElem?_eq_none (not_lt.mp l)] using zero_le.trans_lt pa

private def ValOk {z : Zone} (i : Term z) (j : ℕ) :=
  ∀ {ρ p}, Env ρ p → Pays p (cost j) (evq i ρ).val
private def StemOk (b : Body) (j : ℕ) :=
  ∀ {ρ p}, Env ρ p → Rate p (d j) (evq b ρ).stem
private def OpOk (l : Forest) (j : ℕ) :=
  ∀ {ρ p}, Env ρ p → Pays p (cost j) (evq l ρ).op
private def HeadOk (i : Items) (j : ℕ) :=
  ∀ {ρ p}, Env ρ p → Live p j 0 (hq i ρ)
private def Ok : {z : Zone} → Term z → ℕ → Prop
  | .items,i,j => ValOk i j ∧ HeadOk i j
  | .body,b,j => ValOk b j ∧ StemOk b j
  | .forest,l,j => OpOk l j
  | .roots,t,j | .kids,t,j => ValOk t j

private theorem shift {P : ℕ → Prop} (u : ∀ᶠ j in atTop, P (j+1)) : ∀ᶠ j in atTop, P j := by
  obtain ⟨n,h⟩ := eventually_atTop.1 u
  exact eventually_atTop.2 ⟨n+1,fun j hj => by cases j with
    | zero => omega
    | succ j => exact h j (by omega)⟩

private theorem inc {i : Items} (u : ValOk i j) (h : Env ρ p) : Pays p (cost j) (incq i ρ) :=
  fun e l w x xa => (Ordinal.sub_le_self _ _).trans_lt (u (env h x) e (max_lt l xa) w _ xa)

private theorem noExtra {i : Items} (u : ValOk i j) (z : ∀ ρ, exq i ρ = fun _ _ _ _ => 0) :
    HeadOk i (j+1) := by
  intro ρ p h
  rw [hq,z]
  exact plain (inc u h)

private theorem sub {i : Items} (u : ValOk i j) (h : Env ρ p) (e : E a) (pa : p < a)
    (w : Hit a (cost j a)) {x : O} (xa : x < a) (c : Option ℕ) :
    ω ^ ((evq i (ρ++[x])).val (c.elim 0 (look (ρ++[x])))) < a := by
  apply pow e
  apply u (env h x) e (max_lt pa xa) w
  cases c with
  | none => exact ep e
  | some c => exact lookup (env h x) (max_lt pa xa) c

set_option maxHeartbeats 800000 in
private theorem allOk {z : Zone} (i : Term z) : ∀ᶠ j in atTop, Ok i j := by
  induction i with
  | @nil z =>
    apply shift
    filter_upwards with j
    cases z with
    | roots | kids => exact fun _ => fun _ _ _ _ h => h
    | forest => exact fun _ => act
    | body => exact ⟨fun _ => fun e _ _ _ _ => ep e, fun _ => delta (ds _)⟩
    | items => exact ⟨fun _ => fun _ _ _ _ h => h,noExtra (i := .nil) (fun _ => fun _ _ _ _ h => h) (fun _ => rfl)⟩
  | kf => filter_upwards [eventually_ge_atTop 3] with j h; exact fun _ => kf h
  | om i ih =>
    apply shift
    filter_upwards [ih,eventually_ge_atTop 3] with j hi hj
    have v : ValOk (.om i) j := fun h => fun e l w x xa => kf hj e l w _ (hi.1 h e l w _ xa)
    exact ⟨fun h => nextPay (v h), noExtra v (fun _ => rfl)⟩
  | unit i l hi hl =>
    apply shift
    filter_upwards [hi,hl] with j u y
    have v : ValOk (.unit i l) j := fun h => fun e b w x xa => y h e b w _ (u.1 h e b w _ xa)
    exact ⟨fun h => nextPay (v h), noExtra v (fun _ => rfl)⟩
  | mark l b hl hb =>
    apply shift
    filter_upwards [hl,hb] with j u y
    exact fun h => run (y.2 h) (u h) (y.1 h)
  | copy b k hb hk =>
    apply shift
    filter_upwards [hb,hk] with j u y
    exact ⟨fun _ => fun e _ _ _ _ => ep e,fun h => applyLive (y.2 h) (u.2 h) (u.1 h)⟩
  | @node z i k hi hk =>
    apply shift
    filter_upwards [hi,hk] with j u y
    cases z with
    | roots | kids =>
      exact fun h => fun e l w x xa => plus e (u h e l (cheaper e w) x xa)
        (pow e (nextPay (by first | exact y h | exact y.1 h) e l w 0 (ep e)))
    | forest => exact fun h => fun e l w x xa => hier (u h) e l w xa (sub y.1 h e l (cheaper e w) xa none)
    | body => exact ⟨fun h => fun e l w x xa => plus e (u.1 h e l (cheaper e w) x xa)
        (sub y.1 h e l (cheaper e w) xa none),fun h => nextRate (u.2 h)⟩
    | items =>
      have v : ValOk (.node i k) j := fun h => fun e l w x xa => plus e (u.1 h e l w x xa)
        (pow e (y.1 h e l w 0 (ep e)))
      refine ⟨fun h => nextPay (v h),fun h => branch (inc v h) ?_ (u.2 h)⟩
      exact fun e l w x xa => sub y.1 h e l w xa none
  | @req z c i k hi hk =>
    apply shift
    filter_upwards [hi,hk] with j u y
    cases z with
    | roots | kids =>
      exact fun h => fun e l w x xa => plus e (u h e l (cheaper e w) x xa)
        (pow e (y.1 h e l (cheaper e w) _ (lookup h l c)))
    | forest => exact fun h => fun e l w x xa => hier (u h) e l w xa (sub y.1 h e l (cheaper e w) xa (some c))
    | body => exact ⟨fun h => fun e l w x xa => plus e (u.1 h e l (cheaper e w) x xa)
        (sub y.1 h e l (cheaper e w) xa (some c)),fun h => nextRate (u.2 h)⟩
    | items =>
      have v : ValOk (.req c i k) j := fun h => fun e l w x xa => plus e (u.1 h e l w x xa)
        (pow e (y.1 h e l w _ (lookup h l c)))
      refine ⟨fun h => nextPay (v h),fun h => branch (inc v h) ?_ (u.2 h)⟩
      exact fun e l w x xa => sub y.1 h e l w xa (some c)

open LogicUnity.CrossRepo.O3Gain2Bound (N)
open LogicUnity.CrossRepo.O5Gain2NextEps (jump)

/-- Uniform in the environment, including the point appended at every binder. -/
theorem pointRates {z : Zone} (i : Term z) : ∀ᶠ j in atTop,
    ∀ {ρ : List O} {p : O}, (∀ y ∈ ρ, y ≤ p) → Pays p (cost j) (evq i ρ).val := by
  filter_upwards [allOk i] with j h
  cases z with
  | roots | kids => exact h
  | body | items => exact h.1
  | forest =>
    intro ρ p _ a e l w x xa
    cases i <;> exact xa

theorem headRates (i : Items) : ∀ᶠ j in atTop,
    ∀ {ρ : List O} {p : O}, (∀ y ∈ ρ, y ≤ p) → Live p j 0 (hq i ρ) := by
  filter_upwards [allOk i] with j h
  exact h.2

/-- Finite algebra allowing any previously funded operation in the continuation slot. -/
def Funded (p : O) (f : Op) := ∀ᶠ j in atTop, Pays p (cost j) f
def Rated (p : O) (T : Transformer) := ∀ᶠ j in atTop, Rate p (d j) T

theorem ratedH (n : ℕ) {V : Op} (u : Rated p S) (v : Funded p V) :
    Rated p (Gain2CalibNest.H n S V) := by
  apply shift
  filter_upwards [u,v,eventually_ge_atTop (n+1)] with j r k l
  exact applyLive (liveH n j l) r k

theorem fundedApp (u : Rated p S) (v : Funded p g) : Funded p (S g) := by
  apply shift
  filter_upwards [u,v] with j r k
  exact app r k

theorem fundedBase (p : O) : Rated p Delta ∧ Funded p kfop ∧ Funded p id := by
  refine ⟨Eventually.of_forall fun j => delta (ds j),?_,Eventually.of_forall fun _ => ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with j l; exact kf l
  · intro a e l w x xa; exact xa

private theorem belowFee (e : E a) (j : ℕ) : cost j a < fee 0 a := by
  have l : a*ω ≤ depth 0 a := by
    have eq : R (key 0) a = a*a := by
      simp only [key,R,TransfinitePowers.kx,Nat.cast_zero,zero_add,mul_one,opow_add,e]
    exact (mul_le_mul_right (omega_lt_of_epsilon e).le a).trans (eq.ge.trans
      (le_add_self.trans le_add_self))
  have m : a^ω ≤ expK (depth 0) a := by
    rw [epsilon_omega_power_as_power e]
    exact (isNormal_opow one_lt_omega0).monotone l
  have h : d j a + a ≤ expK (depth 0) a := (principal e (principal e (epsilon_lt_omega_power e)
    (pair_lt (principal e) (key_lt e j))) (epsilon_lt_omega_power e)).le.trans m
  exact (le_add_self : cost j a ≤ pay root (d j) 0 a).trans_lt (gap root e (ep e) h)

/-- Even the supremum over all finite point computations admits a common
strictly smaller witness. The input and the environment bound are fixed. -/
theorem fundedBarrier {x : O} (pa : p < liftBill 0) (xa : x < liftBill 0) :
    ∃ b < liftBill 0, ∀ g, Funded p g → g x < b := by
  obtain ⟨e,w⟩ := (liftBill_least 0).1
  have lt : fee 0 (liftBill 0) < bill 0 (liftBill 0) :=
    lt_add_of_pos_right _ ((bpos _ _).trans_le le_add_self)
  obtain ⟨b,eb,_,m,l,h⟩ := reflect (fee_code 0) e (ep e) w lt _ (max_lt pa xa)
  refine ⟨b,l,fun g u => ?_⟩
  obtain ⟨j,r⟩ := u.exists
  have pb := (le_max_left _ _).trans_lt m
  exact r eb pb (down h ((credit (ds j)).low eb pb) (belowFee eb j).le) x ((le_max_right _ _).trans_lt m)

theorem pointBarrier {z : Zone} : (⨆ i : Term z, (evq i []).val 0) < liftBill 0 := by
  have l := ep (liftBill_least 0).1.1
  obtain ⟨b,h,u⟩ := fundedBarrier l l
  refine lt_of_le_of_lt (Ordinal.iSup_le fun i => (u (evq i []).val ?_).le) h
  filter_upwards [pointRates i] with j k
  exact k (by simp)

theorem nestBelow : N < liftBill 0 := by
  refine lt_of_le_of_lt (Ordinal.iSup_le fun i => ?_) (pointBarrier (z := .roots))
  exact Ordinal.le_iSup _ _

private theorem feeLT (_e : E a) : fee 0 a < bill 0 a :=
  lt_add_of_pos_right _ ((bpos _ _).trans_le le_add_self)

/-- All funded stacks with live continuations, including arbitrary finite
point computations, at N and with parameters through N. -/
theorem liveBarrier {ι : Type*} [Small.{0} ι] {G : ι → Op} (u : ∀ i, Funded N (G i)) :
    (⨆ j : ℕ, jump^[j] (⨆ i, G i N)) < liftBill 0 := by
  obtain ⟨b,l,h⟩ := fundedBarrier nestBelow nestBelow
  have le : (⨆ i, G i N) < liftBill 0 := lt_of_le_of_lt (Ordinal.iSup_le fun i => (h _ (u i)).le) l
  obtain ⟨e,w⟩ := (liftBill_least 0).1
  have m {a : O} (ea : E a) : cost 0 a < cost 1 a := by
    have z := funds ea (ep ea) 0
    exact (lt_add_of_pos_right _ ((bpos _ _).trans_le le_add_self)).trans_le z
  have h1 {a : O} (ea : E a) (w : Hit a (cost 1 a)) : Dense E a :=
    denseStep (credit (ds 0)) ea w (m ea) (fun e _ => e)
  have h2 {a : O} (ea : E a) (w : Hit a (fee 0 a)) : Dense (Dense E) a :=
    denseStep (credit (ds 1)) ea w (belowFee ea 1) h1
  exact closedJump (denseStep (fee_code 0) e w (feeLT e) h2)
    (fun h y => closedJump h epsStep y) le

#print axioms kf
#print axioms nestBelow
#print axioms pointRates
#print axioms headRates
#print axioms ratedH
#print axioms fundedApp
#print axioms fundedBase
#print axioms fundedBarrier
#print axioms pointBarrier
#print axioms liveBarrier
end LogicUnity.CrossRepo.O8Gain2
