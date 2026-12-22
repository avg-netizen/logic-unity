import LogicUnity.CrossRepo.JointPinsRankElementary

/-!
# Root towers: critical sequences and agreement below them

A root tower is a sequence `h 0, h 1, …` in an embedding algebra with
`h m = (h (m+1))_m · h (m+1)`, the `m`-th iterate of the next element applied
to it. This is a `Roots` family over `ℕ` read along the supports `{0,…,m-1}`.

The critical sequences of the members agree on longer and longer initial
parts. In the algebra of moving elementary maps of a limit rank the members
themselves agree below those common critical points.
-/

namespace LogicUnity.CrossRepo.RootTower

open LogicUnity.TrackA LogicUnity.CrossRepo.LaverFBridge

section Algebra

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

theorem kappa_app (a b : E.A) (i : ℕ) :
    kappa E (E.app a b) i = E.act a (kappa E b i) := by
  induction i with
  | zero => exact E.crit_app a b
  | succ i ih =>
    change E.act (E.app a b) (kappa E (E.app a b) i) = E.act a (E.act b (kappa E b i))
    rw [ih,E.act_app]

theorem tail_orbit (g : E.A) (k : ℕ) :
    ∀ d, E.act (uWord E g k) (kappa E g (k+d)) = kappa E g (k+d+1) := by
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    have e : k+1+d = k+d+1 := by omega
    rw [e]
    change E.act (E.app g (uWord E g k)) (E.act g (kappa E g (k+d))) = kappa E g (k+d+1+1)
    rw [E.act_app,ih]
    rfl

theorem iterate_low (g : E.A) {p j : ℕ} (h : j < p) :
    E.act (uWord E g p) (kappa E g j) = kappa E g j :=
  E.crit_fix _ _ ((crit_uWord E g p).symm ▸ kappa_strictMono E g h)

theorem iterate_high (g : E.A) {p j : ℕ} (h : p ≤ j) :
    E.act (uWord E g p) (kappa E g j) = kappa E g (j+1) := by
  have e : p+(j-p) = j := by omega
  simpa only [e] using tail_orbit E g p (j-p)

/-- Each member is the next one acted on by its own `m`-th iterate. -/
def Tower (h : ℕ → E.A) : Prop :=
  ∀ m, h m = E.app (uWord E (h (m+1)) m) (h (m+1))

/-- The `i`-th critical point shared by all members after the `i`-th. -/
def nu (h : ℕ → E.A) (i : ℕ) : α := kappa E (h (i+1)) i

variable {E} {h : ℕ → E.A}

theorem Tower.low (t : Tower E h) {i m : ℕ} (l : i < m) :
    kappa E (h m) i = kappa E (h (m+1)) i := by
  have e : kappa E (h m) i = kappa E (E.app (uWord E (h (m+1)) m) (h (m+1))) i :=
    congrArg (fun x => kappa E x i) (t m)
  rw [e,kappa_app,iterate_low E _ l]

theorem Tower.high (t : Tower E h) {i m : ℕ} (l : m ≤ i) :
    kappa E (h m) i = kappa E (h (m+1)) (i+1) := by
  have e : kappa E (h m) i = kappa E (E.app (uWord E (h (m+1)) m) (h (m+1))) i :=
    congrArg (fun x => kappa E x i) (t m)
  rw [e,kappa_app,iterate_high E _ l]

theorem Tower.nu_add (t : Tower E h) (i d : ℕ) :
    kappa E (h (i+1+d)) i = nu E h i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e := t.low (i:=i) (m:=i+1+d) (by omega)
    rw [← ih,e]
    rfl

theorem Tower.nu_eq (t : Tower E h) {i m : ℕ} (l : i < m) :
    kappa E (h m) i = nu E h i := by
  have e : m = i+1+(m-(i+1)) := by omega
  rw [e]
  exact t.nu_add i _

theorem Tower.diag (t : Tower E h) (m : ℕ) : kappa E (h m) m = kappa E (h 0) 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← t.high (le_refl m)]; exact ih

theorem Tower.nu_lt_succ (t : Tower E h) (i : ℕ) : nu E h i < nu E h (i+1) := by
  rw [← t.nu_eq (show i < i+2 by omega)]
  exact kappa_lt_succ E (h (i+2)) i

theorem Tower.nu_strictMono (t : Tower E h) : StrictMono (nu E h) :=
  strictMono_nat_of_lt_succ t.nu_lt_succ

theorem Tower.nu_lt_diag (t : Tower E h) (i : ℕ) : nu E h i < kappa E (h 0) 0 := by
  rw [← t.diag (i+1)]
  exact kappa_lt_succ E (h (i+1)) i

theorem crit_iterate (h : ℕ → E.A) (r : ℕ) :
    E.crit (uWord E (h (r+1)) r) = nu E h r := crit_uWord E (h (r+1)) r

/-- A later member moves each common critical point to the next. -/
theorem Tower.act_next (t : Tower E h) {m r : ℕ} (l : m < r) :
    E.act (h (r+1)) (nu E h m) = nu E h (m+1) := by
  rw [← t.nu_eq (show m < r+1 by omega),← t.nu_eq (show m+1 < r+1 by omega)]
  rfl

theorem Tower.crit_step (t : Tower E h) (m : ℕ) :
    E.crit (uWord E (h (m+2)) m) = nu E h m := by
  rw [crit_uWord,t.nu_eq (show m < m+2 by omega)]

theorem Tower.act_step (t : Tower E h) (m : ℕ) :
    E.act (uWord E (h (m+2)) m) (nu E h m) = nu E h (m+1) := by
  rw [← t.nu_eq (show m < m+2 by omega),iterate_high E _ (le_refl m)]
  rfl

end Algebra

section Universe

open ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy

universe u
variable {o : Ordinal.{u}} (ho : IsSuccPrelimit o)

/-- The map on sets underlying a member of the algebra of a limit rank. -/
def fn (a : Self ho) : Space o → Space o := a.val.val

theorem fn_level (a : Self ho) (i : Set.Iio o) :
    fn ho a (levels o i) = levels o ((universeAlgebra ho).act a i) :=
  (Horizon.point_index a.val i).symm

theorem fn_mem (a : Self ho) (x y : Space o) :
    x.val ∈ y.val ↔ (fn ho a x).val ∈ (fn ho a y).val :=
  Horizon.Logical.member a.val.prop.1 x y

theorem fn_fix (a : Self ho) {x : Space o}
    (hx : x.val ∈ (levels o ((universeAlgebra ho).crit a)).val) : fn ho a x = x := by
  apply Strong.fix a.prop
  intro i hi
  have l : i < (universeAlgebra ho).crit a :=
    Subtype.coe_lt_coe.mp (lt_of_le_of_lt hi (mem_vonNeumann.mp hx))
  have e : Horizon.index a.val i = i := Horizon.earlier a.val l
  have p := Horizon.point_index a.val i
  rw [e] at p
  exact p.symm

theorem fn_app (a b : Self ho) (x : Space o) :
    fn ho ((universeAlgebra ho).app a b) (fn ho a x) = fn ho a (fn ho b x) :=
  (Horizon.represented a.val b.val).intertwine x

theorem fn_into (a : Self ho) {x : Space o} {i : Set.Iio o}
    (hx : x.val ∈ (levels o i).val) :
    (fn ho a x).val ∈ (levels o ((universeAlgebra ho).act a i)).val := by
  have m := (fn_mem ho a x (levels o i)).mp hx
  rwa [fn_level] at m

variable {ho} {h : ℕ → (universeAlgebra ho).A}

local notation "ν" => nu (universeAlgebra ho) h

theorem Tower.step_agree (t : Tower (universeAlgebra ho) h) {m r : ℕ} (l : m < r)
    {x : Space o} (hx : x.val ∈ (levels o (ν m)).val) :
    fn ho (h r) x = fn ho (h (r+1)) x := by
  let w := uWord (universeAlgebra ho) (h (r+1)) r
  have cu : (universeAlgebra ho).crit w = ν r := crit_iterate h r
  have m1 : ν m ≤ ν r := t.nu_strictMono.monotone l.le
  have m2 : ν (m+1) ≤ ν r := t.nu_strictMono.monotone l
  have fx : fn ho w x = x := fn_fix ho w (by rw [cu]; exact vonNeumann_subset_of_le m1 hx)
  have gx : (fn ho (h (r+1)) x).val ∈ (levels o (ν (m+1))).val := by
    have q := fn_into ho (h (r+1)) hx
    rwa [t.act_next l] at q
  have fg : fn ho w (fn ho (h (r+1)) x) = fn ho (h (r+1)) x :=
    fn_fix ho w (by rw [cu]; exact vonNeumann_subset_of_le m2 gx)
  have e : fn ho (h r) x = fn ho ((universeAlgebra ho).app w (h (r+1))) (fn ho w x) := by
    rw [fx]
    exact congrArg (fun a => fn ho a x) (t r)
  rw [e,fn_app,fg]

theorem Tower.agree_add (t : Tower (universeAlgebra ho) h) (m d : ℕ)
    {x : Space o} (hx : x.val ∈ (levels o (ν m)).val) :
    fn ho (h (m+1+d)) x = fn ho (h (m+1)) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih]
    exact (t.step_agree (show m < m+1+d by omega) hx).symm

/-- Members of the tower past the `m`-th agree on the rank of the `m`-th
common critical point. -/
theorem Tower.agree (t : Tower (universeAlgebra ho) h) {m r : ℕ} (l : m < r)
    {x : Space o} (hx : x.val ∈ (levels o (ν m)).val) :
    fn ho (h r) x = fn ho (h (m+1)) x := by
  have e : r = m+1+(r-(m+1)) := by omega
  rw [e]
  exact t.agree_add m _ hx

end Universe

end LogicUnity.CrossRepo.RootTower
