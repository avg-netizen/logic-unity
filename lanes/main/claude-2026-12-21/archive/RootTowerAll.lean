import LogicUnity.CrossRepo.JointPinsRankElementary
import LogicUnity.CrossRepo.JointPinsFullLimitStageRoots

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


section Relative

open ZFSet Ordinal Order FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy

universe u
variable {o : Ordinal.{u}} {I K : Type}

/-- Truth of a formula with every quantifier restricted to the members of `c`. -/
def Rel (c : Space o) : {n : ℕ} → membership.BoundedFormula I n →
    (I → Space o) → (Fin n → Space o) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t s, v, xs => t.realize (Sum.elim v xs) = s.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i => (ts i).realize (Sum.elim v xs)
  | _, .imp φ ψ, v, xs => Rel c φ v xs → Rel c ψ v xs
  | _, .all φ, v, xs => ∀ y : Space o, objMem y c → Rel c φ v (Fin.snoc xs y)

theorem snoc_mem {n : ℕ} {c : Space o} {xs : Fin n → Space o} {y : Space o}
    (hx : ∀ j, objMem (xs j) c) (hy : objMem y c) :
    ∀ j, objMem ((Fin.snoc xs y : Fin (n+1) → Space o) j) c := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using hy
  · simpa using hx i

/-- Restricted truth is first-order in the tuple together with the bound. -/
theorem Rel.plain {n : ℕ} (φ : membership.BoundedFormula I n) (r : I → K) (s : Fin n → K)
    (k : K) : Plain (o:=o) (fun w : K → Space o => Rel (w k) φ (w ∘ r) (w ∘ s)) := by
  induction φ generalizing K with
  | falsum => exact (Plain.eq k k).neg.congr fun _ => by simp [Rel]
  | equal t u =>
    obtain ⟨i,rfl⟩ := var_only t
    obtain ⟨j,rfl⟩ := var_only u
    cases i <;> cases j <;> exact Plain.eq _ _
  | rel e t =>
    cases e with
    | member =>
      obtain ⟨i,hi⟩ := var_only (t 0)
      obtain ⟨j,hj⟩ := var_only (t 1)
      have q : Plain (o:=o) (fun w : K → Space o =>
          objMem ((Term.var i : membership.Term _).realize (Sum.elim (w ∘ r) (w ∘ s)))
            ((Term.var j : membership.Term _).realize (Sum.elim (w ∘ r) (w ∘ s)))) := by
        cases i <;> cases j <;> exact Plain.member _ _
      refine q.congr fun w => ?_
      rw [← hi,← hj]
      rfl
  | imp _ _ p q => exact Plain.imp (p r s k) (q r s k)
  | all ψ p =>
    apply Plain.allObj (P := fun w y => objMem y (w k) → Rel (w k) ψ (w ∘ r) (Fin.snoc (w ∘ s) y))
    refine Plain.imp (Plain.member (Sum.inr ()) (Sum.inl k)) ?_
    refine (p (Sum.inl ∘ r) (Fin.snoc (Sum.inl ∘ s) (Sum.inr ())) (Sum.inl k)).congr ?_
    intro w
    have e : w ∘ Fin.snoc (Sum.inl ∘ s) (Sum.inr ()) =
        Fin.snoc ((w ∘ Sum.inl) ∘ s) (w (Sum.inr ())) := by
      rw [Fin.comp_snoc]
      rfl
    rw [e]
    rfl

/-- The inclusion of a lower rank. -/
def inc {a : Ordinal.{u}} (l : a ≤ o) (x : Space a) : Space o :=
  ⟨x.val,vonNeumann_subset_of_le l x.prop⟩

theorem inc_injective {a : Ordinal.{u}} (l : a ≤ o) : Function.Injective (inc l) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : Space o => z.val) e)

/-- Truth in a lower rank is truth restricted to that rank. -/
theorem Rel.bridge {a : Ordinal.{u}} (l : a < o) {n : ℕ} (φ : membership.BoundedFormula I n)
    (v : I → Space a) : ∀ xs : Fin n → Space a,
    Rel (levels o ⟨a,l⟩) φ (inc l.le ∘ v) (inc l.le ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t u =>
    intro xs
    obtain ⟨i,rfl⟩ := var_only t
    obtain ⟨j,rfl⟩ := var_only u
    cases i <;> cases j <;> exact (inc_injective l.le).eq_iff
  | rel e t =>
    intro xs
    cases e with
    | member =>
      obtain ⟨i,hi⟩ := var_only (t 0)
      obtain ⟨j,hj⟩ := var_only (t 1)
      change objMem ((t 0).realize (Sum.elim (inc l.le ∘ v) (inc l.le ∘ xs)))
          ((t 1).realize (Sum.elim (inc l.le ∘ v) (inc l.le ∘ xs))) ↔
        objMem ((t 0).realize (Sum.elim v xs)) ((t 1).realize (Sum.elim v xs))
      rw [hi,hj]
      cases i <;> cases j <;> exact Iff.rfl
  | imp _ _ p q => intro xs; exact imp_congr (p xs) (q xs)
  | all ψ p =>
    intro xs
    constructor
    · intro g y
      have w := g (inc l.le y) y.prop
      rw [← Fin.comp_snoc] at w
      exact (p (Fin.snoc xs y)).mp w
    · intro g y hy
      have w := (p (Fin.snoc xs ⟨y.val,hy⟩)).mpr (g ⟨y.val,hy⟩)
      rw [Fin.comp_snoc] at w
      exact w

variable (ho : IsSuccPrelimit o)

/-- A moving map carries restricted truth to restricted truth at the images. -/
theorem Rel.move (a : Self ho) (c : Space o) {n : ℕ} (φ : membership.BoundedFormula I n)
    (v : I → Space o) (xs : Fin n → Space o) :
    Rel c φ v xs ↔ Rel (fn ho a c) φ (fn ho a ∘ v) (fn ho a ∘ xs) := by
  have p := Rel.plain (o:=o) φ (K := (I ⊕ Fin n) ⊕ Unit) (Sum.inl ∘ Sum.inl)
    (Sum.inl ∘ Sum.inr) (Sum.inr ())
  exact p.transfer (asEmbedding ho a) (Sum.elim (Sum.elim v xs) (fun _ => c))

end Relative

section Limit

open ZFSet Ordinal Order FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy

universe u
variable {o : Ordinal.{u}} {I : Type} {ho : IsSuccPrelimit o} {h : ℕ → (universeAlgebra ho).A}

local notation "ν" => nu (universeAlgebra ho) h

/-- The supremum of the common critical points. -/
noncomputable def top (h : ℕ → (universeAlgebra ho).A) : Ordinal.{u} :=
  sSup (Set.range fun i => (nu (universeAlgebra ho) h i).val)

theorem Tower.bdd (t : Tower (universeAlgebra ho) h) :
    BddAbove (Set.range fun i => (ν i).val) := by
  refine ⟨(kappa (universeAlgebra ho) (h 0) 0).val,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (Subtype.coe_lt_coe.mpr (t.nu_lt_diag i)).le

theorem Tower.top_lt (t : Tower (universeAlgebra ho) h) : top h < o := by
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_)
    (kappa (universeAlgebra ho) (h 0) 0).prop
  rintro _ ⟨i,rfl⟩
  exact (Subtype.coe_lt_coe.mpr (t.nu_lt_diag i)).le

theorem Tower.lt_top (t : Tower (universeAlgebra ho) h) (i : ℕ) : (ν i).val < top h :=
  lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (t.nu_lt_succ i)) (le_csSup t.bdd ⟨i+1,rfl⟩)

theorem Tower.below_top (t : Tower (universeAlgebra ho) h) {b : Ordinal.{u}}
    (l : b < top h) : ∃ i, b < (ν i).val := by
  obtain ⟨_,⟨i,rfl⟩,w⟩ := (lt_csSup_iff t.bdd (Set.range_nonempty _)).mp l
  exact ⟨i,w⟩

theorem Tower.top_limit (t : Tower (universeAlgebra ho) h) : IsSuccPrelimit (top h) := by
  rw [isSuccPrelimit_iff_succ_lt]
  intro b l
  obtain ⟨i,w⟩ := t.below_top l
  exact lt_of_le_of_lt (succ_le_of_lt w) (t.lt_top i)

/-- Each common critical rank is elementary in the next. -/
theorem Tower.rel_succ (t : Tower (universeAlgebra ho) h) (m : ℕ) {n : ℕ}
    (φ : membership.BoundedFormula I n) (v : I → Space o) (xs : Fin n → Space o)
    (hv : ∀ i, objMem (v i) (levels o (ν m))) (hx : ∀ j, objMem (xs j) (levels o (ν m))) :
    Rel (levels o (ν m)) φ v xs ↔ Rel (levels o (ν (m+1))) φ v xs := by
  let w : Self ho := uWord (universeAlgebra ho) (h (m+2)) m
  have c : (universeAlgebra ho).crit w = ν m := t.crit_step m
  have s : (universeAlgebra ho).act w (ν m) = ν (m+1) := t.act_step m
  have mv := Rel.move ho w (levels o (ν m)) φ v xs
  have e1 : fn ho w ∘ v = v := funext fun i => fn_fix ho w (by rw [c]; exact hv i)
  have e2 : fn ho w ∘ xs = xs := funext fun j => fn_fix ho w (by rw [c]; exact hx j)
  rwa [fn_level,s,e1,e2] at mv

theorem Tower.rel_add (t : Tower (universeAlgebra ho) h) (m d : ℕ) {n : ℕ}
    (φ : membership.BoundedFormula I n) (v : I → Space o) (xs : Fin n → Space o)
    (hv : ∀ i, objMem (v i) (levels o (ν m))) (hx : ∀ j, objMem (xs j) (levels o (ν m))) :
    Rel (levels o (ν m)) φ v xs ↔ Rel (levels o (ν (m+d))) φ v xs := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    have l : ν m ≤ ν (m+d) := t.nu_strictMono.monotone (Nat.le_add_right m d)
    exact ih.trans (t.rel_succ (m+d) φ v xs (fun i => vonNeumann_subset_of_le l (hv i))
      (fun j => vonNeumann_subset_of_le l (hx j)))

/-- Each common critical rank is elementary in the rank of their supremum. -/
theorem Tower.rel_top (t : Tower (universeAlgebra ho) h) {n : ℕ}
    (φ : membership.BoundedFormula I n) : ∀ (m : ℕ) (v : I → Space o) (xs : Fin n → Space o),
    (∀ i, objMem (v i) (levels o (ν m))) → (∀ j, objMem (xs j) (levels o (ν m))) →
    (Rel (levels o (ν m)) φ v xs ↔ Rel (levels o ⟨top h,t.top_lt⟩) φ v xs) := by
  induction φ with
  | falsum => intro m v xs _ _; exact Iff.rfl
  | equal _ _ => intro m v xs _ _; exact Iff.rfl
  | rel _ _ => intro m v xs _ _; exact Iff.rfl
  | imp _ _ p q => intro m v xs hv hx; exact imp_congr (p m v xs hv hx) (q m v xs hv hx)
  | all ψ p =>
    intro m v xs hv hx
    constructor
    · intro g y hy
      obtain ⟨k,hk⟩ := t.below_top (mem_vonNeumann.mp hy)
      have l : ν m ≤ ν (m+k) := t.nu_strictMono.monotone (Nat.le_add_right m k)
      have l' : ν k ≤ ν (m+k) := t.nu_strictMono.monotone (Nat.le_add_left k m)
      have g' := (t.rel_add m k (.all ψ) v xs hv hx).mp g
      have yk : objMem y (levels o (ν (m+k))) :=
        vonNeumann_subset_of_le l' (mem_vonNeumann.mpr hk)
      exact (p (m+k) v (Fin.snoc xs y) (fun i => vonNeumann_subset_of_le l (hv i))
        (snoc_mem (fun j => vonNeumann_subset_of_le l (hx j)) yk)).mp (g' y yk)
    · intro g y hy
      have yt : objMem y (levels o ⟨top h,t.top_lt⟩) :=
        vonNeumann_subset_of_le (t.lt_top m).le hy
      exact (p m v (Fin.snoc xs y) hv (snoc_mem hx hy)).mpr (g y yt)

theorem Tower.stage (t : Tower (universeAlgebra ho) h) (x : Space (top h)) :
    ∃ m, (inc t.top_lt.le x).val ∈ (levels o (ν m)).val := by
  obtain ⟨m,w⟩ := t.below_top (mem_vonNeumann.mp x.prop)
  exact ⟨m,mem_vonNeumann.mpr w⟩

theorem Tower.into_next (t : Tower (universeAlgebra ho) h) {m : ℕ} {x : Space o}
    (hx : x.val ∈ (levels o (ν m)).val) :
    (fn ho (h (m+2)) x).val ∈ (levels o (ν (m+1))).val := by
  have q := fn_into ho (h (m+2)) hx
  rwa [t.act_next (Nat.lt_succ_self m)] at q

/-- The common restriction of the late members to the rank of the supremum. -/
noncomputable def Tower.lim (t : Tower (universeAlgebra ho) h) (x : Space (top h)) :
    Space (top h) :=
  ⟨(fn ho (h ((t.stage x).choose+2)) (inc t.top_lt.le x)).val,
    vonNeumann_subset_of_le (t.lt_top ((t.stage x).choose+1)).le
      (t.into_next (t.stage x).choose_spec)⟩

theorem Tower.lim_spec (t : Tower (universeAlgebra ho) h) (x : Space (top h)) {m r : ℕ}
    (hx : (inc t.top_lt.le x).val ∈ (levels o (ν m)).val) (l : m < r) :
    inc t.top_lt.le (t.lim x) = fn ho (h r) (inc t.top_lt.le x) := by
  let m₀ := (t.stage x).choose
  have h₀ : (inc t.top_lt.le x).val ∈ (levels o (ν m₀)).val := (t.stage x).choose_spec
  have a : inc t.top_lt.le (t.lim x) = fn ho (h (m₀+2)) (inc t.top_lt.le x) := Subtype.ext rfl
  rw [a,t.agree (show m₀ < m₀+2 by omega) h₀,
    ← t.agree (show m₀ < m₀+m+1 by omega) h₀,
    t.agree (show m < m₀+m+1 by omega) hx,← t.agree l hx]

/-- The limit of a root tower is an elementary self-map of a lower limit rank. -/
noncomputable def Tower.embedding (t : Tower (universeAlgebra ho) h) :
    RankEmbedding (top h) where
  toFun := t.lim
  map_formula' n φ x := by
    choose ms hms using fun i => t.stage (x i)
    obtain ⟨m,hm⟩ := (Set.finite_range ms).bddAbove
    let X : Fin n → Space o := inc t.top_lt.le ∘ x
    let d : Fin 0 → Space o := inc t.top_lt.le ∘ (default : Fin 0 → Space (top h))
    have hX : ∀ i, objMem (X i) (levels o (ν m)) := fun i =>
      vonNeumann_subset_of_le (t.nu_strictMono.monotone (hm (Set.mem_range_self i))) (hms i)
    have hd : ∀ (c : Space o) (j : Fin 0), objMem (d j) c := fun _ j => j.elim0
    have key : inc t.top_lt.le ∘ (t.lim ∘ x) = fn ho (h (m+2)) ∘ X :=
      funext fun i => t.lim_spec (x i) (hX i) (show m < m+2 by omega)
    have hY : ∀ i, objMem ((fn ho (h (m+2)) ∘ X) i) (levels o (ν (m+1))) :=
      fun i => t.into_next (hX i)
    have mv := Rel.move ho (h (m+2)) (levels o (ν m)) φ X d
    have ed : fn ho (h (m+2)) ∘ d = d := funext fun j => j.elim0
    rw [fn_level,t.act_next (Nat.lt_succ_self m),ed] at mv
    have b₁ := Rel.bridge t.top_lt φ (t.lim ∘ x) default
    have b₂ := Rel.bridge t.top_lt φ x default
    rw [key] at b₁
    exact b₁.symm.trans ((t.rel_top φ (m+1) _ d hY (hd _)).symm.trans
      (mv.symm.trans ((t.rel_top φ m X d hX (hd _)).trans b₂)))

theorem Tower.embedding_moves (t : Tower (universeAlgebra ho) h) :
    MovesObject t.embedding := by
  let x : Space (top h) := ⟨V_ (ν 0).val,vonNeumann_mem_of_lt (t.lt_top 0)⟩
  refine ⟨x,fun e => ?_⟩
  have hx : (inc t.top_lt.le x).val ∈ (levels o (ν 1)).val :=
    vonNeumann_mem_of_lt (Subtype.coe_lt_coe.mpr (t.nu_lt_succ 0))
  have s := t.lim_spec x hx (show 1 < 2 by omega)
  have a : inc t.top_lt.le x = levels o (ν 0) := Subtype.ext rfl
  have e' : t.lim x = x := e
  rw [e',a,fn_level,t.act_next (show 0 < 1 by omega)] at s
  exact (t.nu_lt_succ 0).ne ((levels o).injective s)

/-- **A root tower in the algebra of a limit rank gives a moving elementary
map of a smaller limit rank.** -/
theorem Tower.reflects (t : Tower (universeAlgebra ho) h) :
    ∃ b : Ordinal.{u}, b < o ∧ IsSuccPrelimit b ∧ ∃ e : RankEmbedding b, MovesObject e :=
  ⟨top h,t.top_lt,t.top_limit,t.embedding,t.embedding_moves⟩

end Limit


section Roots

open ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit (pos)
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy

universe u
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra α}
variable {X : Type} [LinearOrder X]

theorem pos_range (m : ℕ) : pos (Finset.range m) m = m := by
  unfold pos
  rw [Finset.filter_true_of_mem (fun x hx => Finset.mem_range.mp hx),Finset.card_range]

theorem pos_map (e : ℕ ↪o X) (F : Finset ℕ) (a : ℕ) :
    pos (F.map e.toEmbedding) (e a) = pos F a := by
  unfold pos
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp

/-- A root family over any order restricts along a copy of the naturals. -/
theorem roots_map (e : ℕ ↪o X) {r : Finset X → B.A} (R : Roots B r) :
    Roots B (fun F : Finset ℕ => r (F.map e.toEmbedding)) := by
  intro F a ha
  have w := R (F.map e.toEmbedding) (e a) (by simpa using ha)
  rw [pos_map] at w
  simpa [Finset.map_insert] using w

/-- A root family over the naturals is a root tower along initial segments. -/
theorem tower_of_roots {r : Finset ℕ → B.A} (R : Roots B r) :
    Tower B (fun m => r (Finset.range m)) := by
  intro m
  have w := R (Finset.range m) m (by simp)
  rw [pos_range,← Finset.range_add_one] at w
  exact w

variable {o : Ordinal.{u}}

/-- **A root family over an infinite order, inside the algebra of a limit
rank, gives a moving elementary map of a smaller limit rank.** -/
theorem roots_reflect (ho : IsSuccPrelimit o) (e : ℕ ↪o X)
    {r : Finset X → (universeAlgebra ho).A} (R : Roots (universeAlgebra ho) r) :
    ∃ b : Ordinal.{u}, b < o ∧ IsSuccPrelimit b ∧ ∃ f : RankEmbedding b, MovesObject f :=
  (tower_of_roots (roots_map e R)).reflects

/-- At a least limit rank with a moving map its algebra has no root family. -/
theorem no_roots_of_least (ho : IsSuccPrelimit o)
    (least : ∀ b : Ordinal.{u}, b < o → IsSuccPrelimit b → ¬∃ f : RankEmbedding b, MovesObject f)
    (e : ℕ ↪o X) (r : Finset X → (universeAlgebra ho).A) : ¬Roots (universeAlgebra ho) r := by
  intro R
  obtain ⟨b,l,hb,w⟩ := roots_reflect ho e R
  exact least b l hb w

/-- If any limit rank has a moving elementary map, then some limit rank has
one while its algebra contains no root family over any infinite order. -/
theorem exists_rank_without_roots (ho : IsSuccPrelimit o) (f : RankEmbedding o)
    (hf : MovesObject f) :
    ∃ (b : Ordinal.{u}) (hb : IsSuccPrelimit b), b ≤ o ∧ (∃ g : RankEmbedding b, MovesObject g) ∧
      ∀ (Y : Type) [LinearOrder Y] (_ : ℕ ↪o Y) (r : Finset Y → (universeAlgebra hb).A),
        ¬Roots (universeAlgebra hb) r := by
  let S : Set Ordinal.{u} := {b | IsSuccPrelimit b ∧ ∃ g : RankEmbedding b, MovesObject g}
  have ne : S.Nonempty := ⟨o,ho,f,hf⟩
  let b := Ordinal.lt_wf.min S ne
  have mb : b ∈ S := Ordinal.lt_wf.min_mem S ne
  refine ⟨b,mb.1,not_lt.mp (Ordinal.lt_wf.not_lt_min S (show o ∈ S from ⟨ho,f,hf⟩)),mb.2,?_⟩
  intro Y _ e r
  exact no_roots_of_least mb.1
    (fun c l hc w => Ordinal.lt_wf.not_lt_min S (show c ∈ S from ⟨hc,w⟩) l) e r

end Roots

end LogicUnity.CrossRepo.RootTower

#print axioms LogicUnity.CrossRepo.RootTower.Tower.reflects
#print axioms LogicUnity.CrossRepo.RootTower.roots_reflect
#print axioms LogicUnity.CrossRepo.RootTower.no_roots_of_least
#print axioms LogicUnity.CrossRepo.RootTower.exists_rank_without_roots
