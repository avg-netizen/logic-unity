import LogicUnity.CrossRepo.O6Gain2Spine

/-! Protect a single exponential of a rank in Cantor form. A growth edge
can carry a *moving* exponent, if that exponent has its own trace. -/
namespace LogicUnity.CrossRepo.O7Gain2
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.Lanes.AstraA2.Operators (Op)
open scoped Ordinal Classical
variable {a b p c : O} {k t : Op}

theorem seed (p : O) : Scale p id := by
  refine ⟨fun e _ => ⟨le_rfl,nxL _⟩,fun {a} e h => ?_⟩
  have z : R id a = a := e
  refine ⟨{a}, by simp [z], ?_,fun f _ _ ef _ => ?_⟩
  · simp only [z,Finset.mem_singleton]; rintro x rfl; exact le_self_add
  · rw [z]; exact ef.le

theorem extend (v : Scale p k) (w : Trace p t) (l : ∀ {a}, E a → p < a → a ≤ t a) :
    Scale p (fun a => k a + ω ^ t a) := by
  have sm {a} (e : E a) (h : p < a) : k a + ω ^ t a < nx a :=
    plus (nxE a) (v.bounds e h).2 (pow (nxE a) (w.small e h))
  refine ⟨fun e h => ⟨(v.bounds e h).1.trans le_self_add,sm e h⟩,?_⟩
  intro a e h
  let y := (ω:O) ^ (k a + ω ^ t a)
  have lt : R k a < y := (isNormal_opow one_lt_omega0).strictMono
    (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
  have ty : t a ≤ y := (right_le_opow _ one_lt_omega0).trans
    (le_add_self.trans (right_le_opow _ one_lt_omega0))
  obtain ⟨S,m,b,g⟩ := v.mark e h
  obtain ⟨T,n,d,j⟩ := w.mark e h
  let U := insert y (insert (y+t a) (S ∪ T))
  have s : S ⊆ U := by intro z hz; simp [U,hz]
  have r : T ⊆ U := by intro z hz; simp [U,hz]
  have u : y ∈ U := by simp [U]
  have z : y+t a ∈ U := by simp [U]
  refine ⟨U,u,?_,fun f cp fix ef pf => ?_⟩
  · change ∀ x ∈ U, x ≤ y+y
    intro x hx
    simp only [U,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|rfl|hx|hx
    · exact le_self_add
    · exact add_le_add le_rfl ty
    · exact (b _ hx).trans (add_le_add lt.le lt.le)
    · exact (d _ hx).trans (ty.trans le_self_add)
  · have edge : Q 1 y (y+t a) := ((rowOne_growth_endpoint hQ e (v.bounds e h).1
      (pow (nxE _) (sm e h))).2 _ le_self_add).mpr le_rfl
    have lo := g f (cp.restrict s) (fun _ h' => fix _ (s h')) ef pf
    have mid := j f (cp.restrict r) (fun _ h' => fix _ (r h')) ef pf
    exact rowOne_growth_forces_lower_bound hQ ef (v.bounds ef pf).1
      ((ep ef).trans_le (l ef pf)) (pow (nxE _) (sm ef pf))
      (lo.trans_lt (cp.mono (s m) u lt)) ((add_le_add le_rfl mid).trans_eq
        (cp.add _ u _ (r n) _ z rfl)) (cp.row 1 le_rfl _ u _ z edge)

theorem key_trace (p : O) (j : ℕ) : Trace p (key j) := by
  unfold key
  induction j with
  | zero => simpa [key,TransfinitePowers.kx] using (trId p).add (trId p)
  | succ j ih =>
    simpa only [key,Nat.cast_succ,TransfinitePowers.kx_succ,id] using ih.add (trId p)

theorem extend_mul (v : Scale p k) (w : Trace p t) (l : ∀ {a}, E a → p < a → a ≤ t a)
    (h : ∀ {a}, E a → p < a → c < a) : Scale p (fun a => k a + R t a * c) := by
  obtain ⟨steps,hs⟩ := GrowthSteps.represents c
  subst c
  induction steps with
  | nil => simpa [GrowthSteps.value] using v
  | snoc steps r ih =>
    have ha {a} (e : E a) (pa : p < a) : steps.value + ω^r < a := h e pa
    have ra {a} (e : E a) (pa : p < a) : r < a :=
      (right_le_opow _ one_lt_omega0).trans_lt (le_add_self.trans_lt (ha e pa))
    have tr : Trace p (fun _ => r) := ⟨fun e pa => (ra e pa).trans (nxL _),
      fun e pa => ⟨{r},by simp,by simp,fun _ _ fix _ _ => (fix _ (by simp) (ra e pa)).ge⟩⟩
    have u := extend (ih (fun e pa => le_self_add.trans_lt (ha e pa))) (w.add tr)
      (fun e pa => (l e pa).trans le_self_add)
    simpa only [GrowthSteps.value,mul_add,←add_assoc,R,opow_add] using u

theorem append (v : Scale p k) (j : ℕ) (h : c ≤ p) :
    Scale p (fun a => k a + block (key j) c a) := by
  simp only [block_eq]
  exact extend_mul v (key_trace p j) (fun _ _ => le_self_add)
    (fun e pa => plus e (plus e (h.trans_lt pa) (big e)) (big e))

#print axioms seed
#print axioms extend
#print axioms extend_mul
#print axioms append
end LogicUnity.CrossRepo.O7Gain2
