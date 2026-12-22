import Balance

/-! Uniform obstruction at unbounded lengths, proved on the transducer itself. -/
namespace TernaryReturn

def blocks (b : Word) : ℕ → Word → Word
  | 0, u => u
  | n+1, u => b ++ blocks b n u

@[simp] theorem blocks_length (b u : Word) (n : ℕ) :
    (blocks b n u).length = n * b.length + u.length := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, List.length_append, ih, Nat.succ_mul]; omega

private def u0 (h : ℕ) : Word := blocks [2,0,2,1,2,2,1,1,0,2,0,1,0,0,1,1] h [2,0,2,1,2,2,1,1,0,2,0,1,0,0,1,1,1,1,1]
private def u1 (h : ℕ) : Word := blocks [1,2,2,1,1,0,2,0,1,0,0,1,1,2,0,2] h [1,2,2,1,1,0,2,0,1,0,0,1,1,2,0,2,0,2]
private def u2 (h : ℕ) : Word := blocks [0,2,0,1,0,0,1,1,2,0,2,1,2,2,1,1] h [0,2,0,1,0,0,1,1,2,0,2,1,2,2,1,0,2,2,2]
private def u3 (h : ℕ) : Word := blocks [0,1,1,2,0,2,1,2,2,1,1,0,2,0,1,0] h [0,1,1,2,0,2,1,2,2,1,1,0,2,0,0,2,2,2,2,2]
private def u4 (h : ℕ) : Word := blocks [2,0,2,1,2,2,1,1,0,2,0,1,0,0,1,1] h [2,0,2,1,2,2,1,1,0,2,0,1,0,0,1,1,1,1,1]
private def u5 (h : ℕ) : Word := blocks [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] h [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
private def u6 (h : ℕ) : Word := blocks [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] h [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

private theorem hop0 (h : ℕ) : R (0 :: u0 h) = 2 :: u1 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq : R (0 :: u0 (h+1)) = [2,1,2,2,1,1,0,2,0,1,0,0,1,1,2,0] ++ R (0 :: u0 h) := rfl
    rw [eq, ih]
    rfl

private theorem hop1 (h : ℕ) : R (2 :: u1 h) = 1 :: u2 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq : R (2 :: u1 (h+1)) = [1,0,2,0,1,0,0,1,1,2,0,2,1,2,2,1] ++ R (2 :: u1 h) := rfl
    rw [eq, ih]
    rfl

private theorem hop2 (h : ℕ) : R (1 :: u2 h) = 0 :: u3 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq : R (1 :: u2 (h+1)) = [0,0,1,1,2,0,2,1,2,2,1,1,0,2,0,1] ++ R (1 :: u2 h) := rfl
    rw [eq, ih]
    rfl

private theorem hop3 (h : ℕ) : R (0 :: u3 h) = 1 :: u4 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq : R (0 :: u3 (h+1)) = [1,2,0,2,1,2,2,1,1,0,2,0,1,0,0,1] ++ R (0 :: u3 h) := rfl
    rw [eq, ih]
    rfl

private theorem hop5 (h : ℕ) : R (1 :: u5 h) = 0 :: u6 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq : R (1 :: u5 (h+1)) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ R (1 :: u5 h) := rfl
    rw [eq, ih]
    rfl


variable {A : Type*} [Preorder A]

/-- A rank may even ignore every word of length below a chosen floor. -/
def Above (m : ℕ) (f : Word → A) : Prop :=
  ∀ w : Word, w ≠ [] → m ≤ w.length → f (R w) < f w

theorem reversals (h m : ℕ) (hm : m ≤ 19 + 16*h)
    {f : Word → A} (hf : Above m f) :
    ∃ u v : Word, u.length = 19 + 16*h ∧ v.length = 19 + 16*h ∧
      f (1 :: u) < f (0 :: u) ∧ f (0 :: v) < f (1 :: v) := by
  have hu : (u0 h).length = 19 + 16*h := by simp [u0]; omega
  have hv : (u5 h).length = 19 + 16*h := by simp [u5]; omega
  refine ⟨u0 h, u5 h, hu, hv, ?_⟩
  have t0 := hf (0 :: u0 h) (by simp) (by simp [u0]; omega)
  rw [hop0] at t0
  have t1 := hf (2 :: u1 h) (by simp) (by simp [u1]; omega)
  rw [hop1] at t1
  have t2 := hf (1 :: u2 h) (by simp) (by simp [u2]; omega)
  rw [hop2] at t2
  have t3 := hf (0 :: u3 h) (by simp) (by simp [u3]; omega)
  rw [hop3] at t3
  have t5 := hf (1 :: u5 h) (by simp) (by simp [u5]; omega)
  rw [hop5] at t5

  exact ⟨t3.trans (t2.trans (t1.trans t0)), t5⟩

/-- At length 20+16h even length-dependent scalar orders of the head fail. -/
theorem no_head_above {B : Type*} [LinearOrder B] (h m : ℕ) (hm : m ≤ 19+16*h)
    (f : Word → A) (v : Fin 3 → B) (F : Word → B → A)
    (factor : ∀ (d : Fin 3) (u : Word), u.length = 19+16*h → f (d :: u) = F u (v d))
    (mono : ∀ u : Word, u.length = 19+16*h → Monotone (F u)) : ¬ Above m f := by
  intro hf
  obtain ⟨u,w,hu,hw,ha,hb⟩ := reversals h m hm hf
  rcases le_total (v 0) (v 1) with c|c
  · rw [factor 1 _ hu, factor 0 _ hu] at ha
    exact ha.not_ge (mono u hu c)
  · rw [factor 0 _ hw, factor 1 _ hw] at hb
    exact hb.not_ge (mono w hw c)

#print axioms no_head_above

end TernaryReturn
