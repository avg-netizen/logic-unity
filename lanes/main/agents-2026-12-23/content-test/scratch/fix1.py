p='MainBenchCttTab.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""      revert p q
      decide
""","""      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
""")
r("""  refine ⟨σ, h1, fun i j g => (h2 _).trans (congrArg (fin h) ?_)⟩
  revert i j; decide
""","""  have k : ∀ i j : Fin 3, (i.val, j.val) ∈ [(0, 1), (1, 2)] → i.val + 1 = j.val := by decide
  exact ⟨σ, h1, fun i j g => (h2 _).trans (congrArg (fin h) (k i j g))⟩
""")
r("""  refine ⟨σ, h1, fun i j g => ?_⟩
  have : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by
    change (i.val, j.val) ∈ [(0, 1), (2, 2)] at g
    revert i j; decide
  rcases this with""","""  have k : ∀ i j : Fin 3, (i.val, j.val) ∈ [(0, 1), (2, 2)] → (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by decide
  refine ⟨σ, h1, fun (i : Fin 3) (j : Fin 3) g => ?_⟩
  rcases k i j g with""")
i=s.index("  have v (i : Fin 3) :"); j=s.index("  -- move the points from 1 on")
s=s[:i]+"""  have v (i : Fin 3) : (s (Fin.cast sq.symm i)).val = i.val :=
    three (f := fun i => (s (Fin.cast sq.symm i)).val) (fun _ _ l => lt l) le i
"""+s[j:]
r("/-- **Condition 1 for levels of movers over","""theorem three {f : Fin 3 → ℕ} (hf : StrictMono f) (h : ∀ i, f i ≤ i.val) (i : Fin 3) : f i = i.val := by
  have a := hf (show (0 : Fin 3) < 1 by decide)
  have b := hf (show (1 : Fin 3) < 2 by decide)
  have c : f 2 ≤ 2 := h 2
  have : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by omega
  fin_cases i
  exacts [this.1, this.2.1, this.2.2]

theorem fin_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) : ∀ i (h : i < n), i ≤ f ⟨i, h⟩ := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih => exact fun h => (ih (by omega)).trans_lt (hf (show (⟨i, by omega⟩ : Fin n) < ⟨i+1, h⟩ from Nat.lt_succ_self i))

/-- **Condition 1 for levels of movers over""")
i=s.index("  have hd : StrictMono (iso.symm ∘ d)"); j=s.index("/-- `closedMovers` along ω:")
s=s[:i]+"""  have := iso.monotone (fin_le (f := iso.symm ∘ d) (iso.symm.strictMono.comp hd) i.val i.2)
  simpa using this

"""+s[j:]
for k in ["allMovers","oneMover","closedMovers"]:
    s=s.replace("%s_own (w : Inf.{u}) : Own (ordPart %s.{u}) w := own_of _ w w.2 (OrderIso.refl _)"%(k,k),"%s_own (w : Inf.{u}) : Own (ordPart %s.{u}) w := own_of %s.{u} w w.2 (OrderIso.refl (Iio w.1))"%(k,k,k))
    s=s.replace("News (ordPart %s.{u}) w := news_of _ w h (OrderIso.refl _)"%k,"News (ordPart %s.{u}) w := news_of %s.{u} w h (OrderIso.refl (Iio w.1))"%(k,k))
r("own_of _ w w.2 (OrderIso.refl _) ⟨MainBench.stepD","own_of closedMovers.{u} w w.2 (OrderIso.refl (Iio w.1)) ⟨MainBench.stepD")
open(p,'w').write(s)
