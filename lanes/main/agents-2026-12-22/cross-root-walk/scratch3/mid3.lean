section Head

variable {T : ℕ → Pat} {F : O → O} {X : Pat} {x : O} {i n : ℕ} {u v : Expr} {s : Cnf}
open Mixed.Normal

/-- The navigator from the root `n`, as a trial: the name with cuts of the tape `stem ++ X`. -/
def atRootR (T : ℕ → Pat) (n : ℕ) (X : Pat) : Trial (List Step) :=
  ⟨fun f => nameFor T f n (stem++X),fun l h => nameFor_mono l h⟩

theorem atRootR_hits (g : Jumps T F) (q : Here (ceilingRows T n) X x) :
    ∃ ms, Hits (atRootR T n X) ms ∧ nameCut T (n,ms) = some (stem++X) := by
  obtain ⟨c,_,z⟩ := atRoot_hits g q
  obtain ⟨f,ms,hn,hc⟩ := nameFor_complete g z
  exact ⟨ms,⟨f,hn⟩,hc⟩

/-- Name the value of a head with a sum that may have digits below the seed, at root `n`. -/
def nameHeadR (T : ℕ → Pat) (i : ℕ) (u v : Expr) (s : Cnf) (n : ℕ) : Trial (List Step) :=
  (writeExprR T u).thenDo fun a =>
    (writeExprR T v).thenDo fun b =>
      (writeSmallR T s).thenDo fun t =>
        (recordR T i a b t).thenDo fun out => atRootR T n out.1

/-- **The compiler on heads with digits below the seed, with a name with cuts as output.** -/
theorem nameHead_hitsR (g : Jumps T F) (pu : Printable i u) (cu : Clean F u)
    (pv : Printable i v) (cv : Clean F v) (ps : PrintSum i s) (cs : CleanSum F s)
    (ss : cnfSorted F s) (pr : Proper F i u v s) (lu : lastStage u ≤ n)
    (lv : lastStage v ≤ n) (ls : lastSum s ≤ n) (l : i ≤ n) :
    ∃ c, Hits (nameHeadR T i u v s n) c ∧ acceptsC T (n,c) = true ∧
      denotesC T (n,c) (headVal F i u v s) ∧ headVal F i u v s < height F := by
  obtain ⟨A,h₁,g₁⟩ := (write_spec_auxR g n (u.wt+1)).1 i u (by omega) lu pu cu
  obtain ⟨B,h₂,g₂⟩ := (write_spec_auxR g n (v.wt+1)).1 i v (by omega) lv pv cv
  obtain ⟨C,h₃,g₃⟩ := writeSmall_specR g n i s ls ps cs ss
  obtain ⟨out,R,F₁⟩ := record_hitsR g g₁ g₂ g₃ pr l (le_refl i)
  obtain ⟨ms,q,z⟩ := atRootR_hits g F₁.here
  obtain ⟨a,_,y,e,m,f⟩ := nameCut_sound g z
  rw [hasRankRaw_unique e F₁.block.rank] at m f
  exact ⟨ms,h₁.next (h₂.next (h₃.next (R.next q))),a,m,f⟩

end Head

