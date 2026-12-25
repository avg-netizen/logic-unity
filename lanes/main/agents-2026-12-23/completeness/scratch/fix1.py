import re
s=open('DrvCmp.lean').read()
def r(o,n,c=1):
    global s
    assert s.count(o)==c,(o,s.count(o)); s=s.replace(o,n)
r("""  | all φ a =>
    have : lft (Tm.var (n := _)) = Tm.var := funext fun i => Fin.cases rfl (fun _ => rfl) i
""","""  | @all n k φ a =>
    have : lft (Tm.var : Fin n → Tm n) = Tm.var := by funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
""")
r("""  | allS φ a =>
    have : lftS (id : Fin _ → Fin _) = id := funext fun i => Fin.cases rfl (fun _ => rfl) i
""","""  | @allS n k φ a =>
    have : lftS (id : Fin k → Fin k) = id := by funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
""")
r("""congr 1; · rw [sh_succ]
                                                    · exact sh_id.symm⟩⟩""","""congr 1; · exact funext fun i => congrArg Tm.var (congrFun sh_succ i).symm
                                                    · exact sh_id.symm⟩⟩""")
r("""congr 1; · rw [sh_id]; rfl
""","""congr 1; · exact funext fun i => congrArg Tm.var (congrFun sh_id i).symm
""")
r("    · exact Fin.ext (by simp [sv, lftS])\n    · exact Fin.ext (by have := h2 j; simp only [sv, lftS, Fin.cons_succ, Fin.val_succ]; omega)","    · exact Fin.ext (show A.K + 1 - 1 - A.K = 0 by omega)\n    · exact Fin.ext (show A.K + 1 - 1 - τ j = A.K - 1 - τ j + 1 by have := h2 j; omega)")
r("""  · change ψ.sub _ _ ∈ T
    have : ψ.sub (fun j => vr 0 (nil j)) (fun j : Fin 0 => j.elim0) = ψ := by
      refine Eq.trans ?_ ψ.sub_id; congr 1 <;> exact funext fun j => j.elim0
    exact this.symm ▸ h""","""  · have (ρ : Fin 0 → Tm 0) (τ : Fin 0 → Fin 0) : ψ.sub ρ τ = ψ := by
      refine Eq.trans ?_ ψ.sub_id; congr 1 <;> exact funext fun j => j.elim0
    exact Set.mem_of_eq_of_mem (this _ _) h""")
r("""theorem lt_N : ∀ i, i ≤ (C.Q i).N
  | 0 => Nat.zero_le _
  | i+1 => (C.lt_N i).trans_lt (C.grows i)
""","""theorem lt_N (i : ℕ) : i ≤ (C.Q i).N := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i a => exact a.trans_lt (C.grows i)
""")
r(": Ev R := h.imp fun _ h i hi => f i (h i hi)",": Ev R := by obtain ⟨a, h⟩ := h; exact ⟨a, fun i hi => f i (h i hi)⟩")
r("∃ i, P i := h.elim fun i h => ⟨i, h i le_rfl⟩","∃ i, P i := by obtain ⟨i, h⟩ := h; exact ⟨i, h i le_rfl⟩")
r("  obtain ⟨-, -, h⟩ := h.mono (C.le hj); exact .ax h⟩","  obtain ⟨-, -, h'⟩ := h.mono (C.le hj); exact .ax h'⟩")
r("""    convert this using 2
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    exact ((Tm.up_sub _ _).trans (Tm.sub_var _)).symm
""","""    convert this using 2
    · funext j
      refine Fin.cases rfl (fun j => ?_) j
      exact ((Tm.up_sub _ _).trans (Tm.sub_var _)).symm
    · rfl
""")
r("""    refine holds_con (h ⟨c, i, hc⟩) (holds_in (i := i) ?_)
    have e : (fun j => (cns (⟨c, i, hc⟩ : C.St) τ j).1) = cns c fun j => (τ j).1 := funext fun j => Fin.cases rfl (fun _ => rfl) j
    rw [e]; exact w""","""    let X : C.St := ⟨c, i, hc⟩
    refine holds_con (h X) (holds_in (i := i) ?_)
    have e : (fun j => (cns X τ j).1) = cns c fun j => (τ j).1 := funext fun j => Fin.cases rfl (fun _ => rfl) j
    rw [e]; exact w""")
r("""    convert this using 3
    exact congrArg (Tm.sub · t) (funext fun j => (at_up _ _).symm)
""","""    exact this
""")
r("instance sd : Setoid","def sd : Setoid")
i=s.index("/-- The numbers: names modulo"); j=s.index("/-! ### The theorem -/")
m=s[i:j]; m=re.sub(r'\bmk\b(?!_)','cls',m).replace('Quotient.cls','Quotient.mk').replace('mk_eq','cls_eq').replace('mk_out','cls_out').replace('out_mk','out_cls').replace('Quotient.cls','Quotient.mk')
s=s[:i]+m+s[j:]
r("iff_of_eq (congrArg₂ (· < ·) (t v s) (t v t'))","(iff_of_eq (congrArg₂ (fun a b : A.N => a < b) (t v s) (t v t')) :)")
open('DrvCmp.lean','w').write(s)
