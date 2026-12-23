/-! ### The canonical name: a search without a budget that always ends -/
/-- A total search is computable. -/
theorem search_comp {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun x : α × ℕ => p x.1 x.2) {b : α → Bool} (hb : Computable b) {g : α → Option σ}
    (yes : ∀ a, b a = true → ∃ n, p a n = g a ∧ (g a).isSome = true ∧ ∀ m < n, (p a m).isSome = false) (no : ∀ a, b a = false → g a = none) : Computable g := by
  have k : Partrec fun a => cond (b a) ((Nat.rfindOpt (p a)).map some) (Part.some (none : Option σ)) :=
    Partrec.cond hb ((Partrec.rfindOpt (f:=p) h).map (Computable.option_some.comp .snd).to₂) (Computable.const none).partrec
  refine Partrec.of_eq k fun a => ?_
  cases e : b a with
  | false => show _ = Part.some (g a); rw [cond_false,no a e]
  | true =>
    obtain ⟨n,q,s,l⟩ := yes a e
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp s
    have m : x ∈ Nat.rfindOpt (p a) := by
      refine Part.mem_bind_iff.mpr ⟨n,Nat.mem_rfind.mpr ⟨?_,fun {m} hm => ?_⟩,?_⟩
      · show true ∈ Part.some _; rw [q,s]; exact Part.mem_some _
      · show false ∈ Part.some _; rw [l m hm]; exact Part.mem_some _
      · rw [q,hx]; exact Part.mem_coe.mpr rfl
    show _ = Part.some (g a)
    rw [cond_true,Part.eq_some_iff.mpr m,hx]
    exact Part.map_some _ _
@[rcomp] theorem c_canO : Computable fun i : Walk.CutAddr => Calc.Gen.canO i := by
  have h : Computable fun x : Walk.CutAddr × ℕ => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm x.1) x.2 := by comp
  have b : Computable fun i : Walk.CutAddr => Calc.Gen.isName i := by comp
  refine search_comp (p:=fun i f => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm i) f) h b (fun i e => ?_) fun i e => ?_
  · refine ⟨Nat.find (Calc.Gen.cutNm_halts e),?_,?_,fun m hm => Bool.eq_false_iff.mpr (Nat.find_min (Calc.Gen.cutNm_halts e) hm)⟩
    · rw [Calc.Gen.canO,dif_pos e,Calc.Gen.canN,Option.some_get]
    · rw [Calc.Gen.canO,dif_pos e]; rfl
  · rw [Calc.Gen.canO,dif_neg (by rw [e]; exact Bool.false_ne_true)]
/-- `leafCB` does not need the value of `asmI`, only whether there is one. -/
@[rceq] theorem leafCB_eq (U : Pat) : Calc.Gen.leafCB U = ((Calc.Gen.descT U).isSome || (Compose.Tm.expo (Calc.Gen.pathQ (Calc.Gen.rowsFuel U.length)) (U.length+1) U).isSome || (Calc.Gen.gapT U).isSome ||
    (U.all Calc.formOK && (Calc.Gen.endpointQ (Walk.tapeFuel (BOPath.Above.Product.stem++U).length) (BOPath.Above.Product.stem++U)).isSome)) := by
  rw [Calc.Gen.leafCB,Calc.Gen.asmI,Option.isSome_map]
