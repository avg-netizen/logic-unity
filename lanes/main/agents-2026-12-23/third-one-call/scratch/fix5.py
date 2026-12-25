s=open('ThirdRows.lean').read()
s=s.replace("""theorem TR.lifted (h : ∀ j, TR (T j)) : ∀ i j, TR (PointerCover.Stack.lifted T i j)
  | 0,j => h j
  | i+1,j =>""","""theorem TR.lifted : ∀ (i : ℕ) {T : ℕ → Pat}, (∀ j, TR (T j)) → ∀ j, TR (PointerCover.Stack.lifted T i j)
  | 0,_,h,j => h j
  | i+1,_,h,j =>""").replace("exact TR.lifted (TR.large h) i j","exact TR.lifted i (TR.large h) j")
s=s.replace("""  have e := List.map_eq_self_iff.mp (show (stem++U).map RawNodeProjection.skeletal = stem++U from p) r (by simp [m])
""","""  have e : RawNodeProjection.skeletal r = r := by
    obtain ⟨i,hi,q⟩ := List.mem_iff_getElem.mp (show r ∈ stem++U by simp [m])
    have := congrArg (fun L : Pat => L[i]?) (show (stem++U).map RawNodeProjection.skeletal = stem++U from p)
    simpa [List.getElem?_map,List.getElem?_eq_getElem hi,q] using this
""")
s=s.replace("(show 3 ≤ 3+i by omega)]; congr 1; exact Nat.add_sub_cancel_left ..","(show 3 ≤ 3+i by omega)]; exact congrArg (U[·]?) (Nat.add_sub_cancel_left 3 i)")
i=s.index("  have k3 :"); j=s.index("  suffices ∀ (b")
s=s[:i]+"""  have k3 : ∀ m, 1 ≤ m → m < 4 → ∀ t, g m ≠ .F t := by
    intro m m1 l t q
    have := G m m1 (by omega)
    unfold Shape.Law at this
    rw [q] at this
    obtain ⟨a,b,⟨y,k,_⟩,_⟩ := this
    have := G t (by omega) (by omega)
    unfold Shape.Law at this
    rw [k] at this
    omega
"""+s[j:]
s=s.replace("exact k3 (i+4-2) (by omega) t f","exact k3 (i+4-2) (by omega) (by omega) t f")
s=s.replace("""        split <;> first | (split <;> simp) | simp | (next q => exact absurd q V)""","""        cases q : g (i+4) with
        | V => exact absurd q V
        | B => dsimp only; split <;> simp
        | _ => simp""")
s=s.replace("end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third\n","""/-- Assembled blocks. -/
theorem TR.asm {x : O} (h : Assembled U x) : TR U := by
  obtain ⟨ij,b,_⟩ := h
  have : ∀ {l : Label}, blocks.Builds l → TR l.1 := by
    intro l b
    induction b with
    | @leaf i v p =>
      obtain ⟨U,j⟩ := v
      change Trial.Hits (blockStart i) (U,j) at p
      rw [blockStart] at p
      split at p
      · unfold pureBlock at p
        split at p
        next c =>
          obtain ⟨v,q⟩ := pureOK_iff.mp (Bool.and_eq_true_iff.mp c).2
          obtain ⟨rfl,_⟩ := Prod.mk.inj ((Trial.ret_hits _).unique p)
          exact .pure v q
        next => exact p.impossible.elim
      · unfold pathBlock at p
        obtain ⟨k,hp,ht⟩ := p.split
        split at ht
        next =>
          obtain ⟨rfl,_⟩ := Prod.mk.inj ((Trial.ret_hits _).unique ht)
          obtain ⟨n,q⟩ := (endpoint_iff epsilon_jump).mp ⟨k,hp⟩
          exact .lawful (Shape.cone_lawful q)
        next => exact ht.impossible.elim
    | @join i u v w hu hv p a b =>
      obtain ⟨U,ij⟩ := u
      obtain ⟨V,kl⟩ := v
      change Trial.Hits (joinBlocks i (U,ij) (V,kl)) w at p
      unfold joinBlocks at p
      have pow : ∀ {d : Bool} {X Y : Pat} {m k}, TR X → TR Y → Trial.Hits (emitPow d (X,m) (Y,k)) w → TR w.1 := by
        intro d X Y m k hX hY p
        unfold emitPow at p
        obtain ⟨_,_,p⟩ := p.split
        obtain ⟨_,_,p⟩ := p.split
        obtain ⟨_,_,p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        change TR (powerBody d X Y)
        unfold powerBody
        split
        · exact hX.app (.stub _)
        · exact hX.app (hY.map _)
      split at p
      · unfold emitMul at p
        obtain ⟨_,_,p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        exact a.app (b.map _)
      · split at p
        · exact pow a b p
        · exact p.impossible.elim
      · split at p
        · exact pow a a p
        · exact p.impossible.elim
      · split at p
        · unfold emitNext at p
          obtain ⟨_,_,p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.close (.stub _)
        · exact p.impossible.elim
      · unfold emitIndex at p
        split at p
        · obtain ⟨_,_,p⟩ := p.split
          obtain ⟨_,_,p⟩ := p.split
          obtain ⟨_,_,p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.app (TR.placed TR.eps b _)
        · exact p.impossible.elim
  exact this b

theorem TR.expo {k : ℕ} {A : Compose.Tm} (h : Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) k U = some A) : TR U := by
  obtain ⟨_,a⟩ := expo_assembled (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) (fun h => path_assembled h) k h
  exact .asm a

theorem TR.small {f : NONote} (h : smallG n U = some f) : TR U := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp h
  exact .expo h

theorem TR.leaf {D : Desc} (h : leafG n U = some D) : TR U := by
  unfold leafG at h
  rcases Compose.Tm.orElse_cases h with h|h
  · obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,h,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,e⟩ := Mixed.Parse.decoded (T:=epsStep) epsilon_jump.toSegment h
    rw [← List.append_cancel_left e]
    exact TR.mixed p TR.eps
  · obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp h
    exact .expo h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
""")
open('ThirdRows.lean','w').write(s)
