import LogicUnity.CrossRepo.RoadWeakBaseRetOne

/-!
# WEAK BASE: the restriction theorem for the level with ω·ξ and one number m of points, in every model of RCA₀

* `good_womM`: WO(ω^(ω·m)) gives good pairs for m-tuples of names below ω^(ω·2): each name is cut in two, and WO(ω^(ω·(m + m))) follows from WO(ω^(ω·m)).
* `wom_of_resM`: from the restriction theorem back: the m parts of a name are m points with fixed exponents.
* **`retM_iff`**: for each number m of the model, `ResM 𝔐 m` is WO(ω^(ω·m)). **`retM_res`**: so for each m the two levels are equivalent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Good pairs for m-tuples of names below ω^(ω·2).** -/
theorem good_womM {m : 𝔐.N} (W : WOm 𝔐 m) : GoodP (FD Set.univ) (FL (NLt 𝔐)) m := by
  intro κ hκ h
  have hD := (pw_lin (sum_lin (nlt_lin (𝔐 := 𝔐)))).dom
  have hE := (pw_lin (nlt_lin (𝔐 := 𝔐))).dom
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun x z => x ∈ Pw (FD Set.univ) (FL (NLt 𝔐)) → (fst z ∈ Pw Set.univ (NLt 𝔐) ∧ snd z ∈ Pw Set.univ (NLt 𝔐)) ∧ Spl x (fst z) (snd z))
    (by unfold Spl; bdd [Fn0.memF hD, Fn0.memF hE, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun x => by
      by_cases hx : x ∈ Pw (FD Set.univ) (FL (NLt 𝔐))
      · obtain ⟨a, b, h⟩ := spl_ex hx; exact ⟨pair a b, fun _ => by rw [fst_pair, snd_pair]; exact h⟩
      · exact ⟨0, fun k => absurd k hx⟩
  classical
  let v (n c : 𝔐.N) : 𝔐.N := if c < m then fst (g (ent (κ n) c)) else snd (g (ent (κ n) (sb c m)))
  have hv : Fn fun w : Fin 2 → 𝔐.N => v (w 1) (w 0) := by simp only [v]; rdd [hg.app1, hκ.app1, fn_sb.app2]
  let V (n : 𝔐.N) : 𝔐.N := mkS (m + m) (v n)
  have hV : Fn fun w : Fin 1 → 𝔐.N => V (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => m + m) (g := fun w c => v (w 0) c) (.const _) hv
  have Vs (n : 𝔐.N) := mkS_spec (g := v n) (hv.app2 (F := fun c x => v x c) (.var 0) (.const n)) (m + m)
  have G (n c : 𝔐.N) (hc : c < m) := gs _ ((h n).2.2 c hc)
  have V1 (n c : 𝔐.N) (hc : c < m) : ent (V n) c = fst (g (ent (κ n) c)) := ((Vs n).2.2 c (hc.trans_le le_self_add)).trans (if_pos hc)
  have V2 (n c : 𝔐.N) (hc : c < m) : ent (V n) (m + c) = snd (g (ent (κ n) c)) :=
    ((Vs n).2.2 _ (add_lt_add_right hc m)).trans ((if_neg (not_lt.mpr (le_self_add : m ≤ m + c))).trans (by rw [sb_left]))
  obtain ⟨i, j, ij, a⟩ := good_wom (wom_add W W) V hV fun n => ⟨(Vs n).1, (Vs n).2.1, fun c hc => by
    rcases lt_or_ge c m with q | q
    · rw [V1 n c q]; exact (G n c q).1.1
    · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp q
      have hd := (add_lt_add_iff_left m).mp hc
      rw [V2 n d hd]; exact (G n d hd).1.2⟩
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  rcases spl_lt (G i c hc).2 (G j c hc).2 q with q | q
  · exact a c (hc.trans_le le_self_add) (by rw [V1 i c hc, V1 j c hc]; exact q)
  · exact a (m + c) (add_lt_add_right hc m) (by rw [V2 i c hc, V2 j c hc]; exact q)

/-- κ consists of the m parts of d. -/
def PtR (m d κ : 𝔐.N) : Prop := IsSeq κ ∧ len κ = m ∧ ∀ u, u < m → Rea.Blk d u (ent κ u)
theorem ptR_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => PtR m (v 0) (v 1) := by unfold PtR; rdd [blk_sig.ap3]
theorem ptR_ex (m : 𝔐.N) {d : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) : ∃ κ, PtR m d κ :=
  exists_seq (R := fun u y => Rea.Blk d u y) (by rdd [blk_sig.ap3]) m fun u _ => Rea.blk_ex hd u

/-- **The restriction theorem for the level with ω·ξ gives WO(ω^(ω·m)).** -/
theorem wom_of_resM {m : 𝔐.N} (R : ResM 𝔐 m) : WOm 𝔐 m := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := sum_lin l
  refine ⟨pw_lin (em_lin m), ?_⟩
  rintro ⟨F, f, fd', fs⟩
  have fd (n : 𝔐.N) : f.val n ∈ Pw (E2 𝔐) (L2 𝔐) := ⟨(fd' n).1, fun i hi => em_e2 ((fd' n).2.1 i hi), (fd' n).2.2⟩
  have fm := Ref.desc e2_lin (val_fn f) fd fun n => lexL.mp (fs n)
  have hm (i j : 𝔐.N) (q : i < j) : ∃ u, u < m ∧ ∀ y y', Rea.Blk (f.val i) u y → Rea.Blk (f.val j) u y' → LexS (NLt 𝔐) y' y := by
    obtain ⟨k, k1, k2⟩ := blk_lt (fd i) (fm j i q)
    exact ⟨_, ((fd' i).2.1 k k1).2, k2⟩
  let E (e f : 𝔐.N) : Prop := f = pair 0 e
  have hE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => E (v 0) (v 1) := by simp only [E]; bdd
  have PE : PI (NLt 𝔐) (FL (NLt 𝔐)) E := by
    rintro e _ e' _ rfl rfl
    exact ⟨nlt.trans fl00.symm, fun h => by rw [h], fun h => (pair_inj h).2⟩
  have hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => SeqR E (v 0) (v 1) := Fn0.seqR hE (.var 0) (.var 1)
  obtain ⟨κ₀, hκ₀, ks⟩ := fn_ch (R := fun n y => PtR m (f.val n) y) (by rdd [(ptR_sig m).ap2, (val_fn f).app1]) fun n => ptR_ex m (fd n)
  obtain ⟨κ, hκ, κs⟩ := fn_ch (R := fun n z => IsSeq z ∧ len z = m ∧ ∀ u, u < m → SeqR E (ent (κ₀ n) u) (ent z u)) (by rdd [hS.ap2, hκ₀.app1]) fun n => by
    obtain ⟨z, h1, h2, h3⟩ := exists_seq (R := fun u y => SeqR E (ent (κ₀ n) u) y) (by bdd [hS.app2, Fn0.ent]) m fun u hu => by
      obtain ⟨y, h1, h2, h3⟩ := seq_fn (g := fun i => pair 0 (ent (ent (κ₀ n) u) i)) (by bdd [Fn0.ent]) (len (ent (κ₀ n) u))
      exact ⟨y, ((ks n).2.2 u hu).1, h1, h2.symm, h3⟩
    exact ⟨z, h1, h2, h3⟩
  have g0 (n u i : 𝔐.N) (hu : u < m) (hi : i < len (ent (κ n) u)) : ∃ k, ent (ent (κ n) u) i = pair 0 k := ⟨_, ((κs n).2.2 u hu).2.2.2 i (((κs n).2.2 u hu).2.2.1 ▸ hi)⟩
  have κc (n : 𝔐.N) : CanM m 0 (κ n) := by
    refine ⟨⟨(κs n).1, (κs n).2.1, fun u hu => ?_⟩, fun u hu j hj q => ?_, fun v hv => absurd hv (not_lt_zero v)⟩
    · refine PI.pw PE ((κs n).2.2 u hu) (((ks n).2.2 u hu).pw (fd n)) fun i hi => ?_
      obtain ⟨k, e⟩ := g0 n u i hu hi
      rw [e]; exact fd0 _
    · obtain ⟨k, e⟩ := g0 n u j hu hj
      rw [e, fst_pair] at q; exact absurd q ne01
  have drop {i j : 𝔐.N} (q : i < j) : ∃ u, u < m ∧ LexS (FL (NLt 𝔐)) (ent (κ j) u) (ent (κ i) u) := by
    obtain ⟨u, um, k⟩ := hm i j q
    exact ⟨u, um, PE.lex ((κs j).2.2 u um) ((κs i).2.2 u um) (k _ _ ((ks i).2.2 _ um) ((ks j).2.2 _ um))⟩
  obtain ⟨τ, hτ, τs⟩ := tauM_ex m
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj (i j : 𝔐.N) (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := canM_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    obtain ⟨u, hu, k⟩ := drop q
    rw [this] at k
    exact (pw_lin o).irr _ ((κc i).1.2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ inj
  obtain ⟨T, T1, T2⟩ := R _ hΘ
  obtain ⟨-, T3⟩ := T2 Set.univ (NLt 𝔐) nat_wo
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  -- the least tuple of the type is the tuple itself
  obtain ⟨w, κ', e1, e2, e3⟩ := canM_ex l r1.1.1
  obtain rfl := canM_uniq e2 (κc (h x)) ((canM_typ l r1.1.1 e1 e2.1 e3).mp r1.1.2) (e ▸ ts _)
  obtain ⟨u, hu, k⟩ := drop (hhm _ _ xT)
  have eq : ent ρ u = ent (κ (h x)) u := by
    have b := e3 u hu
    refine seq_ext b.2.1 b.1 b.2.2.1.symm fun i hi => ?_
    have hi := b.2.2.1.symm ▸ hi
    obtain ⟨k, c⟩ := g0 _ u i hu hi
    rcases (b.2.2.2 i hi).cases with ⟨n, c1, c2⟩ | ⟨_, _, c1, -⟩
    · rw [c1, c2]
    · exact absurd (c.symm.trans c1) ne_pair
  exact r2 u hu (eq ▸ k)

/-- **The restriction theorem for the level with ω·ξ, for one number m of points of the model, is WO(ω^(ω·m))**, in every model of RCA₀. -/
theorem retM_iff {m : 𝔐.N} : ResM 𝔐 m ↔ WOm 𝔐 m := ⟨wom_of_resM, fun W => resM_of_good (good_womM W)⟩
/-- **For each m of the model the levels ω^X and ω·ξ are equivalent.** -/
theorem retM_res {m : 𝔐.N} : ResM 𝔐 m ↔ ResB 𝔐 m := retM_iff.trans ret_iff.symm

end LogicUnity.CrossRepo.WeakBase.Ret
