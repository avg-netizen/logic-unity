-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenLeast; 212 of 246 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreGenBack
import LogicUnity.CrossRepo.RoadCoreGenConv
import LogicUnity.CrossRepo.RoadCoreGenInit
import LogicUnity.CrossRepo.RoadCoreGenStart

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The least copy of a free extension

`Q` is a template over the empty structure, `free emp Q e` its free extension. If the free extension has a covering by ordinals, the pointwise least covering `mp` is
an isomorphism onto a set of indecomposable ordinals (`emb`), and the sums over this set are a good set of ordinals (`good`). Each least set lies in one of these
good sets (`exists_good`).
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

open RoadFree (emp emp_sub Pt Str Laws Tm Rea Ref1 Ref2 Refl2 Bel Clo Cov Cv Gd Sta Tgt Fair free run run_ok free_inv free_r1 free_r2 free_cov stage_of io iq w0 ev il ir tmpl mem_tmpl1 mem_tmpl2 mem_tmplx tmpl_rea tmpl_clo single_lt_single map_lt_on map_le_on map_lt_iff pt_single map_ev)

variable {S : Rows} {H : Set O} {a b : O} {Q : Tm O} {e : ℕ → RoadFree.Tri O}

/-- The coverings of the free extension by ordinals. -/
def Cvs (S : Rows) (Q : Tm O) (e : ℕ → RoadFree.Tri O) : Set (O ⊕ₗ ℚ → O) := {f | Cov (free emp Q e) (strOf S Set.univ) f}

/-- The pointwise least covering. -/
noncomputable def mp (S : Rows) (Q : Tm O) (e : ℕ → RoadFree.Tri O) (x : O ⊕ₗ ℚ) : O := sInf ((fun f => f x) '' Cvs S Q e)

lemma cov_of_basis (hS : presents (· ≤ 2) true S) (hQ : Clo emp Q) {n : ℕ} {ψ : O ⊕ₗ ℚ → O} (m : ∀ x ∈ (run emp Q e n).K.E, ∀ y ∈ (run emp Q e n).K.E, x < y → ψ x < ψ y)
    (hE : ∀ x ∈ (run emp Q e n).K.E, ψ x ∈ H ∧ Ind (ψ x))
    (h1 : ∀ x l, (run emp Q e n).K.R1 x l → ∃ t, l ≤ t ∧ (run emp Q e n).K.R1 x t ∧ S 1 (ψ x) (t.map ψ).sum)
    (h2 : ∀ x y, (run emp Q e n).K.R2 x y → S 2 (ψ x) (ψ y)) : Cv emp (strOf S H) ∅ Set.univ (run emp Q e n) ψ := by
  have L := (run_ok gd₀ (sta₀ hQ) e n).inv.laws
  refine ⟨⟨m, hE, fun {x l} r => ?_, fun {x y} r => ?_⟩, fun _ h => h.elim, by simp, fun _ _ => trivial, fun _ _ _ => trivial⟩
  · obtain ⟨t, lt, r', s⟩ := h1 x l r
    have a1 := L.s1 r; have a2 := L.s1 r'
    have p1 : Pt (strOf S H).E (l.map ψ) := a1.2.1.map m hE
    have p2 : Pt (strOf S H).E (t.map ψ) := a2.2.1.map m hE
    exact (strOf_laws hS H).btw (show (strOf S H).R1 (ψ x) (t.map ψ) from ⟨hE x a1.1, p2, map_lt_on (l := [x]) m (by simpa using a1.1) a2.2.1.1 a2.2.2, s⟩) p1
      (map_lt_on (l := [x]) m (by simpa using a1.1) a1.2.1.1 a1.2.2) (map_le_on m a1.2.1.1 a2.2.1.1 lt)
  · have a1 := L.s2 r
    exact ⟨hE x a1.1, hE y a1.2.1, m x a1.1 y a1.2.1 a1.2.2, h2 x y r⟩

/-- The set `W` of points of a stage, with all generators of the stage, on which `mp` is the least copy. -/
structure Stag (S : Rows) (Q : Tm O) (e : ℕ → RoadFree.Tri O) (n : ℕ) (W : Finset (List (O ⊕ₗ ℚ))) : Prop where
  lc : Lc (free emp Q e) W
  on : ∀ l ∈ W, ∀ x ∈ l, x ∈ (run emp Q e n).K.E
  all : ∀ x ∈ (run emp Q e n).K.E, [x] ∈ W
  bas : ∀ x l, (run emp Q e n).K.R1 x l → ∃ t ∈ W, l ≤ t ∧ (run emp Q e n).K.R1 x t
  kp : Kp S (free emp Q e) W (mp S Q e)
  x1 : ∀ x, [x] ∈ W → ∀ l ∈ W, [x] < l → S 1 (mp S Q e x) (l.map (mp S Q e)).sum → (free emp Q e).R1 x l
  x2 : ∀ x y, [x] ∈ W → [y] ∈ W → x < y → S 2 (mp S Q e x) (mp S Q e y) → (free emp Q e).R2 x y
  min : MinSet S 2 (W.image fun l => (l.map (mp S Q e)).sum)

lemma Kp.congr {B : Type*} [LinearOrder B] {K : Str B} {W : Finset (List B)} {ψ χ : B → O} (hW : Lc K W) (k : Kp S K W ψ) (h : ∀ x, [x] ∈ W → ψ x = χ x) : Kp S K W χ := by
  have hl : ∀ l ∈ W, l.map χ = l.map ψ := fun l hl => List.map_congr_left fun x hx => (h x (hW.one l hl x hx)).symm
  exact ⟨fun x y hx hy l => by rw [← h x hx, ← h y hy]; exact k.mono x y hx hy l, fun x hx => by rw [← h x hx]; exact k.ind x hx,
    fun x hx l hl' r => by rw [← h x hx, hl l hl']; exact k.r1 x hx l hl' r, fun x y hx hy r => by rw [← h x hx, ← h y hy]; exact k.r2 x y hx hy r⟩

theorem exists_stag (hS : presents (· ≤ 2) true S) (hQ : Clo emp Q) (ne : (Cvs S Q e).Nonempty) (W₀ : Finset (List (O ⊕ₗ ℚ)))
    (h0 : ∀ l ∈ W₀, Pt (free emp Q e).E l) : ∃ n W, W₀ ⊆ W ∧ Stag S Q e n W := by
  obtain ⟨n, hn⟩ := stage_of (e := e) gd₀ (sta₀ hQ) (W₀.biUnion fun l => l.toFinset) (fun x hx => by
    obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.1 hx
    exact (h0 l hl).1 x (List.mem_toFinset.1 hx))
  have hn := hn n le_rfl
  have ok := (run_ok gd₀ (sta₀ hQ) e n).inv
  obtain ⟨B, hB⟩ := basis (e := e) hQ n
  let W₁ := W₀ ∪ ((run emp Q e n).Z.image fun q => [(iq q : O ⊕ₗ ℚ)]) ∪ B.filter fun t => Pt (run emp Q e n).K.E t
  have h1 : ∀ l ∈ W₁, Pt (run emp Q e n).K.E l := by
    intro l hl
    rcases Finset.mem_union.1 hl with hl | hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact ⟨fun x hx => hn x (Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 hx⟩), (h0 l hl).2⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl; exact pt_single.2 (ok.eq.2 hq)
    · exact (Finset.mem_filter.1 hl).2
  have lc1 := lc_lc h1
  have sub : (run emp Q e n).K.E ⊆ (free emp Q e).E := fun x hx => ⟨n, hx⟩
  have lcW : Lc (free emp Q e) (lc W₁) := ⟨fun l hl => (lc1.pt l hl).mono sub, lc1.one, lc1.tl⟩
  have all : ∀ x ∈ (run emp Q e n).K.E, [x] ∈ lc W₁ := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := run_new hQ hx
    exact sub_lc _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, rfl⟩)))
  have on : ∀ x, [x] ∈ lc W₁ → x ∈ (run emp Q e n).K.E := fun x hx => pt_single.1 (lc1.pt _ hx)
  have bas : ∀ x l, (run emp Q e n).K.R1 x l → ∃ t ∈ lc W₁, l ≤ t ∧ (run emp Q e n).K.R1 x t := fun x l r => by
    obtain ⟨t, ht, l1, r'⟩ := hB x l r
    exact ⟨t, sub_lc _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, (ok.laws.s1 r').2.1⟩)), l1, r'⟩
  obtain ⟨ψ, kp, x1, x2, mn, least⟩ := pat hS (free_inv (e := e) gd₀ (sta₀ hQ)).laws lcW
  have cv : Cv emp (strOf S Set.univ) ∅ Set.univ (run emp Q e n) ψ := cov_of_basis hS hQ (fun x hx y hy => kp.mono x y (all x hx) (all y hy))
    (fun x hx => ⟨trivial, kp.ind x (all x hx)⟩) (fun x l r => by
      obtain ⟨t, ht, l1, r'⟩ := bas x l r
      exact ⟨t, l1, r', kp.r1 x (all x (ok.laws.s1 r').1) t ht ⟨n, r'⟩⟩) fun x y r => kp.r2 x y (all x (ok.laws.s2 r).1) (all y (ok.laws.s2 r).2.1) ⟨n, r⟩
  obtain ⟨f', c', -, ag⟩ := free_cov gd₀ (tgt hS (univ_ref hS)) (sta₀ hQ) n cv
  have eq : ∀ x, [x] ∈ lc W₁ → ψ x = mp S Q e x := fun x hx => by
    refine le_antisymm (le_csInf (ne.image _) ?_) ?_
    · rintro _ ⟨f, hf, rfl⟩
      have hf : Cov (free emp Q e) (strOf S Set.univ) f := hf
      exact least f ⟨fun x y hx hy l => hf.mono x (sub (on x hx)) y (sub (on y hy)) l, fun x hx => (hf.mem x (sub (on x hx))).2, fun x _ l _ r => (hf.r1 r).2.2.2,
        fun x y _ _ r => (hf.r2 r).2.2.2⟩ x hx
    · rw [← ag x (on x hx)]; exact csInf_le (OrderBot.bddBelow _) ⟨f', c', rfl⟩
  have ml : ∀ l ∈ lc W₁, l.map (mp S Q e) = l.map ψ := fun l hl => List.map_congr_left fun x hx => (eq x (lcW.one l hl x hx)).symm
  refine ⟨n, lc W₁, fun l hl => sub_lc _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl)), lcW, fun l hl x hx => (lc1.pt l hl).1 x hx, all, bas,
    kp.congr lcW eq, fun x hx l hl xl s => ?_, fun x y hx hy l s => ?_, ?_⟩
  · rw [← eq x hx, ml l hl] at s; exact x1 x hx l hl xl s
  · rw [← eq x hx, ← eq y hy] at s; exact x2 x y hx hy l s
  · rwa [Finset.image_congr (g := fun l => (l.map ψ).sum) fun l hl => by simp only; rw [ml l hl]]

/-- **The least covering is an isomorphism onto its image.** -/
theorem emb (hS : presents (· ≤ 2) true S) (hQ : Clo emp Q) (ne : (Cvs S Q e).Nonempty) : Emb S (free emp Q e) (mp S Q e) := by
  have st := fun W h => exists_stag hS hQ (e := e) ne W h
  refine ⟨(free_inv gd₀ (sta₀ hQ)).laws, fun x hx y hy l => ?_, fun x hx => ?_, fun x hx l hl xl => ?_, fun x hx y hy l => ?_⟩
  · obtain ⟨n, W, h, s⟩ := st {[x], [y]} (by simp [pt_single, hx, hy])
    exact s.kp.mono x y (h (by simp)) (h (by simp)) l
  · obtain ⟨n, W, h, s⟩ := st {[x]} (by simp [pt_single, hx])
    exact s.kp.ind x (h (by simp))
  · obtain ⟨n, W, h, s⟩ := st {[x], l} (by simp [pt_single, hx, hl])
    exact ⟨s.kp.r1 x (h (by simp)) l (h (by simp)), s.x1 x (h (by simp)) l (h (by simp)) xl⟩
  · obtain ⟨n, W, h, s⟩ := st {[x], [y]} (by simp [pt_single, hx, hy])
    exact ⟨s.kp.r2 x y (h (by simp)) (h (by simp)), s.x2 x y (h (by simp)) (h (by simp)) l⟩

/-- **The sums over the least copy are a good set.** -/
theorem good (hS : presents (· ≤ 2) true S) (hQ : Clo emp Q) (he : Fair emp e) (ne : (Cvs S Q e).Nonempty) : Good S (Im (free emp Q e) (mp S Q e)) := by
  have E := emb hS hQ ne
  have pI : ∀ {l}, Pt (free emp Q e).E l → Pt IS (l.map (mp S Q e)) := fun h => h.map E.mono E.ind
  have key : ∀ F : Finset O, (F : Set O) ⊆ Im (free emp Q e) (mp S Q e) → ∃ V, MinSet S 2 V ∧ F ⊆ V ∧ (V : Set O) ⊆ Im (free emp Q e) (mp S Q e) ∧
      ∀ H', Gen S H' → (V : Set O) ⊆ H' → ∃ g : O → O, (∀ x ∈ Im (free emp Q e) (mp S Q e), g x ∈ H') ∧
        (∀ x ∈ Im (free emp Q e) (mp S Q e), ∀ y ∈ Im (free emp Q e) (mp S Q e), x < y → g x < g y) ∧ ∀ x ∈ V, g x = x := by
    intro F hF
    obtain ⟨n, W, h, s⟩ := exists_stag hS hQ (e := e) ne (F.image (lst (free emp Q e) (mp S Q e))) (by
      intro l hl; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl; exact E.lst_pt (hF hx))
    refine ⟨_, s.min, fun x hx => ?_, fun x hx => ?_, fun H' G hV => ?_⟩
    · refine Finset.mem_image.2 ⟨_, h (Finset.mem_image_of_mem _ hx), ?_⟩
      rw [Emb.lst_map (hF hx), nf_sum]
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      intro c hc
      rw [nf_eq (pI (s.lc.pt l hl))] at hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      exact ⟨y, (s.lc.pt l hl).1 y hy, rfl⟩
    · have ok := (run_ok gd₀ (sta₀ hQ) e n).inv
      have cv : Cv emp (strOf S H') ∅ Set.univ (run emp Q e n) (mp S Q e) := cov_of_basis hS hQ (fun x hx y hy => s.kp.mono x y (s.all x hx) (s.all y hy))
        (fun x hx => ⟨hV (Finset.mem_coe.2 (Finset.mem_image.2 ⟨[x], s.all x hx, by simp⟩)), s.kp.ind x (s.all x hx)⟩) (fun x l r => by
          obtain ⟨t, ht, l1, r'⟩ := s.bas x l r
          exact ⟨t, l1, r', s.kp.r1 x (s.all x (ok.laws.s1 r').1) t ht ⟨n, r'⟩⟩) fun x y r => s.kp.r2 x y (s.all x (ok.laws.s2 r).1) (s.all y (ok.laws.s2 r).2.1) ⟨n, r⟩
      obtain ⟨f, c, -, ag⟩ := free_cov gd₀ (tgt hS (G.ref hS)) (sta₀ hQ) n cv
      have g1 : Good₁ (mp S Q e '' (free emp Q e).E) (fun x => f (bk (free emp Q e) (mp S Q e) x)) :=
        ⟨fun x hx => ⟨E.Ii x hx, (c.mem _ (Emb.bk_mem hx).1).2⟩, fun x hx y hy l => c.mono _ (Emb.bk_mem hx).1 _ (Emb.bk_mem hy).1 (E.bk_mono x hx y hy l)⟩
      refine ⟨RoadCoreGen.lift fun x => f (bk (free emp Q e) (mp S Q e) x), fun x hx => G.toCl.sum _ fun d hd => ?_, fun x hx y hy l => lift_lt g1 hx hy l, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
        exact (c.mem _ (Emb.bk_mem (hx y hy)).1).1
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
        rw [RoadCoreGen.lift, nf_eq (pI (s.lc.pt l hl)), List.map_map]
        refine congrArg _ (List.map_congr_left fun y hy => ?_)
        simp only [Function.comp_apply]
        rw [E.bk_eq ((s.lc.pt l hl).1 y hy), ag y (s.on l hl y hy)]
  have rf := E.refl hS (free_ref hQ he).1 (free_ref hQ he).2
  exact ⟨gen_of hS (fun F hF => let ⟨V, h1, h2, h3, _⟩ := key F hF; ⟨V, h1, h2, h3⟩) E.cl rf.1 rf.2, key⟩

/-! ### Each least set lies in a good set -/

/-- A copy of the template in the ordinals gives a covering of the free extension. -/
theorem cov_of_rea (hS : presents (· ≤ 2) true S) (hQ : Clo emp Q) {g : Fin Q.n → O} (hg : Rea (strOf S Set.univ) Q id g) : ∃ f ∈ Cvs S Q e, ∀ i, f (w0 i) = g i := by
  have r := univ_ref hS
  obtain ⟨-, f, h1, -, h3⟩ := RoadFree.legal_of_real (e := e) (D := Set.univ) gd₀ (emp_sub _) (strOf_laws hS Set.univ) (fun h => h.elim) (RoadFree.ord_wf _) isLowerSet_univ
    (fun _ _ h => r.1 _ _ h) (fun _ h => r.2 _ _ h) hQ ⟨hg, .inl fun _ h => h.elim⟩ (fun _ => trivial) fun _ _ _ => trivial
  exact ⟨f, h1, h3⟩

theorem exists_good (hS : presents (· ≤ 2) true S) (he : Fair emp e) (U : Finset O) (hU : MinSet S 2 U) : ∃ H, Good S H ∧ (U : Set O) ⊆ H := by
  have L := strOf_laws hS Set.univ
  let T : Finset (List (O ⊕ₗ Fin (U.filter Ind).card)) := U.image fun u => (nf u).map (code (strOf S Set.univ) id U id)
  let Q : Tm O := tmpl (strOf S Set.univ) (zz U) T ∅
  have zE : ∀ i, zz U i ∈ (strOf S Set.univ).E := fun i => ⟨trivial, (zz_mem i).2⟩
  have hQ : Clo emp Q := tmpl_clo L zz_mono zE (by simp) (by simp)
  have hg : Rea (strOf S Set.univ) Q id (zz U) := tmpl_rea zz_mono zE
  obtain ⟨f, hf, fz⟩ := cov_of_rea (e := e) hS hQ hg
  have ne : (Cvs S Q e).Nonempty := ⟨f, hf⟩
  have E := emb hS hQ ne
  refine ⟨_, good hS hQ he ne, ?_⟩
  have st := start_rea (e := e) hQ
  have le : ∀ i : Fin Q.n, mp S Q e (w0 i) ≤ zz U i := fun i => by rw [← fz i]; exact csInf_le (OrderBot.bddBelow _) ⟨f, hf, rfl⟩
  have en : ∀ u ∈ U, ∀ c ∈ nf u, ∃ i, zz U i = c := fun u hu c hc => zz_surj (nf_mem hU.1 (Finset.mem_coe.2 hu) c hc) ((nf_pt u).1 c hc)
  let χ : O → O := fun c => if q : ∃ i : Fin Q.n, zz U i = c then mp S Q e (w0 q.choose) else 0
  have χz : ∀ i : Fin Q.n, χ (zz U i) = mp S Q e (w0 i) := fun i => by
    have q : ∃ j : Fin Q.n, zz U j = zz U i := ⟨i, rfl⟩
    simp only [χ, dif_pos q]; rw [zz_mono.injective q.choose_spec]
  have g1 : Good₁ {c | c ∈ U ∧ Ind c} χ := by
    refine ⟨fun c hc => ?_, fun c hc d hd l => ?_⟩
    · obtain ⟨i, rfl⟩ := zz_surj hc.1 hc.2; refine ⟨hc.2, ?_⟩; rw [χz]; exact E.ind _ (st.mem i)
    · obtain ⟨i, rfl⟩ := zz_surj hc.1 hc.2; obtain ⟨j, rfl⟩ := zz_surj hd.1 hd.2
      rw [χz, χz]; exact E.mono _ (st.mem i) _ (st.mem j) (st.mono (zz_mono.lt_iff_lt.1 l))
  have k := lift_acov (S := S) hU.1 g1
  have cov : ACov S 2 U (RoadCoreGen.lift χ) := by
    refine ⟨k.mono, k.zero, k.add, k.ind, fun u hu v hv k' k1 k2 s => ?_⟩
    rcases (presented_row_le hS k2 s).eq_or_lt with rfl | l
    · exact RnHardWall.rows_refl_of_allowed hS k1 k2 _
    have iu : Ind u := PatMat.Add.principal_of_row hS (by norm_num) (presented_row_down hS (by norm_num) k2 k1 s) l
    obtain ⟨i, rfl⟩ := zz_surj hu iu
    rw [lift_ind iu]
    rcases (show k' = 1 ∨ k' = 2 by omega) with rfl | rfl
    · have nv : ((nf v).map (code (strOf S Set.univ) id U id)).map (ev id (zz U)) = nf v := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id (nf v)]
        refine List.map_congr_left fun c hc => ?_
        obtain ⟨j, rfl⟩ := en v hv c hc
        simp only [Function.comp_apply]; rw [Dat.code_z]; rfl
      have mem : ((i : Fin Q.n), (nf v).map (code (strOf S Set.univ) id U id)) ∈ Q.P1 := by
        refine mem_tmpl1.2 ⟨.inl (Finset.mem_image_of_mem _ hv), fun x hx => ?_, ?_⟩
        · obtain ⟨c, hc, h⟩ := List.mem_map.1 hx
          obtain ⟨j, rfl⟩ := en v hv c hc
          rw [Dat.code_z] at h
          have h : (ir j : O ⊕ₗ Fin (U.filter Ind).card) = il x := h
          simp at h
        · rw [nv]
          show (strOf S Set.univ).R1 (zz U i) (nf v)
          exact ⟨zE i, Pt.mono (E' := {x | x ∈ (Set.univ : Set O) ∧ Ind x}) (fun _ h => ⟨trivial, h⟩) (nf_pt v), (single_lt_sum iu (nf_pt v)).2 (by rwa [nf_sum]), by rwa [nf_sum]⟩
      have r : (free emp Q e).R1 (w0 (n := (U.filter Ind).card) i) (((nf v).map (code (strOf S Set.univ) id U id)).map (ev io (w0 (n := (U.filter Ind).card)))) := st.r1 i _ mem
      have p := E.laws.s1 r
      have := (E.r1 _ p.1 _ p.2.1 p.2.2).1 r
      rw [χz]
      refine (congrArg (S 1 _) ?_).mpr this
      show ((nf v).map χ).sum = _
      rw [List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun c hc => ?_)
      obtain ⟨j, rfl⟩ := en v hv c hc
      simp only [Function.comp_apply]; rw [Dat.code_z, χz]; rfl
    · have iv : Ind v := ⟨(zero_le.trans_lt l).ne', PatMat.Add.target_principal hS (by norm_num) le_rfl le_rfl s l⟩
      obtain ⟨j, rfl⟩ := zz_surj hv iv
      have ij := zz_mono.lt_iff_lt.1 l
      have mem : ((i : Fin Q.n), (j : Fin Q.n)) ∈ Q.P2 := mem_tmpl2.2 ⟨zE i, zE j, l, s⟩
      rw [lift_ind iv, χz, χz]
      exact (E.r2 _ (st.mem i) _ (st.mem j) (st.mono ij)).1 (st.r2 i j mem)
  have low : ∀ x ∈ U, RoadCoreGen.lift χ x ≤ x := fun x hx => by
    have : ∀ l : List O, (∀ c ∈ l, χ c ≤ c) → (l.map χ).sum ≤ l.sum := fun l => by
      induction l with
      | nil => simp
      | cons c l ih => intro h; simp only [List.map_cons, List.sum_cons]; exact add_le_add (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
    conv_rhs => rw [← nf_sum x]
    refine this _ fun c hc => ?_
    obtain ⟨i, rfl⟩ := en x hx c hc
    rw [χz]; exact le i
  have up := hU.2.2 _ cov low
  have eq : ∀ i : Fin Q.n, mp S Q e (w0 i) = zz U i := fun i => by
    refine le_antisymm (le i) ?_
    have := up _ (zz_mem i).1
    rwa [lift_ind (zz_mem i).2, χz] at this
  intro u hu c hc
  obtain ⟨i, rfl⟩ := en u hu c hc
  exact ⟨w0 (i : Fin Q.n), st.mem i, eq i⟩

end LogicUnity.CrossRepo.RoadCoreGen
