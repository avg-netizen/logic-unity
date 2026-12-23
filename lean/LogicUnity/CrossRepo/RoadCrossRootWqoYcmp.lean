import LogicUnity.CrossRepo.RoadCrossRootWqoYwrd
/-!
# CROSS-ROOT: a reader for wide blocks that follows the rows, no reading of a word is lost

* **`wdB_cmp`**: from complete readings of shorter rows, every word has an answer with its key, and all its parts, letters and cuts are noted.
* **`wdF_snd`, `wdF_cmp`**, `wdT_spec`: the reader of words, without and with a table, is right and complete.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel)
namespace Wide
variable {a : At} {Ks : List SK} {i j n m : ℕ} {S R U X : Pat} {rb : Rb} {w : Ww} {k k' : SK} {t e c : Tm}
variable {A B : List (Ke × List It)} {S₁ : Pat} {K K' : Ke} {L M : List It}

theorem full_st {s : St} (h : ∀ X, s.has X = true → .has X ∈ L) : Full j (.st s) L :=
  ⟨fun X _ _ q => h X (by rw [Ww.has] at q; exact q),fun X _ _ q => by simp [Ww.hit] at q,fun p q => by simp [Ww.dep,Ww.dS] at q⟩

theorem ansC_cmp (h : (K,L) ∈ A) : (clK a Ks oneT K,L.flatMap itC) ∈ ansC a Ks j i [nodeRow j (j+i)] A := by
  rw [ansC,if_pos rfl]; exact List.mem_map.mpr ⟨_,h,rfl⟩
theorem full_cp (h : Full j w L) : Full j (.cp w) (L.flatMap itC) := by
  refine ⟨fun X n y q => ?_,fun X n y q => ?_,fun p q o g => ?_⟩
  · rw [Ww.has] at q
    exact List.mem_flatMap.mpr ⟨_,h.has X n y q,List.mem_cons_self⟩
  · rw [Ww.hit] at q
    exact List.mem_flatMap.mpr ⟨_,h.has X n y q,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · rcases p with _|⟨_|_|_|_,p⟩
    all_goals first | (exfalso; simp [Ww.dep,Ww.dS] at q; done) | skip
    refine List.mem_flatMap.mpr ⟨_,h.ent p ?_ o (fun X e => by have := g X e; rw [Ww.has] at this; exact this),List.mem_singleton.mpr ?_⟩
    · rw [Ww.dep,Ww.dep,Ww.dS] at q
      cases d : w.dep p true with
      | some _ => exact .inl rfl
      | none => rw [d] at q; exact .inr (.inr (by simpa using q))
    · rw [Ww.mkpos,Ww.dep,Ww.dep,Ww.dS]
      cases w.dep p true <;> rfl

theorem ansL_cmp {Y : Bl} (hY : CmpB Y.rows (rb Y.rows)) (x : Y.ex = some e) (l : letB (some e) = true) (h : (K,L) ∈ A) (f : Full j w L) :
    ∃ M, (clK a Ks e K,M) ∈ ansL rb a Ks j i (relabel (j-3) (j-4+i) Y.rows) A ∧ Full j (.ov w Y) M := by
  obtain ⟨N,mN,g⟩ := hY Y e rfl x
  refine ⟨L.flatMap itO ++ N.flatMap fun Y => .has Y::(if (atm (some e)).isNone = true then [.hit Y] else []),?_,?_⟩
  · unfold ansL
    dsimp only
    rw [unlayer_relabel,if_pos rfl]
    refine List.mem_flatMap.mpr ⟨_,mN,?_⟩
    rw [if_pos l]
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  · refine ⟨fun X n y q => ?_,fun X n y q => ?_,fun p q => by simp [Ww.dep,Ww.dS] at q⟩
    · rw [Ww.has,Bool.or_eq_true] at q
      rcases q with q|q
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,f.has X n y q,List.mem_cons_self⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,g X n y q,List.mem_cons_self⟩)
    · rw [Ww.hit,Bool.or_eq_true,Bool.and_eq_true] at q
      rcases q with q|⟨q,q'⟩
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,f.has X n y q,List.mem_cons_of_mem _ List.mem_cons_self⟩)
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,g X n y q',List.mem_cons_of_mem _ ?_⟩)
        rw [x] at q
        rw [if_pos q]; exact List.mem_singleton_self _

theorem ansR_cmp {p : List Dir} {s : ℕ × ℕ} {v : ℕ} (x : w.dS p = some s) (h : (K,L) ∈ A) (f : Full j w L) :
    ∃ M, (clK a Ks (rpT (s.2+v) s.1) K,M) ∈ (A.flatMap fun u => u.2.flatMap (ansR a Ks j i (rowsTo (w.mkpos p j) (j+i) (v+1)) u)) ∧ Full j (.mk w p v) M := by
  have c : (w.dep p true).isSome = true ∨ (w.dep p false).isSome = true ∨ (w.dS p).isSome = true := .inr (.inr (by rw [x]; rfl))
  have m0 := f.ent p c none (fun X e => by cases e)
  rw [x] at m0
  have ll : (rowsTo (w.mkpos p j) (j+i) (v+1)).length = v+1 := rowsTo_length _ _ _
  refine ⟨.ent (w.mkpos p j) none none (some (s.1,s.2+v+1)) none::itM (w.mkpos p j) s (s.1,s.2+v+1) L,
    List.mem_flatMap.mpr ⟨_,h,List.mem_flatMap.mpr ⟨_,m0,?_⟩⟩,?_⟩
  · simp only [ansR]
    rw [ll,if_pos ⟨by simp [rowsTo],rfl⟩]
    exact List.mem_singleton_self _
  · have key : ∀ X, X ≠ [] → AtB X → w.has X = true → ∀ t ∈ [It.has X,.hit X,.ent (w.mkpos p j) none none (some (s.1,s.2+v+1)) (some X)],
        t ∈ itM (w.mkpos p j) s (s.1,s.2+v+1) L := fun X n y q t m => by
      have m1 := f.ent p c (some X) (fun Z e => by rw [← Option.some.inj e]; exact ⟨n,y,q⟩)
      refine List.mem_flatMap.mpr ⟨_,m1,?_⟩
      dsimp only
      rw [if_pos ⟨rfl,x⟩]; exact m
    refine ⟨fun X n y q => ?_,fun X n y q => ?_,fun p' q o g => ?_⟩
    · rw [Ww.has] at q; exact List.mem_cons_of_mem _ (key X n y q _ (by simp))
    · rw [Ww.hit] at q; exact List.mem_cons_of_mem _ (key X n y q _ (by simp))
    · rcases p' with _|⟨_|_|_|_,_|⟨_,_⟩⟩
      all_goals first | (exfalso; simp [Ww.dep,Ww.dS] at q; done) | skip
      have e1 : (Ww.mk w p v).dep [.s] true = none := by simp [Ww.dep]
      have e2 : (Ww.mk w p v).dep [.s] false = none := by simp [Ww.dep]
      rw [e1,e2,Ww.mkpos,Ww.dS,x]
      cases o with
      | none => exact List.mem_cons_self
      | some X =>
        obtain ⟨n,y,q⟩ := g X rfl
        rw [Ww.has] at q
        exact List.mem_cons_of_mem _ (key X n y q _ (by simp))

theorem ansW_cmp {u v : Ww} (h : (K,L) ∈ A) (h' : (K',M) ∈ B) (f : Full j u L) (f' : Full (j+(u.den j).length) v M) :
    ∃ N, (catK K K',N) ∈ ansW j (u.den j).length A B ∧ Full j (.cat u v) N := by
  refine ⟨_,List.mem_flatMap.mpr ⟨_,h',List.mem_map.mpr ⟨_,h,rfl⟩⟩,?_⟩
  dsimp only
  have h1 : ∀ X, X ≠ [] → AtB X → u.has X = true → .has X ∈ L.flatMap itL := fun X n y q => List.mem_flatMap.mpr ⟨_,f.has X n y q,List.mem_singleton_self _⟩
  have h2 : ∀ X, X ≠ [] → AtB X → v.has X = true → .has X ∈ M.flatMap itR := fun X n y q => List.mem_flatMap.mpr ⟨_,f'.has X n y q,List.mem_singleton_self _⟩
  refine ⟨fun X n y q => ?_,fun X n y q => by simp [Ww.hit] at q,fun p q o g => ?_⟩
  · rw [Ww.has,Bool.or_eq_true] at q
    simp only [List.mem_append]
    exact q.elim (fun q => .inr (.inl (h1 X n y q))) (fun q => .inr (.inr (.inl (h2 X n y q))))
  · have g' : ∀ X, o = some X → X ≠ [] ∧ AtB X ∧ (u.has X = true ∨ v.has X = true) := fun X e => by
      have := g X e; rw [Ww.has,Bool.or_eq_true] at this; exact this
    simp only [List.mem_append]
    rcases p with _|⟨_|_|_|_,p⟩
    all_goals first | (exfalso; simp [Ww.dep,Ww.dS] at q; done) | skip
    · have e : (Ww.cat u v).dS [] = none := by simp [Ww.dS]
      rw [Ww.mkpos,Ww.dep,Ww.dep,e]
      cases o with
      | none => exact .inl (List.mem_singleton_self _)
      | some X =>
        obtain ⟨n,y,q⟩ := g' X rfl
        rcases q with q|q
        · exact .inr (.inr (.inr (.inr (.inr (.inl (mem_itX.mpr ⟨_,_,_,_,_,rfl,List.mem_singleton_self _,h1 X n y q⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (mem_itX.mpr ⟨_,_,_,_,_,rfl,List.mem_singleton_self _,h2 X n y q⟩))))))
    · rw [Ww.dep,Ww.dep,Ww.dS] at q ⊢
      rw [Ww.mkpos]
      have a1 : ∀ o : Option Pat, (∀ X, o = some X → X ≠ [] ∧ AtB X ∧ u.has X = true) →
          .ent (u.mkpos p j) (u.dep p true) (u.dep p false) (u.dS p) o ∈ L.flatMap itL := fun o g =>
        List.mem_flatMap.mpr ⟨_,f.ent p q o g,List.mem_singleton_self _⟩
      cases o with
      | none => exact .inr (.inl (a1 none fun X e => by cases e))
      | some X =>
        obtain ⟨n,y,r⟩ := g' X rfl
        rcases r with r|r
        · exact .inr (.inl (a1 _ fun Z e => by rw [← Option.some.inj e]; exact ⟨n,y,r⟩))
        · exact .inr (.inr (.inr (.inl (mem_itX.mpr ⟨_,_,_,_,_,rfl,a1 none (fun X e => by cases e),h2 X n y r⟩))))
    · have e : (Ww.cat u v).dS (.r::p) = none := by simp [Ww.dS]
      rw [Ww.dep,Ww.dep,e] at q ⊢
      rw [Ww.mkpos]
      have q : (v.dep p false).isSome = true := by simpa using q
      have a1 : ∀ o : Option Pat, (∀ X, o = some X → X ≠ [] ∧ AtB X ∧ v.has X = true) →
          .ent (v.mkpos p (j+(u.den j).length)) (v.dep p false) (v.dep p false) none o ∈ M.flatMap itR := fun o g =>
        List.mem_flatMap.mpr ⟨_,f'.ent p (.inr (.inl q)) o g,List.mem_singleton_self _⟩
      cases o with
      | none => exact .inr (.inr (.inl (a1 none fun X e => by cases e)))
      | some X =>
        obtain ⟨n,y,r⟩ := g' X rfl
        rcases r with r|r
        · exact .inr (.inr (.inr (.inr (.inl (mem_itX.mpr ⟨_,_,_,_,_,rfl,a1 none (fun X e => by cases e),h1 X n y r⟩)))))
        · exact .inr (.inr (.inl (a1 _ fun Z e => by rw [← Option.some.inj e]; exact ⟨n,y,r⟩)))

/-- **From complete readings of shorter rows, no word is lost.** -/
theorem wdB_cmp {rec : ℕ → Pat → List (Ke × List It)} (hj : 4 < j) (hr : ∀ X, X.length < S.length → CmpB X (rb X))
    (h : ∀ j' S', 4 < j' → S'.length < S.length → CmpW a Ks j' S' (rec j' S')) : CmpW a Ks j S (wdB rb a Ks rec j S) := by
  intro w wf den hk
  subst den
  suffices q : ∃ L, (w.ke a Ks,L) ∈ (ansS rb a Ks j (w.den j) ++ (List.range (w.den j).length).flatMap fun i => if i = 0 then [] else
      match rec j ((w.den j).take i) with
      | [] => []
      | A => ansC a Ks j i ((w.den j).drop i) A ++ (ansL rb a Ks j i ((w.den j).drop i) A ++
          (A.flatMap (fun u => u.2.flatMap (ansR a Ks j i ((w.den j).drop i) u)) ++ ansW j i A (rec (j+i) ((w.den j).drop i))))) ∧ Full j w L by
    obtain ⟨L,m,f⟩ := q
    obtain ⟨M,m,s⟩ := grp_in m
    refine ⟨M,?_,f.mono s⟩
    unfold wdB
    rw [if_pos (by rw [wide_pw wf hj]; rfl)]; exact m
  have pick : ∀ {u : Ww} {R : Pat} {K : Ke} {L : List It} {z : Ke × List It}, w.den j = u.den j ++ R → R ≠ [] → (K,L) ∈ rec j (u.den j) →
      z ∈ ansC a Ks j (u.den j).length R (rec j (u.den j)) ++ (ansL rb a Ks j (u.den j).length R (rec j (u.den j)) ++
        ((rec j (u.den j)).flatMap (fun x => x.2.flatMap (ansR a Ks j (u.den j).length R x)) ++
          ansW j (u.den j).length (rec j (u.den j)) (rec (j+(u.den j).length) R))) →
      z ∈ (ansS rb a Ks j (w.den j) ++ (List.range (w.den j).length).flatMap fun i => if i = 0 then [] else
      match rec j ((w.den j).take i) with
      | [] => []
      | A => ansC a Ks j i ((w.den j).drop i) A ++ (ansL rb a Ks j i ((w.den j).drop i) A ++
          (A.flatMap (fun u => u.2.flatMap (ansR a Ks j i ((w.den j).drop i) u)) ++ ansW j i A (rec (j+i) ((w.den j).drop i))))) := by
    intro u R K L z e ne mA mz
    have p := u.pos j
    have p' := List.length_pos_iff.mpr ne
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u.den j).length,List.mem_range.mpr (by rw [e,List.length_append]; omega),?_⟩)
    rw [if_neg (by omega),e,List.take_left,List.drop_left]
    split
    next q => rw [q] at mA; cases mA
    · exact mz
  have less : ∀ {u : Ww} {R : Pat}, w.den j = u.den j ++ R → R ≠ [] → (u.den j).length < (w.den j).length := fun e ne => by
    have p' := List.length_pos_iff.mpr ne
    rw [e,List.length_append]; omega
  cases w with
  | st s =>
    rw [Ww.wf] at wf
    obtain ⟨k,hs⟩ := Option.isSome_iff_exists.mp wf
    have ks := hk s (List.mem_singleton_self _) k hs
    rw [Ww.den] at hr ⊢
    obtain ⟨L,m,f⟩ := stK_cmp hj hr hs
    refine ⟨L,List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,m,?_⟩),full_st f⟩
    rw [if_pos ks]
    refine List.mem_singleton.mpr (Prod.ext ?_ rfl)
    unfold Ww.ke
    refine Prod.ext (by rw [Ww.top]; exact hs) (Prod.ext (List.map_congr_left fun k _ => ?_) (by rw [Ww.lst]; exact hs))
    rw [Ww.inc,hs]; rfl
  | cp u =>
    rw [Ww.wf] at wf
    have e : (Ww.cp u).den j = u.den j ++ [nodeRow j (j+(u.den j).length)] := by rw [Ww.den,capStep]
    obtain ⟨L,m,f⟩ := h j _ hj (less e (by simp)) u wf rfl hk
    exact ⟨_,by rw [ke_cp (Ww.top_ks (w:=u) hk)]; exact pick e (by simp) m (List.mem_append_left _ (ansC_cmp m)),full_cp f⟩
  | ov u Y =>
    rw [Ww.wf,Bool.and_eq_true] at wf
    obtain ⟨x,hx,nx⟩ := let_some wf.2
    have e : (Ww.ov u Y).den j = u.den j ++ relabel (j-3) (j-4+(u.den j).length) Y.rows := by rw [Ww.den,Product.placed]
    have ne : relabel (j-3) (j-4+(u.den j).length) Y.rows ≠ [] := fun q => by
      have := len_pos hx nx
      rw [← relabel_len (j-3) (j-4+(u.den j).length) Y.rows,q] at this; exact absurd this (lt_irrefl _)
    have l1 := u.pos j
    have hY := hr Y.rows (by rw [e,List.length_append,relabel_len]; omega)
    obtain ⟨L,m,f⟩ := h j _ hj (less e ne) u wf.1 rfl hk
    obtain ⟨M,m',f'⟩ := ansL_cmp (a:=a) (Ks:=Ks) (i:=(u.den j).length) hY hx (by rw [← hx]; exact wf.2) m f
    exact ⟨M,by rw [ke_ov (Ww.top_ks (w:=u) hk) hx]; exact pick e ne m (List.mem_append_right _ (List.mem_append_left _ m')),f'⟩
  | mk u p v =>
    rw [Ww.wf,Bool.and_eq_true] at wf
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp wf.2
    have e := Ww.mk_den (v:=v) hs j
    have ne : rowsTo (u.mkpos p j) (j+(u.den j).length) (v+1) ≠ [] := by simp [rowsTo]
    obtain ⟨L,m,f⟩ := h j _ hj (less e ne) u wf.1 rfl hk
    obtain ⟨M,m',f'⟩ := ansR_cmp (a:=a) (Ks:=Ks) (i:=(u.den j).length) (v:=v) hs m f
    exact ⟨M,by rw [ke_mk (Ww.top_ks (w:=u) hk) hs]; exact pick e ne m (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m'))),f'⟩
  | cat u v =>
    rw [Ww.wf,Bool.and_eq_true] at wf
    have e : (Ww.cat u v).den j = u.den j ++ v.den (j+(u.den j).length) := by rw [Ww.den,two]
    have ne : v.den (j+(u.den j).length) ≠ [] := List.length_pos_iff.mp (v.pos _)
    have l1 := u.pos j
    obtain ⟨L,m,f⟩ := h j _ hj (less e ne) u wf.1 rfl fun s q => hk s (List.mem_append_left _ q)
    obtain ⟨L',m',f'⟩ := h (j+(u.den j).length) _ (by omega) (by rw [e,List.length_append]; omega) v wf.2 rfl fun s q => hk s (List.mem_append_right _ q)
    obtain ⟨M,m1,f1⟩ := ansW_cmp m m' f f'
    exact ⟨M,by rw [ke_cat]; exact pick e ne m (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m1))),f1⟩

/-! ## The reader of words -/

theorem wdF_snd (hr : ∀ X, SndB X (rb X)) : ∀ (m : ℕ) {j : ℕ} {S : Pat}, 4 < j → SndW a Ks j S (wdF rb a Ks m j S)
  | 0, _, _, _ => fun u m => by cases m
  | m+1, _, _, hj => by rw [wdF]; exact wdB_snd hr (fun _ _ h => wdF_snd hr m h) hj
theorem wdF_cmp : ∀ (m : ℕ) {j : ℕ} {S : Pat}, 4 < j → S.length < m → (∀ X, X.length < S.length → CmpB X (rb X)) → CmpW a Ks j S (wdF rb a Ks m j S)
  | 0, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | m+1, _, S, hj, l, hr => by
    rw [wdF]
    exact wdB_cmp hj hr fun j' S' h l' => wdF_cmp m h (by omega) fun X q => hr X (by omega)

/-- What an entry of the table says is right, and complete if the blocks shorter than `n` are read completely. -/
def TabOk (a : At) (Ks : List SK) (n : ℕ) (tb : WTab) : Prop :=
  ∀ e ∈ tb, 4 < e.1.1 → SndW a Ks e.1.1 e.1.2 e.2.get ∧ (e.1.2.length ≤ n → CmpW a Ks e.1.1 e.1.2 e.2.get)
theorem wlk_spec {tb : WTab} (hr : ∀ X, SndB X (rb X)) (hc : ∀ X, X.length < n → CmpB X (rb X)) (h : TabOk a Ks n tb) (hj : 4 < j) :
    SndW a Ks j S (wlk rb a Ks tb j S) ∧ (S.length ≤ n → CmpW a Ks j S (wlk rb a Ks tb j S)) := by
  unfold wlk
  split
  next e q =>
    have m := List.mem_of_find?_eq_some q
    have k : e.1 = (j,S) := by simpa using List.find?_some q
    have := h e m
    rw [k] at this; exact this hj
  next => exact ⟨wdF_snd hr _ hj,fun l => wdF_cmp _ hj (Nat.lt_succ_self _) fun X q => hc X (by omega)⟩
theorem wtab_ok (hr : ∀ X, SndB X (rb X)) (hc : ∀ X, X.length < n → CmpB X (rb X)) : ∀ l, TabOk a Ks n (wtab rb a Ks l)
  | [] => fun e m => by cases m
  | (j,S)::l => fun e m hj => by
    rcases List.mem_cons.mp m with rfl|m
    · change SndW a Ks j S (wdB rb a Ks (wlk rb a Ks (wtab rb a Ks l)) j S) ∧ (S.length ≤ n → CmpW a Ks j S (wdB rb a Ks (wlk rb a Ks (wtab rb a Ks l)) j S))
      have q := wtab_ok hr hc l
      exact ⟨wdB_snd hr (fun _ _ h => (wlk_spec hr hc q h).1) hj,fun b => wdB_cmp hj (fun X l => hc X (by omega)) fun _ _ h l => (wlk_spec hr hc q h).2 (by omega)⟩
    · exact wtab_ok hr hc l e m hj
/-- **The reader of words** is right, and complete if the shorter blocks are read completely. -/
theorem wdT_spec (hr : ∀ X, SndB X (rb X)) (hc : ∀ X, X.length < S.length → CmpB X (rb X)) (hj : 4 < j) :
    SndW a Ks j S (wdT rb a Ks j S) ∧ CmpW a Ks j S (wdT rb a Ks j S) := by
  obtain ⟨p,q⟩ := wlk_spec (S:=S) hr hc (wtab_ok (a:=a) (Ks:=Ks) hr hc (segs j S)) hj
  exact ⟨p,q le_rfl⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
