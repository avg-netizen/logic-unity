import LogicUnity.CrossRepo.RoadFootIndexTerm

/-!
# The normal term of any hydra with labels: every smaller normal sum is passed; the rank

Second half of `foothills/R/NOTE.md`, section 36.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexTerm
open RoadFootIndex
open FoothillLabels (G)
universe u
variable {ι : Type u} [LinearOrder ι]

inductive Chd (e : ι ×ₗ T ι) : T ι → Prop
  | here (R) : Chd e (cn e R)
  | there (d) {R} : Chd e R → Chd e (cn d R)
theorem ad_pass {e e' : ι ×ₗ T ι} {V : T ι} : ∀ {s}, s < ad e V → (∀ d, Chd d s → d < e → d < e') → s < ad e' V := by
  induction V using ind with
  | h =>
    intro s
    induction s using ind with
    | h => exact fun _ _ => nil_cn
    | h' d R _ =>
      intro h p
      rcases cn_lt.1 h with q | ⟨_, q⟩
      · exact cn_lt.2 (.inl (p d (.here R) q))
      · exact absurd q (not_lt_nil _)
  | h' c V ih =>
    intro s
    induction s using ind with
    | h => exact fun _ _ => (nil_le _).trans_lt (lt_ad _ _)
    | h' d R _ =>
      intro h p
      rcases le_or_gt e c with g | g
      · rw [ad_ge g] at h
        rcases le_or_gt e' c with g' | g'
        · rw [ad_ge g']
          rcases cn_lt.1 h with q | ⟨rfl, q⟩
          · exact cn_lt.2 (.inl q)
          · exact cn_lt.2 (.inr ⟨rfl, ih q fun x hx => p x (.there _ hx)⟩)
        · rw [ad_cut g']
          rcases cn_lt.1 h with q | ⟨rfl, q⟩
          exacts [cn_lt.2 (.inl (q.trans g')), cn_lt.2 (.inl g')]
      · rw [ad_cut g] at h
        have q := p d (.here R) ((cn_lt.1 h).resolve_right fun q => not_lt_nil _ q.2)
        rcases le_or_gt e' c with g' | g'
        · rw [ad_ge g']; exact cn_lt.2 (.inl (q.trans_le g'))
        · rw [ad_cut g']; exact cn_lt.2 (.inl q)
theorem adm_pass {e e' : ι ×ₗ T ι} {m : T ι} : ∀ {s m'}, ¬ Big e m → s < ad e m → (∀ M z, z ≠ T.nil → m = ap M z → M < m') →
    (∀ d, Chd d s → d < e → d < e') → s < m' ∨ ¬ Big e' m' ∧ s < ad e' m' := by
  induction m using ind with
  | h => exact fun h => absurd trivial h
  | h' c M ih =>
    intro s m' hB h p1 p
    have n0 : T.nil < m' := p1 .nil (cn c M) nil_cn.ne' rfl
    induction m' using ind with
    | h => exact absurd n0 (not_lt_nil _)
    | h' x r _ =>
      induction s using ind with
      | h => exact .inl n0
      | h' d R _ =>
        rcases le_or_gt e c with g | g
        · have hM : ¬ Big e M := fun q => hB ⟨g, q⟩
          have hM0 : M ≠ T.nil := fun q => hM (q ▸ trivial)
          have hx : c ≤ x := by
            rcases cn_lt.1 (p1 (cn c .nil) M hM0 rfl) with q | ⟨q, _⟩
            exacts [q.le, q.le]
          rw [ad_ge g] at h
          rcases cn_lt.1 h with q | ⟨rfl, q⟩
          · exact .inl (cn_lt.2 (.inl (q.trans_le hx)))
          rcases hx.lt_or_eq with hx | rfl
          · exact .inl (cn_lt.2 (.inl hx))
          rcases le_or_gt e' d with g' | g'
          · rcases ih hM q (fun M' z hz e => (cn_lt.1 (p1 (cn d M') z hz (by rw [e]; rfl))).resolve_left (lt_irrefl _) |>.2)
              (fun x hx => p x (.there _ hx)) with q | ⟨q, q'⟩
            · exact .inl (cn_lt.2 (.inr ⟨rfl, q⟩))
            · exact .inr ⟨fun b => q b.2, by rw [ad_ge g']; exact cn_lt.2 (.inr ⟨rfl, q'⟩)⟩
          · exact .inr ⟨fun b => g'.not_ge b.1, by rw [ad_cut g']; exact cn_lt.2 (.inl g')⟩
        · rw [ad_cut g] at h
          have q := p d (.here R) ((cn_lt.1 h).resolve_right fun q => not_lt_nil _ q.2)
          rcases lt_or_ge d x with a | a
          · exact .inl (cn_lt.2 (.inl a))
          · exact .inr ⟨fun b => (a.trans_lt q).not_ge b.1, by rw [ad_cut (a.trans_lt q)]; exact cn_lt.2 (.inl q)⟩
theorem cb_pass {V m m' s : T ι} {e e'} (h : s < cb V m e) (h2 : s < m → s < m') (p1 : ∀ M z, z ≠ T.nil → m = ap M z → M < m')
    (p : ∀ d, Chd d s → d < e → d < e') : s < cb V m' e' := by
  unfold cb at h
  split_ifs at h with a b
  · exact (ad_pass h p).trans_le (ad_cb _ _ _)
  · exact (h2 h).trans_le (cb_m _ _ _)
  · rcases adm_pass b h p1 p with q | ⟨q, q'⟩
    exacts [q.trans_le (cb_m _ _ _), q'.trans_le (adm_cb q)]

/-! ### Beginnings -/

theorem pr_ad {e : ι ×ₗ T ι} {V : T ι} : ∀ {M z}, z ≠ T.nil → ad e V = ap M z → ∃ z', V = ap M z' ∧ (¬ Big e V → z' ≠ T.nil) := by
  induction V using ind with
  | h =>
    intro M z hz h
    refine ⟨.nil, ?_, fun b => absurd trivial b⟩
    cases M with
    | nil => rfl
    | cons k X M => exact absurd (T.cons.inj h).2.2.symm (ap_ne M hz)
  | h' c V ih =>
    intro M z hz h
    cases M with
    | nil => exact ⟨_, rfl, fun _ => nil_cn.ne'⟩
    | cons k X M =>
      rcases le_or_gt e c with g | g
      · rw [ad_ge g] at h
        obtain ⟨a, b, h⟩ := T.cons.inj h
        obtain ⟨z', h1, h2⟩ := ih hz h
        refine ⟨z', ?_, fun q => h2 fun q' => q ⟨g, q'⟩⟩
        show T.cons _ _ V = T.cons k X (ap M z')
        rw [a, b, ← h1]
      · rw [ad_cut g] at h
        exact absurd (T.cons.inj h).2.2.symm (ap_ne M hz)
theorem pr_cb {V m r : T ι} {e M z} (hz : z ≠ T.nil) (h : cb V m e = ap M z) (hV : V < r) (hm : ∀ z, z ≠ T.nil → m = ap M z → M < r) : M < r := by
  unfold cb at h
  split_ifs at h with a b
  · obtain ⟨z', h, _⟩ := pr_ad hz h; exact (h ▸ le_ap M z' : M ≤ V).trans_lt hV
  · exact hm z hz h
  · obtain ⟨z', h, h'⟩ := pr_ad hz h; exact hm z' (h' b) h
variable {Λ : Finset ι} [WellFoundedLT ι]
/-- Every proper beginning of the value of `X` is below the value of `X'`. -/
def Pr (Λ : Finset ι) (X' X : G ι) (l : ι) : Prop := ∀ M z, z ≠ T.nil → f Λ X l = ap M z → M < f Λ X' l
omit [WellFoundedLT ι] in
theorem pr_nil (X' : G ι) (l) : Pr Λ X' .nil l := fun M _ hz h => absurd h.symm (ap_ne M hz)
theorem pr_gen {X' S Z : G ι} {k} (hS : ∀ q, f Λ S q < f Λ X' q) (hZ : ∀ q ≤ k, ∀ M z, z ≠ T.nil → f Λ Z q = ap M z → M < f Λ X' q) :
    ∀ l, Pr Λ X' (.pt S k Z) l := by
  intro l
  induction l using (nx_wf Λ).induction with
  | _ l ih =>
    intro M z hz h
    rcases lt_or_ge k l with c | c
    · rw [f_gt c] at h
      obtain ⟨z', h, _⟩ := pr_ad hz h
      exact (h ▸ le_ap M z' : M ≤ f Λ S l).trans_lt (hS l)
    by_cases n : ∃ r, Nx Λ l r ∧ r < k
    · obtain ⟨r, n, hr⟩ := n
      rw [f_lo c n hr] at h
      rcases max_choice (f Λ (.pt S k Z) r) (cb (f Λ S l) (f Λ Z l) (ch r (f Λ (.pt S k Z) r))) with e | e <;> rw [e] at h
      · exact (ih r n M z hz h).trans_le (mono X' (nx_lt n).le)
      · exact pr_cb hz h (hS l) (hZ l c M)
    · rw [f_hi c n] at h; exact pr_cb hz h (hS l) (hZ l c M)
theorem pr_up {S Z' Z : G ι} {k} (h : ∀ q ≤ k, Pr Λ Z' Z q) : ∀ l, Pr Λ (.pt S k Z') (.pt S k Z) l :=
  pr_gen (fun _ => f_V) fun q hq M z hz e => (h q hq M z hz e).trans_le (f_m hq)
theorem op_pr {i κ : ι} {Y W' W : G ι} (h : Op i κ Y W' W) : ∀ l, Pr Λ W' W l := by
  induction h with
  | base T => exact pr_gen (fun _ => f_V) fun q _ M z hz e => absurd e.symm (ap_ne M hz)
  | step S k _ _ ih => exact pr_up fun q _ => ih q

/-! ### Passing, outwards -/

omit [WellFoundedLT ι] in
theorem pass_up {S Z' Z : G ι} {k : ι} (Q : ι → T ι → Prop) (c1 : ∀ {l q s}, l ≤ q → Q l s → Q q s)
    (c2 : ∀ {l s k' c}, Q l s → Chd (ch k' c) s → k' = k ∨ l ≤ k' → Q k' c) (pr : ∀ q ≤ k, Pr Λ Z' Z q)
    (hZ : ∀ q ≤ k, ∀ s, Q q s → s < f Λ Z q → s < f Λ Z' q) : ∀ l s, Q l s → s < f Λ (.pt S k Z) l → s < f Λ (.pt S k Z') l := by
  intro l
  have last : ∀ {l s}, Q l s → ∀ d, Chd d s → d < ch k (f Λ Z k) → d < ch k (f Λ Z' k) := fun {l s} hs d hd h => by
    obtain ⟨⟨k', c⟩, rfl⟩ := toLex.surjective d
    rcases ch_lt.1 h with h | ⟨rfl, h⟩
    · exact ch_lt.2 (.inl h)
    · exact ch_lt.2 (.inr ⟨rfl, hZ _ le_rfl c (c2 hs hd (.inl rfl)) h⟩)
  induction l using (nx_wf Λ).induction with
  | _ l ih =>
    intro s hs h
    rcases lt_or_ge k l with c | c
    · rw [f_gt c] at h ⊢; exact ad_pass h (last hs)
    by_cases n : ∃ r, Nx Λ l r ∧ r < k
    · obtain ⟨r, n, hr⟩ := n
      rw [f_lo c n hr] at h
      rcases lt_max_iff.1 h with h | h
      · exact (ih r n s (c1 (nx_lt n).le hs) h).trans_le (f_u c n hr)
      · rw [f_lo c n hr]
        refine lt_max_of_lt_right (cb_pass h (hZ l c s hs) (pr l c) fun d hd h => ?_)
        obtain ⟨⟨k', c'⟩, rfl⟩ := toLex.surjective d
        rcases ch_lt.1 h with h | ⟨rfl, h⟩
        · exact ch_lt.2 (.inl h)
        · exact ch_lt.2 (.inr ⟨rfl, ih _ n c' (c2 hs hd (.inr (nx_lt n).le)) h⟩)
    · rw [f_hi c n] at h ⊢; exact cb_pass h (hZ l c s hs) (pr l c) (last hs)
/-- Levels from `i` on. -/
theorem op_passA {Λ₀ : Finset ι} {i κ : ι} {Y W' W : G ι} (h : Op i κ Y W' W) (ho : Oc Λ₀ W)
    (hb : ∀ T, Oc Λ₀ (.pt T κ .nil) → ∀ l, i ≤ l → f Λ (.pt T κ .nil) l = ad (ch κ .nil) (f Λ T l)) (Q : T ι → Prop)
    (q1 : ∀ {s k' c}, Q s → Chd (ch k' c) s → k' < κ → ch k' c < ch i (f Λ Y i))
    (q2 : ∀ {s k' c}, Q s → Chd (ch k' c) s → i ≤ k' → Q c) : ∀ l, i ≤ l → ∀ s, Q s → s < f Λ W l → s < f Λ W' l := by
  induction h with
  | base T =>
    intro l hl s hs h
    rw [hb T ho l hl] at h
    have g : s < ad (ch i (f Λ Y i)) (f Λ T l) := ad_pass h fun d hd h => by
      obtain ⟨⟨k', c⟩, rfl⟩ := toLex.surjective d
      exact q1 hs hd ((ch_lt.1 h).resolve_right fun q => not_lt_nil _ q.2)
    rcases hl.lt_or_eq with c | rfl
    · rwa [f_gt c]
    · rw [f_hi le_rfl fun ⟨q, n, h⟩ => (nx_lt n).not_gt h]; exact g.trans_le (ad_cb _ _ _)
  | step S k hk h ih =>
    intro l hl s hs hlt
    refine pass_up (fun l s => i ≤ l ∧ Q s) (fun a b => ⟨b.1.trans a, b.2⟩) (fun {l s k' c} a b c' => ?_) (fun q _ => op_pr h q)
      (fun q _ s a b => ih ho.2.2 q a.1 s a.2 b) l s ⟨hl, hs⟩ hlt
    have : i ≤ k' := c'.elim (fun e => e ▸ hk.le) a.1.trans
    exact ⟨this, q2 a.2 b this⟩
/-- Levels up to `i`. -/
theorem op_passB {i κ : ι} {Y W' W D : G ι} (hi : i < κ) (hΛ : i ∈ Λ) (h : Op i κ Y W' W) (hD : Sub i W D) (ho : Oc Λ W) (ho' : Oc Λ W')
    (Q : ι → T ι → Prop) (c1 : ∀ {l q s}, l ≤ q → Q l s → Q q s) (c2 : ∀ {l s k' c}, Q l s → Chd (ch k' c) s → Q k' c)
    (hY : ∀ s, Q i s → s < f Λ D i → s < f Λ Y i)
    (hA : ∀ W' W, Op i κ Y W' W → Oc Λ W → Sub i W D → ∀ s, Q i s → s < f Λ W i → s < f Λ W' i) :
    ∀ l ≤ i, ∀ s, Q l s → s < f Λ W l → s < f Λ W' l := by
  have far : ∀ {W' W}, Op i κ Y W' W → Sub i W D → Oc Λ W → Oc Λ W' → ∀ {l q}, l ≤ i → Nx Λ l q → i < q → ∀ s, Q l s → s < f Λ W l → s < f Λ W' l := by
    intro W' W h hD ho ho' l q hl n hq s hs hlt
    have g : ∀ x ∈ Λ, l ≤ x → i ≤ x := by
      obtain ⟨l₀, m, a, b, c, d⟩ := n
      exact fun x hx hx' => (not_lt.1 fun e => (d i e).not_gt hq).trans (b x hx hx')
    rw [same _ ho hl g] at hlt; rw [same _ ho' hl g]
    exact hA _ _ h ho hD s (c1 hl hs) hlt
  induction h with
  | base T₁ =>
    intro l
    induction l using (nx_wf Λ).induction with
    | _ l ih =>
      intro hl s hs hlt
      obtain ⟨q, n, sm⟩ := nx_ex hΛ hl hi
      rcases lt_or_ge i q with c | c
      · exact far (.base T₁) hD ho ho' hl n c s hs hlt
      have ih' := ih q n c
      rw [f_lo (hl.trans hi.le) n (c.trans_lt hi)] at hlt
      rcases lt_max_iff.1 hlt with g | g
      · exact (ih' s (c1 (nx_lt n).le hs) g).trans_le (mono _ (nx_lt n).le)
      have pn : ∀ M z, z ≠ T.nil → f Λ (G.nil : G ι) l = ap M z → M < f Λ Y l := fun M z hz e => absurd e.symm (ap_ne M hz)
      have p2 : s < f Λ (G.nil : G ι) l → s < f Λ Y l := fun h => absurd h (not_lt_nil _)
      rcases c.lt_or_eq with c | rfl
      · rw [f_lo hl n c]
        refine lt_max_of_lt_right (cb_pass g p2 pn fun d hd h => ?_)
        obtain ⟨⟨k', c'⟩, rfl⟩ := toLex.surjective d
        rcases ch_lt.1 h with h | ⟨rfl, h⟩
        exacts [ch_lt.2 (.inl h), ch_lt.2 (.inr ⟨rfl, ih' c' (c2 hs hd) h⟩)]
      · rw [f_hi hl fun ⟨q', n', h'⟩ => (nx_uniq n n' ▸ h').false]
        refine cb_pass g p2 pn fun d hd h => ?_
        obtain ⟨⟨k', c'⟩, rfl⟩ := toLex.surjective d
        rcases ch_lt.1 h with h | ⟨rfl, h⟩
        exacts [ch_lt.2 (.inl h), ch_lt.2 (.inr ⟨rfl, hY c' (c2 hs hd) (h.trans_le (hD.le fun x hx => hx.le))⟩)]
  | @step S k W' W hk h ihh =>
    have inner := ihh (hD.up hk) ho.2.2 ho'.2.2
    intro l
    induction l using (nx_wf Λ).induction with
    | _ l ih =>
      intro hl s hs hlt
      obtain ⟨q, n, sm⟩ := nx_ex hΛ hl hi
      rcases lt_or_ge i q with c | c
      · exact far (.step S k hk h) hD ho ho' hl n c s hs hlt
      have ih' := ih q n c
      rw [f_lo (hl.trans hk.le) n (c.trans_lt hk)] at hlt
      rcases lt_max_iff.1 hlt with g | g
      · exact (ih' s (c1 (nx_lt n).le hs) g).trans_le (mono _ (nx_lt n).le)
      rw [f_lo (hl.trans hk.le) n (c.trans_lt hk)]
      refine lt_max_of_lt_right (cb_pass g (inner l hl s hs) (op_pr h l) fun d hd h => ?_)
      obtain ⟨⟨k', c'⟩, rfl⟩ := toLex.surjective d
      rcases ch_lt.1 h with h | ⟨rfl, h⟩
      exacts [ch_lt.2 (.inl h), ch_lt.2 (.inr ⟨rfl, ih' c' (c2 hs hd) h⟩)]
end LogicUnity.CrossRepo.RoadFootIndexTerm
