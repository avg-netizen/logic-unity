import LogicUnity.CrossRepo.RoadFootIndexTermPass

/-!
# The rank of every hydra whose ground points have the least label, as a normal sum

* `rank_term`: **the rank of such a hydra `X`, normal or not, is the order type of the normal sums below `term X`.** `foothills/R/NOTE.md`, section 36.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexTerm
open RoadFootIndex
open FoothillLabels (G plug rep it)
open RoadFootIndexReach (Mx Lg ex_lg)
universe u
variable {ι : Type u} [LinearOrder ι]

/-! ### Copies -/

noncomputable def apN (e : ι ×ₗ T ι) (a : T ι) : ℕ → T ι | 0 => a | n + 1 => ad e (apN e a n)
theorem apN_ge {e c : ι ×ₗ T ι} (h : e ≤ c) (b n) : apN e (cn c b) n = cn c (apN e b n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [apN, ih, ad_ge h]; rfl
theorem apN_nil (e : ι ×ₗ T ι) (n) : apN e .nil (n + 1) = cn e (apN e .nil n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [apN, ih, ad_ge le_rfl]
    rfl
theorem apN_cut {e c : ι ×ₗ T ι} (h : c < e) (b n) : apN e (cn c b) (n + 1) = cn e (apN e .nil n) := by
  induction n with
  | zero => exact ad_cut h
  | succ n ih => rw [apN, ih, ad_ge le_rfl]; rfl
omit [LinearOrder ι] in
theorem chd_cn {d x : ι ×ₗ T ι} {R : T ι} (h : Chd x (cn d R)) : x = d ∨ Chd x R := by
  generalize e : cn d R = s at h
  cases h with
  | here R' => exact .inl (toLex.injective.eq_iff.1 (Prod.ext (T.cons.inj e).1 (T.cons.inj e).2.1)).symm
  | there y h => obtain rfl : R = _ := (T.cons.inj e).2.2; exact .inr h
theorem chd_le {d x : ι ×ₗ T ι} {R : T ι} (h : Nrm (cn d R)) (hx : Chd x R) : x ≤ d := by
  induction hx generalizing d with
  | here R => exact ch_le.2 h.2.2.1
  | @there y R _ ih => exact (ih h.2.2.2).trans (ch_le.2 h.2.2.1)
omit [LinearOrder ι] in
theorem sz_cn (d : ι ×ₗ T ι) (R : T ι) : sz (cn d R) = sz (ofLex d).2 + sz R + 1 := rfl
theorem low_pass {e : ι ×ₗ T ι} : ∀ {s : T ι}, (∀ d, Chd d s → d ≤ e) → ∀ (b : T ι) (n), sz s < n → s < apN e b n := by
  intro s
  induction s using ind with
  | h =>
    intro _ b n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (nil_le _).trans_lt (lt_ad _ _)
  | h' d R ih =>
    intro hd b
    have hR := ih fun x hx => hd x (.there _ hx)
    have hde := hd d (.here R)
    induction b using ind with
    | h =>
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [apN_nil]
      rcases hde.lt_or_eq with q | q
      · exact cn_lt.2 (.inl q)
      · exact cn_lt.2 (.inr ⟨q, hR _ _ (by rw [sz_cn] at hn; omega)⟩)
    | h' c b _ =>
      intro n hn
      rcases le_or_gt e c with g | g
      · rw [apN_ge g]
        rcases (hde.trans g).lt_or_eq with q | q
        · exact cn_lt.2 (.inl q)
        · exact cn_lt.2 (.inr ⟨q, hR _ _ (by rw [sz_cn] at hn; omega)⟩)
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [apN_cut g]
        rcases hde.lt_or_eq with q | q
        · exact cn_lt.2 (.inl q)
        · exact cn_lt.2 (.inr ⟨q, hR _ _ (by rw [sz_cn] at hn; omega)⟩)
theorem cop {e e₀ : ι ×ₗ T ι} (he : e < e₀) {a : T ι} : ∀ {s : T ι}, Nrm s → s < ad e₀ a → (∀ d, Chd d s → d < e₀ → d ≤ e) →
    ∀ n, sz s < n → s < apN e a n := by
  have fin : ∀ {s : T ι} (b : T ι), Nrm s → s < cn e₀ .nil → (∀ d, Chd d s → d < e₀ → d ≤ e) → ∀ n, sz s < n → s < apN e b n := by
    intro s b hs h hd
    refine low_pass (fun x hx => ?_) b
    induction s using ind with
    | h => cases hx
    | h' d R _ =>
      have q := hd d (.here R) ((cn_lt.1 h).resolve_right fun q => not_lt_nil _ q.2)
      rcases chd_cn hx with rfl | hx
      exacts [q, (chd_le hs hx).trans q]
  induction a using ind with
  | h => exact fun hs h hd => fin .nil hs h hd
  | h' c a ih =>
    intro s hs h hd n hn
    rcases le_or_gt e₀ c with g | g
    · rw [ad_ge g] at h
      rw [apN_ge (he.le.trans g)]
      induction s using ind with
      | h => exact nil_cn
      | h' d R _ =>
        rcases cn_lt.1 h with q | ⟨rfl, q⟩
        · exact cn_lt.2 (.inl q)
        · exact cn_lt.2 (.inr ⟨rfl, ih hs.2.2.2 q (fun x hx => hd x (.there _ hx)) n (by rw [sz_cn] at hn; omega)⟩)
    · rw [ad_cut g] at h; exact fin _ hs h hd n hn
theorem ad_ad {e₁ e₀ : ι ×ₗ T ι} (h : e₁ < e₀) (a : T ι) : ad e₀ (ad e₁ a) = ad e₀ a := by
  induction a using ind with
  | h => rw [ad_nil, ad_cut h, ad_nil]
  | h' c a ih =>
    rcases le_or_gt e₁ c with g | g
    · rw [ad_ge g]
      rcases le_or_gt e₀ c with g' | g'
      · rw [ad_ge g', ad_ge g', ih]
      · rw [ad_cut g', ad_cut g']
    · rw [ad_cut g, ad_cut h, ad_cut (g.trans h)]
theorem chd_big {e d : ι ×ₗ T ι} {s : T ι} (h : Big e s) (hd : Chd d s) : e ≤ d := by
  induction hd with
  | here R => exact h.1
  | there _ _ ih => exact ih h.2
theorem chd_ad (e : ι ×ₗ T ι) (a : T ι) : Chd e (ad e a) := by
  induction a using ind with
  | h => exact .here _
  | h' c a ih =>
    rcases le_or_gt e c with g | g
    · rw [ad_ge g]; exact .there _ ih
    · rw [ad_cut g]; exact .here _
omit [LinearOrder ι] in
theorem chd_sz {k : ι} {c s : T ι} (h : Chd (ch k c) s) : sz c < sz s := by
  generalize e : ch k c = d at h
  induction h with
  | here R => subst e; rw [sz_cn]; show sz c < sz c + _ + 1; omega
  | there d _ ih => have := ih; rw [sz_cn]; omega
theorem chd_nrm {k : ι} {c s : T ι} (h : Chd (ch k c) s) (hs : Nrm s) : Nrm c ∧ ∀ x ∈ Gb k c, x < c := by
  generalize e : ch k c = d at h
  induction h with
  | here R => subst e; exact ⟨hs.1, hs.2.1⟩
  | there d _ ih => exact ih hs.2.2.2
theorem chd_gb {j k : ι} {c s : T ι} (h : Chd (ch k c) s) (hj : j ≤ k) : c ∈ Gb j s := by
  generalize e : ch k c = d at h
  induction h with
  | here R => subst e; exact .inl ⟨hj, .inl rfl⟩
  | there d _ ih => exact .inr ih

section bot
variable [WellFoundedLT ι] [OrderBot ι] {Λ : Finset ι}
omit [WellFoundedLT ι] in
theorem bot_ad {c a : T ι} (h : c < ad (ch ⊥ .nil) a) : c ≤ a := by
  induction a using ind generalizing c with
  | h =>
    induction c using ind with
    | h => exact le_rfl
    | h' d R _ =>
      exfalso
      rcases cn_lt.1 h with q | ⟨_, q⟩
      · obtain ⟨⟨k, x⟩, rfl⟩ := toLex.surjective d
        rcases ch_lt.1 q with q | ⟨_, q⟩
        exacts [not_lt_bot q, not_lt_nil _ q]
      · exact not_lt_nil _ q
  | h' d a ih =>
    have hd : ch ⊥ .nil ≤ d := by
      obtain ⟨⟨k, x⟩, rfl⟩ := toLex.surjective d
      exact ch_le.2 ((bot_le : ⊥ ≤ k).lt_or_eq.imp_right fun e => ⟨e, nil_le _⟩)
    rw [ad_ge hd] at h
    induction c using ind with
    | h => exact nil_cn.le
    | h' d' R _ =>
      rcases cn_lt.1 h with q | ⟨rfl, q⟩
      · exact (cn_lt.2 (.inl q)).le
      · rcases (ih q).lt_or_eq with q | rfl
        exacts [(cn_lt.2 (.inr ⟨rfl, q⟩)).le, le_rfl]
omit [WellFoundedLT ι] in
theorem f_bot (S : G ι) (q) : f Λ (.pt S ⊥ .nil) q = ad (ch ⊥ .nil) (f Λ S q) := by
  rcases (bot_le : ⊥ ≤ q).lt_or_eq with h | rfl
  · exact f_gt h
  · rw [f_hi le_rfl fun ⟨_, _, h⟩ => not_lt_bot h]
    exact if_pos ((nil_le _).trans_lt (lt_ad _ _))
/-- Normal contents for a point of label `l`, with a condition `K`. -/
def Q (K : T ι → Prop) (l : ι) (s : T ι) : Prop := Nrm s ∧ (∀ x ∈ Gb l s, x < s) ∧ K s
omit [WellFoundedLT ι] [OrderBot ι] in
theorem Q.up {K : T ι → Prop} {l q : ι} {s} (h : l ≤ q) (a : Q K l s) : Q K q s := ⟨a.1, fun x hx => a.2.1 x (gb_anti h hx), a.2.2⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem Q.dn {K : T ι → Prop} (hK : ∀ {s k c}, K s → Chd (ch k c) s → K c) {l k : ι} {s c} (a : Q K l s) (h : Chd (ch k c) s) : Q K k c :=
  ⟨(chd_nrm h a.1).1, (chd_nrm h a.1).2, hK a.2.2 h⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem rep_mono (P : G ι) (j S l) : StrictMono fun n => f Λ (rep P j S n) l := strictMono_nat_of_lt_succ fun _ => f_V
theorem copies {P S : G ι} {j : ι} : ∀ l s, Nrm s → s < f Λ (.pt P j (.pt S ⊥ .nil)) l → ∀ N, sz s + 1 < N → s < f Λ (rep P j S N) l := by
  have hy : ch j (f Λ S j) < ch j (f Λ (.pt S ⊥ .nil) j) := ch_lt.2 (.inr ⟨rfl, f_V⟩)
  have kids : ∀ {s : T ι}, ∀ d, Chd d s → d < ch j (f Λ (.pt S ⊥ .nil) j) → d ≤ ch j (f Λ S j) := by
    intro s d _ h
    obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective d
    rcases ch_lt.1 h with h | ⟨rfl, h⟩
    · exact ch_le.2 (.inl h)
    · rw [f_bot] at h; exact ch_le.2 (.inr ⟨rfl, bot_ad h⟩)
  have grow : ∀ {l}, (∀ n, ad (ch j (f Λ S j)) (f Λ (rep P j S n) l) ≤ f Λ (rep P j S (n + 1)) l) →
      ∀ {b}, b ≤ f Λ (rep P j S 0) l → ∀ n, apN (ch j (f Λ S j)) b n ≤ f Λ (rep P j S n) l := by
    intro l h b hb n
    induction n with
    | zero => exact hb
    | succ n ih => exact (ad_le (ih.trans_lt (lt_ad _ _)) (big_ad _ _)).trans (h n)
  intro l
  induction l using (nx_wf Λ).induction with
  | _ l ih =>
    intro s hs h N hN
    rcases lt_or_ge j l with c | c
    · rw [f_gt c] at h
      exact (cop hy hs h kids N (by omega)).trans_le (grow (fun n => (f_gt c).ge) f_V.le N)
    have hS : f Λ S l ≤ f Λ (rep P j S 0) l := f_m c
    by_cases n : ∃ r, Nx Λ l r ∧ r < j
    · obtain ⟨r, n, hr⟩ := n
      rw [f_lo c n hr] at h
      have ihr := ih r n
      have up : f Λ (rep P j S N) r ≤ f Λ (rep P j S N) l := mono _ (nx_lt n).le
      rcases lt_max_iff.1 h with g | g
      · exact (ihr s hs g N hN).trans_le up
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have hx : f Λ S l < f Λ (rep P j S M) l := hS.trans_lt (rep_mono P j S l (by omega : 0 < M))
      have hV : f Λ P l < f Λ (rep P j S M) l := f_V.trans_le ((rep_mono P j S l).monotone (Nat.zero_le M))
      rw [f_bot] at g
      refine (cb_pass (m' := f Λ (rep P j S M) l) (e' := ch r (f Λ (rep P j S (M + 1)) r)) g (fun h => (bot_ad h).trans_lt hx) (fun M' z hz e => ?_)
        fun d hd h => ?_).trans_le (cb_le (hV.trans f_V) f_V.le (big_lo c n hr))
      · obtain ⟨z', e, _⟩ := pr_ad hz e; exact (e ▸ le_ap M' z' : M' ≤ f Λ S l).trans_lt hx
      · obtain ⟨⟨k', c'⟩, rfl⟩ := toLex.surjective d
        rcases ch_lt.1 h with h | ⟨rfl, h⟩
        · exact ch_lt.2 (.inl h)
        · exact ch_lt.2 (.inr ⟨rfl, ihr c' (chd_nrm hd hs).1 h _ (by have := chd_sz hd; omega)⟩)
    · have g := fun {b} => grow (l := l) (fun k => by
        show _ ≤ f Λ (.pt (rep P j S k) j S) l
        rw [f_hi c n]; exact ad_cb _ _ _) (b := b)
      rw [f_hi c n] at h
      unfold cb at h
      split_ifs at h with a b
      · exact (cop hy hs h kids N (by omega)).trans_le (g f_V.le N)
      · rw [f_bot] at h
        exact ((bot_ad h).trans hS).trans_lt (rep_mono P j S l (by omega : 0 < N))
      · have e : ch ⊥ .nil < ch j (f Λ (.pt S ⊥ .nil) j) := by
          rcases (bot_le : ⊥ ≤ j).lt_or_eq with q | q
          · exact ch_lt.2 (.inl q)
          · exact ch_lt.2 (.inr ⟨q, (nil_le _).trans_lt f_V⟩)
        rw [f_bot S l, ad_ad e] at h
        exact (cop hy hs h kids N (by omega)).trans_le (g hS N)
theorem copies_pr {P S : G ι} {j : ι} {N} (hN : 0 < N) : ∀ l, Pr Λ (rep P j S N) (.pt P j (.pt S ⊥ .nil)) l := by
  refine pr_gen (fun q => f_V.trans_le ((rep_mono P j S q).monotone (Nat.zero_le N))) fun q hq M z hz e => ?_
  rw [f_bot] at e
  obtain ⟨z', e, _⟩ := pr_ad hz e
  exact (e ▸ le_ap M z' : M ≤ f Λ S q).trans_lt ((f_m hq : _ ≤ f Λ (rep P j S 0) q).trans_lt (rep_mono P j S q hN))
omit [WellFoundedLT ι] [OrderBot ι] in
theorem copies_lt {P S : G ι} {j κ : ι} : ∀ n l, f Λ (rep P j S n) l < f Λ (.pt P j (.pt S κ .nil)) l
  | 0, _ => up_lt (fun _ _ => f_V) f_V fun _ _ _ => f_V
  | n + 1, _ => up_lt (fun q _ => copies_lt n q) f_V fun _ _ _ => f_V

/-! ### Smaller labels -/

omit [WellFoundedLT ι] [OrderBot ι] in
theorem op_plug {i κ : ι} {Y W' W : G ι} (h : Op i κ Y W' W) : ∀ A : FoothillLabels.Cx ι, (∀ x ∈ A, i < x.2) → Op i κ Y (plug A W') (plug A W)
  | [], _ => h
  | (P, k) :: A, hA => op_plug (.step P k (hA (P, k) (by simp)) h) A fun x hx => hA x (by simp [hx])
omit [WellFoundedLT ι] [OrderBot ι] in
theorem op_shape {i κ : ι} {A : FoothillLabels.Cx ι} (hA : ∀ x ∈ A, i < x.2) (T : G ι) (n) :
    Op i κ (plug A (it T i A n)) (plug A (it T i A (n + 1))) (plug A (.pt T κ .nil)) := op_plug (.base T) A hA
omit [OrderBot ι] in
theorem low_lt {i κ : ι} (hi : i < κ) (hΛ : i ∈ Λ) {A : FoothillLabels.Cx ι} (hA : ∀ x ∈ A, i < x.2) (T : G ι) :
    ∀ n, ∀ l ≤ i, f Λ (plug A (it T i A n)) l < f Λ (plug A (.pt T κ .nil)) l
  | 0 => by
    have : ∀ (A : FoothillLabels.Cx ι) {Z' Z : G ι}, (∀ l, f Λ Z' l < f Λ Z l) → ∀ l, f Λ (plug A Z') l < f Λ (plug A Z) l := by
      intro A
      induction A with
      | nil => exact fun h => h
      | cons g A ih => exact fun h => ih fun l => up_lt (fun _ _ => f_V) (h _) fun q _ _ => h q
    exact fun l _ => this A (fun _ => f_V) l
  | n + 1 => op_lo hi hΛ (op_shape hA T n) .refl (low_lt hi hΛ hA T n)
/-- All labels below `κ` are at most `i`. -/
def Lb (i κ : ι) : T ι → Prop | .nil => True | .cons k X R => (k < κ → k ≤ i) ∧ Lb i κ X ∧ Lb i κ R
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lb_chd {i κ k : ι} {c s : T ι} (h : Lb i κ s) (hd : Chd (ch k c) s) : (k < κ → k ≤ i) ∧ Lb i κ c := by
  generalize e : ch k c = d at hd
  induction hd with
  | here R => subst e; exact ⟨h.1, h.2.1⟩
  | there d _ ih => exact ih h.2.2
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lb_gb {i κ j : ι} {x : T ι} : ∀ {s : T ι}, Lb i κ s → x ∈ Gb j s → Lb i κ x
  | .nil, _, h => h.elim
  | .cons _ _ _, h, .inl ⟨_, .inl e⟩ => e ▸ h.2.1
  | .cons _ _ _, h, .inl ⟨_, .inr e⟩ => lb_gb h.2.1 e
  | .cons _ _ _, h, .inr e => lb_gb h.2.2 e
omit [WellFoundedLT ι] [OrderBot ι] in
theorem Sub.oc {Λ₀ : Finset ι} {i : ι} {W D : G ι} (h : Sub i W D) : Oc Λ₀ D → Oc Λ₀ W := by
  induction h with
  | refl => exact id
  | step S k _ _ ih => exact fun o => ih o.2.2
omit [OrderBot ι] in
theorem lev_leaf {Λ₀ : Finset ι} (h0 : Λ₀ ⊆ Λ) {i κ : ι} (hc : ∀ l₀ ∈ Λ₀, i ≤ l₀ → l₀ < κ → ∀ q, l₀ < q → κ ≤ q) (S₁ : G ι)
    (o : Oc Λ₀ (.pt S₁ κ .nil)) (l) (hl : i ≤ l) : f Λ (.pt S₁ κ .nil) l = ad (ch κ .nil) (f Λ S₁ l) := by
  rcases lt_or_ge κ l with c | c
  · exact f_gt c
  rw [lev h0 _ o, lev h0 _ o.1, f_hi c fun ⟨q, ⟨l₀, m, a, _, b, _⟩, hq⟩ => (hc l₀ m (hl.trans a) (b.trans hq) q b).not_gt hq]
  exact if_pos ((nil_le _).trans_lt (lt_ad _ _))
omit [OrderBot ι] in
theorem low_ps {Λ₀ : Finset ι} (h0 : Λ₀ ⊆ Λ) {i κ : ι} (hi : i < κ) (hΛ : i ∈ Λ) {A : FoothillLabels.Cx ι} (hA : ∀ x ∈ A, i < x.2) (S₁ : G ι)
    (ho : Oc Λ₀ (plug A (.pt S₁ κ .nil))) (h1 : Oc Λ (plug A (.pt S₁ κ .nil))) (h2 : ∀ n, Oc Λ (plug A (it S₁ i A n)))
    (hc : ∀ l₀ ∈ Λ₀, i ≤ l₀ → l₀ < κ → ∀ q, l₀ < q → κ ≤ q) (n : ℕ) :
    ∀ l ≤ i, ∀ s, Q (Lb i κ) l s ∧ sz s < n → s < f Λ (plug A (.pt S₁ κ .nil)) l → s < f Λ (plug A (it S₁ i A (n + 1))) l := by
  have stA : ∀ n W' W, Op i κ (plug A (it S₁ i A n)) W' W → Oc Λ₀ W → ∀ s, (Lb i κ s ∧ ∀ h ∈ Gb i s, h < f Λ (plug A (it S₁ i A n)) i) →
      s < f Λ W i → s < f Λ W' i := by
    intro n W' W h ho s hq hlt
    refine op_passA h ho (lev_leaf h0 hc) (fun s => Lb i κ s ∧ ∀ h ∈ Gb i s, h < f Λ (plug A (it S₁ i A n)) i) (fun {s k' c} a b c' => ?_)
      (fun {s k' c} a b c' => ?_) i le_rfl s hq hlt
    · rcases ((lb_chd a.1 b).1 c').lt_or_eq with q | rfl
      exacts [ch_lt.2 (.inl q), ch_lt.2 (.inr ⟨rfl, a.2 c (chd_gb b le_rfl)⟩)]
    · exact ⟨(lb_chd a.1 b).2, fun h hh => a.2 h (gb_tr hh (chd_gb b c'))⟩
  have P0 : ∀ n g, sz g < n → Lb i κ g → (∀ h ∈ Gb i g, h < f Λ (plug A (.pt S₁ κ .nil)) i) → g < f Λ (plug A (.pt S₁ κ .nil)) i →
      g < f Λ (plug A (it S₁ i A n)) i := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro g hg hk h1 h2
      exact stA n _ _ (op_shape hA S₁ n) ho g ⟨hk, fun h hh => ih h (by have := gb_sz hh; omega) (lb_gb hk hh)
        (fun h' hh' => h1 h' (gb_tr hh' hh)) (h1 h hh)⟩ h2
  refine op_passB hi hΛ (op_shape hA S₁ n) .refl h1 (h2 (n + 1)) (fun l s => Q (Lb i κ) l s ∧ sz s < n) (fun a b => ⟨b.1.up a, b.2⟩)
    (fun a b => ⟨a.1.dn (fun h h' => (lb_chd h h').2) b, (chd_sz b).trans a.2⟩)
    (fun s a b => P0 n s a.2 a.1.2.2 (fun h hh => (a.1.2.1 h hh).trans b) b) fun W' W h o hD s a b => ?_
  have b' := b.trans_le (hD.le fun x hx => hx.le)
  exact stA n _ _ h (hD.oc ho) s ⟨a.1.2.2, fun h hh => P0 n h ((gb_sz hh).trans a.2) (lb_gb a.1.2.2 hh)
    (fun h' hh' => (a.1.2.1 h' (gb_tr hh' hh)).trans b') ((a.1.2.1 h hh).trans b')⟩ b

/-! ### Outwards -/

omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem plug_ap (X : G ι) : ∀ A B : FoothillLabels.Cx ι, plug (A ++ B) X = plug B (plug A X)
  | [], _ => rfl
  | (_, _) :: A, B => plug_ap _ A B
omit [WellFoundedLT ι] [OrderBot ι] in
theorem plug_lt : ∀ (A : FoothillLabels.Cx ι) {Z' Z : G ι}, (∀ l, f Λ Z' l < f Λ Z l) → ∀ l, f Λ (plug A Z') l < f Λ (plug A Z) l
  | [], _, _, h => h
  | (_, _) :: A, _, _, h => plug_lt A fun _ => up_lt (fun _ _ => f_V) (h _) fun q _ _ => h q
omit [OrderBot ι] in
theorem plug_ps (q : ι → T ι → Prop) (c1 : ∀ {l r s}, l ≤ r → q l s → q r s) (c2 : ∀ {l s k' c}, q l s → Chd (ch k' c) s → q k' c) :
    ∀ (A : FoothillLabels.Cx ι) {Z' Z : G ι}, (∀ l, Pr Λ Z' Z l) → (∀ l s, q l s → s < f Λ Z l → s < f Λ Z' l) →
      ∀ l s, q l s → s < f Λ (plug A Z) l → s < f Λ (plug A Z') l
  | [], _, _, _, h => h
  | (_, _) :: A, _, _, p, h => plug_ps q c1 c2 A (pr_up fun l _ => p l) (pass_up q c1 (fun a b _ => c2 a b) (fun l _ => p l) fun l _ => h l)

/-! ### Hydras with ground labels `⊥` -/

def Gd : G ι → Prop | .nil => True | .pt S k _ => Gd S ∧ k = ⊥
open Classical in
noncomputable def lab : G ι → Finset ι | .nil => ∅ | .pt S k X => insert k (lab S ∪ lab X)
omit [WellFoundedLT ι] [OrderBot ι] in
theorem oc_lab : ∀ {X : G ι}, Oc Λ X ↔ lab X ⊆ Λ
  | .nil => by simp [Oc, lab]
  | .pt S k X => by
    rw [Oc, oc_lab, oc_lab, lab, Finset.insert_subset_iff, Finset.union_subset_iff]; tauto
/-- The normal sum of a hydra, computed with the levels `Λ`. -/
noncomputable def tm (Λ : Finset ι) : G ι → T ι | .nil => .nil | .pt S _ Z => ad (ch ⊥ (f Λ Z ⊥)) (tm Λ S)
/-- **The normal sum of a hydra.** -/
noncomputable def term (X : G ι) : T ι := tm (lab X) X
theorem tm_lev {Λ' : Finset ι} (h : Λ ⊆ Λ') : ∀ X : G ι, Oc Λ X → tm Λ' X = tm Λ X
  | .nil, _ => rfl
  | .pt S _ Z, o => by rw [tm, tm, tm_lev h S o.1, lev h Z o.2.2]
theorem term_eq {X : G ι} (o : Oc Λ X) : term X = tm Λ X := (tm_lev (oc_lab.1 o) X (oc_lab.2 (Finset.Subset.refl _))).symm
omit [WellFoundedLT ι] in
theorem gr_ad {c a : T ι} (h : Gr a) : Gr (ad (ch ⊥ c) a) := by
  induction a using ind with
  | h => exact ⟨rfl, trivial⟩
  | h' d a ih =>
    rcases le_or_gt (ch ⊥ c) d with g | g
    · rw [ad_ge g]; exact ⟨h.1, ih h.2⟩
    · rw [ad_cut g]; exact ⟨rfl, trivial⟩
theorem tm_sum : ∀ X : G ι, Nrm (tm Λ X) ∧ Gr (tm Λ X)
  | .nil => ⟨trivial, trivial⟩
  | .pt S _ Z => ⟨nrm_ad (tm_sum S).1 (nrm Z _) (good Z _), gr_ad (tm_sum S).2⟩
omit [WellFoundedLT ι] in
theorem tm_rep (P S : G ι) (k : ι) : ∀ n, tm Λ (rep P k S n) = apN (ch ⊥ (f Λ S ⊥)) (tm Λ (rep P k S 0)) n
  | 0 => rfl
  | n + 1 => by rw [apN, ← tm_rep P S k n]; rfl
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem oc_plug {A : FoothillLabels.Cx ι} {X Y : G ι} (hY : Oc Λ X → Oc Λ Y) (h : Oc Λ (plug A X)) : Oc Λ (plug A Y) := by
  induction A generalizing X Y with
  | nil => exact hY h
  | cons g A ih => exact ih (X := .pt g.1 g.2 X) (Y := .pt g.1 g.2 Y) (fun o => ⟨o.1, o.2.1, hY o.2.2⟩) h
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem oc_in {A : FoothillLabels.Cx ι} {X : G ι} (h : Oc Λ (plug A X)) : Oc Λ X := by
  induction A generalizing X with
  | nil => exact h
  | cons g A ih => exact (ih h).2.2
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem oc_it {i κ : ι} (hi : i ∈ Λ) {A : FoothillLabels.Cx ι} {S₁ : G ι} (h : Oc Λ (plug A (.pt S₁ κ .nil))) : ∀ n, Oc Λ (it S₁ i A n)
  | 0 => (oc_in h).1
  | n + 1 => ⟨(oc_in h).1, hi, oc_plug (fun _ => oc_it hi h n) h⟩
omit [WellFoundedLT ι] in
theorem gr_lt {P Z' Z : G ι} {k} (h : f Λ Z' ⊥ < f Λ Z ⊥) : tm Λ (.pt P k Z') < tm Λ (.pt P k Z) :=
  ad_lt (lt_ad _ _) (big_ad _ _) (ch_lt.2 (.inr ⟨rfl, h⟩))
omit [WellFoundedLT ι] in
theorem gr_ps {P Z' Z : G ι} {k} {s : T ι} (h : s < tm Λ (.pt P k Z)) (hc : ∀ c, Chd (ch ⊥ c) s → c < f Λ Z ⊥ → c < f Λ Z' ⊥) :
    s < tm Λ (.pt P k Z') := ad_pass h fun d hd h1 => by
  obtain ⟨⟨k', c⟩, rfl⟩ := toLex.surjective d
  rcases ch_lt.1 h1 with h2 | ⟨h2, h3⟩
  · exact absurd h2 not_lt_bot
  · subst h2; exact ch_lt.2 (.inr ⟨rfl, hc c hd h3⟩)
omit [WellFoundedLT ι] [OrderBot ι] in
omit [LinearOrder ι] in
theorem oc_rep {P S : G ι} {j κ : ι} (h : Oc Λ (.pt P j (.pt S κ .nil))) : ∀ n, Oc Λ (rep P j S n)
  | 0 => ⟨h.1, h.2.1, h.2.2.1⟩
  | n + 1 => ⟨oc_rep h n, h.2.1, h.2.2.1⟩
theorem oc_term {X Y : G ι} (hX : Oc Λ X) (hY : Oc Λ Y) (h : tm Λ Y < tm Λ X) : term Y < term X := by rwa [term_eq hX, term_eq hY]
omit [WellFoundedLT ι] [OrderBot ι] in
theorem oc_self (X : G ι) : Oc (lab X) X := oc_lab.2 (Finset.Subset.refl _)
omit [WellFoundedLT ι] [OrderBot ι] in
theorem oc_ins (i : ι) (X : G ι) : ∃ Λ : Finset ι, lab X ⊆ Λ ∧ i ∈ Λ := by
  classical exact ⟨insert i (lab X), Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩
theorem mid_lt {i κ : ι} (hi : i < κ) (hΛ : i ∈ Λ) {A B : FoothillLabels.Cx ι} (hA : ∀ x ∈ A, i < x.2) (hB : ∀ x B', B = x :: B' → x.2 ≤ i)
    (S₁ : G ι) (n) : f Λ (plug (A ++ B) (it S₁ i A n)) ⊥ < f Λ (plug (A ++ B) (.pt S₁ κ .nil)) ⊥ := by
  have h := low_lt hi hΛ hA S₁ n
  rw [plug_ap, plug_ap]
  cases B with
  | nil => exact h ⊥ bot_le
  | cons x B =>
    have hx := hB x B rfl
    exact plug_lt B (Z' := .pt x.1 x.2 _) (Z := .pt x.1 x.2 _) (fun l => up_lt (fun _ _ => f_V) (h _ hx) fun q _ hq => h q (hq.trans hx)) ⊥
/-- **Calls lead from good hydras to good hydras with a smaller sum.** -/
theorem fall {x y : G ι} (g : Gd x) (h : Mx x y) : Gd y ∧ term y < term x := by
  cases h with
  | off C S κ =>
    rcases C.eq_nil_or_concat with rfl | ⟨C, ⟨P, k⟩, rfl⟩
    · have o := oc_self (.pt S κ .nil : G ι)
      exact ⟨g.1, oc_term o o.1 (lt_ad _ _)⟩
    · simp only [List.concat_eq_append, plug_ap _ C] at g ⊢
      have o := oc_self (.pt P k (plug C (.pt S κ .nil)))
      exact ⟨g, oc_term o ⟨o.1, o.2.1, oc_plug (X := .pt S κ .nil) (fun o => o.1) o.2.2⟩ (gr_lt (plug_lt C (fun _ => f_V) ⊥))⟩
  | side P j B S κ n =>
    rcases B.eq_nil_or_concat with rfl | ⟨B, ⟨P₀, k⟩, rfl⟩
    · have o := oc_self (.pt P j (.pt S κ .nil))
      have g' : Gd (.pt P j (.pt S κ .nil)) := g
      have a : ∀ n, Gd (rep P j S n) := fun n => by
        induction n with
        | zero => exact ⟨g'.1, g'.2⟩
        | succ n ih => exact ⟨ih, g'.2⟩
      refine ⟨a n, oc_term o (oc_rep o n) ?_⟩
      have e : ch ⊥ (f (lab (.pt P j (.pt S κ .nil))) S ⊥) < ch ⊥ (f (lab (.pt P j (.pt S κ .nil))) (.pt S κ .nil) ⊥) := ch_lt.2 (.inr ⟨rfl, f_V⟩)
      show tm _ (rep P j S n) < _
      induction n with
      | zero => exact ad_lt (lt_ad _ _) (big_ad _ _) e
      | succ n ih => exact ad_lt ih (big_ad _ _) e
    · rw [List.concat_eq_append, ← List.cons_append] at g ⊢
      rw [plug_ap] at g ⊢
      rw [plug_ap]
      have o := oc_self (.pt P₀ k (plug B (.pt P j (.pt S κ .nil))))
      exact ⟨g, oc_term o ⟨o.1, o.2.1, oc_plug (fun o => oc_rep o n) o.2.2⟩ (gr_lt (plug_lt B (copies_lt n) ⊥))⟩
  | go A B S κ i n hi hL =>
    rcases B.eq_nil_or_concat with rfl | ⟨B, ⟨P, k⟩, rfl⟩
    · exfalso
      rw [List.append_nil] at g
      rcases A.eq_nil_or_concat with rfl | ⟨A, ⟨P, k⟩, rfl⟩
      · exact not_lt_bot (g.2 ▸ hi)
      · rw [List.concat_eq_append, plug_ap] at g
        have := hL.1 (P, k) (by simp)
        exact not_lt_bot (g.2 ▸ this)
    · rw [List.concat_eq_append, ← List.append_assoc] at g ⊢
      rw [plug_ap _ (A ++ B)] at g ⊢
      rw [plug_ap _ (A ++ B)]
      obtain ⟨Λ, h0, hΛ⟩ := oc_ins i (.pt P k (plug (A ++ B) (.pt S κ .nil)))
      have o := oc_lab.2 h0
      have o' := o.2.2
      rw [plug_ap] at o'
      refine ⟨g, oc_term o ⟨o.1, o.2.1, oc_plug (fun _ => oc_it hΛ (oc_in o') n) o.2.2⟩ (gr_lt (mid_lt hi hΛ hL.1 (fun x B' e => ?_) S n))⟩
      exact hL.2 x (B' ++ [(P, k)]) (by rw [List.concat_eq_append, e]; rfl)
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lb_mono {i j κ : ι} (h : i ≤ j) : ∀ {s : T ι}, Lb i κ s → Lb j κ s
  | .nil, _ => trivial
  | .cons _ _ _, a => ⟨fun q => (a.1 q).trans h, lb_mono h a.2.1, lb_mono h a.2.2⟩
omit [WellFoundedLT ι] in
theorem ex_lb {κ : ι} (hκ : ⊥ < κ) : ∀ s : T ι, ∃ m < κ, Lb m κ s
  | .nil => ⟨⊥, hκ, trivial⟩
  | .cons k X R => by
    obtain ⟨m, a, b⟩ := ex_lb hκ X
    obtain ⟨m', a', b'⟩ := ex_lb hκ R
    by_cases h : k < κ
    · exact ⟨max k (max m m'), by simp [h, a, a'], fun _ => le_max_left _ _, lb_mono (by simp) b, lb_mono (by simp) b'⟩
    · exact ⟨max m m', by simp [a, a'], fun q => absurd q h, lb_mono (by simp) b, lb_mono (by simp) b'⟩
omit [WellFoundedLT ι] in
theorem ex_i {κ : ι} (hκ : ⊥ < κ) (Λ₀ : Finset ι) (s : T ι) :
    ∃ i < κ, Lb i κ s ∧ ∀ l₀ ∈ Λ₀, i ≤ l₀ → l₀ < κ → ∀ q, l₀ < q → κ ≤ q := by
  classical
  obtain ⟨m, a, b⟩ := ex_lb hκ s
  have : ∃ m' < κ, ∀ l ∈ Λ₀, l < κ → l ≤ m' := by
    induction Λ₀ using Finset.induction with
    | empty => exact ⟨⊥, hκ, by simp⟩
    | insert x F _ ih =>
      obtain ⟨m', a, b⟩ := ih
      by_cases h : x < κ
      · refine ⟨max x m', by simp [h, a], fun l hl hl' => ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        exacts [le_max_left _ _, (b l hl hl').trans (le_max_right _ _)]
      · refine ⟨m', a, fun l hl hl' => ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        exacts [absurd hl' h, b l hl hl']
  obtain ⟨m', a', b'⟩ := this
  by_cases h : ∀ q, max m m' < q → κ ≤ q
  · exact ⟨max m m', by simp [a, a'], lb_mono (le_max_left _ _) b, fun l _ h1 _ q hq => h q (h1.trans_lt hq)⟩
  · push Not at h
    obtain ⟨q, h1, h2⟩ := h
    refine ⟨q, h2, lb_mono ((le_max_left _ _).trans h1.le) b, fun l hl h3 h4 => ?_⟩
    exact absurd ((b' l hl h4).trans (le_max_right m m')) (h1.trans_le h3).not_ge
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem ex_leaf : ∀ Z : G ι, Z = .nil ∨ ∃ C S κ, Z = plug C (.pt S κ .nil)
  | .nil => .inl rfl
  | .pt S k X => by
    rcases ex_leaf X with rfl | ⟨C, S', κ, rfl⟩
    · exact .inr ⟨[], S, k, rfl⟩
    · exact .inr ⟨C ++ [(S, k)], S', κ, by rw [plug_ap]; rfl⟩
/-- **Every smaller normal sum is passed.** -/
theorem pass {x : G ι} {s : T ι} (g : Gd x) (hs : Nrm s) (h : s < term x) : ∃ y, Mx x y ∧ s ≤ term y := by
  cases x with
  | nil => exact absurd h (not_lt_nil _)
  | pt P k Z =>
    obtain ⟨_, rfl⟩ := g
    rcases ex_leaf Z with rfl | ⟨C, S, κ, rfl⟩
    · refine ⟨P, .off [] P ⊥, ?_⟩
      rw [term_eq (oc_self (.pt P ⊥ .nil)).1]; exact bot_ad h
    rcases (bot_le : ⊥ ≤ κ).eq_or_lt with rfl | hκ
    · cases C with
      | nil =>
        refine ⟨_, .side P ⊥ [] S ⊥ (sz s + 1), ?_⟩
        have o := oc_self (.pt P ⊥ (.pt S ⊥ .nil))
        show s ≤ term (rep P ⊥ S (sz s + 1))
        rw [term_eq (Λ := lab (.pt P ⊥ (.pt S ⊥ .nil))) (oc_rep o _)]
        have c := cop (e := ch ⊥ (f (lab (.pt P ⊥ (.pt S ⊥ .nil))) S ⊥)) (ch_lt.2 (.inr ⟨rfl, f_V⟩)) hs h (fun d _ h => by
          obtain ⟨⟨k', c⟩, rfl⟩ := toLex.surjective d
          rcases ch_lt.1 h with h2 | ⟨h2, h3⟩
          · exact absurd h2 not_lt_bot
          · subst h2; rw [f_bot] at h3; exact ch_le.2 (.inr ⟨rfl, bot_ad h3⟩)) (sz s + 1) (Nat.lt_succ_self _)
        refine c.le.trans ?_
        generalize sz s + 1 = n
        induction n with
        | zero => exact (lt_ad _ _).le
        | succ n ih => exact ad_le (ih.trans_lt (lt_ad _ _)) (big_ad _ _)
      | cons x C =>
        obtain ⟨P₁, j⟩ := x
        have m := Mx.side P₁ j (C ++ [(P, ⊥)]) S ⊥ (sz s + 2)
        rw [← List.cons_append, plug_ap, plug_ap] at m
        refine ⟨_, m, le_of_lt ?_⟩
        have o := oc_self (.pt P ⊥ (plug C (.pt P₁ j (.pt S ⊥ .nil))))
        refine (gr_ps h fun c hd h => ?_).trans_eq (term_eq (X := .pt P ⊥ (plug C (rep P₁ j S (sz s + 2))))
          ⟨o.1, o.2.1, oc_plug (fun o => oc_rep o _) o.2.2⟩).symm
        exact plug_ps (fun _ t => Nrm t ∧ sz t + 1 < sz s + 2) (fun _ a => a) (fun a b => ⟨(chd_nrm b a.1).1, by have := chd_sz b; omega⟩) C
          (copies_pr (by omega)) (fun l t a b => copies l t a.1 b _ a.2) ⊥ c ⟨(chd_nrm hd hs).1, by have := chd_sz hd; omega⟩ h
    · obtain ⟨i, hi, hb, hc⟩ := ex_i hκ (lab (.pt P ⊥ (plug C (.pt S κ .nil)))) s
      obtain ⟨A, B, rfl, hL⟩ := ex_lg i C
      have m := Mx.go A (B ++ [(P, ⊥)]) S κ i (sz s + 1) hi ⟨hL.1, fun x B' e => by
        cases B with
        | nil => cases e; exact bot_le
        | cons y B => cases e; exact hL.2 _ _ rfl⟩
      rw [← List.append_assoc, plug_ap _ (A ++ B), plug_ap _ (A ++ B)] at m
      refine ⟨_, m, le_of_lt ?_⟩
      obtain ⟨Λ, h0, hΛ⟩ := oc_ins i (.pt P ⊥ (plug (A ++ B) (.pt S κ .nil)))
      obtain ⟨Λ₀, e⟩ : ∃ Λ₀, Λ₀ = lab (.pt P ⊥ (plug (A ++ B) (.pt S κ .nil))) := ⟨_, rfl⟩
      have o0 : Oc Λ₀ (plug (A ++ B) (.pt S κ .nil)) := (e ▸ oc_self _ : Oc Λ₀ (.pt P ⊥ (plug (A ++ B) (.pt S κ .nil)))).2.2
      have o := oc_lab.2 h0
      rw [← e] at h0 hc
      have o' := o.2.2
      rw [plug_ap] at o' o0
      have o2 := oc_it hΛ (oc_in o')
      rw [term_eq o] at h
      refine (gr_ps h fun c hd h => ?_).trans_eq (term_eq (X := .pt P ⊥ (plug (A ++ B) (it S i A (sz s + 1))))
        ⟨o.1, o.2.1, oc_plug (fun _ => o2 _) o.2.2⟩).symm
      have low := low_ps h0 hi hΛ hL.1 S (oc_in o0) (oc_in o') (fun n => oc_plug (fun _ => o2 n) (oc_in o')) hc (sz s)
      have hq : Q (Lb i κ) ⊥ c ∧ sz c < sz s := ⟨⟨(chd_nrm hd hs).1, (chd_nrm hd hs).2, (lb_chd hb hd).2⟩, chd_sz hd⟩
      have pr := op_pr (Λ := Λ) (op_shape hL.1 S (sz s) (κ := κ))
      have c1 : ∀ {l r t}, l ≤ r → Q (Lb i κ) l t ∧ sz t < sz s → Q (Lb i κ) r t ∧ sz t < sz s := fun a b => ⟨b.1.up a, b.2⟩
      have c2 : ∀ {l t k' c}, Q (Lb i κ) l t ∧ sz t < sz s → Chd (ch k' c) t → Q (Lb i κ) k' c ∧ sz c < sz s :=
        fun a b => ⟨a.1.dn (fun h h' => (lb_chd h h').2) b, (chd_sz b).trans a.2⟩
      rw [plug_ap] at h ⊢
      cases B with
      | nil => exact low ⊥ bot_le c hq h
      | cons x B =>
        have hx : x.2 ≤ i := hL.2 x B rfl
        exact plug_ps (fun l t => Q (Lb i κ) l t ∧ sz t < sz s) c1 c2 B (Z' := .pt x.1 x.2 _) (Z := .pt x.1 x.2 _) (pr_up fun l _ => pr l)
          (pass_up _ c1 (fun a b _ => c2 a b) (fun l _ => pr l) fun l hl => low l (hl.trans hx)) ⊥ c hq h

/-! ### The rank -/

open RoadFootIndexRank Ordinal Relation
noncomputable def val (X : G ι) : Sums ι := ⟨term X, tm_sum X⟩
theorem valued : RoadCrossRootFoothillPassValue.Valued (Mx (ι := ι)) Gd val where
  fall g h := fall g h
  pass {x s} g h := by
    obtain ⟨y, a, b⟩ := pass g s.2.1 h
    exact ⟨y, .single a, b⟩
theorem mx_rank (X : G ι) : R X = (mx_acc X).rank := by
  obtain ⟨_, l⟩ := RoadFootIndexReach.rank_le (mx_acc X)
  refine l.antisymm ?_
  have : ∀ x (a : Acc (fun v w : G ι => FoothillLabels.St w v) x) (b : Acc (fun v w : G ι => Mx w v) x), b.rank ≤ a.rank := by
    intro x a
    induction a with
    | intro x a ih =>
      intro b
      rw [Acc.rank_eq b]
      exact Ordinal.iSup_le fun ⟨y, h⟩ => Order.succ_le_of_lt ((ih y h.st _).trans_lt (Acc.rank_lt_of_rel (Acc.intro x a) h.st))
  exact this X _ _
/-- **The rank of a hydra whose ground points have the label `⊥`, normal or not, is the order type of the normal sums below its sum.** -/
theorem rank_term {X : G ι} (g : Gd X) : R X = typeLT {s : Sums ι // s < val X} := by
  rw [mx_rank]; exact RoadCrossRootFoothillPassValue.rank_eq valued g _
/-- **It has the rank of its normal hydra.** -/
theorem rank_same {X : G ι} (g : Gd X) : R X = R (w (term X)) := (rank_term g).trans (RoadFootIndexRank.rank_eq (val X)).symm
theorem rank_lt {X Y : G ι} (g : Gd X) (g' : Gd Y) : R X < R Y ↔ term X < term Y := by
  rw [rank_term g, rank_term g', ← pos_eq, ← pos_eq]; exact pos_lt
end bot
end LogicUnity.CrossRepo.RoadFootIndexTerm
