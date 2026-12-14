import LogicUnity.CrossRepo.DeepStem
import LogicUnity.CrossRepo.DepthLimits

/-! Calibration of the copy-head transformers against the depth hierarchy (note A-R981).

`lit α` is the literal iteration of the copy head over the empty body: one more head
at a successor, the supremum at a limit. Part 1 shows that a copy head with nodes of
value `a` over `lit α` is `lit (α+ω^a)`. Part 2 identifies `lit` with the hierarchy of
`DepthHierarchy`: `lit (1+β) = E β` at a non-limit `β`, and `lit l` is the supremum
`supE l` at a limit `l` (on calibrated operators). -/
namespace LogicUnity.CrossRepo.DeepCalibration

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy DeepStem DepthLimits
open scoped Ordinal

/-- The copy head iterated over the empty body. -/
noncomputable def lit (α : O) : Transformer :=
  Ordinal.limitRecOn α Delta (fun _ T => cp T 0)
    (fun l _ ih g s => ⨆ j : Set.Iio l,ih j.1 j.2 g s)

theorem lit_zero : lit 0 = Delta := by unfold lit; rw [limitRecOn_zero]
theorem lit_succ (α : O) : lit (α+1) = cp (lit α) 0 := by unfold lit; rw [limitRecOn_add_one]
theorem lit_limit {l : O} (hl : IsSuccLimit l) (g : Op) (s : O) :
    lit l g s = ⨆ j : Set.Iio l,lit j.1 g s := by
  unfold lit; rw [limitRecOn_limit _ _ _ _ hl]

theorem lit_raises : ∀ α : O,Raises (lit α) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl|⟨i,rfl⟩|la
    · rw [lit_zero]; exact raises_B 0
    · rw [Order.succ_eq_add_one,lit_succ]; exact cp_raises (ih i (Order.lt_succ i)) 0
    · intro g hg s
      rw [lit_limit la]
      have pos : (0:O)<α := pos_iff_ne_zero.2 la.ne_bot
      exact (ih 0 pos g hg s).trans_le
        (Ordinal.le_iSup (fun j : Set.Iio α => lit j.1 g s) ⟨0,pos⟩)

theorem lit_lt_succ (α : O) {g : Op} (hg : Exp g) (s : O) : lit α g s<lit (α+1) g s := by
  rw [lit_succ,← deepStem_zero]
  exact self_lt 0 (lit_raises α) hg s

theorem lit_mono {g : Op} (hg : Exp g) (s : O) :
    ∀ (b : O) {a : O},a ≤ b → lit a g s ≤ lit b g s := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a ab
    rcases ab.lt_or_eq with lt|rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with rfl|⟨i,rfl⟩|lb
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at lt ⊢
        exact (ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt)).trans (lit_lt_succ i hg s).le
      · rw [lit_limit lb]
        exact Ordinal.le_iSup (fun j : Set.Iio b => lit j.1 g s) ⟨a,lt⟩
    · exact le_rfl

/-! ### Stems that agree on expansive operators -/

theorem iter_congr {X Y : Transformer} (hY : Raises Y)
    (h : ∀ g,Exp g → X g = Y g) {g : Op} (hg : Exp g) : ∀ a : O,it X a g = it Y a g := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [iter_zero,iter_zero]
    · rw [Order.succ_eq_add_one,iter_succ,iter_succ,ih i (Order.lt_succ i),h _ (it_exp hY hg i)]
    · funext s
      rw [iter_limit _ _ la,iter_limit _ _ la]
      congr 1
      funext j
      rw [ih j.1 j.2]

theorem cp_congr {X Y : Transformer} (hY : Raises Y) (h : ∀ g,Exp g → X g = Y g) (v : O)
    {g : Op} (hg : Exp g) : cp X v g = cp Y v g := by
  funext s
  unfold cp
  rw [iter_congr hY h hg]

theorem deepStem_congr : ∀ (a : O) {X Y : Transformer},Raises X → Raises Y →
    (∀ g,Exp g → X g = Y g) → ∀ (v : O) {g : Op},Exp g → deepStem a X v g = deepStem a Y v g := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro X Y hX hY h v g hg
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero,deepStem_zero]; exact cp_congr hY h v hg
    · rw [Order.succ_eq_add_one]
      have ch : ∀ n : ℕ,∀ g,Exp g → chain i X v n g = chain i Y v n g := by
        intro n
        induction n with
        | zero => exact fun g hg => ih i (Order.lt_succ i) hX hY h v hg
        | succ n ihn =>
          intro g hg
          rw [chain_succ,chain_succ]
          exact ih i (Order.lt_succ i) (chain_raises i hX v n) (chain_raises i hY v n) ihn 0 hg
      funext s
      rw [deepStem_succ,deepStem_succ]
      congr 1
      funext n
      rw [ch n g hg]
    · funext s
      rw [deepStem_limit la,deepStem_limit la]
      congr 1
      funext μ
      rw [ih μ.1 μ.2 hX hY h v hg]

/-! ### Part 1: nodes of value `a` under the head add `ω^a` to the literal depth -/

theorem deepStem_lit : ∀ (a α : O) {g : Op},Exp g → deepStem a (lit α) 0 g = lit (α+ω^a) g := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro α g hg
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [deepStem_zero,opow_zero,lit_succ]
    · rw [Order.succ_eq_add_one]
      have hi := Order.lt_succ i
      have ch : ∀ n : ℕ,∀ g,Exp g →
          chain i (lit α) 0 n g = lit (α+ω^i*((n+1 : ℕ) : O)) g := by
        intro n
        induction n with
        | zero =>
          intro g hg
          rw [chain_zero,ih i hi α hg,Nat.cast_one,mul_one]
        | succ n ihn =>
          intro g hg
          rw [chain_succ,deepStem_congr i (chain_raises i (lit_raises α) 0 n) (lit_raises _) ihn 0 hg,
            ih i hi _ hg,Nat.cast_succ (n+1),mul_add_one,add_assoc]
      have ap := rep_approaches α i
      have lim : IsSuccLimit (α+ω^(i+1)) :=
        (isNormal_add_right α).map_isSuccLimit
          (isSuccLimit_opow_left isSuccLimit_omega0 (by simp))
      funext s
      rw [deepStem_succ,lit_limit lim]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        rw [ch n g hg]
        have lt : α+ω^i*((n+1 : ℕ) : O)<α+ω^(i+1) := by
          rw [opow_add_one]
          exact (isNormal_add_right α).strictMono
            ((isNormal_mul_right (opow_pos i omega0_pos)).strictMono (natCast_lt_omega0 _))
        exact Ordinal.le_iSup (fun j : Set.Iio (α+ω^(i+1)) => lit j.1 g s) ⟨_,lt⟩
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        have hj' : j<⨆ m : ℕ,α+ω^i*((2^(m+1) : ℕ) : O) := by rw [ap.2]; exact hj
        obtain ⟨m,hm⟩ := (Ordinal.lt_iSup_iff).mp hj'
        have e := ch (2^(m+1)-1) g hg
        have p : 2^(m+1)-1+1 = 2^(m+1) := by have := Nat.one_le_two_pow (n:=m+1); omega
        rw [p] at e
        calc lit j g s ≤ lit (α+ω^i*((2^(m+1) : ℕ) : O)) g s := lit_mono hg s _ hm.le
          _ = chain i (lit α) 0 (2^(m+1)-1) g s := by rw [e]
          _ ≤ _ := Ordinal.le_iSup (fun n : ℕ => chain i (lit α) 0 n g s) (2^(m+1)-1)
    · have nf : IsNormal (fun x : O => α+ω^x) :=
        (isNormal_add_right α).comp (isNormal_opow one_lt_omega0)
      have lim : IsSuccLimit (α+ω^a) := nf.map_isSuccLimit la
      funext s
      rw [deepStem_limit la,lit_limit lim]
      apply le_antisymm
      · apply Ordinal.iSup_le
        rintro ⟨μ,hμ⟩
        rw [ih μ hμ α hg]
        exact Ordinal.le_iSup (fun j : Set.Iio (α+ω^a) => lit j.1 g s) ⟨_,nf.strictMono hμ⟩
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        obtain ⟨μ,hμ,jμ⟩ := (nf.lt_iff_exists_lt la).mp hj
        have e : deepStem μ (lit α) 0 g s = lit (α+ω^μ) g s := by rw [ih μ hμ α hg]
        exact (lit_mono hg s _ jμ.le).trans (e.ge.trans
          (Ordinal.le_iSup (fun μ : Set.Iio a => deepStem μ.1 (lit α) 0 g s) ⟨μ,hμ⟩))

/-! ### Part 2: the literal depths are the depths of the hierarchy -/

variable {f g : Op}

theorem cp_zero_eq_Tx (T : Transformer) : cp T 0 = Tx T := by
  funext g s
  unfold cp Tx
  rw [zero_add]

theorem lit_one : lit 1 = E 0 := by
  rw [show (1:O)=0+1 from (zero_add 1).symm,lit_succ,lit_zero,cp_zero_eq_Tx,E_zero]
  rfl

/-- `Tx_delta` for any raising transformer that does not see `Delta`. -/
theorem Tx_delta' {T : Transformer} (hT : Raises T) (hd : ∀ g,Exp g → T (Delta g) = T g)
    {g : Op} (hg : Exp g) : Tx T (Delta g) = Tx T g := by
  have hdE : Exp (Delta g) := fun s => lt_Hier hg _ _
  funext s
  change it T (ω^ω^s) (Delta g) s = it T (ω^ω^s) g s
  have e : 1+ω^ω^s = ω^ω^s := one_add_of_omega0_le (omega0_le_of_isSuccLimit (opow_limit s))
  have k {h : Op} (hh : Exp h) : it T (ω^ω^s) h = it T (ω^ω^s) (T h) := by
    rw [← iter_one T h,iter_add hT hh,e]
  rw [k hdE,k hg,hd g hg]

theorem lit_delta : ∀ α : O,1 ≤ α → ∀ g,Exp g → lit α (Delta g) = lit α g := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro one g hg
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl|⟨i,rfl⟩|la
    · exact ((zero_lt_one : (0:O)<1).not_ge one).elim
    · rw [Order.succ_eq_add_one] at one ⊢
      by_cases iz : i=0
      · subst i
        rw [zero_add,lit_one]
        exact (good_depth 0).delta hg
      · have i1 : 1 ≤ i := Order.one_le_iff_pos.mpr (pos_of_ne_zero iz)
        rw [lit_succ,cp_zero_eq_Tx]
        exact Tx_delta' (lit_raises i) (ih i (lt_add_one i) i1) hg
    · have lt1 : (1:O)<α := Ordinal.one_lt_of_isSuccLimit la
      have hd : Exp (Delta g) := fun s => lt_Hier hg _ _
      have e1 : lit 1 (Delta g) = lit 1 g := ih 1 lt1 le_rfl g hg
      funext s
      rw [lit_limit la,lit_limit la]
      apply le_antisymm
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        by_cases jz : j=0
        · subst j
          have h := lit_mono hd s 1 (zero_le : (0:O) ≤ 1)
          rw [e1] at h
          exact h.trans (Ordinal.le_iSup (fun j : Set.Iio α => lit j.1 g s) ⟨1,lt1⟩)
        · have e : lit j (Delta g) s = lit j g s := by
            rw [ih j hj (Order.one_le_iff_pos.mpr (pos_of_ne_zero jz)) g hg]
          exact e.le.trans (Ordinal.le_iSup (fun j : Set.Iio α => lit j.1 g s) ⟨j,hj⟩)
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        by_cases jz : j=0
        · subst j
          have h := lit_mono hg s 1 (zero_le : (0:O) ≤ 1)
          rw [← e1] at h
          exact h.trans (Ordinal.le_iSup (fun j : Set.Iio α => lit j.1 (Delta g) s) ⟨1,lt1⟩)
        · have e : lit j g s = lit j (Delta g) s := by
            rw [ih j hj (Order.one_le_iff_pos.mpr (pos_of_ne_zero jz)) g hg]
          exact e.le.trans (Ordinal.le_iSup (fun j : Set.Iio α => lit j.1 (Delta g) s) ⟨j,hj⟩)

/-- An operator that is calibrated, or becomes calibrated under `Delta`. The iterates
of a good transformer over a calibrated operator are of this kind. -/
def GoodIn (h : Op) : Prop := Exp h ∧ ((∃ f,Calibrates f h) ∨ ∃ f,Calibrates f (Delta h))

theorem agree_goodIn {T1 T2 : Transformer} (cal : ∀ {f h : Op},Calibrates f h → T1 h = T2 h)
    (d1 : ∀ h,Exp h → T1 (Delta h) = T1 h) (d2 : ∀ h,Exp h → T2 (Delta h) = T2 h)
    {h : Op} (gh : GoodIn h) : T1 h = T2 h := by
  rcases gh with ⟨eh,⟨f,c⟩|⟨f,c⟩⟩
  · exact cal c
  · rw [← d1 h eh,cal c,d2 h eh]

theorem iter_agree {T1 T2 : Transformer} (ag : ∀ h,GoodIn h → T1 h = T2 h) {g : Op}
    (gi : ∀ a,GoodIn (it T2 a g)) : ∀ a : O,it T1 a g = it T2 a g := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨i,rfl⟩|la
    · rw [iter_zero,iter_zero]
    · rw [Order.succ_eq_add_one,iter_succ,iter_succ,ih i (Order.lt_succ i),ag _ (gi i)]
    · funext s
      rw [iter_limit _ _ la,iter_limit _ _ la]
      congr 1
      funext j
      rw [ih j.1 j.2]

theorem goodIn_iter_good {S T : Op → Op} (G : Good S T) (c : Calibrates f g) (a : O) :
    GoodIn (it T a g) := by
  have w := (calibrationG G c a).1
  refine ⟨it_exp G.raises c.expansive a,?_⟩
  unfold wrkG at w
  split_ifs at w with la
  · exact .inr ⟨_,w⟩
  · exact .inl ⟨_,w⟩

theorem goodIn_iter_supE (c : Calibrates f g) {l : O} (lb : IsSuccLimit l) (a : O) :
    GoodIn (it (supE l) a g) := by
  have G2 := good_depth l
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨b,rfl⟩|la
  · rw [iter_zero]; exact ⟨c.expansive,.inl ⟨f,c⟩⟩
  · rw [Order.succ_eq_add_one,(iter_supE c lb b).2]
    have cb := (calibrationG G2 c b).1
    refine ⟨fun s => lt_supE cb lb s,.inr ⟨D l (Lv (D l) f b),?_⟩⟩
    rw [← E_limit_supE cb lb]
    exact G2.cal cb
  · rw [(iter_supE c lb a).1 la]
    have w := (calibrationG G2 c a).1
    unfold wrkG at w
    rw [if_pos la] at w
    exact ⟨it_exp G2.raises c.expansive a,.inr ⟨_,w⟩⟩

private theorem one_add_lt_limit {β j : O} (lβ : IsSuccLimit β) (hj : j<β) : 1+j<β := by
  rcases lt_or_ge j ω with fin|inf
  · obtain ⟨n,rfl⟩ := lt_omega0.mp fin
    have h : (1:O)+(n:O)<ω := by
      rw [← Nat.cast_one,← Nat.cast_add]; exact natCast_lt_omega0 _
    exact h.trans_le (omega0_le_of_isSuccLimit lβ)
  · rwa [one_add_of_omega0_le inf]

/-- The literal depths against the hierarchy: `lit (1+β) = E β` at a non-limit depth and
`lit l = supE l` at a limit depth, on calibrated operators. -/
theorem lit_E : ∀ β : O,∀ {f g : Op},Calibrates f g →
    (¬IsSuccLimit β → lit (1+β) g = E β g) ∧ (IsSuccLimit β → lit β g = supE β g) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro f g c
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl|⟨γ,rfl⟩|lβ
    · exact ⟨fun _ => by rw [add_zero,lit_one],fun h => (h.ne_bot (by simp)).elim⟩
    · have hγ := Order.lt_succ γ
      have nl : ¬IsSuccLimit (Order.succ γ) :=
        fun lim => (lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ γ))
      refine ⟨fun _ => ?_,fun h => (nl h).elim⟩
      rw [Order.succ_eq_add_one,(add_assoc 1 γ 1).symm,lit_succ,cp_zero_eq_Tx]
      by_cases lγ : IsSuccLimit γ
      · have one : 1+γ = γ := one_add_of_omega0_le (omega0_le_of_isSuccLimit lγ)
        have g1 : (1:O) ≤ γ := (Ordinal.one_lt_of_isSuccLimit lγ).le
        rw [one,← Tx_supE c lγ]
        funext s
        change it (lit γ) (ω^ω^s) g s = it (supE γ) (ω^ω^s) g s
        rw [iter_agree (fun h gh => agree_goodIn (fun c' => (ih γ hγ c').2 lγ)
          (lit_delta γ g1) (fun h hh => supE_delta hh) gh) (goodIn_iter_supE c lγ)]
      · rw [E_succ]
        funext s
        change it (lit (1+γ)) (ω^ω^s) g s = it (E γ) (ω^ω^s) g s
        rw [iter_agree (fun h gh => agree_goodIn (fun c' => (ih γ hγ c').1 lγ)
          (lit_delta (1+γ) le_self_add) (fun h hh => (good_depth γ).delta hh) gh)
          (goodIn_iter_good (good_depth γ) c)]
    · refine ⟨fun h => (h lβ).elim,fun _ => ?_⟩
      have hg : Exp g := c.expansive
      funext s
      rw [lit_limit lβ]
      apply le_antisymm
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        by_cases lj : IsSuccLimit j
        · have e : lit j g s = supE j g s := by rw [(ih j hj c).2 lj]
          have d : supE j g s ≤ E j g s := by
            rw [E_limit_supE c lj]
            exact le_delta (fun t => lt_supE c lj t) s
          exact e.le.trans (d.trans (E_le_supE hj g s))
        · have e : lit (1+j) g s = E j g s := by rw [(ih j hj c).1 lj]
          exact (lit_mono hg s _ (le_add_self : j ≤ 1+j)).trans (e.le.trans (E_le_supE hj g s))
      · apply Ordinal.iSup_le
        rintro ⟨j,hj⟩
        by_cases lj : IsSuccLimit j
        · have hj1 : j+1<β := by
            rw [← Order.succ_eq_add_one]; exact lβ.isSuccPrelimit.succ_lt hj
          have nl : ¬IsSuccLimit (j+1) := by
            rw [← Order.succ_eq_add_one]
            exact fun lim => (lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ j))
          have one : 1+(j+1) = j+1 := by
            rw [← add_assoc,one_add_of_omega0_le (omega0_le_of_isSuccLimit lj)]
          have e : lit (j+1) g s = E (j+1) g s := by
            have h := (ih (j+1) hj1 c).1 nl
            rw [one] at h
            rw [h]
          exact (E_le_succ c j s).trans (e.ge.trans
            (Ordinal.le_iSup (fun j : Set.Iio β => lit j.1 g s) ⟨j+1,hj1⟩))
        · have e : lit (1+j) g s = E j g s := by rw [(ih j hj c).1 lj]
          exact e.ge.trans
            (Ordinal.le_iSup (fun j : Set.Iio β => lit j.1 g s) ⟨1+j,one_add_lt_limit lβ hj⟩)

/-- Nodes of value `a` under a copy head over the empty body, at a limit depth. -/
theorem deepStem_limit_depth (c : Calibrates f g) {a : O} (la : IsSuccLimit (ω^a)) :
    deepStem a Delta 0 g = supE (ω^a) g := by
  rw [← lit_zero,deepStem_lit a 0 c.expansive,zero_add,(lit_E (ω^a) c).2 la]

#print axioms deepStem_lit
#print axioms lit_E
#print axioms deepStem_limit_depth
end LogicUnity.CrossRepo.DeepCalibration
