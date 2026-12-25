p='RoadCrossRootMainCoitDirRel.lean'
s=open(p).read()
s=s.replace("choose hv P hP kP using hF\n","have hv := fun i => (hF i).1\n  choose P hP kP using fun i => (hF i).2\n")
s=s.replace("obtain ⟨h1, Q, h2, h3⟩ := h\n  exact FB.of (F := fun i s => (place (s (ρ i)).1).toZFSet) (fun i => FB.coord _) (fun s => h1 _) h2 fun s y => h3 (s ∘ ρ) y",
 "obtain ⟨h1, Q, h2, h3⟩ := h\n  exact FB.of (F := fun i s => (place (s (ρ i)).1).toZFSet) (fun i => FB.coord _) (fun s => h1 _) h2 fun s y => h3 (s ∘ ρ) y")
s=s.replace("/-- One limit for finitely many statements","include c in\n/-- One limit for finitely many statements")
s=s.replace("rw [ZFSet.mem_diff, mem_zs]","rw [ZFSet.mem_sdiff, mem_zs]")
i=s.index("/-- **Normality** in the form")
s=s[:i]
# move KF earlier
s=s.replace("""variable (V) in
omit hL H in
/-- A function κⁿ → κ of L_δ[V]. -/
def KF (f : (Fin n → Iio c) → Iio c) : Prop := SFun V fun s => (place (f s).1).toZFSet

""","")
s=s.replace("/-! ### The measure -/","""/-! ### Functions κⁿ → κ and operations of logic -/

variable (V) in
/-- **A function κⁿ → κ of L_δ[V].** -/
def KF (f : (Fin n → Iio c) → Iio c) : Prop := SFun V fun s => (place (f s).1).toZFSet

section Logic
variable (hL : Lims (typeLT A))
include hL

theorem RL.compl {R : Set (Fin n → Iio c)} (h : RL V R) : RL V Rᶜ := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact h1.compl.rl b3 b2 (hL.limit (pos_type c))
theorem RL.inter {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∩ S) := by
  obtain ⟨b, b2, b3, hb, h1, h2⟩ := rl_two hL h k
  exact (h1.inter h2).rl b3 b2 (hL.limit (pos_type c))
theorem RL.union {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∪ S) := by
  obtain ⟨b, b2, b3, hb, h1, h2⟩ := rl_two hL h k
  exact (h1.union h2).rl b3 b2 (hL.limit (pos_type c))
theorem RL.reindex {R : Set (Fin n → Iio c)} (h : RL V R) (ρ : Fin n → Fin k) : RL V {s : Fin k → Iio c | s ∘ ρ ∈ R} := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact (h1.reindex ρ).rl b3 b2 (hL.limit (pos_type c))
theorem RL.ex {R : Set (Fin (n+1) → Iio c)} (h : RL V R) : RL V {s | ∃ x, sn s x ∈ R} := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact h1.ex.rl b3 b2 (hL.limit (pos_type c))

theorem KF.lt {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s < g s} := by
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1
  convert this using 1
  ext s; exact (Ordinal.toZFSet_mem_toZFSet_iff.trans place_lt).symm
theorem KF.eq {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s = g s} := by
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 = v 1) fun b => Dl.eq 0 1
  convert this using 1
  ext s; exact ⟨fun h => congrArg (fun x : Iio c => (place x.1).toZFSet) h, fun h => Subtype.ext (place_inj (Ordinal.toZFSet_injective h))⟩

/-- A function with its graph in L_δ[V]. -/
theorem KF.of_graph {f : (Fin n → Iio c) → Iio c} (h : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = f (t ∘ Fin.castSucc)}) : KF V f := by
  obtain ⟨b, b2, b3, hb, ⟨Q, h1, h2⟩, -⟩ := rl_two hL h h
  refine FB.sfun (hb := hb) b3 b2 (hL.limit (pos_type c)) (FB.of (F := fun i s => (place (s i).1).toZFSet) (fun i => FB.coord _) (fun s => place_lev hb _)
    ((Dl.memc ((ord_mem _ _).mpr hb) (Fin.last n)).and h1) fun s y => ?_)
  have q (x : Iio c) : Q (Fin.snoc (pv V hb s) ⟨_, place_lev hb x⟩) ↔ x = f s := by
    rw [← pv_snoc, h2]
    simp only [mem_setOf_eq, sn, Fin.snoc_last]
    rw [show (Fin.snoc s x : Fin (n+1) → Iio c) ∘ Fin.castSucc = s from funext fun i => by simp only [Function.comp_apply, Fin.snoc_castSucc]]
  simp only [Fin.snoc_last]
  constructor
  · rintro ⟨a1, a2⟩
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := mem_kap.mp a1
    rw [(q x).mp a2]
  · intro e
    refine ⟨mem_kap.mpr ⟨_, e⟩, ?_⟩
    rw [show y = ⟨_, place_lev hb (f s)⟩ from Subtype.ext e]
    exact (q _).mpr rfl

/-- **Composition.** -/
theorem SFun.comp {f : (Fin k → Iio c) → ZFSet.{u}} (hf : SFun V f) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) :
    SFun V fun s => f fun i => g i s := by
  obtain ⟨b₀, h1, h2⟩ := hf.fb hL
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hg h1
  obtain ⟨-, h3, Q, h4, h5⟩ := h2 b b1 b3
  exact (FB.of h (fun s => h3 _) h4 fun s y => h5 (fun i => g i s) y).sfun b3 b2 (hL.limit (pos_type c))
theorem RL.comp {R : Set (Fin k → Iio c)} (hR : RL V R) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) :
    RL V {s | (fun i => g i s) ∈ R} := by
  obtain ⟨b₀, h1, h2⟩ := hR.rb hL
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hg h1
  obtain ⟨-, Q, h4, h5⟩ := h2 b b1 b3
  exact (RB.of h h4 fun s => h5 fun i => g i s).rl b3 b2 (hL.limit (pos_type c))

end Logic

/-! ### The measure -/""")
s+="""/-- **Normality** in the form of functions on κ. -/
theorem fil_press {f : (Fin 1 → Iio c) → Iio c} (hf : KF V f) (k : {x | f (fun _ => x) < x} ∈ dfil hL H) : ∃ a, {x | f (fun _ => x) = a} ∈ dfil hL H := by
  have r1 : ZL V {x | f (fun _ => x) < x} := by
    refine ZL.of_one hL ?_
    convert hf.lt hL (sfun_co hL 0 : KF V fun s => s 0) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t < s 0) (funext fun i => by rw [Subsingleton.elim i 0]))
  have r2 (a) : ZL V {x | f (fun _ => x) = a} := by
    refine ZL.of_one hL ?_
    convert hf.eq hL (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a)) : KF V fun _ => a) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t = a) (funext fun i => by rw [Subsingleton.elim i 0]))
  obtain ⟨y, hy, ky⟩ := hf
  have ky' (z) : z ∈ y ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (place (f fun _ => x).1).toZFSet := by
    rw [ky]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s 0, ?_⟩
      rw [show (fun _ => s 0) = s from funext fun i => by rw [Subsingleton.elim i 0]]; rfl
    · rintro ⟨x, rfl⟩; exact ⟨fun _ => x, rfl⟩
  have pin (x : Iio c) (w : ZFSet.{u}) : ZFSet.pair (place x.1).toZFSet w ∈ y ↔ w = (place (f fun _ => x).1).toZFSet := by
    rw [ky']
    constructor
    · rintro ⟨x', e⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rwa [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]
    · rintro rfl; exact ⟨x, rfl⟩
  have fc : ZFSet.IsFunc (place c).toZFSet (place c).toZFSet y := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨x, rfl⟩ := (ky' z).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨mem_kap.mpr ⟨x, rfl⟩, mem_kap.mpr ⟨_, rfl⟩⟩
    · obtain ⟨x, rfl⟩ := mem_kap.mp hz
      exact ⟨_, (pin x _).mpr rfl, fun w hw => (pin x w).mp hw⟩
  have e1 : regr (place c) y = zs c {x | f (fun _ => x) < x} := by
    ext z
    rw [regr, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, w, hw, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      obtain rfl := (pin x w).mp p
      exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hw), rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h), (pin x _).mpr rfl⟩
  have e2 (a : Iio c) : fiber (place c) y (place a.1) = zs c {x | f (fun _ => x) = a} := by
    ext z
    rw [fiber, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      exact ⟨x, (Subtype.ext (place_inj (Ordinal.toZFSet_injective ((pin x _).mp p)))).symm, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, (pin x _).mpr (by rw [show f _ = a from h])⟩
  obtain ⟨a, ha, h⟩ := H.normal y hy fc (by rw [e1]; exact (mem_dfil hL H r1).mp k)
  obtain ⟨x, hx⟩ := place_onto (ha.trans (typein_lt_type _ c))
  subst hx
  have hx : x < c := place_lt.mp ha
  exact ⟨⟨x, hx⟩, (mem_dfil hL H (r2 _)).mpr (by rw [← e2]; exact h)⟩

theorem dfil_neBot : (dfil hL H).NeBot := by
  rw [Filter.neBot_iff]
  intro e
  have : (∅ : Set (Iio c)) ∈ dfil hL H := by rw [e]; exact Filter.mem_bot
  obtain ⟨Y, -, h2, h3⟩ := this
  obtain rfl := subset_empty_iff.mp h3
  refine H.empty ?_
  convert h2 using 1
  ext z; rw [mem_zs]; simp

theorem sn_init {Ω : Type u} (t : Fin (n+1) → Ω) : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]

/-- **The structure of the functions and relations of L_δ[V] on κ**: no numbers, δ any limit of limit ordinals. -/
def dm : Measured (Iio c) where
  fn _ := {f | KF V f}
  rel _ := {R | RL V R}
  D := dfil hL H
  neBot := dfil_neBot hL H
  coord := fun i => sfun_co hL i
  comp := fun hf hg => SFun.comp hL hf hg
  lt := fun hf hg => KF.lt hL hf hg
  compl := fun h => RL.compl hL h
  inter := fun h k => RL.inter hL h k
  pull := fun h hg => RL.comp hL h hg
  tail := tail_dfil hL H
  decide := fun h s => fil_dich hL H (RL.sec hL h s)
  amen := fun {n R} h => by
    have := (rl_sect hL h).2
    convert this using 1
    ext s; exact mem_dfil hL H (RL.sec hL h s)
  press := fun {n f} hf => by
    classical
    haveI := dfil_neBot hL H
    obtain ⟨a₀, -⟩ := Filter.nonempty_of_mem (f := dfil hL H) Filter.univ_mem
    have hf : KF V f := hf
    -- f(s, x) = a, as a relation of s, a, x
    have g : RL V {t : Fin (n+2) → Iio c | f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc} := by
      refine KF.eq hL (f := fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) ?_ (sfun_co hL _)
      have := SFun.re hL hf (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))
      convert this using 6 with t
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
    have sec (s : Fin n → Iio c) (a : Iio c) : {x | sn (sn s a) x ∈ {t : Fin (n+2) → Iio c |
        f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc}} = {x | f (sn s x) = a} := by
      ext x; simp [sn]
    have P0 := (rl_sect hL g).2
    let P (s : Fin n → Iio c) (a : Iio c) : Prop := zs c {x | f (sn s x) = a} ∈ V
    have zP (s a) : ZL V {x | f (sn s x) = a} := by rw [← sec]; exact RL.sec hL g _
    have hP : RL V {t : Fin (n+1) → Iio c | P (t ∘ Fin.castSucc) (t (Fin.last n))} := by
      convert P0 using 1
      ext t
      conv_rhs => rw [← sn_init t]
      rw [mem_setOf_eq, mem_setOf_eq, sec]
    have uq {s a a'} (h : P s a) (h' : P s a') : a = a' := by
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem ((mem_dfil hL H (zP s a)).mpr h) ((mem_dfil hL H (zP s a')).mpr h'))
      exact (show f (sn s x) = a from h1).symm.trans h2
    let h (s : Fin n → Iio c) : Iio c := if q : ∃ a, P s a then q.choose else a₀
    have h1 {s a} (k : P s a) : h s = a := by
      have q : ∃ a, P s a := ⟨a, k⟩
      change (if q : ∃ a, P s a then q.choose else a₀) = a
      rw [dif_pos q]; exact uq q.choose_spec k
    have h2 {s} (k : ¬ ∃ a, P s a) : h s = a₀ := dif_neg k
    refine ⟨h, KF.of_graph hL ?_, fun s k => ?_⟩
    · have e1 : RL V {t : Fin (n+1) → Iio c | ∃ a, P (t ∘ Fin.castSucc) a} := by
        have := RL.reindex hL (RL.ex hL hP) (Fin.castSucc : Fin n → Fin (n+1))
        convert this using 1
        ext t
        refine exists_congr fun a => iff_of_eq ?_
        change P _ _ = P _ _
        congr 1
        · funext i; simp [sn]
        · simp [sn]
      have e2 : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = a₀} :=
        KF.eq hL (sfun_co hL (Fin.last n) : KF V fun t => t (Fin.last n)) (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a₀)) : KF V fun _ => a₀)
      have := RL.union hL hP (RL.inter hL (RL.compl hL e1) e2)
      convert this using 1
      ext t
      constructor
      · intro e
        by_cases q : ∃ a, P (t ∘ Fin.castSucc) a
        · obtain ⟨a, ha⟩ := id q
          refine .inl ?_
          change P _ (t (Fin.last n))
          rw [show t (Fin.last n) = a from (show t (Fin.last n) = h _ from e).trans (h1 ha)]; exact ha
        · exact .inr ⟨q, (show t (Fin.last n) = h _ from e).trans (h2 q)⟩
      · rintro (k | ⟨q, e⟩)
        · exact (h1 k).symm
        · exact (show t (Fin.last n) = a₀ from e).trans (h2 q).symm
    · have hs : KF V fun t : Fin 1 → Iio c => f (sn s (t 0)) := by
        have := SFun.comp hL hf (n := 1) (g := fun i t => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
          Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t) (Fin.lastCases (by simp only [sn, Fin.snoc_last]; exact sfun_co hL 0) fun i => by
            simp only [sn, Fin.snoc_castSucc]; exact sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' (s i))))
        convert this using 6 with t
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
      obtain ⟨a, ha⟩ := fil_press hL H hs k
      have := h1 ((mem_dfil hL H (zP s a)).mp ha)
      rw [this]; exact ha

theorem dm_constants : (dm hL H).Constants := fun a => sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a))

end Measure
end LogicUnity.CrossRepo.MainCoitPart
"""
s=s.replace("/-! ### Definability over one level -/","""theorem place_lev' (x : Iio c) : (place x.1).toZFSet ∈ Lev V (place c) := (ord_mem _ _).mpr (place_lt.mpr x.2)

/-! ### Definability over one level -/""")
open(p,'w').write(s)
