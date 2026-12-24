import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterProof
/-! Checks on `IsIterateAt`: (1) a level with a normal measure is no iterate of itself along a nonempty order, with ANY map j -/
namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
set_option autoImplicit false
universe u v w

/-- Any map j, not only the identity. -/
theorem never_itself {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ) (hδ : Order.IsSuccLimit δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (W : Type w) [LinearOrder W] [Nonempty W]
    (j : (lev V δ).M → (lev V δ).M) (k : W → (lev V δ).M) : ¬ IsIterateAt K W (lev V δ) j k := fun H => by
  obtain ⟨a⟩ := ‹Nonempty W›
  have κδ := kap_of K hK
  let o (ξ : Ordinal.{u}) (l : ξ < κ) : (lev V δ).M := ⟨ξ.toZFSet, (kap_mem V ξ δ).mpr (l.trans κδ)⟩
  have inK (x : (lev V δ).M) (hx : (lev V δ).E x K) : ∃ ξ, ∃ l : ξ < κ, x = o ξ l := by
    have : x.1 ∈ κ.toZFSet := hK ▸ hx
    obtain ⟨ξ, l, e⟩ := Ordinal.mem_toZFSet_iff.mp this
    exact ⟨ξ, l, Subtype.ext e.symm⟩
  -- n = 0
  have mem0 (x y : (lev V δ).M) : (lev V δ).E (j x) (j y) ↔ (lev V δ).E x y := by
    have := H.mem 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 x y (j x) (j y) (fun i => i.elim0) trivial trivial rfl rfl
    exact this.trans ⟨fun ⟨_, _, e1, e2, l⟩ => by cases e1; cases e2; exact l, fun l => ⟨x, y, rfl, rfl, l⟩⟩
  have pred0 (x : (lev V δ).M) : (lev V δ).P (j x) ↔ (lev V δ).P x := by
    have := H.pred 0 0 Fin.elim0 Fin.elim0 x (j x) (fun i => i.elim0) trivial rfl
    exact this.trans ⟨fun ⟨_, e1, l⟩ => by cases e1; exact l, fun l => ⟨x, rfl, l⟩⟩
  obtain ⟨f, hf, ef, kf⟩ := H.ident
  have mono : StrictMono (fun _ : Fin 1 => a) := fun i j l => absurd l (by omega)
  have sn (x : (lev V δ).M) : (Fin.snoc (Fin.elim0 : Fin 0 → (lev V δ).M) x : Fin 1 → (lev V δ).M) 0 = x := rfl
  -- everything is large
  have big : (lev V δ).Large K fun x => ∃ y z, (lev V δ).ValN f (fun i : Fin 1 => (Fin.snoc (Fin.elim0 : Fin 0 → (lev V δ).M) x : Fin 1 → (lev V δ).M) (id i)) y ∧
      (lev V δ).ValN f (fun i : Fin 1 => (Fin.snoc (Fin.elim0 : Fin 0 → (lev V δ).M) x : Fin 1 → (lev V δ).M) (id i)) z ∧ y = z :=
    (H.eq 1 1 1 (fun _ => a) id id f f (k a) (k a) mono (funN_one hf) (funN_one hf) (valN_one.mpr (kf a)) (valN_one.mpr (kf a))).mp rfl
  obtain ⟨U, U1, U2⟩ := big
  have UK : U = K := by
    refine Subtype.ext (ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · have : z ∈ κ.toZFSet := h.sub _ U2 hz
      rw [hK]; exact this
    · have hz' : z ∈ κ.toZFSet := hK ▸ hz
      obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz'
      have hx : (lev V δ).E (o ξ l) K := hz
      exact (U1 (o ξ l)).mpr ⟨hx, _, _, valN_one.mpr (ef _ hx), valN_one.mpr (ef _ hx), rfl⟩
  have PK : (lev V δ).P K := UK ▸ U2
  have jK : (j K).1 ⊆ κ.toZFSet := h.sub _ ((pred0 K).mpr PK)
  have jK' (x : (lev V δ).M) (hx : (lev V δ).E x (j K)) : (lev V δ).E x K := by
    have : x.1 ∈ κ.toZFSet := jK hx
    rw [← hK] at this; exact this
  -- the point lies in j(K)
  have kK : (lev V δ).E (k a) (j K) := by
    refine (H.mem 1 1 0 (fun _ => a) id Fin.elim0 f K (k a) (j K) mono (funN_one hf) trivial (valN_one.mpr (kf a)) rfl).mpr ?_
    refine ⟨K, fun x => ⟨fun hx => ⟨hx, x, K, valN_one.mpr (ef x hx), rfl, hx⟩, fun q => q.1⟩, PK⟩
  obtain ⟨η, hη, eη⟩ := inK _ (jK' _ kK)
  -- and above each j(ξ)
  have above (ξ : Ordinal.{u}) (l : ξ < κ) : (lev V δ).E (j (o ξ l)) (k a) := by
    have t := h.tail ξ l
    have sub : cut κ (fun ζ => ξ < ζ) ∈ L V δ := by
      have s1 : Order.succ κ < δ := hδ.succ_lt κδ
      rw [L_limit V hδ]
      refine Set.mem_iUnion₂.mpr ⟨Order.succ (Order.succ κ), hδ.succ_lt s1, ?_⟩
      rw [L_succ]
      refine ⟨2, .imp (.imp (.mem 2 0) (.imp (.mem 1 2) .false)) .false, ![⟨κ.toZFSet, (kap_mem V _ _).mpr (Order.lt_succ κ)⟩, ⟨ξ.toZFSet, (kap_mem V _ _).mpr (l.trans (Order.lt_succ κ))⟩], fun z => ?_⟩
      rw [mem_cut]
      constructor
      · rintro ⟨ζ, lζ, rfl, q⟩
        refine ⟨(kap_mem V _ _).mpr (lζ.trans (Order.lt_succ κ)), fun f => f (Ordinal.mem_toZFSet_iff.mpr ⟨ζ, lζ, rfl⟩) (Ordinal.mem_toZFSet_iff.mpr ⟨ξ, q, rfl⟩)⟩
      · rintro ⟨_, f⟩
        have f : ¬ (z ∈ κ.toZFSet → ξ.toZFSet ∈ z → False) := f
        push Not at f
        obtain ⟨m1, m2⟩ := f
        obtain ⟨ζ, lζ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp m1
        obtain ⟨ξ', l', e⟩ := Ordinal.mem_toZFSet_iff.mp m2.1
        exact ⟨ζ, lζ, rfl, Ordinal.toZFSet_injective e ▸ l'⟩
    refine (H.mem 1 0 1 (fun _ => a) Fin.elim0 id (o ξ l) f (j (o ξ l)) (k a) mono trivial (funN_one hf) rfl (valN_one.mpr (kf a))).mpr ?_
    refine ⟨⟨_, sub⟩, fun x => ?_, t⟩
    change x.1 ∈ cut κ (fun ζ => ξ < ζ) ↔ _
    constructor
    · intro hx
      obtain ⟨ζ, lζ, e, q⟩ := mem_cut.mp hx
      have hx' : (lev V δ).E x K := by change x.1 ∈ K.1; rw [hK, e]; exact Ordinal.mem_toZFSet_iff.mpr ⟨ζ, lζ, rfl⟩
      refine ⟨hx', o ξ l, x, rfl, valN_one.mpr (ef x hx'), ?_⟩
      change ξ.toZFSet ∈ x.1; rw [e]; exact Ordinal.mem_toZFSet_iff.mpr ⟨ξ, q, rfl⟩
    · rintro ⟨hx, y, z, e1, e2, q⟩
      cases e1
      have : x = z := (hf.1 x hx).unique (ef x hx) (valN_one.mp e2)
      subst this
      obtain ⟨ζ, lζ, rfl⟩ := inK x hx
      obtain ⟨ξ', l', e⟩ := Ordinal.mem_toZFSet_iff.mp (show ξ.toZFSet ∈ ζ.toZFSet from q)
      exact mem_cut'.mpr ⟨lζ, Ordinal.toZFSet_injective e ▸ l'⟩
  -- j is increasing on κ, so j(ξ) ≥ ξ
  have up (ξ : Ordinal.{u}) : ∀ (l : ξ < κ) ζ (lζ : ζ < κ), j (o ξ l) = o ζ lζ → ξ ≤ ζ := by
    induction ξ using WellFoundedLT.induction with
    | _ ξ ih =>
      intro l ζ lζ e
      by_contra c
      push Not at c
      have q : (lev V δ).E (j (o ζ lζ)) (j (o ξ l)) := (mem0 _ _).mpr (Ordinal.mem_toZFSet_iff.mpr ⟨ζ, c, rfl⟩)
      rw [e] at q
      obtain ⟨ζ', l', e'⟩ := Ordinal.mem_toZFSet_iff.mp q
      exact absurd (ih ζ c lζ ζ' (l'.trans lζ) (Subtype.ext e'.symm)) (not_le.mpr l')
  have q := above η hη
  rw [eη] at q
  obtain ⟨ζ, l, e⟩ := Ordinal.mem_toZFSet_iff.mp q
  exact absurd (up η hη ζ (l.trans hη) (Subtype.ext e.symm)) (not_le.mpr l)

end LogicUnity.CrossRepo.PlainMeas
#print axioms LogicUnity.CrossRepo.PlainMeas.never_itself
