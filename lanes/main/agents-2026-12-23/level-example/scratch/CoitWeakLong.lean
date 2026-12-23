import CoitWeakDef

/-!
# The filter game of length κ⁺

`measure_of_answers`: if 2^κ = κ⁺, then `Answers κ κ⁺` gives a normal measure on all subsets of κ: the first player lists all
subsets and all functions. So under 2^κ = κ⁺ the game of length κ⁺ is no weaker than a measure (`answers_iff_measure`), and the
theorems of `CoitWeak` say something new at most for lengths below κ⁺. For the game of Holy and Schlicht this is Observation 3.5 of
arXiv 1710.10043. Whether the games of all lengths below κ⁺ already give a measure is not decided here.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u

/-- **At length κ⁺ the game gives a measure**, if 2^κ = κ⁺. -/
theorem measure_of_answers {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (inf : ℵ₀ ≤ #Ω) (ch : 2 ^ #Ω = Order.succ #Ω)
    (h : Answers Ω (Order.succ #Ω).ord) : Nonempty (NormalMeasure Ω) := by
  classical
  set δ := (Order.succ #Ω).ord with hδ
  have r : (Order.succ #Ω).IsRegular := isRegular_succ inf
  have pos : 0 < δ := (isSuccLimit_ord (inf.trans (Order.le_succ _))).bot_lt
  have c1 : #(Set Ω) = #δ.ToType := by rw [mk_set, ch, mk_toType, card_ord]
  have c2 : #(Ω → Ω) = #δ.ToType := by rw [← power_def, power_self_eq inf, ch, mk_toType, card_ord]
  obtain ⟨e1⟩ := Cardinal.eq.mp c1
  obtain ⟨e2⟩ := Cardinal.eq.mp c2
  have lim : Order.IsSuccLimit δ := isSuccLimit_ord (inf.trans (Order.le_succ _))
  have few {T : Type u} (e : T ≃ δ.ToType) (a : Ordinal.{u}) (ha : a < δ) : #{t | (ToType.mk.symm (e t)).1 < a} ≤ #Ω := by
    have : #(Iio (ToType.mk ⟨a, ha⟩ : δ.ToType)) < Order.succ #Ω := mk_Iio_toType_ord_lt _
    let g (t : {t | (ToType.mk.symm (e t)).1 < a}) : Iio (ToType.mk ⟨a, ha⟩ : δ.ToType) := ⟨e t.1, ToType.mk.symm_apply_lt.mp t.2⟩
    refine le_trans (mk_le_of_injective (f := g) fun s t k => ?_) (Order.lt_succ_iff.mp this)
    exact Subtype.ext (e.injective (congrArg Subtype.val k))
  obtain ⟨G, mono, dec⟩ := h
    (fun a _ => ({S | (ToType.mk.symm (e1 S)).1 < a}, {f | (ToType.mk.symm (e2 f)).1 < a})) fun a ha _ => ⟨few e1 a ha, few e2 a ha⟩
  have nb (a : Ordinal.{u}) (ha : a < δ) : (G a).NeBot := Filter.neBot_iff.mpr fun e => by
    obtain ⟨x, hx⟩ := (dec a ha).common (fun _ => ∅) fun _ => e ▸ Filter.mem_bot
    exact mem_iInter.mp hx 0
  -- the sets in one of the filters
  let W : Set (Set Ω) := {S | ∃ a < δ, S ∈ G a}
  have two {S T : Set Ω} (hS : S ∈ W) (hT : T ∈ W) : ∃ a < δ, S ∈ G a ∧ T ∈ G a := by
    obtain ⟨a, ha, m⟩ := hS
    obtain ⟨b, hb, m'⟩ := hT
    exact ⟨max a b, max_lt ha hb, mono _ _ (le_max_left a b) (max_lt ha hb) m, mono _ _ (le_max_right a b) (max_lt ha hb) m'⟩
  let F : Filter Ω :=
    { sets := W
      univ_sets := ⟨0, pos, Filter.univ_mem⟩
      sets_of_superset := fun ⟨a, ha, m⟩ s => ⟨a, ha, Filter.mem_of_superset m s⟩
      inter_sets := fun hS hT => by
        obtain ⟨a, ha, m, m'⟩ := two hS hT
        exact ⟨a, ha, Filter.inter_mem m m'⟩ }
  have hF : F.NeBot := Filter.neBot_iff.mpr fun e => by
    obtain ⟨a, ha, m⟩ : (∅ : Set Ω) ∈ F := e ▸ Filter.mem_bot
    have := nb a ha
    exact Filter.empty_notMem _ m
  have ult (S : Set Ω) : S ∈ F ∨ Sᶜ ∈ F := by
    have hb := lim.succ_lt (mem_Iio.mp (ToType.mk.symm (e1 S)).2)
    exact ((dec _ hb).ultra S (Order.lt_succ (ToType.mk.symm (e1 S)).1)).imp (fun m => ⟨_, hb, m⟩) fun m => ⟨_, hb, m⟩
  let U : Ultrafilter Ω := Ultrafilter.ofComplNotMemIff F fun S =>
    ⟨fun no => (ult S).resolve_right no, fun m no => by
      obtain ⟨x, p, q⟩ := F.nonempty_of_mem (Filter.inter_mem m no)
      exact q p⟩
  have press (f : Ω → Ω) (hf : {x | f x < x} ∈ F) : ∃ y, {x | f x = y} ∈ F := by
    obtain ⟨a, ha, m⟩ := hf
    have hb := lim.succ_lt (mem_Iio.mp (ToType.mk.symm (e2 f)).2)
    have hm := max_lt ha hb
    obtain ⟨y, hy⟩ := (dec _ hm).normal f ((Order.lt_succ (ToType.mk.symm (e2 f)).1).trans_le (le_max_right a _)) (mono _ _ (le_max_left a _) hm m)
    exact ⟨y, _, hm, hy⟩
  refine ⟨U, fun a => ⟨0, pos, (dec 0 pos).tail a⟩, fun S hS => ?_, fun S hS => ?_⟩
  · refine (ult _).resolve_right fun no => ?_
    choose a ha m using fun n => hS n
    obtain ⟨b, hb, k⟩ := no
    have hs : (⨆ n : ULift.{u} ℕ, a n.down) < δ := iSup_lt_of_lt_cof (by rw [r.cof_ord]; simpa using Order.lt_succ_iff.mpr inf) fun n => ha n.down
    have hm := max_lt hs hb
    obtain ⟨x, hx⟩ := (dec _ hm).common (fun n => S n ∩ (⋂ n, S n)ᶜ) fun n => Filter.inter_mem
      (mono _ _ ((Ordinal.le_iSup (fun n : ULift.{u} ℕ => a n.down) ⟨n⟩).trans (le_max_left _ b)) hm (m n)) (mono _ _ (le_max_right _ b) hm k)
    exact (mem_iInter.mp hx 0).2 (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1)
  · refine (ult _).resolve_right fun no => ?_
    let f (x : Ω) : Ω := if k : ∃ a < x, x ∉ S a then k.choose else x
    have hf {x : Ω} (k : ∃ a < x, x ∉ S a) : f x < x ∧ x ∉ S (f x) := by
      have : f x = k.choose := dif_pos k
      rw [this]; exact k.choose_spec
    have ex {x : Ω} (hx : x ∈ {x | ∀ a < x, x ∈ S a}ᶜ) : ∃ a < x, x ∉ S a := by
      simpa using hx
    obtain ⟨y, hy⟩ := press f (Filter.mem_of_superset no fun x hx => (hf (ex hx)).1)
    obtain ⟨x, ⟨p, q⟩, s⟩ := F.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem no hy) (hS y))
    have q : f x = y := q
    exact (hf (ex p)).2 (q ▸ s)

/-- So under 2^κ = κ⁺ the game of length κ⁺ is the existence of a normal measure on all subsets. -/
theorem answers_iff_measure {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (inf : ℵ₀ ≤ #Ω) (ch : 2 ^ #Ω = Order.succ #Ω) :
    Answers Ω (Order.succ #Ω).ord ↔ Nonempty (NormalMeasure Ω) :=
  ⟨measure_of_answers inf ch, fun ⟨W⟩ => answers_of_measure W _⟩

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.answers_iff_measure
