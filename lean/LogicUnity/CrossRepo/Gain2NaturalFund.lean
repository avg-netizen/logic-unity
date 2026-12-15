import LogicUnity.CrossRepo.Gain2NaturalSem

/-! The fundamental lemma of the natural semantics: a binary logical relation between the
denotations of a term in two environments `E ≤ E'`
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NATURAL-draft.md`).

For every term of every zone (`good`):

* lists: the count is monotone in the environment and the bottom; the Church numeral is
  monotone in the environment and in the iterated map (`ChGood`), and for every
  hereditarily monotone inflationary map it is hereditarily monotone and inflationary
  (`ChReg`), at every threshold;
* forests: monotone in the environment and the input, and above the empty forest
  `v ↦ v + ω^v`;
* bodies: monotone in the environment, hereditarily monotone and inflationary, at every
  threshold.

This is the step A-R1028 called (N) in logical-relations form. It holds with frame atoms
that read the environment, including the innermost frame read at the bottom (`id`), so
it covers semantic atoms; the price is that frames are ordinals, not numeral families. -/
namespace LogicUnity.CrossRepo.Gain2Natural
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

/-! ### Environments -/

/-- Two environments of the same length, the first below the second, both monotone. -/
structure EnvOK (E E' : Env) : Prop where
  len : E.length = E'.length
  le : ∀ c β, frm E c β ≤ frm E' c β
  mono : ∀ c, Monotone (frm E c)
  mono' : ∀ c, Monotone (frm E' c)

theorem EnvOK.left {E E' : Env} (h : EnvOK E E') : EnvOK E E :=
  ⟨rfl, fun _ _ => le_rfl, h.mono, h.mono⟩

theorem EnvOK.right {E E' : Env} (h : EnvOK E E') : EnvOK E' E' :=
  ⟨rfl, fun _ _ => le_rfl, h.mono', h.mono'⟩

theorem frm_append_left (E F : Env) {c : ℕ} (h : c < E.length) : frm (E ++ F) c = frm E c := by
  simp [frm, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem frm_append_right (E F : Env) {c : ℕ} (h : E.length ≤ c) :
    frm (E ++ F) c = frm F (c - E.length) := by
  simp [frm, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem frm_beyond {E : Env} {c : ℕ} (h : E.length ≤ c) : frm E c = fun _ => 0 := by
  simp [frm, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

@[simp] theorem freeze_length (E : Env) (β : O) : (freeze E β).length = E.length := by
  simp [freeze]

theorem frm_freeze (E : Env) (β : O) (c : ℕ) : frm (freeze E β) c = fun _ => frm E c β := by
  rcases lt_or_ge c E.length with h | h
  · simp [frm, freeze, List.getD_eq_getElem?_getD, List.getElem?_map, h]
  · rw [frm_beyond (by simpa using h), frm_beyond h]

/-- Pushing a frame read at the bottom after freezing. -/
theorem EnvOK.push {E E' : Env} (h : EnvOK E E') {β β' : O} (hb : β ≤ β') :
    EnvOK (freeze E β ++ [id]) (freeze E' β' ++ [id]) where
  len := by simp [h.len]
  le c x := by
    rcases lt_or_ge c E.length with hc | hc
    · rw [frm_append_left _ _ (by simpa using hc), frm_append_left _ _ (by simpa [← h.len] using hc),
        frm_freeze, frm_freeze]
      exact (h.mono c hb).trans (h.le c β')
    · rw [frm_append_right _ _ (by simpa using hc), frm_append_right _ _ (by simpa [← h.len] using hc)]
      simp [h.len]
  mono c := by
    rcases lt_or_ge c E.length with hc | hc
    · rw [frm_append_left _ _ (by simpa using hc), frm_freeze]; exact fun _ _ _ => le_rfl
    · rw [frm_append_right _ _ (by simpa using hc)]
      rcases (c - (freeze E β).length).eq_zero_or_pos with h0 | h0
      · rw [h0]; exact fun _ _ h => h
      · rw [frm_beyond (show ([id] : Env).length ≤ c - (freeze E β).length by
          simp only [List.length_singleton]; omega)]; exact fun _ _ _ => le_rfl
  mono' c := by
    rcases lt_or_ge c E'.length with hc | hc
    · rw [frm_append_left _ _ (by simpa using hc), frm_freeze]; exact fun _ _ _ => le_rfl
    · rw [frm_append_right _ _ (by simpa using hc)]
      rcases (c - (freeze E' β').length).eq_zero_or_pos with h0 | h0
      · rw [h0]; exact fun _ _ h => h
      · rw [frm_beyond (show ([id] : Env).length ≤ c - (freeze E' β').length by
          simp only [List.length_singleton]; omega)]; exact fun _ _ _ => le_rfl

theorem EnvOK.lastF {E E' : Env} (h : EnvOK E E') :
    (∀ β, lastF E β ≤ lastF E' β) ∧ Monotone (lastF E) ∧ Monotone (lastF E') := by
  refine ⟨fun β => ?_, h.mono _, h.mono' _⟩
  unfold Gain2Natural.lastF; rw [h.len]; exact h.le _ β

theorem EnvOK.fb {E E' : Env} (h : EnvOK E E') (own : Form) :
    (∀ β, fb E own β ≤ fb E' own β) ∧ Monotone (fb E own) ∧ Monotone (fb E' own) := by
  cases own with
  | none => exact ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | some c => exact ⟨h.le c, h.mono c, h.mono' c⟩

/-! ### The relations -/

/-- Application of a type-1 object, typed into the ordinals. -/
def ev1 (ψ : Fn O 1) (v : O) : O := ψ v

/-- Church numerals related across environments. -/
def ChGood (N N' : (e : ℕ) → Fn O (e+2)) : Prop :=
  ∀ (s : O) (e : ℕ) (G G' : Fn O (e+1)), HM s (e+1) G → Infl s e G → HM s (e+1) G' →
    Infl s e G' → LeH s (e+1) G G' → LeH s (e+1) (N e G) (N' e G')

/-- A Church numeral is hereditarily monotone and inflationary on such maps. -/
def ChReg (N : (e : ℕ) → Fn O (e+2)) : Prop :=
  ∀ (s : O) (e : ℕ) (G : Fn O (e+1)), HM s (e+1) G → Infl s e G →
    HM s (e+1) (N e G) ∧ Infl s e (N e G)

def PairGood (D : Env → Form → (O → O) × ((e : ℕ) → Fn O (e+2))) : Prop :=
  ∀ E E', EnvOK E E' → ∀ own,
    (∀ β β', β ≤ β' → (D E own).1 β ≤ (D E' own).1 β') ∧ ChGood (D E own).2 (D E' own).2 ∧
      ChReg (D E own).2

def Good : (z : Zone) → Term z → Prop
  | .forest, l => ∀ E E', EnvOK E E' → ∀ own,
      (∀ v v' : O, v ≤ v' → ev1 (sem l E own) v ≤ ev1 (sem l E' own) v') ∧
        ∀ v : O, ev1 fnil v ≤ ev1 (sem l E own) v
  | .body, b => ∀ E E', EnvOK E E' → ∀ own, ∀ s : O,
      LeH s 2 (sem b E own) (sem b E' own) ∧ HM s 2 (sem b E own) ∧ Infl s 1 (sem b E own)
  | .roots, t => PairGood (fun E own => sem t E own)
  | .kids, t => PairGood (fun E own => sem t E own)
  | .items, t => PairGood (fun E own => sem t E own)

/-! ### Basic objects -/

theorem fnil_mono {v v' : O} (h : v ≤ v') : ev1 fnil v ≤ ev1 fnil v' :=
  add_le_add h (opow_le_opow_right omega0_pos h)

theorem le_fnil (v : O) : v ≤ ev1 fnil v := le_self_add

/-- A forest that is monotone and above the empty forest is hereditarily monotone and
inflationary at every threshold. -/
theorem forest_HMI {ψ : Fn O 1} (hm : ∀ v v' : O, v ≤ v' → ev1 ψ v ≤ ev1 ψ v')
    (hn : ∀ v : O, ev1 fnil v ≤ ev1 ψ v) (s : O) : HM s 1 ψ ∧ Infl s 0 ψ := by
  refine ⟨⟨fun x y _ _ hxy => hm x y hxy, fun x hx => ?_⟩, fun x _ => ?_⟩
  · exact le_trans (α := O) hx ((le_fnil x).trans (hn x))
  · exact (le_fnil x).trans (hn x)

theorem fnil_HMI (s : O) : HM s 1 fnil ∧ Infl s 0 fnil :=
  forest_HMI (fun _ _ h => fnil_mono h) (fun _ => le_rfl) s

theorem P_HMI (s : O) (e : ℕ) : HM s (e+2) (P ordBase e) ∧ Infl s (e+1) (P ordBase e) :=
  ⟨HM_P e, P_infl e⟩

theorem atom_good {s : O} {e : ℕ} {f f' : O → O} (hf : Monotone f) (hf' : Monotone f')
    (hff : ∀ β, f β ≤ f' β) {G G' : Fn O (e+1)} (hG : HM s (e+1) G) (hI : Infl s e G)
    (hG' : HM s (e+1) G') (hI' : Infl s e G') (h : LeH s (e+1) G G') :
    LeH s (e+1) (atom f e G) (atom f' e G') ∧ HM s (e+1) (atom f e G) ∧ Infl s e (atom f e G) :=
  ⟨LeH.trans (e+1) (nmr_le_count hG hI fun β _ => opow_le_opow_right omega0_pos (hff β))
      (nmr_le_fn hG hG' h _),
    atom_HM hG hI hf, atom_infl hG hI f⟩

/-! ### The list rows -/

/-- The common shape of `node` and `req` rows: `N e G x = Nk (e+1) (P e) (S e G) (Ni e G x)`. -/
theorem row_good {Nk Nk' Ni Ni' : (e : ℕ) → Fn O (e+2)}
    {S S' : (e : ℕ) → Fn O (e+1) → Fn O (e+1)}
    (hk : ChGood Nk Nk') (hkr : ChReg Nk) (hkr' : ChReg Nk')
    (hi : ChGood Ni Ni') (hir : ChReg Ni) (hir' : ChReg Ni')
    (hS : ∀ s e G, HM s (e+1) G → Infl s e G → HM s (e+1) (S e G) ∧ Infl s e (S e G))
    (hS' : ∀ s e G, HM s (e+1) G → Infl s e G → HM s (e+1) (S' e G) ∧ Infl s e (S' e G))
    (hSS : ∀ s e G G', HM s (e+1) G → Infl s e G → HM s (e+1) G' → Infl s e G' →
      LeH s (e+1) G G' → LeH s (e+1) (S e G) (S' e G')) :
    ChGood (fun e G x => Nk (e+1) (P ordBase e) (S e G) (Ni e G x))
        (fun e G x => Nk' (e+1) (P ordBase e) (S' e G) (Ni' e G x)) ∧
      ChReg (fun e G x => Nk (e+1) (P ordBase e) (S e G) (Ni e G x)) := by
  refine ⟨fun s e G G' hG hI hG' hI' h x hx => ?_, fun s e G hG hI => ?_⟩
  · obtain ⟨hP, hPI⟩ := P_HMI s e
    obtain ⟨hSG, hSI⟩ := hS s e G hG hI
    obtain ⟨hSG', hSI'⟩ := hS' s e G' hG' hI'
    obtain ⟨hK, _⟩ := hkr s (e+1) _ hP hPI
    obtain ⟨hK', _⟩ := hkr' s (e+1) _ hP hPI
    obtain ⟨hNi, _⟩ := hir s e G hG hI
    have y := hNi.2 x hx
    -- environment
    have s1 := hk s (e+1) _ _ hP hPI hP hPI (LeH.refl (e+2) _) (S e G) hSG (Ni e G x) y
    -- step map
    have s2 := hK'.1 (S e G) (S' e G') hSG hSG' (hSS s e G G' hG hI hG' hI' h) (Ni e G x) y
    -- start
    have hy' : HM s e (Ni' e G' x) := ((hir' s e G' hG' hI').1).2 x hx
    have s3 := (hK'.2 _ hSG').1 _ _ y hy' (hi s e G G' hG hI hG' hI' h x hx)
    exact LeH.trans e s1 (LeH.trans e s2 s3)
  · obtain ⟨hP, hPI⟩ := P_HMI s e
    obtain ⟨hSG, hSI⟩ := hS s e G hG hI
    obtain ⟨hK, hKI⟩ := hkr s (e+1) _ hP hPI
    obtain ⟨hNi, hNiI⟩ := hir s e G hG hI
    have hKS := hK.2 _ hSG
    refine ⟨⟨fun x y hx hy hxy => hKS.1 _ _ (hNi.2 x hx) (hNi.2 y hy) (hNi.1 x y hx hy hxy),
      fun x hx => hKS.2 _ (hNi.2 x hx)⟩, fun x hx => ?_⟩
    exact LeH.trans e (hNiI x hx)
      (LeH.trans e (hSI _ (hNi.2 x hx)) (hKI _ hSG _ (hNi.2 x hx)))


theorem EnvOK.freeze {E E' : Env} (h : EnvOK E E') {β β' : O} (hb : β ≤ β') :
    EnvOK (freeze E β) (freeze E' β') where
  len := by simp [h.len]
  le c x := by rw [frm_freeze, frm_freeze]; exact (h.mono c hb).trans (h.le c β')
  mono c := by rw [frm_freeze]; exact fun _ _ _ => le_rfl
  mono' c := by rw [frm_freeze]; exact fun _ _ _ => le_rfl

/-- One application step of the relation. -/
theorem LeH_app {s : O} {d : ℕ} {f f' : Fn O (d+1)} {x x' : Fn O d} (hff : LeH s (d+1) f f')
    (hf' : HM s (d+1) f') (hx : HM s d x) (hx' : HM s d x') (hxx : LeH s d x x') :
    LeH s d (f x) (f' x') :=
  LeH.trans d (hff x hx) (hf'.1 x x' hx hx' hxx)

theorem HM_id {s : O} {d : ℕ} : HM s (d+1) (fun x : Fn O d => x) :=
  ⟨fun _ _ _ _ h => h, fun _ hx => hx⟩

/-- The relation at a threshold, for forests, from the forest clauses. -/
theorem forest_rel {ψ ψ' : Fn O 1} (h : ∀ v v' : O, v ≤ v' → ev1 ψ v ≤ ev1 ψ' v') (s : O) :
    LeH s 1 ψ ψ' := fun v _ => h v v le_rfl

/-- Forest rows `node`/`req`: `v ↦ Nk 2 (P 1) A ψ v`. -/
theorem forest_row {Nk Nk' : (e : ℕ) → Fn O (e+2)} {A A' : Fn O 2} {ψ ψ' : Fn O 1}
    (hkG : ChGood Nk Nk') (hkR : ChReg Nk) (hkR' : ChReg Nk')
    (hA : ∀ v, HM v 2 A ∧ Infl v 1 A) (hA' : ∀ v, HM v 2 A') (hAA : ∀ v, LeH v 2 A A')
    (hψ : ∀ v v' : O, v ≤ v' → ev1 ψ v ≤ ev1 ψ' v')
    (hψm : ∀ v v' : O, v ≤ v' → ev1 ψ v ≤ ev1 ψ v') (hψn : ∀ v, ev1 fnil v ≤ ev1 ψ v)
    (hψm' : ∀ v v' : O, v ≤ v' → ev1 ψ' v ≤ ev1 ψ' v') (hψn' : ∀ v, ev1 fnil v ≤ ev1 ψ' v) :
    (∀ v v' : O, v ≤ v' → ev1 (fun w => Nk 2 (P ordBase 1) A ψ w) v ≤
        ev1 (fun w => Nk' 2 (P ordBase 1) A' ψ' w) v') ∧
      ∀ v, ev1 fnil v ≤ ev1 (fun w => Nk 2 (P ordBase 1) A ψ w) v := by
  refine ⟨fun v v' hv => ?_, fun v => ?_⟩
  · obtain ⟨hP1, hP1I⟩ := P_HMI v 1
    obtain ⟨hK', -⟩ := hkR' v 2 _ hP1 hP1I
    have st0 : LeH v 2 (Nk 2 (P ordBase 1) A) (Nk' 2 (P ordBase 1) A') :=
      LeH_app (hkG v 2 _ _ hP1 hP1I hP1 hP1I (LeH.refl 3 _)) hK' (hA v).1 (hA' v) (hAA v)
    have hK'A := hK'.2 _ (hA' v)
    have st1 := LeH_app st0 hK'A (forest_HMI hψm hψn v).1 (forest_HMI hψm' hψn' v).1
      (forest_rel hψ v)
    exact LeH_app st1 (hK'A.2 _ (forest_HMI hψm' hψn' v).1) (le_refl v) hv hv
  · obtain ⟨hP1, hP1I⟩ := P_HMI v 1
    obtain ⟨-, hKI⟩ := hkR v 2 _ hP1 hP1I
    have hl := (forest_HMI hψm hψn v).1
    exact (hψn v).trans (LeH.trans 0 ((hA v).2 _ hl v (le_refl v))
      (hKI _ (hA v).1 _ hl v (le_refl v)))

/-- Body rows `node`/`req`/`copy`: `Nk 3 (P 2) A B`. -/
theorem body_row {Nk Nk' : (e : ℕ) → Fn O (e+2)} {A A' : Fn O 3} {B B' : Fn O 2}
    (hkG : ChGood Nk Nk') (hkR : ChReg Nk) (hkR' : ChReg Nk')
    (hA : ∀ s, HM s 3 A ∧ Infl s 2 A) (hA' : ∀ s, HM s 3 A') (hAA : ∀ s, LeH s 3 A A')
    (hB : ∀ s, LeH s 2 B B' ∧ HM s 2 B ∧ Infl s 1 B) (hB' : ∀ s, HM s 2 B') (s : O) :
    LeH s 2 (Nk 3 (P ordBase 2) A B) (Nk' 3 (P ordBase 2) A' B') ∧
      HM s 2 (Nk 3 (P ordBase 2) A B) ∧ Infl s 1 (Nk 3 (P ordBase 2) A B) := by
  obtain ⟨hP2, hP2I⟩ := P_HMI s 2
  obtain ⟨hK, hKI⟩ := hkR s 3 _ hP2 hP2I
  obtain ⟨hK', -⟩ := hkR' s 3 _ hP2 hP2I
  have st0 : LeH s 3 (Nk 3 (P ordBase 2) A) (Nk' 3 (P ordBase 2) A') :=
    LeH_app (hkG s 3 _ _ hP2 hP2I hP2 hP2I (LeH.refl 4 _)) hK' (hA s).1 (hA' s) (hAA s)
  refine ⟨LeH_app st0 (hK'.2 _ (hA' s)) (hB s).2.1 (hB' s) (hB s).1,
    (hK.2 _ (hA s).1).2 _ (hB s).2.1, fun F hF => ?_⟩
  exact LeH.trans 1 ((hB s).2.2 F hF) (LeH.trans 1 ((hA s).2 _ (hB s).2.1 F hF)
    (hKI _ (hA s).1 _ (hB s).2.1 F hF))

theorem list_node {Di Dk : Env → Form → (O → O) × ((e : ℕ) → Fn O (e+2))}
    (hi : PairGood Di) (hk : PairGood Dk) :
    PairGood (fun E own => (fun β => (Di E own).1 β + ω^((Dk E none).1 β),
      fun e G x => (Dk E none).2 (e+1) (P ordBase e) G ((Di E own).2 e G x))) := by
  intro E E' h own
  obtain ⟨hi1, hiG, hiR⟩ := hi E E' h own
  obtain ⟨-, -, hiR'⟩ := hi E' E' h.right own
  obtain ⟨hk1, hkG, hkR⟩ := hk E E' h none
  obtain ⟨-, -, hkR'⟩ := hk E' E' h.right none
  refine ⟨fun β β' hb => add_le_add (hi1 β β' hb) (opow_le_opow_right omega0_pos (hk1 β β' hb)), ?_⟩
  exact row_good (S := fun _ G => G) (S' := fun _ G => G) hkG hkR hkR' hiG hiR hiR'
    (fun _ _ _ hG hI => ⟨hG, hI⟩) (fun _ _ _ hG hI => ⟨hG, hI⟩) (fun _ _ _ _ _ _ _ _ h => h)

theorem list_req {Di Dk : Env → Form → (O → O) × ((e : ℕ) → Fn O (e+2))} (c : ℕ)
    (hi : PairGood Di) (hk : PairGood Dk) :
    PairGood (fun E own => (fun β => (Di E own).1 β + ω^(frm E c β + (Dk E (some c)).1 β),
      fun e G x => (Dk E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G)
        ((Di E own).2 e G x))) := by
  intro E E' h own
  obtain ⟨hi1, hiG, hiR⟩ := hi E E' h own
  obtain ⟨-, -, hiR'⟩ := hi E' E' h.right own
  obtain ⟨hk1, hkG, hkR⟩ := hk E E' h (some c)
  obtain ⟨-, -, hkR'⟩ := hk E' E' h.right (some c)
  refine ⟨fun β β' hb => add_le_add (hi1 β β' hb) (opow_le_opow_right omega0_pos
    (add_le_add ((h.mono c hb).trans (h.le c β')) (hk1 β β' hb))), ?_⟩
  exact row_good (S := fun e G => atom (frm E c) e G) (S' := fun e G => atom (frm E' c) e G)
    hkG hkR hkR' hiG hiR hiR'
    (fun _ _ _ hG hI => ⟨atom_HM hG hI (h.mono c), atom_infl hG hI _⟩)
    (fun _ _ _ hG hI => ⟨atom_HM hG hI (h.mono' c), atom_infl hG hI _⟩)
    (fun _ _ _ _ hG hI hG' hI' hGG =>
      (atom_good (h.mono c) (h.mono' c) (h.le c) hG hI hG' hI' hGG).1)

/-- Bottom-reading numerals with a count monotone in the environment and the bottom. -/
theorem list_nmr {cnt : Env → Form → O → O}
    (hc : ∀ E E', EnvOK E E' → ∀ own β β', β ≤ β' → cnt E own β ≤ cnt E' own β') :
    PairGood (fun E own => (cnt E own, fun e G x => nmr (cnt E own) e G x)) := by
  intro E E' h own
  refine ⟨hc E E' h own, fun s e G G' hG hI hG' _ hGG => ?_, fun s e G hG hI =>
    ⟨nmr_HM hG hI fun _ _ hb => hc E E h.left own _ _ hb, nmr_infl hG hI _⟩⟩
  exact LeH.trans (e+1) (nmr_le_count hG hI fun β _ => hc E E' h own β β le_rfl)
    (nmr_le_fn hG hG' hGG _)

theorem kf_good {f f' : O → O} (hf : Monotone f) (hf' : Monotone f') (hff : ∀ β, f β ≤ f' β) :
    (∀ v v' : O, v ≤ v' →
      ev1 (fun w => atom f 3 (P ordBase 2) (atom f 2 (P ordBase 1)) (atom f 1 (P ordBase 0)) fnil w) v ≤
      ev1 (fun w => atom f' 3 (P ordBase 2) (atom f' 2 (P ordBase 1)) (atom f' 1 (P ordBase 0)) fnil w)
        v') ∧
    ∀ v : O, ev1 fnil v ≤
      ev1 (fun w => atom f 3 (P ordBase 2) (atom f 2 (P ordBase 1)) (atom f 1 (P ordBase 0)) fnil w) v := by
  refine ⟨fun v v' hv => ?_, fun v => ?_⟩
  · obtain ⟨h3, hA3, -⟩ := atom_good hf hf' hff (P_HMI v 2).1 (P_HMI v 2).2 (P_HMI v 2).1
      (P_HMI v 2).2 (LeH.refl 4 _)
    obtain ⟨h2, hA2, -⟩ := atom_good hf hf' hff (P_HMI v 1).1 (P_HMI v 1).2 (P_HMI v 1).1
      (P_HMI v 1).2 (LeH.refl 3 _)
    obtain ⟨h1, hA1, -⟩ := atom_good hf hf' hff (P_HMI v 0).1 (P_HMI v 0).2 (P_HMI v 0).1
      (P_HMI v 0).2 (LeH.refl 2 _)
    have hA3' := atom_HM (s := v) (P_HMI v 2).1 (P_HMI v 2).2 hf'
    have hA2' := atom_HM (s := v) (P_HMI v 1).1 (P_HMI v 1).2 hf'
    have hA1' := atom_HM (s := v) (P_HMI v 0).1 (P_HMI v 0).2 hf'
    have hn := (fnil_HMI v).1
    have st3 := LeH_app h3 hA3' hA2 hA2' h2
    have H3 := hA3'.2 _ hA2'
    have st2 := LeH_app st3 H3 hA1 hA1' h1
    have H2 := H3.2 _ hA1'
    have st1 := LeH_app st2 H2 hn hn (LeH.refl 1 _)
    exact LeH_app st1 (H2.2 _ hn) (le_refl v) hv hv
  · obtain ⟨-, hA3, hI3⟩ := atom_good hf hf (fun _ => le_rfl) (P_HMI v 2).1 (P_HMI v 2).2
      (P_HMI v 2).1 (P_HMI v 2).2 (LeH.refl 4 _)
    obtain ⟨-, hA2, hI2⟩ := atom_good hf hf (fun _ => le_rfl) (P_HMI v 1).1 (P_HMI v 1).2
      (P_HMI v 1).1 (P_HMI v 1).2 (LeH.refl 3 _)
    obtain ⟨-, hA1, hI1⟩ := atom_good hf hf (fun _ => le_rfl) (P_HMI v 0).1 (P_HMI v 0).2
      (P_HMI v 0).1 (P_HMI v 0).2 (LeH.refl 2 _)
    have hn := (fnil_HMI v).1
    exact LeH.trans 0 (hI1 _ hn v (le_refl v)) (LeH.trans 0 (hI2 _ hA1 _ hn v (le_refl v))
      (hI3 _ hA2 _ hA1 _ hn v (le_refl v)))

/-- The forest of `om`'s move result, read through a Church numeral at level 4. -/
theorem om_deep {N N' : (e : ℕ) → Fn O (e+2)} (hNG : ChGood N N') (hNR' : ChReg N')
    {A A' : Fn O 4} (hA : ∀ v, HM v 4 A) (hA' : ∀ v, HM v 4 A') (hAA : ∀ v, LeH v 4 A A')
    {v v' : O} (hv : v ≤ v') :
    ev1 (N 4 (P ordBase 3) A (atom id 2 (P ordBase 1)) (atom id 1 (P ordBase 0)) fnil) v ≤
      ev1 (N' 4 (P ordBase 3) A' (atom id 2 (P ordBase 1)) (atom id 1 (P ordBase 0)) fnil) v' := by
  obtain ⟨hP3, hP3I⟩ := P_HMI v 3
  obtain ⟨hK', -⟩ := hNR' v 4 _ hP3 hP3I
  have hcs := atom_HM (s := v) (P_HMI v 1).1 (P_HMI v 1).2 (f := id) (fun _ _ h => h)
  have hbn := atom_HM (s := v) (P_HMI v 0).1 (P_HMI v 0).2 (f := id) (fun _ _ h => h)
  have hn := (fnil_HMI v).1
  have st4 := LeH_app (hNG v 4 _ _ hP3 hP3I hP3 hP3I (LeH.refl 5 _)) hK' (hA v) (hA' v) (hAA v)
  have H4 := hK'.2 _ (hA' v)
  have st3 := LeH_app st4 H4 hcs hcs (LeH.refl 3 _)
  have H3 := H4.2 _ hcs
  have st2 := LeH_app st3 H3 hbn hbn (LeH.refl 2 _)
  have H2 := H3.2 _ hbn
  have st1 := LeH_app st2 H2 hn hn (LeH.refl 1 _)
  exact LeH_app st1 (H2.2 _ hn) (le_refl v) hv hv

/-- **The fundamental lemma.** -/
theorem good : ∀ {z : Zone} (t : Term z), Good z t := by
  intro z t
  induction t with
  | @nil z =>
    cases z with
    | forest => intro E E' _ _; exact ⟨fun _ _ h => fnil_mono h, fun _ => le_rfl⟩
    | body =>
      intro E E' h _ s
      obtain ⟨hl, hm, hm'⟩ := h.lastF
      obtain ⟨hP, hPI⟩ := P_HMI s 0
      exact atom_good hm hm' hl hP hPI hP hPI (LeH.refl 2 _)
    | roots | kids | items =>
      intro E E' _ _
      exact ⟨fun _ _ _ => le_rfl, fun s e _ _ _ _ _ _ _ => LeH.refl (e+1) _,
        fun s e _ _ _ => ⟨HM_id, fun _ _ => LeH.refl e _⟩⟩
  | @node z i k ihi ihk =>
    cases z with
    | forest =>
      intro E E' h own
      obtain ⟨hi1, -⟩ := ihi E E' h own
      obtain ⟨-, hkG, hkR⟩ := ihk E E' h none
      obtain ⟨-, -, hkR'⟩ := ihk E' E' h.right none
      obtain ⟨hii1, hii2⟩ := ihi E E h.left own
      obtain ⟨hi'1, hi'2⟩ := ihi E' E' h.right own
      exact forest_row hkG hkR hkR' (fun v => P_HMI v 0) (fun v => (P_HMI v 0).1)
        (fun _ => LeH.refl 2 _) hi1 hii1 hii2 hi'1 hi'2
    | body =>
      intro E E' h own s
      obtain ⟨-, hkG, hkR⟩ := ihk E E' h none
      obtain ⟨-, -, hkR'⟩ := ihk E' E' h.right none
      exact body_row hkG hkR hkR' (fun s => P_HMI s 1) (fun s => (P_HMI s 1).1)
        (fun _ => LeH.refl 3 _) (ihi E E' h own) (fun s => (ihi E' E' h.right own s).2.1) s
    | roots => exact list_node ihi ihk
    | kids => exact list_node ihi ihk
    | items => exact list_node ihi ihk
  | @req z c i k ihi ihk =>
    cases z with
    | forest =>
      intro E E' h own
      obtain ⟨hi1, -⟩ := ihi E E' h own
      obtain ⟨-, hkG, hkR⟩ := ihk E E' h (some c)
      obtain ⟨-, -, hkR'⟩ := ihk E' E' h.right (some c)
      obtain ⟨hii1, hii2⟩ := ihi E E h.left own
      obtain ⟨hi'1, hi'2⟩ := ihi E' E' h.right own
      exact forest_row hkG hkR hkR'
        (fun v => ⟨atom_HM (P_HMI v 0).1 (P_HMI v 0).2 (h.mono c),
          atom_infl (P_HMI v 0).1 (P_HMI v 0).2 _⟩)
        (fun v => atom_HM (P_HMI v 0).1 (P_HMI v 0).2 (h.mono' c))
        (fun v => (atom_good (h.mono c) (h.mono' c) (h.le c) (P_HMI v 0).1 (P_HMI v 0).2
          (P_HMI v 0).1 (P_HMI v 0).2 (LeH.refl 2 _)).1) hi1 hii1 hii2 hi'1 hi'2
    | body =>
      intro E E' h own s
      obtain ⟨-, hkG, hkR⟩ := ihk E E' h (some c)
      obtain ⟨-, -, hkR'⟩ := ihk E' E' h.right (some c)
      exact body_row hkG hkR hkR'
        (fun s => ⟨atom_HM (P_HMI s 1).1 (P_HMI s 1).2 (h.mono c),
          atom_infl (P_HMI s 1).1 (P_HMI s 1).2 _⟩)
        (fun s => atom_HM (P_HMI s 1).1 (P_HMI s 1).2 (h.mono' c))
        (fun s => (atom_good (h.mono c) (h.mono' c) (h.le c) (P_HMI s 1).1 (P_HMI s 1).2
          (P_HMI s 1).1 (P_HMI s 1).2 (LeH.refl 3 _)).1)
        (ihi E E' h own) (fun s => (ihi E' E' h.right own s).2.1) s
    | roots => exact list_req c ihi ihk
    | kids => exact list_req c ihi ihk
    | items => exact list_req c ihi ihk
  | unit i l ihi ihl =>
    refine list_nmr (cnt := fun E own β =>
      ev1 (sem l (freeze E β ++ [id]) own) (fb E own β + (sem i E own).1 β)) ?_
    intro E E' h own β β' hb
    exact ((ihl _ _ (h.push hb) own).1 _ _
      (add_le_add (((h.fb own).2.1 hb).trans ((h.fb own).1 β')) ((ihi E E' h own).1 β β' hb)))
  | mark l b ihl ihb =>
    intro E E' h own
    obtain ⟨hl1, -⟩ := ihl E E' h own
    obtain ⟨hll1, hll2⟩ := ihl E E h.left own
    obtain ⟨hl'1, hl'2⟩ := ihl E' E' h.right own
    refine ⟨fun v v' hv => ?_, fun v => ?_⟩
    · obtain ⟨hbb, -, -⟩ := ihb E E' h own v
      obtain ⟨-, hB', -⟩ := ihb E' E' h.right own v
      have hl := (forest_HMI hll1 hll2 v).1
      have hl' := (forest_HMI hl'1 hl'2 v).1
      exact LeH_app (LeH_app hbb hB' hl hl' (forest_rel hl1 v)) (hB'.2 _ hl') (le_refl v) hv hv
    · obtain ⟨-, -, hBI⟩ := ihb E E h.left own v
      exact (hll2 v).trans (hBI _ (forest_HMI hll1 hll2 v).1 v (le_refl v))
  | copy b k ihb ihk =>
    intro E E' h own s
    have hl := h.len
    obtain ⟨hl1, hm, hm'⟩ := h.lastF
    obtain ⟨-, hkG, hkR⟩ := ihk E E' h (some (E.length - 1))
    obtain ⟨-, -, hkR'⟩ := ihk E' E' h.right (some (E.length - 1))
    have := body_row (A := atom (lastF E) 2 (P ordBase 1)) (A' := atom (lastF E') 2 (P ordBase 1))
      hkG hkR hkR'
      (fun s => ⟨atom_HM (P_HMI s 1).1 (P_HMI s 1).2 hm, atom_infl (P_HMI s 1).1 (P_HMI s 1).2 _⟩)
      (fun s => atom_HM (P_HMI s 1).1 (P_HMI s 1).2 hm')
      (fun s => (atom_good hm hm' hl1 (P_HMI s 1).1 (P_HMI s 1).2
          (P_HMI s 1).1 (P_HMI s 1).2 (LeH.refl 3 _)).1)
      (ihb E E' h own) (fun s => (ihb E' E' h.right own s).2.1) s
    change LeH s 2 ((sem k E (some (E.length - 1))).2 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1))
        (sem b E own)) ((sem k E' (some (E'.length - 1))).2 3 (P ordBase 2)
        (atom (lastF E') 2 (P ordBase 1)) (sem b E' own)) ∧
      HM s 2 ((sem k E (some (E.length - 1))).2 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1))
        (sem b E own)) ∧
      Infl s 1 ((sem k E (some (E.length - 1))).2 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1))
        (sem b E own))
    rw [← hl]
    exact this
  | om i ihi =>
    refine list_nmr (cnt := fun E own β =>
      ev1 (omK own (freeze E β) (sem i (freeze E β) none).2 (sem i (freeze E β) own).2
          3 (P ordBase 2) (atom id 2 (P ordBase 1)) (atom id 1 (P ordBase 0)) fnil)
        (fb E own β + (sem i E own).1 β)) ?_
    intro E E' h own β β' hb
    have h0 := h.freeze hb
    have hv : fb E own β + (sem i E own).1 β ≤ fb E' own β' + (sem i E' own).1 β' :=
      add_le_add (((h.fb own).2.1 hb).trans ((h.fb own).1 β')) ((ihi E E' h own).1 β β' hb)
    cases own with
    | none =>
      exact om_deep (ihi _ _ h0 none).2.1 (ihi _ _ h0.right none).2.2
        (fun v => (P_HMI v 2).1) (fun v => (P_HMI v 2).1) (fun _ => LeH.refl 4 _) hv
    | some c =>
      exact om_deep (ihi _ _ h0 (some c)).2.1 (ihi _ _ h0.right (some c)).2.2
        (fun v => atom_HM (P_HMI v 2).1 (P_HMI v 2).2 (h0.mono c))
        (fun v => atom_HM (P_HMI v 2).1 (P_HMI v 2).2 (h0.mono' c))
        (fun v => (atom_good (h0.mono c) (h0.mono' c) (h0.le c) (P_HMI v 2).1 (P_HMI v 2).2
          (P_HMI v 2).1 (P_HMI v 2).2 (LeH.refl 4 _)).1) hv
  | kf =>
    intro E E' h _
    obtain ⟨hl1, hm, hm'⟩ := h.lastF
    exact kf_good hm hm' hl1

end LogicUnity.CrossRepo.Gain2Natural

#print axioms LogicUnity.CrossRepo.Gain2Natural.good
