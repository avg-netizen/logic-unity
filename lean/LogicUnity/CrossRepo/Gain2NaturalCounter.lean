import LogicUnity.CrossRepo.Gain2NaturalLim
import LogicUnity.CrossRepo.DeepRequestsRank

/-! The single-base natural semantics is not sup-lawful: an explicit `unit0` move raises
the root value (draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NATURAL-draft.md`).

The scoped root term `t = node nil (node nil (unit nil (mark nil (node nil K))))` with
`K = unit j nil`, `j = req 0 nil nil` (a request of frame 0, legal in the marker body),
moves by `unit0` (`K ⟶ node j j`) to `u`. Then `V t < V u` (`unit0_raises`).

Mechanism. The unit `K` reads the bottom once and evaluates its frame list `j` there
(frame value `ω^β`). The material `node j j` is a Church numeral whose two atoms read the
bottom of *their own* applications; the outer one iterates bodies (type 2), so the inner
copies run at ever larger points. Reading frames per application is what makes the leaf
limit laws hold by definition (`Gain2NaturalLim`), but a unit that freezes its frame
list cannot then dominate its own `unit0` material. -/
namespace LogicUnity.CrossRepo.Gain2Natural
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

namespace Counter

def j : Items := .req 0 .nil .nil
def K : Items := .unit j .nil
def K' : Items := .node j j
def b : Body := .node .nil K
def b' : Body := .node .nil K'
def T : Items := .unit .nil (.mark .nil b)
def T' : Items := .unit .nil (.mark .nil b')
def t : Roots := .node .nil (.node .nil T)
def u : Roots := .node .nil (.node .nil T')

theorem t_ok : t.Ok DeepRequests.Top 0 := by
  simp [t, T, b, K, j, Term.Ok, DeepRequests.Top]

theorem move : Term.Move [] none t u :=
  .node (.node (.unit (.mark (.node (Term.Move.unit0 (fs := [⟨none, .nil⟩]) (own := none) (i := j))))))

/-! ### Basic facts at threshold 0 -/

theorem hm0 (x : O) : HM 0 0 x := zero_le

/-- `P d G x` dominates every finite iterate. -/
theorem iter_le_P {d : ℕ} (G : Fn O (d+1)) (x : Fn O d) (n : ℕ) :
    LeH 0 d (G^[n] x) (P ordBase d G x) := le_sup' d (fun m => G^[m] x) n

abbrev E1 : Env := freeze [] 0 ++ [id]

noncomputable abbrev bn : Fn O 2 := atom (lastF E1) 1 (P ordBase 0)
noncomputable abbrev Y : Fn O 3 := atom (lastF E1) 3 (P ordBase 2) (P ordBase 1)

theorem lastF_E1 : lastF E1 = id := rfl

theorem bn_HM : HM 0 2 bn ∧ Infl 0 1 bn :=
  ⟨atom_HM (P_HMI 0 0).1 (P_HMI 0 0).2 (fun _ _ h => h), atom_infl (P_HMI 0 0).1 (P_HMI 0 0).2 _⟩

theorem Y_HM : HM 0 3 Y ∧ Infl 0 2 Y := by
  have h4 := atom_HM (s := (0 : O)) (e := 3) (P_HMI 0 2).1 (P_HMI 0 2).2 (f := lastF E1) (fun _ _ h => h)
  have i4 := atom_infl (s := (0 : O)) (e := 3) (P_HMI 0 2).1 (P_HMI 0 2).2 (lastF E1)
  exact ⟨h4.2 _ (P_HMI 0 1).1, fun x hx => LeH.trans 2 ((P_HMI 0 1).2 x hx)
    (i4 _ (P_HMI 0 1).1 x hx)⟩

/-- `bn G w ≥ G^[n] w`. -/
theorem bn_ge {G : Fn O 1} (hG : HM 0 1 G) (n : ℕ) (w : O) :
    LeH 0 0 (G^[n] w) (bn G w) := by
  have hP := P_HMI (0 : O) 0
  have c := itT_count_mono hP.1 hP.2 hG (Order.one_le_iff_pos.2 (opow_pos (w : O) omega0_pos))
  rw [itT_one] at c
  exact LeH.trans 0 (iter_le_P G w n) (c w (hm0 w))

/-- `Y H G w ≥ H G w` and `Y H G w ≥ H (H G) w`. -/
theorem Y_ge {H : Fn O 2} (hH : HM 0 2 H) {G : Fn O 1} (hG : HM 0 1 G) (w : O) :
    LeH 0 0 (H (H G) w) (Y H G w) := by
  have hP := P_HMI (0 : O) 2
  have c := itT_count_mono hP.1 hP.2 (P_HMI 0 1).1 (Order.one_le_iff_pos.2 (opow_pos (w : O) omega0_pos))
  rw [itT_one] at c
  have m := iter_le_P (d := 2) (P ordBase 1) H 1 G hG w (hm0 w)
  exact LeH.trans 0 (iter_le_P (d := 1) H G 2 w (hm0 w)) (LeH.trans 0 m (c H hH G hG w (hm0 w)))


noncomputable abbrev psi : Fn O 1 := sem (Term.mark .nil b) E1 none
noncomputable abbrev psi' : Fn O 1 := sem (Term.mark .nil b') E1 none
noncomputable abbrev g : Fn O 1 := Y bn fnil

theorem g_HM : HM 0 1 g := (Y_HM.1.2 _ bn_HM.1).2 _ (fnil_HMI 0).1
theorem Ybn_HM : HM 0 2 (Y bn) := Y_HM.1.2 _ bn_HM.1

/-- The root value as a function of the top unit's count. -/
noncomputable def rootv (c : O) : O := itT 2 (P ordBase 1) c (P ordBase 0) succF zeroF

theorem V_t : V t = rootv (ev1 psi (0 + 0)) := rfl
theorem V_u : V u = rootv (ev1 psi' (0 + 0)) := rfl

theorem psi_eq (v : O) : ev1 psi v =
    itT 3 (P ordBase 2) (ev1 fnil (0 + ((0 : O) + ω^(v + 0)))) (P ordBase 1) bn fnil v := rfl

theorem g_eq (v : O) : ev1 g v = itT 3 (P ordBase 2) (ω^v) (P ordBase 1) bn fnil v := rfl

theorem psi'_eq : ev1 psi' 0 = itT 4 (P ordBase 3) (ω^(0 : O)) (P ordBase 2) Y bn fnil zeroF := rfl

theorem fnil_lt (z : O) : z < ev1 fnil z :=
  lt_add_of_pos_right z (opow_pos z omega0_pos)

theorem g_ge_fnil (z : O) : ev1 fnil z ≤ ev1 g z := by
  have h1 := Y_ge bn_HM.1 (fnil_HMI 0).1 z
  have h2 := bn_ge ((bn_HM.1).2 _ (fnil_HMI 0).1) 1 z
  have h3 := bn_ge (fnil_HMI 0).1 1 z
  exact LeH.trans 0 h3 (LeH.trans 0 h2 h1)

theorem g_lt (z : O) : z < ev1 g z := (fnil_lt z).trans_le (g_ge_fnil z)

/-- The unit's count is below `g` at every point `≥ 1`. -/
theorem psi_le_g {y : O} (hy : 0 < y) : ev1 psi 0 ≤ ev1 g y := by
  have hc : ev1 fnil (0 + ((0 : O) + ω^((0 : O) + 0))) = ω := by
    simp [ev1, fnil]
  rw [psi_eq, hc, g_eq]
  have hW := (((HM_itT_fn (s := (0 : O)) (P_HMI 0 2).1 ω).2 _ (P_HMI 0 1).1).2 _ bn_HM.1).2 _
    (fnil_HMI 0).1
  have m1 := hW.1 zeroF y (hm0 0) (hm0 y) (zero_le (a := y))
  have c := itT_count_mono (P_HMI (0 : O) 2).1 (P_HMI 0 2).2 (P_HMI 0 1).1
    (Ordinal.left_le_opow ω hy)
  exact LeH.trans 0 m1 (c bn bn_HM.1 fnil (fnil_HMI 0).1 y (hm0 y))

/-- The material dominates three steps of `g`. -/
theorem g3_le_psi' : ev1 g (ev1 g (ev1 g 0)) ≤ ev1 psi' 0 := by
  rw [psi'_eq, opow_zero, itT_one]
  have hP3 := iter_le_P (d := 3) (P ordBase 2) Y 1 bn bn_HM.1 fnil (fnil_HMI 0).1 zeroF (hm0 0)
  have hP2 := iter_le_P (d := 2) Y bn 2 fnil (fnil_HMI 0).1 zeroF (hm0 0)
  have s1 := Y_ge Ybn_HM (fnil_HMI 0).1 0
  have s2 := Y_ge bn_HM.1 g_HM 0
  have hbg := (bn_HM.1).2 _ g_HM
  have s3 := bn_ge hbg 1 0
  have s4 := bn_ge g_HM 3 0
  refine LeH.trans 0 s4 (LeH.trans 0 s3 (LeH.trans 0 s2 (LeH.trans 0 s1 (LeH.trans 0 hP2 ?_))))
  exact hP3

theorem psi_lt_psi' : ev1 psi 0 < ev1 psi' 0 := by
  have h0 : 0 < ev1 g 0 := g_lt 0
  have h1 : (0 : O) < ev1 g (ev1 g 0) := h0.trans (g_lt _)
  exact ((psi_le_g h0).trans_lt (g_lt _)).trans_le g3_le_psi'

/-- The root value is strictly monotone in the count of the top unit. -/
theorem root_strict {c c' : O} (h : c < c') : rootv c < rootv c' := by
  have hP1 := P_HMI (0 : O) 1
  set H := itT 2 (P ordBase 1) c (P ordBase 0)
  have hH : HM 0 2 H := HM_itT hP1.1 c (P_HMI 0 0).1
  have hHG : ∀ G : Fn O 1, HM 0 1 G → ∀ w : O, (show O from G^[2] w) ≤ ev1 (H G) w := by
    intro G hG w
    have c0 := itT_count_mono hP1.1 hP1.2 (P_HMI 0 0).1 (zero_le (a := c))
    rw [itT_zero] at c0
    exact LeH.trans 0 (iter_le_P G w 2) (c0 G hG w (hm0 w))
  have hHs := hH.2 _ HM_succF
  have hlt : ev1 (H succF) 0 < ev1 (H succF) (ev1 (H succF) 0) := by
    have := hHG succF HM_succF (ev1 (H succF) 0)
    exact (Order.lt_succ _).trans_le ((Order.le_succ _).trans this)
  have hstep : ev1 (H succF) (ev1 (H succF) 0) ≤ rootv (c+1) := by
    have e1 : rootv (c+1) = P ordBase 1 H succF zeroF := by
      unfold rootv; rw [itT_succ]
    rw [e1]
    have a1 := hHG (H succF) hHs 0
    have a2 := iter_le_P (d := 1) H succF 2 zeroF (hm0 0)
    exact a1.trans a2
  have cm := itT_count_mono hP1.1 hP1.2 (P_HMI 0 0).1 (Order.add_one_le_of_lt h)
  exact hlt.trans_le (hstep.trans (cm succF HM_succF zeroF (hm0 0)))

/-- **The `unit0` move raises the root value**: the single-base natural semantics is not
sup-lawful, already on scoped root terms. -/
theorem unit0_raises : t.Ok DeepRequests.Top 0 ∧ Term.Move [] none t u ∧ V t < V u := by
  refine ⟨t_ok, move, ?_⟩
  rw [V_t, V_u, add_zero]
  exact root_strict psi_lt_psi'

end Counter
end LogicUnity.CrossRepo.Gain2Natural

#print axioms LogicUnity.CrossRepo.Gain2Natural.Counter.unit0_raises
