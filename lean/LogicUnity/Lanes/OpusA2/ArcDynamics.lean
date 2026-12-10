import LogicUnity.TrackA.BridgeGadget

/-!
# LogicUnity.Lanes.OpusA2.ArcDynamics

The dynamics of the translation `Φ` of single-arc patterns of resemblance (notes A-R36),
on Qi's literal rows.

* `arc_E` — `E(m)` of the rows of the markers `es ++ [e+1]` are the rows of
  `es ++ [e]^(2^m)`.
* `arcSucc_E` — `E(m)` of the rows with a closing limit row are `2^m` copies of the unit.
* `arc_M` — `M` of the rows of `es ++ [0]` without limit row are the rows of `es` with it.
* gadget versions: `gadget_E`, `gadgetSucc_E`, `gadget_M`, `gadget_pending_M`.
-/

namespace LogicUnity.Lanes.OpusA2

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

/-! ### Lists of markers -/

theorem markersOf_append : ∀ (es fs : List ℕ) (l : U4),
    markersOf (es ++ fs) l = markersOf fs (markersOf es l)
  | [], _, _ => rfl
  | e :: es, fs, l => markersOf_append es fs (.tr l (leavesK e))

theorem markersOf_snoc (es : List ℕ) (e : ℕ) (l : U4) :
    markersOf (es ++ [e]) l = .tr (markersOf es l) (leavesK e) := by
  rw [markersOf_append]; rfl

theorem emb_leavesK : ∀ n : ℕ, emb (leavesK n) = leavesK5 n
  | 0 => rfl
  | n + 1 => by
    show U5.child (emb (leavesK n)) .nil = _
    rw [emb_leavesK n]; rfl

theorem emb_markersOf_replicate (e : ℕ) (l : U4) : ∀ n : ℕ,
    emb (markersOf (List.replicate n e) l) = U5.repTr5 n (emb l) (leavesK5 e)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', markersOf_snoc]
    show U5.tr (emb (markersOf (List.replicate n e) l)) (emb (leavesK e)) = _
    rw [emb_markersOf_replicate e l n, emb_leavesK]; rfl

theorem top_arc (es : List ℕ) : Top5 (emb (place4 (arcTerm es))) :=
  emb_top (top_place4 (.unit .nil (wfF_markersOf es .nil)))

theorem top_arcSucc (es : List ℕ) : Top5 (emb (place4 (arcTermSucc es))) :=
  emb_top (top_place4 (.unit .nil (.root (wfF_markersOf es .nil) .nil)))

/-! ### Single arc -/

/-- **The limit rule on the translation.**  Qi's `E(m)` sends the literal rows of the
markers `es ++ [e+1]` to the literal rows of the markers `es ++ [e, …, e]` (`2^m` copies). -/
theorem arc_E (es : List ℕ) (e m : ℕ) :
    E (pat4 (place4 (arcTerm (es ++ [e + 1])))) m
      = some (pat4 (place4 (arcTerm (es ++ List.replicate (2 ^ m) e)))) := by
  have h1 : emb (place4 (arcTerm (es ++ [e + 1])))
      = .child .nil (.child .nil (.unit .nil
          (.tr (emb (markersOf es .nil)) (.child (leavesK5 e) .nil)))) := by
    rw [place4, arcTerm, markersOf_snoc]
    show U5.child .nil (.child .nil (.unit .nil
      (.tr (emb (markersOf es .nil)) (.child (emb (leavesK e)) .nil)))) = _
    rw [emb_leavesK]
  have h2 : emb (place4 (arcTerm (es ++ List.replicate (2 ^ m) e)))
      = .child .nil (.child .nil (.unit .nil
          (U5.repTr5 (2 ^ m) (emb (markersOf es .nil)) (leavesK5 e)))) := by
    rw [place4, arcTerm, markersOf_append]
    show U5.child .nil (.child .nil (.unit .nil
      (emb (markersOf (List.replicate (2 ^ m) e) (markersOf es .nil))))) = _
    rw [emb_markersOf_replicate]
  have hok := (top_arc (es ++ [e + 1])).ok
  have hl : U5.Lim5 (emb (place4 (arcTerm (es ++ [e + 1])))) := by
    rw [h1]; exact ⟨fun h => U5.noConfusion h, rfl⟩
  unfold pat4
  rw [E_pat5 m hok hl, h2, h1]
  rfl


/-- `k` copies of the unit whose limit forest is the markers of `es` (`arcUnits 1 = arcTerm`). -/
def arcUnits : ℕ → List ℕ → U4
  | 0, _ => .nil
  | k + 1, es => .unit (arcUnits k es) (markersOf es .nil)

theorem arcUnits_one (es : List ℕ) : arcUnits 1 es = arcTerm es := rfl

theorem emb_arcUnits (es : List ℕ) : ∀ k : ℕ,
    emb (arcUnits k es) = U5.repUnit5 k .nil (emb (markersOf es .nil))
  | 0 => rfl
  | k + 1 => by
    show U5.unit (emb (arcUnits k es)) (emb (markersOf es .nil)) = _
    rw [emb_arcUnits es k]; rfl

theorem wf_arcUnits (es : List ℕ) : ∀ k : ℕ, Wf (arcUnits k es)
  | 0 => .nil
  | k + 1 => .unit (wf_arcUnits es k) (wfF_markersOf es .nil)

/-- **The limit rule on the closing limit row.**  Qi's `E(m)` sends the rows of the
markers `es` with the leaf limit row to `2^m` consecutive copies of the unit with the
markers `es`. -/
theorem arcSucc_E (es : List ℕ) (m : ℕ) :
    E (pat4 (place4 (arcTermSucc es))) m = some (pat4 (place4 (arcUnits (2 ^ m) es))) := by
  have h1 : emb (place4 (arcTermSucc es))
      = .child .nil (.child .nil (.unit .nil (.child (emb (markersOf es .nil)) .nil))) := rfl
  have h2 : emb (place4 (arcUnits (2 ^ m) es))
      = .child .nil (.child .nil (U5.repUnit5 (2 ^ m) .nil (emb (markersOf es .nil)))) := by
    show U5.child .nil (.child .nil (emb (arcUnits (2 ^ m) es))) = _
    rw [emb_arcUnits]
  have hok := (top_arcSucc es).ok
  have hl : U5.Lim5 (emb (place4 (arcTermSucc es))) := by
    rw [h1]; exact ⟨fun h => U5.noConfusion h, rfl⟩
  unfold pat4
  rw [E_pat5 m hok hl, h2, h1]
  rfl

theorem t4_arcUnits (es : List ℕ) : ∀ k : ℕ,
    U4.t4 (arcUnits k es) = (DD (shapeOrd es))^[k] 0
  | 0 => rfl
  | k + 1 => by
    show U4.op4 (markersOf es .nil) (U4.t4 (arcUnits k es)) = _
    rw [op_markersOf, t4_arcUnits es k, Function.iterate_succ_apply']
    show MH (fun t : Ordinal.{0} => t + ω ^ t) (shapeOrd es) _ = _
    rw [MH_start]

/-- The ranks along that sequence: `ω^ω^(D^k 0)`, `D = DD (shapeOrd es)` the operator of
the markers. -/
theorem rank_arcUnits (es : List ℕ) (k : ℕ) :
    HasRankRaw (pat4 (place4 (arcUnits k es))) (ω ^ ω ^ ((DD (shapeOrd es))^[k] 0)) := by
  rw [raw_rank4 (top_place4 (wf_arcUnits es k)), t4_place4, t4_arcUnits]

/-- **The transient rule on the translation.**  Qi's `M` sends the rows of the markers
`es ++ [0]` (no limit row) to the rows of the markers `es` with the leaf limit row: a bare
transfer row at the end becomes the closing limit row. -/
theorem arc_M (es : List ℕ) :
    M (pat4 (place4 (arcTerm (es ++ [0])))) = some (pat4 (place4 (arcTermSucc es))) := by
  have h1 : emb (place4 (arcTerm (es ++ [0])))
      = .child .nil (.child .nil (.unit .nil (.tr (emb (markersOf es .nil)) .nil))) := by
    rw [place4, arcTerm, markersOf_snoc]; rfl
  have hs : U5.steps5 (emb (place4 (arcTerm (es ++ [0])))) ≠ 0 := by
    rw [h1]; exact Nat.one_ne_zero
  unfold pat4
  rw [M_pat5 (top_arc _) hs, h1]
  rfl

theorem case_arc_zero (es : List ℕ) : case (pat4 (place4 (arcTerm (es ++ [0])))) = .M := by
  have h1 : emb (place4 (arcTerm (es ++ [0])))
      = .child .nil (.child .nil (.unit .nil (.tr (emb (markersOf es .nil)) .nil))) := by
    rw [place4, arcTerm, markersOf_snoc]; rfl
  have hs : U5.steps5 (emb (place4 (arcTerm (es ++ [0])))) ≠ 0 := by
    rw [h1]; exact Nat.one_ne_zero
  exact case_pat5_trans (top_arc _) hs

/-! ### The gadget family -/

theorem markersOf5_append : ∀ (es fs : List ℕ) (l : U5),
    markersOf5 (es ++ fs) l = markersOf5 fs (markersOf5 es l)
  | [], _, _ => rfl
  | e :: es, fs, l => markersOf5_append es fs (.tr l (leavesK5 e))

theorem markersOf5_snoc (es : List ℕ) (e : ℕ) (l : U5) :
    markersOf5 (es ++ [e]) l = .tr (markersOf5 es l) (leavesK5 e) := by
  rw [markersOf5_append]; rfl

theorem markersOf5_replicate (e : ℕ) (l : U5) : ∀ n : ℕ,
    markersOf5 (List.replicate n e) l = U5.repTr5 n l (leavesK5 e)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', markersOf5_snoc, markersOf5_replicate e l n]; rfl

theorem top_gadget (n : ℕ) (es : List ℕ) : Top5 (place5 (gadgetTerm n es)) :=
  top_place5 (.unit .nil (wfF5_markersOf5 es (LogicUnity.Lanes.AstraA.wf_markers n)))

theorem top_gadgetSucc (n : ℕ) (es : List ℕ) : Top5 (place5 (gadgetTermSucc n es)) :=
  top_place5 (.unit .nil (.root (wfF5_markersOf5 es (LogicUnity.Lanes.AstraA.wf_markers n)) .nil))

/-- **Gadget family, limit rule.**  With `n` pending markers in front, `E(m)` still
replaces the last marker with `e+1` leaf children by `2^m` markers with `e`. -/
theorem gadget_E (n : ℕ) (es : List ℕ) (e m : ℕ) :
    E (pat5 (place5 (gadgetTerm n (es ++ [e + 1])))) m
      = some (pat5 (place5 (gadgetTerm n (es ++ List.replicate (2 ^ m) e)))) := by
  have h1 : place5 (gadgetTerm n (es ++ [e + 1]))
      = .child .nil (.child .nil (.unit .nil
          (.tr (markersOf5 es (LogicUnity.Lanes.AstraA.markers n)) (.child (leavesK5 e) .nil)))) := by
    rw [place5, gadgetTerm, markersOf5_snoc]; rfl
  have h2 : place5 (gadgetTerm n (es ++ List.replicate (2 ^ m) e))
      = .child .nil (.child .nil (.unit .nil
          (U5.repTr5 (2 ^ m) (markersOf5 es (LogicUnity.Lanes.AstraA.markers n)) (leavesK5 e)))) := by
    rw [place5, gadgetTerm, markersOf5_append, markersOf5_replicate]
  have hl : U5.Lim5 (place5 (gadgetTerm n (es ++ [e + 1]))) := by
    rw [h1]; exact ⟨fun h => U5.noConfusion h, rfl⟩
  rw [E_pat5 m (top_gadget n _).ok hl, h2, h1]
  rfl

/-- **Gadget family, closing limit row.**  `E(m)` gives `2^m` copies of the unit. -/
theorem gadgetSucc_E (n : ℕ) (es : List ℕ) (m : ℕ) :
    E (pat5 (place5 (gadgetTermSucc n es))) m
      = some (pat5 (place5
          (U5.repUnit5 (2 ^ m) .nil (markersOf5 es (LogicUnity.Lanes.AstraA.markers n))))) := by
  have hl : U5.Lim5 (place5 (gadgetTermSucc n es)) := ⟨fun h => U5.noConfusion h, rfl⟩
  rw [E_pat5 m (top_gadgetSucc n es).ok hl]
  rfl

/-- **Gadget family, transient rule.**  A bare ordinary marker at the end becomes the
closing limit row. -/
theorem gadget_M (n : ℕ) (es : List ℕ) :
    M (pat5 (place5 (gadgetTerm n (es ++ [0])))) = some (pat5 (place5 (gadgetTermSucc n es))) := by
  have h1 : place5 (gadgetTerm n (es ++ [0]))
      = .child .nil (.child .nil (.unit .nil
          (.tr (markersOf5 es (LogicUnity.Lanes.AstraA.markers n)) .nil))) := by
    rw [place5, gadgetTerm, markersOf5_snoc]; rfl
  have hs : U5.steps5 (place5 (gadgetTerm n (es ++ [0]))) ≠ 0 := by
    rw [h1]; exact Nat.one_ne_zero
  rw [M_pat5 (top_gadget n _) hs, h1]
  rfl

/-- **Unfolding a pending marker.**  With no ordinary marker after it, the last pending
marker is the active row: `M` turns it into an ordinary marker with one leaf child. -/
theorem gadget_pending_M (n : ℕ) :
    M (pat5 (place5 (gadgetTerm (n + 1) []))) = some (pat5 (place5 (gadgetTerm n [1]))) := by
  have hs : U5.steps5 (place5 (gadgetTerm (n + 1) [])) ≠ 0 := Nat.one_ne_zero
  rw [M_pat5 (top_gadget (n + 1) []) hs]
  rfl

end LogicUnity.Lanes.OpusA2

#print axioms LogicUnity.Lanes.OpusA2.arc_E
#print axioms LogicUnity.Lanes.OpusA2.arcSucc_E
#print axioms LogicUnity.Lanes.OpusA2.rank_arcUnits
#print axioms LogicUnity.Lanes.OpusA2.arc_M
#print axioms LogicUnity.Lanes.OpusA2.case_arc_zero
#print axioms LogicUnity.Lanes.OpusA2.gadget_E
#print axioms LogicUnity.Lanes.OpusA2.gadgetSucc_E
#print axioms LogicUnity.Lanes.OpusA2.gadget_M
#print axioms LogicUnity.Lanes.OpusA2.gadget_pending_M
