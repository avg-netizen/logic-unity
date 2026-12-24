import LogicUnity.CrossRepo.RoadMixedRecogTape

/-!
# Recognized Mixed tapes, part 9: the forest F* read from the rows of a tape

Everything here is read from the entries of the rows. Shapes, names (`nam`), kid rows (`isKid`) and labels (`lab`) are those of `RoadMixedRowsDef`.
* `runS`: goes through the tape with a stack of open sections (`Ent`: place, depth, state). States: 0 plain, 1 a kid row before the copies nc, nb, 4 after them, 3 after its source row, 2 a copied section, which is left out.
  The *events* of a piece (kid rows, and rows n that name an event) are written with the same depth, one below that of the piece, with their place, and links also with the place that they name.
* `RF`, `toR`: these rows as a forest. `fin`: in each piece the events are put together by the term `tm` of the word that their names give; `asm` does this for one piece.
* **`readS U`**: the rows of F*, with depth, label and mark.
Stage two is proved here: **`asm_eq`**: from the events of a legal word one gets the items `it` of the piece.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.MixedRows (Lab Shp Ent shp fe nam look lab isKid)
open FF

/-! ### Stage one -/

/-- A row that is read: depth, label, place (0 if it is no event), the place that a link names (0 for other rows). -/
abbrev Rs := List (ℕ × Lab × ℕ × ℕ)
/-- One row at the place a with the label l, which names x; the stack is already cut to the places ≤ x. -/
def stp (a : ℕ) (l : Lab) (x : ℕ) : List Ent → Rs × List Ent
  | [] => ([(0, l, 0, 0)], [⟨a, 0, 0⟩])
  | p :: Q =>
    if p.st = 2 then ([], ⟨a, 0, 2⟩ :: p :: Q)
    else if p.st = 1 ∧ l = .nc then ([], ⟨a, 0, 2⟩ :: p :: Q)
    else if p.st = 1 ∧ l = .nb then ([], ⟨a, 0, 2⟩ :: ⟨p.pl, p.dep, 4⟩ :: Q)
    else if p.st = 4 then ([(p.dep+1, l, 0, 0)], ⟨a, p.dep+1, 0⟩ :: ⟨p.pl, p.dep, 3⟩ :: Q)
    else if p.st = 3 then ([(p.dep, l, a, x)], p :: Q)
    else if l = .n ∧ x ≠ p.pl then ([(p.dep+2, l, a, x)], p :: Q)
    else if l = .k then ([(p.dep+2, l, a, 0)], ⟨a, p.dep+2, 1⟩ :: p :: Q)
    else ([(p.dep+1, l, 0, 0)], ⟨a, p.dep+1, 0⟩ :: p :: Q)
def runS : List Shp → List Ent → Pat → Rs
  | _, _, [] => []
  | H, st, r :: Z =>
    let a := H.length + 4
    let x := nam a r
    let t := look H x
    let s := stp a (lab (shp r) t (isKid a r t Z)) x (st.dropWhile fun e => x < e.pl)
    s.1 ++ runS (H ++ [shp r]) s.2 Z

/-! ### Stage two -/

inductive RF | nil | cons (l : Lab) (a x : ℕ) (k r : RF) deriving DecidableEq, Repr
def toR : ℕ → ℕ → Rs → RF
  | n+1, d, (_, l, a, x) :: Z => .cons l a x (toR n (d+1) (Z.takeWhile fun r => d < r.1)) (toR n d (Z.dropWhile fun r => d < r.1))
  | _, _, _ => .nil
/-- An event: its place, the place that it names (0 for a kid), its tree. -/
abbrev Evt := ℕ × ℕ × FF
/-- The forest of a term, where the event k has the tree N k. -/
def fe' (N : ℕ → FF) : Tm → FF
  | .nil => .nil
  | .ev k _ => N k
  | .sq s t => fe' N s ++ fe' N t
  | .ex s a => put (fe' N s) (fe' N a)
  | .dr s _ => fe' N s
/-- The letters of the events: 0 for a kid, 1 + i for a link to the event i. -/
def lts (E : List Evt) : List ℕ := E.map fun e => if e.2.1 = 0 then 0 else 1 + (E.map (·.1)).idxOf e.2.1
/-- **The items of a piece from its events.** -/
def asm (E : List Evt) : FF := fe' (fun k => (E.getD k (0, 0, .nil)).2.2) (.tm 1 0 (lts E))
/-- The rows that are no events, and the events. -/
def fin : RF → FF × List Evt
  | .nil => (.nil, [])
  | .cons l a x k r =>
    let K := (fin k).1 ++ asm (fin k).2
    if a = 0 then (.cons l false K (fin r).1, (fin r).2) else ((fin r).1, (a, x, .cons l false K .nil) :: (fin r).2)
/-- **The rows of F\*, read from the tape.** -/
def readS (U : Pat) : Ms :=
  let X := runS [] [] (U.drop 3)
  fs 0 (fin (toR X.length 0 X)).1

/-! ### The items of a piece -/

/-- All events of a term. -/
def Al (Q : ℕ → ℕ → Prop) : Tm → Prop | .nil => True | .ev k p => Q k p | .sq s t => Al Q s ∧ Al Q t | .ex s a => Al Q s ∧ Al Q a | .dr s a => Al Q s ∧ Al Q a
section
variable {Q : ℕ → ℕ → Prop} {i : ℕ}
theorem al_sel : ∀ {t : Tm}, Al Q t → Al Q (t.sel i)
  | .nil, h => h
  | .ev _ _, h => by rw [Tm.sel]; split_ifs; exacts [h, trivial]
  | .sq _ _, h => ⟨al_sel h.1, al_sel h.2⟩
  | .ex _ _, h => ⟨al_sel h.1, h.2⟩
  | .dr _ _, h => ⟨al_sel h.1, h.2⟩
theorem al_rst : ∀ {t : Tm}, Al Q t → Al Q (t.rst i)
  | .nil, h => h
  | .ev _ _, h => by rw [Tm.rst]; split_ifs; exacts [trivial, h]
  | .sq _ _, h => ⟨al_rst h.1, al_rst h.2⟩
  | .ex _ _, h => by rw [Tm.rst]; split_ifs; exacts [⟨al_rst h.1, h.2⟩, h]
  | .dr _ _, h => ⟨al_rst h.1, h.2⟩
theorem al_jn : ∀ {t x : Tm}, Al Q t → Al Q x → Al Q (.jn i x t)
  | .nil, _, _, h => h
  | .ev _ _, _, a, h => by rw [Tm.jn]; split_ifs; exacts [⟨h, a⟩, ⟨h, a⟩]
  | .sq s t, x, a, h => show Al Q (.jn i (.jn i x s) t) from al_jn a.2 (al_jn a.1 h)
  | .ex _ _, _, a, h => by rw [Tm.jn]; split_ifs; exacts [⟨⟨h, al_rst a.1⟩, al_sel a.1, a.2⟩, ⟨h, a⟩]
  | .dr _ _, _, a, h => by rw [Tm.jn]; split_ifs; exacts [⟨⟨h, al_rst a.1⟩, al_sel a.1, a.2⟩, ⟨h, a⟩]
theorem al_tm (d : ℕ) : ∀ (w : List ℕ) (k : ℕ), (∀ t (h : t < w.length), Q (k+t) w[t]) → Al Q (.tm d k w)
  | [], _, _ => trivial
  | p :: w, k, h => al_jn (al_tm d w (k+1) fun t l => by have := h (t+1) (by simpa using l); rwa [show k + (t+1) = k + 1 + t by omega] at this) (h 0 (by simp))
end
/-- Other letters. -/
def ren' (g : ℕ → ℕ) : Tm → Tm | .nil => .nil | .ev k p => .ev k (g p) | .sq s t => .sq (ren' g s) (ren' g t) | .ex s a => .ex (ren' g s) (ren' g a) | .dr s a => .dr (ren' g s) (ren' g a)
section
variable {g : ℕ → ℕ} {i i' : ℕ} (hg : ∀ p, g p = i' ↔ p = i)
theorem lv_ren : ∀ t : Tm, (ren' g t).lv = t.lv | .nil | .ev _ _ => rfl | .sq s t => by rw [ren', Tm.lv, Tm.lv, lv_ren s, lv_ren t] | .ex s _ => lv_ren s | .dr s _ => lv_ren s
include hg
theorem sel_ren : ∀ t : Tm, (ren' g t).sel i' = ren' g (t.sel i)
  | .nil => rfl
  | .ev k p => by simp only [ren', Tm.sel, hg]; split_ifs <;> rfl
  | .sq s t => by rw [ren', Tm.sel, Tm.sel, sel_ren s, sel_ren t]; rfl
  | .ex s _ => by rw [ren', Tm.sel, Tm.sel, sel_ren s]; rfl
  | .dr s _ => by rw [ren', Tm.sel, Tm.sel, sel_ren s]; rfl
theorem rst_ren : ∀ t : Tm, (ren' g t).rst i' = ren' g (t.rst i)
  | .nil => rfl
  | .ev k p => by simp only [ren', Tm.rst, hg]; split_ifs <;> rfl
  | .sq s t => by rw [ren', Tm.rst, Tm.rst, rst_ren s, rst_ren t]; rfl
  | .ex s _ => by rw [ren', Tm.rst, Tm.rst, sel_ren hg s, lv_ren, rst_ren s]; split_ifs <;> rfl
  | .dr s _ => by rw [ren', Tm.rst, Tm.rst, rst_ren s]; rfl
theorem jn_ren : ∀ t x : Tm, (.jn i' (ren' g x) (ren' g t) : Tm) = ren' g (.jn i x t)
  | .nil, _ => rfl
  | .ev k p, _ => by simp only [ren', Tm.jn, hg]; split_ifs <;> rfl
  | .sq s t, x => show Tm.jn i' (.jn i' (ren' g x) (ren' g s)) (ren' g t) = ren' g (.jn i (.jn i x s) t) by rw [jn_ren s, jn_ren t]
  | .ex s _, _ => by rw [ren', Tm.jn, Tm.jn, sel_ren hg s, lv_ren, rst_ren hg s]; split_ifs <;> rfl
  | .dr s _, _ => by rw [ren', Tm.jn, Tm.jn, sel_ren hg s, lv_ren, rst_ren hg s]; split_ifs <;> rfl
end
/-- Kids become the letter 0. -/
def lt1 (d p : ℕ) : ℕ := if p < d then 0 else 1 + (p - d)
theorem tm_ren (d : ℕ) : ∀ (w : List ℕ) (k : ℕ), Tm.tm 1 k (w.map (lt1 d)) = ren' (lt1 d) (.tm d k w)
  | [], _ => rfl
  | p :: w, k => by
    rw [List.map_cons, Tm.tm, Tm.tm, tm_ren d w (k+1), ← jn_ren (i := d+k)]
    · rfl
    · intro q; unfold lt1; split_ifs <;> omega
theorem fe_ren' (N : ℕ → FF) (g : ℕ → ℕ) : ∀ t : Tm, fe' N (ren' g t) = fe' N t
  | .nil | .ev _ _ => rfl
  | .sq s t => by rw [ren', fe', fe', fe_ren' N g s, fe_ren' N g t]
  | .ex s a => by rw [ren', fe', fe', fe_ren' N g s, fe_ren' N g a]
  | .dr s _ => by rw [ren', fe', fe', fe_ren' N g s]
theorem fe_fo {j d : ℕ} {C : Fin d → FF} {N : ℕ → FF} : ∀ {t : Tm}, Al (fun k p => N k = fo j d C (.ev k p)) t → fe' N t = fo j d C t
  | .nil, _ => rfl
  | .ev _ _, h => h
  | .sq s t, h => by rw [fe', fo, fe_fo h.1, fe_fo h.2]
  | .ex s a, h => by rw [fe', fo, fe_fo h.1, fe_fo h.2]
  | .dr s _, h => by rw [fe', fo, fe_fo (t := s) h.1]
/-- **Stage two for one piece**: E has the events of the word w, at the places P, with the right names and trees. -/
theorem asm_eq {j d : ℕ} {K : Fin d → Mixed} {w : List ℕ} {E : List Evt}
    (tree : ∀ k (h : k < w.length), (E.getD k (0, 0, .nil)).2.2 = fo j d (fun i => ct (K i) j) (.ev k w[k])) (let' : lts E = w.map (lt1 d)) : asm E = it j d K w := by
  rw [asm, let', tm_ren, fe_ren', it]
  exact fe_fo (al_tm d w 0 fun t h => by rw [Nat.zero_add]; exact tree t h)
#print axioms asm_eq

end LogicUnity.CrossRepo.MixedRecog
