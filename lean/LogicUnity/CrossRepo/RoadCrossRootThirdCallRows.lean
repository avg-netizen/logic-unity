import LogicUnity.CrossRepo.RoadCrossRootThirdCall
import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
/-!
# CROSS-ROOT: one call into the recursive class, flat or not

* **`class_rows`**: in every tape of the recursive class, at every rank, the rows have at most 6 entries, except for rows of 7 entries that stand after a row of 5
  and a row of 6. The leaves of the class are tapes in the cones of the chain roots, where this is read off the laws of rows (`TR.lawful`, from `FastCone`).
* **`class_call`**: `P` valid with `p` rows, one call with one result from a tape `Q` of the class: `Q` has at most `3p-7` rows. No condition on `Q`, on the rank, or on
  the stability of `P`.
* **`one_call`**: if `P` has rank `ε_f`, `f < ω^ω` or a limit, then `L+7 ≤ 3p`, where `L = 6 + wN eC f` is the least number of rows of the class at `ε_f`.
* `narrow_call`, `third_of_narrow`: at most `2p-3` rows if `Q` has no row of 7 entries, and then `L+16 ≤ 3p` for `L ≥ 22`, the bound of `ThirdOn`.

Not proved here: that tapes of the class have no row of 7 entries. **Proved later**, at every rank, by Gemini: `treeIn_le_six` in `GeminiCrossRootThirdCallSevenLean`. So the condition of `narrow_call` always holds
(`narrow_call_all` there), and one call gives `L+16 ≤ 3p` for every `L ≥ 22` (`third_one_call` there). Open: one call for `L` from 14 to 21, and two or more calls.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
open Trial
private abbrev O := Ordinal.{0}
variable {U V X : Pat} {T : ℕ → Pat} {n i j d : ℕ}

/-- The rows have at most 6 entries, except for rows of 7 entries after rows of 5 and 6. -/
def TR (U : Pat) : Prop := Tri 0 0 (lens U)

theorem TR.app (h : TR U) (k : TR V) : TR (U++V) := by unfold TR; rw [lens_append]; exact Tri.append k h
theorem TR.low (h : ∀ r ∈ U, r.1.length ≤ 6) : TR U := Tri.small fun z m => by
  obtain ⟨r,a,rfl⟩ := List.mem_map.mp m; exact h r a
theorem TR.nil : TR [] := trivial
theorem lens_map (f : ℕ → ℕ) (U : Pat) : lens (U.map (mapRow f)) = lens U := by simp [lens,mapRow]
theorem TR.map (h : TR U) (f : ℕ → ℕ) : TR (U.map (mapRow f)) := by unfold TR; rw [lens_map]; exact h
theorem node_len (p i : ℕ) : (nodeRow p i).1.length ≤ 6 := by unfold nodeRow; split <;> simp
theorem TR.node (p i : ℕ) : TR [nodeRow p i] := .low (by simpa using node_len p i)
theorem TR.eps (j : ℕ) : TR (epsStep j) := .low (by simp [epsStep,node_len,BOGainMultiplication.stub])
theorem TR.stub (j : ℕ) : TR [BOGainMultiplication.stub j] := .low (by simp [BOGainMultiplication.stub])
theorem TR.placed (h : ∀ j, TR (T j)) (k : TR V) (j : ℕ) : TR (Product.placed T V j) := (h j).app (k.map _)
theorem TR.copies (h : TR V) (a : ℕ) : ∀ n, TR (RawTransientClosure.copies a V n)
  | 0 => .nil
  | n+1 => (TR.copies h a n).app (h.map _)
theorem TR.sequence (h : TR U) (k : TR V) (n : ℕ) : TR (Product.sequence U V n) := h.app (k.copies _ _)
theorem TR.close (h : TR U) (k : TR V) : TR (closeAt U V) := (h.app k).app (.node _ _)
theorem TR.cap (h : ∀ j, TR (T j)) (j : ℕ) : TR (capStep T j) := (h j).app (.node _ _)
theorem TR.readAt (a b c : ℕ) : TR [readAt a b c] := .low (by simp [Product.readAt])
theorem TR.pairAt (j k : ℕ) : TR (pairAt j k) := .low (by simp [Product.pairAt,Product.back,node_len])
theorem TR.arityPair (j k a : ℕ) : TR (arityPair j k a) := .low (by simp [Product.arityPair,Product.readAt,node_len])
theorem TR.atBlock (h : TR V) (j k : ℕ) : TR (atBlock V j k) := (TR.pairAt j k).app (TR.placed (fun a => TR.arityPair j k a) h _)
theorem TR.attach {A : ℕ → ℕ → Pat} (a : ∀ j k, TR (A j k)) (h : ∀ j, TR (T j)) (j : ℕ) : TR (Product.attach A T j) := (h j).app (a _ _)
theorem TR.inscribe {A : ℕ → ℕ → Pat} (a : ∀ j k, TR (A j k)) (k : TR V) (h : ∀ j, TR (T j)) (j : ℕ) : TR (Product.inscribe A V T j) :=
  TR.attach (fun j i => TR.placed (a j) k i) h j
theorem TR.move (h : ∀ j, TR (T j)) (j : ℕ) : TR (movePosition T j) := (TR.attach (TR.atBlock .nil) h j).app (.readAt ..)
theorem TR.large (h : ∀ j, TR (T j)) (j : ℕ) : TR (largeRows T j) := TR.cap (TR.move h) j
theorem TR.lifted : ∀ (i : ℕ) {T : ℕ → Pat}, (∀ j, TR (T j)) → ∀ j, TR (PointerCover.Stack.lifted T i j)
  | 0,_,h,j => h j
  | i+1,_,h,j => by unfold PointerCover.Stack.lifted; rw [Function.iterate_succ_apply]; exact TR.lifted i (TR.large h) j
theorem TR.factor : TR factorRows := .low (by decide)

theorem TR.src : ∀ p : Src, TR (Src.im4 epsStep p)
  | .seed => .factor
  | .mv p q => by
    have hp := TR.src p
    rw [Src.im4]
    refine TR.app ?_ (TR.inscribe (TR.atBlock hp) (TR.src q) TR.eps _)
    unfold seqB pb Product.withReader
    exact (TR.factor.sequence (TR.move TR.eps _) _).sequence ((TR.attach (TR.atBlock hp) TR.eps _).app (.readAt ..)) _

theorem TR.body {D : ℕ → Pat} (h : ∀ p, TR (D p)) (o d : ℕ) : ∀ (w s : Word), TR (PointerCover.Stack.write o D d s w)
  | [],_ => .nil
  | p::w,s => by
    refine TR.app ?_ (TR.body h o d w _)
    unfold emit
    split
    · exact (h p).map _
    · exact .node _ _

theorem TR.mixed : ∀ (p : Mixed) {T : ℕ → Pat}, (∀ j, TR (T j)) → TR (p.rows T)
  | .seed,_,_ => .factor
  | .raise t,_,h => TR.mixed t (TR.large h)
  | .move p q d kids w,T,h => by
    have hb := TR.inscribe (TR.atBlock (TR.mixed p h)) (TR.mixed q h) h
    rw [Mixed.rows]
    refine TR.app ((TR.mixed p h).app (hb _)) (TR.body (fun k => TR.placed hb ?_ _) _ _ _ _)
    unfold Diagram.fill
    split
    · exact TR.mixed (kids _) h
    · exact .nil

/-! ## The leaves -/

theorem TR.pure (v : Valid (stem++U)) (p : RawNodeProjection.Pure (stem++U)) : TR U := .low fun r m => by
  have e : RawNodeProjection.skeletal r = r := by
    obtain ⟨i,hi,q⟩ := List.mem_iff_getElem.mp (show r ∈ stem++U by simp [m])
    have : ((stem++U).map RawNodeProjection.skeletal)[i]? = (stem++U)[i]? := congrArg (fun L : Pat => L[i]?) p
    rw [List.getElem?_map,List.getElem?_eq_getElem hi,q] at this
    exact Option.some.inj this
  unfold RawNodeProjection.skeletal at e
  dsimp only at e
  split at e
  next h =>
    rcases h with h|⟨_,h⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
      have w := v.rows (stem.length+i) (by simp; omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at w
      have := w.own
      have : 3 ≤ stem.length := by decide
      omega
    · rw [h]; exact node_len _ _
  next => rw [← e]; exact node_len _ _

theorem TR.lawful (h : Shape.Lawful (stem++U)) : TR U := by
  obtain ⟨g,n,e,G⟩ := h
  have len : n = 3+U.length := by have := congrArg List.length e; rw [Shape.tape_length,List.length_append] at this; exact this.symm
  have row : ∀ i, i < U.length → (lens U)[i]? = some (Shape.row g (i+4)).1.length := by
    intro i hi
    have a : (stem++U)[3+i]? = U[i]? := by rw [List.getElem?_append_right (show 3 ≤ 3+i by omega)]; exact congrArg (U[·]?) (Nat.add_sub_cancel_left 3 i)
    rw [lens,List.getElem?_map,← a,e,Shape.tape_get (by omega),show 3+i+1 = i+4 by omega]; rfl
  have k3 : ∀ m, 1 ≤ m → m < 4 → ∀ t, g m ≠ .F t := by
    intro m m1 l t q
    have := G m m1 (by omega)
    unfold Shape.Law at this
    rw [q] at this
    obtain ⟨a,b,⟨y,k,_⟩,_⟩ := this
    have := G t (by omega) (by omega)
    unfold Shape.Law at this
    rw [k] at this
    omega
  suffices ∀ (b : List ℕ) (i : ℕ), (lens U).drop i = b → Tri (if 2 ≤ i then (lens U).getD (i-2) 0 else 0) (if 1 ≤ i then (lens U).getD (i-1) 0 else 0) b from
    this _ 0 rfl
  intro b
  induction b with
  | nil => intro i _; trivial
  | cons z b ih =>
    intro i hb
    have hi : i < U.length := by
      by_contra q; rw [List.drop_eq_nil_of_le (by rw [lens_length]; omega)] at hb; cases hb
    have hz : (lens U)[i]? = some z := by rw [← List.head?_drop,hb]; rfl
    have hz' : z = (Shape.row g (i+4)).1.length := Option.some.inj (hz.symm.trans (row i hi))
    have t := ih (i+1) (by rw [← List.drop_drop,hb]; rfl)
    refine ⟨?_,?_⟩
    · rw [hz']
      by_cases V : g (i+4) = .V
      · right
        have L := G (i+4) (by omega) (by omega)
        unfold Shape.Law at L
        rw [V] at L
        obtain ⟨_,t,s,f⟩ := L
        have i2 : 2 ≤ i := by by_contra q; exact k3 (i+4-2) (by omega) (by omega) t f
        refine ⟨by unfold Shape.row; rw [V]; rfl,?_,?_⟩
        · rw [if_pos (by omega),List.getD_eq_getElem?_getD,row _ (by omega),show i-1+4 = i+4-1 by omega]
          unfold Shape.row; rw [s]; rfl
        · rw [if_pos i2,List.getD_eq_getElem?_getD,row _ (by omega),show i-2+4 = i+4-2 by omega]
          unfold Shape.row; rw [f]; rfl
      · left
        unfold Shape.row
        cases q : g (i+4) with
        | V => exact absurd q V
        | B => dsimp only; split <;> simp
        | _ => simp
    · convert t using 1
      · rw [show i+1-2 = i-1 by omega]; split <;> split <;> first | rfl | omega
      · rw [if_pos (by omega),Nat.add_sub_cancel,List.getD_eq_getElem?_getD,hz]; rfl

/-- Assembled blocks. -/
theorem TR.asm {x : O} (h : Assembled U x) : TR U := by
  obtain ⟨ij,b,_⟩ := h
  have : ∀ {l : Label}, blocks.Builds l → TR l.1 := by
    intro l b
    induction b with
    | @leaf i v p =>
      obtain ⟨U,j⟩ := v
      change Trial.Hits (blockStart i) (U,j) at p
      rw [blockStart] at p
      split at p
      · unfold pureBlock at p
        split at p
        next c =>
          obtain ⟨v,q⟩ := pureOK_iff.mp (Bool.and_eq_true_iff.mp c).2
          obtain ⟨rfl,_⟩ := Prod.mk.inj ((Trial.ret_hits _).unique p)
          exact .pure v q
        next => exact p.impossible.elim
      · unfold pathBlock at p
        obtain ⟨k,hp,ht⟩ := p.split
        split at ht
        next =>
          obtain ⟨rfl,_⟩ := Prod.mk.inj ((Trial.ret_hits _).unique ht)
          obtain ⟨n,q⟩ := (endpoint_iff epsilon_jump).mp ⟨k,hp⟩
          exact .lawful (Shape.cone_lawful q)
        next => exact ht.impossible.elim
    | @join i u v w hu hv p a b =>
      obtain ⟨U,ij⟩ := u
      obtain ⟨V,kl⟩ := v
      change Trial.Hits (joinBlocks i (U,ij) (V,kl)) w at p
      unfold joinBlocks at p
      have pow : ∀ {d : Bool} {X Y : Pat} {m k}, TR X → TR Y → Trial.Hits (emitPow d (X,m) (Y,k)) w → TR w.1 := by
        intro d X Y m k hX hY p
        unfold emitPow at p
        obtain ⟨_,_,p⟩ := p.split
        obtain ⟨_,_,p⟩ := p.split
        obtain ⟨_,_,p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        change TR (powerBody d X Y)
        unfold powerBody
        split
        · exact hX.app (.stub _)
        · exact hX.app (hY.map _)
      split at p
      · unfold emitMul at p
        obtain ⟨_,_,p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        exact a.app (b.map _)
      · split at p
        · exact pow a b p
        · exact p.impossible.elim
      · split at p
        · exact pow a a p
        · exact p.impossible.elim
      · split at p
        · unfold emitNext at p
          obtain ⟨_,_,p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.close (.stub _)
        · exact p.impossible.elim
      · unfold emitIndex at p
        split at p
        · obtain ⟨_,_,p⟩ := p.split
          obtain ⟨_,_,p⟩ := p.split
          obtain ⟨_,_,p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.app (TR.placed TR.eps b _)
        · exact p.impossible.elim
  exact this b

theorem TR.expo {k : ℕ} {A : Compose.Tm} (h : Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) k U = some A) : TR U := by
  obtain ⟨_,a⟩ := expo_assembled (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) (fun h => path_assembled h) k h
  exact .asm a

theorem TR.small {f : NONote} (h : smallG n U = some f) : TR U := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp h
  exact .expo h

theorem TR.leaf {D : Desc} (h : leafG n U = some D) : TR U := by
  unfold leafG at h
  rcases Compose.Tm.orElse_cases h with h|h
  · obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,h,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,e⟩ := Mixed.Parse.decoded (T:=epsStep) epsilon_jump.toSegment h
    rw [← List.append_cancel_left e]
    exact TR.mixed p TR.eps
  · obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp h
    exact .expo h

/-! ## All trees -/

theorem TR.op (o : Op) (h : TR U) (k : TR V) : TR (opRows o U V) := by
  cases o with
  | opn => exact h.app k
  | cls => exact h.close k
  | inn => exact (h.app k).close (.node _ _)

theorem TR.rowsTo (a : ℕ) : ∀ n p, TR (rowsTo a p n)
  | 0,_ => .nil
  | n+1,p => (TR.node a p).app (TR.rowsTo a n (p+1))

theorem TR.zr : ∀ (rs : List ℕ) (j : ℕ), TR (Gen.zr rs j)
  | [],_ => .nil
  | r::rs,j => (TR.node r j).app (TR.zr rs (j+1))

theorem TR.high {w : ℕ → ℕ → Pat} {b : ℕ → Pat} (h : ∀ i j, TR (w i j)) (k : ∀ j, TR (b j)) (N j : ℕ) : TR (highS w b N j) := by
  have dn : ∀ (n : ℕ) (A : Pc), (∀ rs i, TR (A rs i)) → ∀ rs i, TR (dnP w n A rs i) := by
    intro n
    induction n with
    | zero => exact fun _ a => a
    | succ n ih => exact fun A a => ih _ fun rs i => (h n _).app (a _ _)
  exact dn _ _ (fun rs i => ((h (N+1) i).app ((k _).app (.zr _ _))).app (.node _ _)) _ _

mutual
theorem TR.tree : ∀ (s : Tr) {D : Desc}, s.desc = some D → TR s.rows
  | .leaf U n, D, h => by rw [Tr.desc] at h; exact .leaf h
  | .src p, D, h => TR.src p
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ((TR.tree U hE).app (.stub _)).close (.node _ _)
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact .op o (TR.tree U hE) ((TR.word w hc).1 _)
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact .op o (TR.tree U hE) ((TR.word w hc).1 _)
theorem TR.stepS : ∀ (s : Sp) {k : SKey}, s.key = some k → ∀ j, TR (s.step j)
  | .eps, k, h => TR.eps
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact TR.inscribe (TR.atBlock (TR.tree p hp)) (TR.tree q hq) (TR.lifted i TR.eps)
theorem TR.word : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    (∀ j, TR (e.den j)) ∧ (∀ i j, TR (e.parts i j)) ∧ ∀ m j, TR (e.tl m j)
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.stepS s hk,fun _ _ => .nil,fun _ _ => .nil⟩
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    exact ⟨TR.placed (TR.stepS s hk) (TR.tree X hx),fun _ _ => .nil,fun _ _ => .nil⟩
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.placed (TR.stepS s hk) (.small hf),fun _ _ => .nil,fun _ _ => .nil⟩
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have p := TR.word a hx
    have q := TR.word b hy
    refine ⟨fun j => (p.1 j).app (q.1 _),?_,?_⟩
    · rintro (_|i) j
      · exact p.1 j
      · exact q.2.1 i j
    · rintro (_|i) j
      · exact q.1 j
      · exact q.2.2 i j
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.cap (TR.word a hx).1,fun _ _ => .nil,fun _ _ => .nil⟩
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => (TR.cap (TR.word a hx).1 j).app (.node _ _),fun _ _ => .nil,fun _ _ => .nil⟩
  | .ptr s a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => (TR.cap (fun j => ((TR.word a hx).1 j).app ((TR.word b hy).1 _)) j).app (.node _ _),fun _ _ => .nil,fun _ _ => .nil⟩
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.placed (TR.word a hx).1 (.small hf),fun _ _ => .nil,fun _ _ => .nil⟩
  | .nst s a b d, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => ((((TR.word a hx).1 _).app ((TR.word b hy).1 _)).app ((((TR.word d hz).1 _).app (.node _ _)).app (.node _ _))).app (.node _ _),
      fun _ _ => .nil,fun _ _ => .nil⟩
  | .hi s w N, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have p := TR.word w hx
    refine ⟨fun j => ?_,fun _ _ => .nil,fun _ _ => .nil⟩
    rw [Wd.den]
    split
    · exact TR.high p.2.1 (p.2.2 _) N j
    · exact p.1 j
  | .mk s w p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have q := TR.word w hx
    refine ⟨fun j => ?_,fun _ _ => .nil,fun _ _ => .nil⟩
    rw [Wd.den]
    split
    · exact (q.1 j).app (.rowsTo _ _ _)
    · exact q.1 j
end

/-- **The rows of the recursive class**, at every rank: at most 6 entries, except for rows of 7 entries that stand after rows of 5 and 6. -/
theorem class_rows {Q : Pat} (h : TreeIn Q) : Tri 0 0 (lens Q) := by
  obtain ⟨U,rfl,s,rfl,h⟩ := h
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  exact TR.app (U:=stem) (.low (by decide)) (.tree s h)

/-- **One call at most triples the number of rows**, if it ends in the recursive class; no condition on the end or on the rank. -/
theorem class_call {P Q : Pat} (t : TreeIn Q) (v : Valid P) (h : Calc.Unary P Q) : Q.length+7 ≤ 3*P.length := by
  have k := class_rows t
  have l6 : 6 ≤ Q.length := Count.tree_least t
  obtain ⟨U,rfl,s,rfl,g⟩ := t
  obtain ⟨D,g⟩ := Option.isSome_iff_exists.mp g
  exact call_tri k (s.reads g).block.linked l6 v h

/-- **The lower bound for one call into the class, flat or not.** -/
theorem one_call {f : NONote} (h : Att (.low f)) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) : 6+wN eC f.1+7 ≤ 3*P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := class_call t v u
  omega

/-- If the end has no row of more than 6 entries, nothing is completed on the way, and **one call at most doubles**. -/
theorem narrow_call {P Q : Pat} (t : TreeIn Q) (v : Valid P) (h : Calc.Unary P Q) (n : ∀ r ∈ Q, r.1.length ≤ 6) : Q.length+3 ≤ 2*P.length := by
  have l6 : 6 ≤ Q.length := Count.tree_least t
  obtain ⟨U,rfl,s,rfl,g⟩ := t
  obtain ⟨D,g⟩ := Option.isSome_iff_exists.mp g
  exact call_two (s.reads g).block.linked (by omega) v h n

/-- The exact bound of `ThirdOn` for one call, from `L = 22` on, under the hypothesis that `Q` has no row of 7 entries. -/
theorem third_of_narrow {f : NONote} (h : Att (.low f)) (big : 16 ≤ wN eC f.1) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) (n : ∀ r ∈ Q, r.1.length ≤ 6) : 6+wN eC f.1+16 ≤ 3*P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := narrow_call t v u n
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
