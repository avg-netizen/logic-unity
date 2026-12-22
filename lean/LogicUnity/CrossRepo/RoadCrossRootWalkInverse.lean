import LogicUnity.CrossRepo.RoadCrossRootWalkParseComplete

/-!
# CROSS-ROOT: the structural inverse of the image, and the clause with no scan over sources

* `isNode`, `kindsOf`, **`kinds_image`**: which rows of the image of a source are nodes (first
  entry 0) is a list of Booleans computed from the source alone, and it does not change under
  the relabelings.
* `unK`: the source is read back from the kinds of the rows — count the position copies, read
  the first factor, count the reader copies, read the second factor.
  **`unK_complete`**: on the kinds of an image, followed by anything that is not a position
  copy, it returns the source and the number of rows.
* `letterS`, `parseS`, `stepS`: the index letter, the word and the sources of the step are read
  from the rows; every result is checked by recomputing the rows.
  **`parseS_complete`**, **`stepS_complete`**.
* `allWS`, **`allWS_law : LimitLawOnC AllW allWS`**: the clause with no scan over sources and no
  bound is a law on the whole class `AllW`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc

/-- The row is a node: its first entry is 0. -/
def isNode (r : Row × ℕ) : Bool := r.1.head? == some 0

def hdK : List Bool := [true,false,false,false,true]
def mvK : List Bool := [false,true,false,true,false,true,false]
def blK : List Bool := [false,true,false,true,false,true]

/-- `n` copies. -/
def reps : ℕ → List Bool → List Bool
  | 0, _ => []
  | n+1, ks => reps n ks ++ ks

/-- The kinds of the rows of an image. -/
def kindsOf : Src → List Bool
  | .seed => hdK
  | .mv p q => hdK ++ reps ((Src.lv4 p).getD 0 + 1) mvK ++
      reps (Src.ht4 (.mv p q)) (blK ++ kindsOf p ++ [false]) ++ (blK ++ kindsOf p ++ kindsOf q)

def countMv : ℕ → List Bool → ℕ
  | 0, _ => 0
  | f+1, ks => if mvK <+: ks then countMv f (ks.drop 7) + 1 else 0

def countBl (lp : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | f+1, ks => if ks[6+lp]? = some false then countBl lp f (ks.drop (7+lp)) + 1 else 0

/-- **The structural inverse of the image**, on the kinds of the rows: the source and the
number of rows of its image. -/
def unK : ℕ → List Bool → Option (Src × ℕ)
  | 0, _ => none
  | f+1, ks =>
    if hdK <+: ks then
      if countMv ks.length (ks.drop 5) = 0 then some (.seed,5)
      else
        (unK f (ks.drop (5 + 7 * countMv ks.length (ks.drop 5) + 6))).bind fun r₁ =>
          (unK f (ks.drop (5 + 7 * countMv ks.length (ks.drop 5) +
            countBl r₁.2 ks.length (ks.drop (5 + 7 * countMv ks.length (ks.drop 5))) * (7 + r₁.2)
              + 6 + r₁.2))).bind fun r₂ =>
            some (.mv r₁.1 r₂.1,5 + 7 * countMv ks.length (ks.drop 5) +
              countBl r₁.2 ks.length (ks.drop (5 + 7 * countMv ks.length (ks.drop 5))) * (7 + r₁.2)
                + 6 + r₁.2 + r₂.2)
    else none

/-- The index letter after the step at slot `j`, read from the rows. -/
def letterS (j : ℕ) (L : ℕ → Pat) (rows : Pat) : Option Src :=
  (unK rows.length ((rows.drop (L j).length).map isNode)).bind fun r =>
    if r.1.lv4.isSome = true ∧ Product.placed L (LX r.1) j <+: rows then some r.1 else none

/-- The parser of the word with no scan over sources. -/
def parseS (L : ℕ → Pat) : ℕ → ℕ → Pat → List Item → Option (SegE (Option Src))
  | 0,_,_,_ => none
  | f+1,j,rows,stack =>
    match rows with
    | [] => finishItems stack
    | r::rest =>
      if L j <+: rows then
        match letterS j L rows with
        | some s => parseS L f (j + (Product.placed L (LX s) j).length)
            (rows.drop (Product.placed L (LX s) j).length) ((j,.atom (some s))::stack)
        | none => parseS L f (j + (L j).length) (rows.drop (L j).length) ((j,.atom none)::stack)
      else
        match capRow r j with
        | some j₀ =>
          match closeItems j₀ stack with
          | some (w,st) => parseS L f (j+1) rest ((j₀,.cap w)::st)
          | none => none
        | none => none

/-- The sources of the step, read from the first step of the segment. -/
def stepS (seg : Pat) : Option (Src × Src) :=
  (unK seg.length ((seg.drop 6).map isNode)).bind fun r₁ =>
    (unK seg.length ((seg.drop (6 + r₁.2)).map isNode)).map fun r₂ => (r₁.1,r₂.1)


/-! ## The kinds of the rows of an image -/

theorem isNode_node (p j : ℕ) : isNode (nodeRow p j) = true := by
  unfold nodeRow
  split_ifs <;> rfl

theorem isNode_stub (j : ℕ) : isNode (stub j) = false := rfl
theorem isNode_back (j k : ℕ) : isNode (back j k) = false := rfl
theorem isNode_readAt (j p k : ℕ) : isNode (readAt j p k) = false := rfl

theorem isNode_map {f : ℕ → ℕ} (h : ∀ x, f x = 0 ↔ x = 0) (r : Row × ℕ) :
    isNode (mapRow f r) = isNode r := by
  obtain ⟨l,st⟩ := r
  cases l with
  | nil => rfl
  | cons y ys =>
    simp only [isNode,mapRow,List.map_cons,List.head?_cons]
    by_cases hy : y = 0
    · subst hy
      rw [(h 0).mpr rfl]
    · have : f y ≠ 0 := fun e => hy ((h y).mp e)
      simp [hy,this]

theorem jump_zero {pivot d x : ℕ} : jump pivot d x = 0 ↔ x = 0 := by
  unfold jump sh
  split_ifs <;> omega

theorem sh_zero {a d x : ℕ} (ha : 0 < a) : sh a d x = 0 ↔ x = 0 := by
  unfold sh
  split_ifs <;> omega

theorem kinds_relabel (pivot d : ℕ) (V : Pat) : (relabel pivot d V).map isNode = V.map isNode := by
  unfold relabel
  rw [List.map_map]
  exact List.map_congr_left fun r _ => isNode_map (fun _ => jump_zero) r

theorem kinds_copies (U B : Pat) : ∀ n,
    (RawTransientClosure.copies (slot U) B n).map isNode = reps n (B.map isNode)
  | 0 => rfl
  | n+1 => by
    rw [RawTransientClosure.copies,List.map_append,kinds_copies U B n,List.map_map,reps]
    congr 1
    exact List.map_congr_left fun r _ =>
      isNode_map (fun _ => sh_zero (by rw [slot_eq]; omega)) r

theorem kinds_factor : factorRows.map isNode = hdK := by decide

theorem kinds_eps (j : ℕ) : (epsStep j).map isNode = [false,true] := by
  simp [epsStep,isNode_node,isNode_stub]

theorem kinds_atBlock (V : Pat) (j k : ℕ) :
    (atBlock V j k).map isNode = [false,true,false,true] ++ V.map isNode := by
  unfold atBlock extendBy pairAt Product.placed arityPair
  simp [isNode_node,isNode_back,isNode_readAt,kinds_relabel]

theorem kinds_attach (V : Pat) (j : ℕ) :
    (Product.attach (atBlock V) epsStep j).map isNode = blK ++ V.map isNode := by
  unfold Product.attach
  rw [List.map_append,kinds_eps,kinds_atBlock]
  rfl

theorem kinds_move (j : ℕ) : (movePosition epsStep j).map isNode = mvK := by
  unfold movePosition
  rw [List.map_append,kinds_attach]
  rfl

theorem kinds_reader (V : Pat) (j : ℕ) :
    (Product.withReader (atBlock V) epsStep j).map isNode = blK ++ V.map isNode ++ [false] := by
  unfold Product.withReader
  rw [List.map_append,kinds_attach]
  rfl

theorem kinds_inscribe (V W : Pat) (j : ℕ) :
    (inscribe (atBlock V) W epsStep j).map isNode = blK ++ V.map isNode ++ W.map isNode := by
  unfold inscribe Product.attach writeAt Product.placed
  rw [List.map_append,List.map_append,kinds_eps,kinds_atBlock,kinds_relabel]
  rfl

/-- **The kinds of the rows of an image.** -/
theorem kinds_image : ∀ s : Src, (Src.im4 epsStep s).map isNode = kindsOf s
  | .seed => kinds_factor
  | .mv p q => by
    rw [Src.im4,img,seqB,pb,Product.sequence,Product.sequence,kindsOf]
    simp only [List.map_append,kinds_copies,kinds_move,kinds_reader,kinds_inscribe,kinds_factor,
      kinds_image p,kinds_image q]

theorem kinds_head : ∀ s : Src, ∃ t, kindsOf s = true :: t
  | .seed => ⟨_,rfl⟩
  | .mv _ _ => ⟨_,rfl⟩

/-! ## Copies -/

theorem reps_succ' (ks : List Bool) : ∀ n, reps (n+1) ks = ks ++ reps n ks
  | 0 => by simp [reps]
  | n+1 => by
    show reps (n+1) ks ++ ks = ks ++ (reps n ks ++ ks)
    rw [reps_succ' ks n,List.append_assoc]

theorem drop_hd (Y : List Bool) : (hdK ++ Y).drop 5 = Y := List.drop_left' rfl
theorem drop_mv (Y : List Bool) : (mvK ++ Y).drop 7 = Y := List.drop_left' rfl

theorem reps_length (ks : List Bool) : ∀ n, (reps n ks).length = n * ks.length
  | 0 => by simp [reps]
  | n+1 => by rw [reps,List.length_append,reps_length ks n,Nat.succ_mul]

theorem countMv_none {X : List Bool} (h : ¬ mvK <+: X) : ∀ f, countMv f X = 0
  | 0 => rfl
  | f+1 => by rw [countMv,if_neg h]

theorem countMv_reps {X : List Bool} (h : ¬ mvK <+: X) : ∀ m f, m ≤ f →
    countMv f (reps m mvK ++ X) = m
  | 0, f, _ => countMv_none h f
  | m+1, f, l => by
    obtain ⟨f',rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
    rw [reps_succ',List.append_assoc,countMv,if_pos (List.prefix_append _ _),
      drop_mv,countMv_reps h m f' (by omega)]

theorem countBl_none {lp : ℕ} {Z : List Bool} (h : Z[6+lp]? ≠ some false) : ∀ f, countBl lp f Z = 0
  | 0 => rfl
  | f+1 => by rw [countBl,if_neg h]

theorem countBl_reps {lp : ℕ} {B Z : List Bool} (hB : B.length = 7 + lp)
    (hF : B[6+lp]? = some false) (h : Z[6+lp]? ≠ some false) : ∀ k f, k ≤ f →
    countBl lp f (reps k B ++ Z) = k
  | 0, f, _ => countBl_none h f
  | k+1, f, l => by
    obtain ⟨f',rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
    have g : (B ++ (reps k B ++ Z))[6+lp]? = some false := by
      rw [List.getElem?_append_left (by omega)]
      exact hF
    rw [reps_succ',List.append_assoc,countBl,if_pos g,List.drop_left' hB,
      countBl_reps hB hF h k f' (by omega)]

/-! ## The inverse is complete -/

theorem unK_seed {f : ℕ} {ks : List Bool} (h : hdK <+: ks)
    (c : countMv ks.length (ks.drop 5) = 0) : unK (f+1) ks = some (.seed,5) := by
  rw [unK,if_pos h,if_pos c]

theorem unK_mv {f m c lp lq : ℕ} {p q : Src} {ks : List Bool} (h : hdK <+: ks)
    (hm : countMv ks.length (ks.drop 5) = m) (m0 : m ≠ 0)
    (hp : unK f (ks.drop (5 + 7 * m + 6)) = some (p,lp))
    (hc : countBl lp ks.length (ks.drop (5 + 7 * m)) = c)
    (hq : unK f (ks.drop (5 + 7 * m + c * (7 + lp) + 6 + lp)) = some (q,lq)) :
    unK (f+1) ks = some (.mv p q,5 + 7 * m + c * (7 + lp) + 6 + lp + lq) := by
  subst hm
  rw [unK,if_pos h,if_neg m0,hp,Option.bind_some]
  dsimp only
  rw [hc,hq]
  rfl

theorem no_mv (W : List Bool) : ¬ mvK <+: blK ++ true :: W := by
  intro h
  simp [mvK,blK] at h

theorem no_mv_true (W : List Bool) : ¬ mvK <+: true :: W := by
  intro h
  simp [mvK] at h

theorem no_mv_nil : ¬ mvK <+: [] := by
  intro h
  simp [mvK] at h

theorem unK_mv_complete (p q : Src) (n k f : ℕ) (rest Kp Kq : List Bool)
    (hp : ∀ Y, ¬ mvK <+: Y → unK f (Kp ++ Y) = some (p,Kp.length))
    (hq : unK f (Kq ++ rest) = some (q,Kq.length))
    (tp : ∃ t, Kp = true :: t) (tq : ∃ t, Kq = true :: t) :
    unK (f+1) (hdK ++ reps (n+1) mvK ++ reps k (blK ++ Kp ++ [false]) ++ (blK ++ Kp ++ Kq) ++ rest) =
      some (.mv p q,
        (hdK ++ reps (n+1) mvK ++ reps k (blK ++ Kp ++ [false]) ++ (blK ++ Kp ++ Kq)).length) := by
  obtain ⟨tp,etp⟩ := tp
  obtain ⟨tq,etq⟩ := tq
  obtain ⟨B,hBdef⟩ : ∃ B, B = blK ++ Kp ++ [false] := ⟨_,rfl⟩
  rw [← hBdef]
  have hl : (blK ++ Kp).length = 6 + Kp.length := by rw [List.length_append]; rfl
  have hB : B.length = 7 + Kp.length := by
    rw [hBdef,List.length_append,hl]
    simp only [List.length_cons,List.length_nil]
    omega
  have hF : B[6+Kp.length]? = some false := by
    rw [hBdef,List.getElem?_append_right (by rw [hl]),hl,Nat.sub_self]
    rfl
  have hZ : (blK ++ (Kp ++ (Kq ++ rest)))[6+Kp.length]? ≠ some false := by
    rw [← List.append_assoc,List.getElem?_append_right (by rw [hl]),hl,Nat.sub_self,etq]
    simp
  have e0 : hdK ++ reps (n+1) mvK ++ reps k B ++ (blK ++ Kp ++ Kq) ++ rest =
      hdK ++ (reps (n+1) mvK ++ (reps k B ++ (blK ++ (Kp ++ (Kq ++ rest))))) := by
    simp only [List.append_assoc]
  rw [e0]
  obtain ⟨Y,eY,hY⟩ : ∃ Y, reps k B ++ (blK ++ (Kp ++ (Kq ++ rest))) = blK ++ (Kp ++ Y) ∧
      ¬ mvK <+: Y := by
    cases k with
    | zero => exact ⟨Kq ++ rest,rfl,by rw [etq]; exact no_mv_true _⟩
    | succ k' =>
      refine ⟨false :: (reps k' B ++ (blK ++ (Kp ++ (Kq ++ rest)))),?_,?_⟩
      · rw [reps_succ']
        subst hBdef
        simp only [List.append_assoc,List.cons_append,List.nil_append]
      · have st : ∃ t, reps k' B ++ (blK ++ (Kp ++ (Kq ++ rest))) = false :: t := by
          cases k' with
          | zero => exact ⟨_,rfl⟩
          | succ k'' =>
            refine ⟨[true,false,true,false,true] ++ Kp ++ [false] ++ reps k'' B ++
              (blK ++ (Kp ++ (Kq ++ rest))),?_⟩
            rw [reps_succ',hBdef]
            simp [blK]
        obtain ⟨t,et⟩ := st
        rw [et]
        intro h
        simp [mvK] at h
  obtain ⟨ks,hks⟩ : ∃ ks, ks = hdK ++ (reps (n+1) mvK ++ (reps k B ++ (blK ++ (Kp ++ (Kq ++ rest))))) :=
    ⟨_,rfl⟩
  rw [← hks]
  have l5 : hdK.length = 5 := rfl
  have l7 : mvK.length = 7 := rfl
  have l6 : blK.length = 6 := rfl
  have len : ks.length = 5 + 7 * (n+1) + k * (7 + Kp.length) + 6 + Kp.length + Kq.length +
      rest.length := by
    rw [hks]
    simp only [List.length_append,reps_length,hB,l5,l7,l6]
    omega
  have kle : k ≤ k * (7 + Kp.length) := Nat.le_mul_of_pos_right k (by omega)
  have hd : hdK <+: ks := by rw [hks]; exact List.prefix_append _ _
  have c1 : countMv ks.length (ks.drop 5) = n+1 := by
    have dr : ks.drop 5 = reps (n+1) mvK ++ (reps k B ++ (blK ++ (Kp ++ (Kq ++ rest)))) := by
      rw [hks]
      exact List.drop_left' l5
    rw [dr]
    exact countMv_reps (by rw [eY,etp]; exact no_mv _) (n+1) _ (by rw [len]; omega)
  have d1 : ks.drop (5 + 7 * (n+1) + 6) = Kp ++ Y := by
    have e : ks = (hdK ++ reps (n+1) mvK ++ blK) ++ (Kp ++ Y) := by
      rw [hks,eY]
      simp only [List.append_assoc]
    rw [e]
    exact List.drop_left' (by
      simp only [List.length_append,reps_length,l5,l7,l6]
      omega)
  have c2 : countBl Kp.length ks.length (ks.drop (5 + 7 * (n+1))) = k := by
    have dr : ks.drop (5 + 7 * (n+1)) = reps k B ++ (blK ++ (Kp ++ (Kq ++ rest))) := by
      have e : ks = (hdK ++ reps (n+1) mvK) ++ (reps k B ++ (blK ++ (Kp ++ (Kq ++ rest)))) := by
        rw [hks]
        simp only [List.append_assoc]
      rw [e]
      exact List.drop_left' (by
        simp only [List.length_append,reps_length,l5,l7]
        omega)
    rw [dr]
    exact countBl_reps hB hF hZ k _ (by rw [len]; omega)
  have d2 : ks.drop (5 + 7 * (n+1) + k * (7 + Kp.length) + 6 + Kp.length) = Kq ++ rest := by
    have e : ks = (hdK ++ reps (n+1) mvK ++ reps k B ++ blK ++ Kp) ++ (Kq ++ rest) := by
      rw [hks]
      simp only [List.append_assoc]
    rw [e]
    exact List.drop_left' (by
      simp only [List.length_append,reps_length,hB,l5,l7,l6]
      omega)
  have hp' : unK f (ks.drop (5 + 7 * (n+1) + 6)) = some (p,Kp.length) := by
    rw [d1]
    exact hp Y hY
  have hq' : unK f (ks.drop (5 + 7 * (n+1) + k * (7 + Kp.length) + 6 + Kp.length)) =
      some (q,Kq.length) := by
    rw [d2]
    exact hq
  rw [unK_mv hd c1 (Nat.succ_ne_zero n) hp' c2 hq']
  congr 2
  simp only [List.length_append,reps_length,hB,l5,l7,l6]
  omega

/-- **The inverse is complete**: on the kinds of the image of `s`, followed by anything that
does not begin as a position copy, it returns `s` and the number of rows of the image. -/
theorem unK_complete : ∀ (s : Src) (f : ℕ) (rest : List Bool), (kindsOf s).length ≤ f →
    ¬ mvK <+: rest → unK f (kindsOf s ++ rest) = some (s,(kindsOf s).length)
  | .seed, f, rest, hf, hr => by
    obtain ⟨f',rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by
      have : (kindsOf .seed).length = 5 := rfl
      omega⟩
    exact unK_seed (List.prefix_append _ _) (by
      rw [show kindsOf .seed = hdK from rfl,drop_hd]
      exact countMv_none hr _)
  | .mv p q, f, rest, hf, hr => by
    have lp : (kindsOf p).length < (kindsOf (.mv p q)).length := by
      rw [kindsOf]
      simp only [List.length_append,show hdK.length = 5 from rfl,show blK.length = 6 from rfl]
      omega
    have lq : (kindsOf q).length < (kindsOf (.mv p q)).length := by
      rw [kindsOf]
      simp only [List.length_append,show hdK.length = 5 from rfl,show blK.length = 6 from rfl]
      omega
    obtain ⟨f',rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
    exact unK_mv_complete p q ((Src.lv4 p).getD 0) (Src.ht4 (.mv p q)) f' rest (kindsOf p)
      (kindsOf q) (fun Y hY => unK_complete p f' Y (by omega) hY)
      (unK_complete q f' rest (by omega) hr) (kinds_head p) (kinds_head q)

/-! ## What may follow a subword -/

/-- The step begins with a block of six rows and a node. -/
def StepK (L : ℕ → Pat) : Prop := ∀ j, ∃ t, (L j).map isNode = blK ++ true :: t

theorem gStep_kinds (p q : Src) (j : ℕ) :
    (gStep p q j).map isNode = blK ++ kindsOf p ++ kindsOf q := by
  unfold gStep
  rw [kinds_inscribe,kinds_image,kinds_image]

theorem gStep_stepK (p q : Src) : StepK (gStep p q) := fun j => by
  obtain ⟨t,et⟩ := kinds_head p
  exact ⟨t ++ kindsOf q,by rw [gStep_kinds,et]; simp⟩

inductive TailS (L : ℕ → Pat) (J : ℕ) : ℕ → Pat → Prop
  | nil (j : ℕ) : TailS L J j []
  | step (j : ℕ) (t : Pat) : TailS L J j (L j ++ t)
  | cap (j j₀ : ℕ) (t : Pat) : j₀ ≤ J → 4 ≤ j₀ → TailS L J (j+1) t → TailS L J j (nodeRow j₀ j :: t)

variable {L : ℕ → Pat} {j J : ℕ} {rest : Pat}

theorem TailS.mono {J' : ℕ} (l : J ≤ J') : ∀ {j : ℕ} {t : Pat}, TailS L J j t → TailS L J' j t
  | _,_,.nil j => .nil j
  | _,_,.step j t => .step j t
  | _,_,.cap j j₀ t a c h => .cap j j₀ t (a.trans l) c (h.mono l)

theorem TailS.tail (hL : Head L) : ∀ {j : ℕ} {t : Pat}, TailS L J j t → Tail J j t
  | _,_,.nil j => .nil j
  | _,_,.step j t => by
    obtain ⟨R,e⟩ := hL j
    rw [e]
    exact .stub j _
  | _,_,.cap j j₀ t a c h => .cap j j₀ t a c (h.tail hL)

theorem TailS.free (hK : StepK L) : ∀ {j : ℕ} {t : Pat}, TailS L J j t → ¬ mvK <+: t.map isNode
  | _,_,.nil j => no_mv_nil
  | _,_,.step j t => by
    obtain ⟨u,e⟩ := hK j
    rw [List.map_append,e,List.append_assoc,List.cons_append]
    exact no_mv _
  | _,_,.cap j j₀ t a c h => by
    rw [List.map_cons,isNode_node]
    exact no_mv_true _

/-! ## The index letter -/

theorem relI_kinds (L : ℕ → Pat) (j : ℕ) (i : Src) : (relI L j i).map isNode = kindsOf (ltr i) := by
  rw [relI,kinds_relabel,LX,kinds_image]

theorem LX_ltr (i : Src) : LX (ltr i) = LX i := by rw [LX,LX,ltr_ltr]

theorem letterS_some (hK : StepK L) {i : Src}
    (ht : TailS L J (j + (Product.placed L (LX i) j).length) rest) :
    letterS j L (Product.placed L (LX i) j ++ rest) = some (ltr i) := by
  unfold letterS
  have dr : ((Product.placed L (LX i) j ++ rest).drop (L j).length).map isNode =
      kindsOf (ltr i) ++ rest.map isNode := by
    rw [placed_eq,List.append_assoc,List.drop_left,List.map_append,relI_kinds]
  have fu : (kindsOf (ltr i)).length ≤ (Product.placed L (LX i) j ++ rest).length := by
    rw [← relI_kinds L j i,List.length_map,placed_eq]
    simp only [List.length_append]
    omega
  rw [dr,unK_complete (ltr i) _ _ fu (ht.free hK),Option.bind_some]
  dsimp only
  rw [if_pos ⟨ltr_ok i,by rw [LX_ltr]; exact List.prefix_append _ _⟩]

theorem letterS_none (hL : Head L) (hj : 4 ≤ j) (ht : Tail J (j + (L j).length) rest) :
    letterS j L (L j ++ rest) = none := by
  unfold letterS
  cases unK (L j ++ rest).length (((L j ++ rest).drop (L j).length).map isNode) with
  | none => rfl
  | some r =>
    rw [Option.bind_some]
    exact if_neg fun c => letter_none hL hj r.1 ht c.2

/-! ## One step of the parser -/

theorem parseS_nil (L : ℕ → Pat) (f j : ℕ) (stack : List Item) :
    parseS L (f+1) j [] stack = finishItems stack := rfl

theorem parseS_step {f : ℕ} {r : Row × ℕ} {rs : Pat} {stack : List Item}
    (pre : L j <+: r :: rs) (bn : letterS j L (r :: rs) = none) :
    parseS L (f+1) j (r :: rs) stack =
      parseS L f (j + (L j).length) ((r :: rs).drop (L j).length) ((j,.atom none) :: stack) := by
  rw [parseS.eq_def]
  simp only [if_pos pre,bn]

theorem parseS_letter {f : ℕ} {r : Row × ℕ} {rs : Pat} {stack : List Item} {s : Src}
    (pre : L j <+: r :: rs) (bs : letterS j L (r :: rs) = some s) :
    parseS L (f+1) j (r :: rs) stack =
      parseS L f (j + (Product.placed L (LX s) j).length)
        ((r :: rs).drop (Product.placed L (LX s) j).length) ((j,.atom (some s)) :: stack) := by
  rw [parseS.eq_def]
  simp only [if_pos pre,bs]

theorem parseS_close {f j₀ : ℕ} {r : Row × ℕ} {rs : Pat} {stack st : List Item} {w : Wd}
    (np : ¬ L j <+: r :: rs) (cr : capRow r j = some j₀)
    (cl : closeItems j₀ stack = some (w,st)) :
    parseS L (f+1) j (r :: rs) stack = parseS L f (j+1) rs ((j₀,.cap w) :: st) := by
  rw [parseS.eq_def]
  simp only [if_neg np,cr,cl]

/-! ## Reading the segment of a word -/

def GoodS (L : ℕ → Pat) (S : ℕ → Pat) : Prop :=
  ∀ (j : ℕ) (rest : Pat) (stack : List Item), 4 ≤ j → TailS L j (j + (S j).length) rest →
    ∃ items c, c ≤ (S j).length ∧ Run (advAtoms L LX) j items (S j) ∧
      ∀ f, parseS L (f + c) j (S j ++ rest) stack =
        parseS L f (j + (S j).length) rest (items ++ stack)

theorem goodS_two {S S' : ℕ → Pat} (g : GoodS L S) (g' : GoodS L S') (h' : ∀ j, L j <+: S' j) :
    GoodS L (two S S') := by
  intro j rest stack hj ht
  have len : (two S S' j).length = (S j).length + (S' (j + (S j).length)).length := by
    simp [two]
  obtain ⟨t,et⟩ := h' (j + (S j).length)
  obtain ⟨is,c,lc,r,p⟩ := g j (S' (j + (S j).length) ++ rest) stack hj (by
    rw [← et,List.append_assoc]
    exact .step _ _)
  obtain ⟨is',c',lc',r',p'⟩ := g' (j + (S j).length) rest (is ++ stack) (by omega) (by
    rw [len,← Nat.add_assoc] at ht
    exact ht.mono (by omega))
  refine ⟨is' ++ is,c + c',by omega,r.append r',fun f => ?_⟩
  have e1 : f + (c + c') = (f + c') + c := by omega
  rw [e1,two,List.append_assoc,p,p']
  simp only [List.length_append,Nat.add_assoc,List.append_assoc]

theorem starts_two {S S' : ℕ → Pat} (h : ∀ j, L j <+: S j) : ∀ j, L j <+: two S S' j := fun j =>
  (h j).trans (List.prefix_append _ _)

theorem goodS_many {S : ℕ → Pat} (g : GoodS L S) (h : ∀ j, L j <+: S j) : ∀ m, GoodS L (many S m)
  | 0 => g
  | m+1 => goodS_two (goodS_many g h m) g h

theorem goodS_cap (hL : Head L) {a : Wd} (g : GoodS L (a.den (advAtoms L LX))) :
    GoodS L ((SegE.cap a).den (advAtoms L LX)) := by
  intro j rest stack hj ht
  have len : ((SegE.cap a).den (advAtoms L LX) j).length = (a.den (advAtoms L LX) j).length + 1 := by
    change (a.den _ j ++ [_]).length = _
    simp
  have ht' : TailS L j (j + (a.den (advAtoms L LX) j).length + 1) rest := by
    rw [len,← Nat.add_assoc] at ht
    exact ht
  obtain ⟨is,c,lc,r,p⟩ := g j (nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest) stack hj
    (.cap _ j _ le_rfl hj ht')
  obtain ⟨w,cl,dw⟩ := r.close (nonEmpty hL) stack
  refine ⟨[(j,.cap w)],c+1,by omega,?_,fun f => ?_⟩
  · have x := Run.one (A:=advAtoms L LX) (j:=j) (.cap w)
    have e : (SegE.cap w).den (advAtoms L LX) j = (SegE.cap a).den (advAtoms L LX) j := by
      change w.den _ j ++ [nodeRow j (j + (w.den _ j).length)] =
        a.den _ j ++ [nodeRow j (j + (a.den _ j).length)]
      rw [dw]
    rwa [e] at x
  · have e1 : f + (c + 1) = (f + 1) + c := by omega
    have e2 : (SegE.cap a).den (advAtoms L LX) j ++ rest =
        a.den (advAtoms L LX) j ++ nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest := by
      change (a.den _ j ++ [_]) ++ rest = _
      simp
    rw [e1,e2,p]
    obtain ⟨R,eR⟩ := hL (j + (a.den (advAtoms L LX) j).length)
    have np : ¬ L (j + (a.den (advAtoms L LX) j).length) <+:
        nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest := by
      intro pre
      rw [eR] at pre
      have h := (List.cons_prefix_cons.mp pre).1
      have := congrArg Prod.snd h
      rw [node_six hj] at this
      simp [stub] at this
    have cr : capRow (nodeRow j (j + (a.den (advAtoms L LX) j).length))
        (j + (a.den (advAtoms L LX) j).length) = some j := by
      rw [node_six hj]
      simp [capRow]
    rw [parseS_close np cr cl,len,← Nat.add_assoc]
    rfl

theorem goodS_den (hL : Head L) (hK : StepK L) : ∀ e : Wd, GoodS L (e.den (advAtoms L LX))
  | .atom none => by
    intro j rest stack hj ht
    obtain ⟨R,eR⟩ := hL j
    refine ⟨[(j,.atom none)],1,?_,.one _ _,fun f => ?_⟩
    · change 1 ≤ (L j).length
      rw [eR]
      simp
    · change parseS L (f+1) j (L j ++ rest) stack = _
      have bn := letterS_none hL hj (ht.tail hL)
      have ne : L j ++ rest = stub j :: (R ++ rest) := by rw [eR]; rfl
      have pre : L j <+: L j ++ rest := List.prefix_append _ _
      rw [ne] at bn pre
      have x := parseS_step (f:=f) (stack:=stack) pre bn
      rw [← ne] at x
      rw [x,List.drop_left]
      rfl
  | .atom (some i) => by
    intro j rest stack hj ht
    obtain ⟨R,eR⟩ := hL j
    have bs := letterS_some hK ht
    have eq : Product.placed L (LX (ltr i)) j = Product.placed L (LX i) j := by
      rw [placed_eq,placed_eq,relI,relI,LX_ltr]
    refine ⟨[(j,.atom (some (ltr i)))],1,?_,?_,fun f => ?_⟩
    · change 1 ≤ (Product.placed L (LX i) j).length
      rw [placed_eq,eR]
      simp
    · have x := Run.one (A:=advAtoms L LX) (j:=j) (.atom (some (ltr i)))
      have e : (SegE.atom (some (ltr i))).den (advAtoms L LX) j =
          (SegE.atom (some i)).den (advAtoms L LX) j := eq
      rwa [e] at x
    · change parseS L (f+1) j (Product.placed L (LX i) j ++ rest) stack = _
      have ne : Product.placed L (LX i) j ++ rest = stub j :: (R ++ relI L j i ++ rest) := by
        rw [placed_eq,eR]
        simp
      have pre : L j <+: Product.placed L (LX i) j ++ rest := by
        rw [placed_eq,List.append_assoc]
        exact List.prefix_append _ _
      rw [ne] at bs pre
      have x := parseS_letter (f:=f) (stack:=stack) pre bs
      rw [← ne,eq] at x
      rw [x,List.drop_left]
      rfl
  | .cat x y => goodS_two (goodS_den hL hK x) (goodS_den hL hK y) (den_step y)
  | .rep x m => goodS_many (goodS_den hL hK x) (den_step x) m
  | .cap x => goodS_cap hL (goodS_den hL hK x)

/-- **Completeness of the parser with no scan**, for every word. -/
theorem parseS_complete (hL : Head L) (hK : StepK L) (hj : 4 ≤ j) (e : Wd) :
    ∃ e' : Wd, parseS L ((e.den (advAtoms L LX) j).length + 1) j (e.den (advAtoms L LX) j) [] =
        some e' ∧ e'.den (advAtoms L LX) j = e.den (advAtoms L LX) j := by
  obtain ⟨is,c,lc,r,p⟩ := goodS_den hL hK e j [] [] hj (.nil _)
  obtain ⟨w,fw,dw,_⟩ := r.finish
  refine ⟨w,?_,dw⟩
  have e2 : (e.den (advAtoms L LX) j).length - c + 1 + c =
      (e.den (advAtoms L LX) j).length + 1 := by omega
  have q := p ((e.den (advAtoms L LX) j).length - c + 1)
  rw [List.append_nil,List.append_nil,e2] at q
  rw [q,parseS_nil]
  exact fw

/-! ## The sources of the step -/

/-- What follows the first step of a segment: nothing, a node, or a step. -/
def FreeK (ks : List Bool) : Prop := ks = [] ∨ (∃ t, ks = true :: t) ∨ ∃ t, ks = blK ++ true :: t

theorem FreeK.append {ks : List Bool} (h : FreeK ks) (ne : ks ≠ []) (ys : List Bool) :
    FreeK (ks ++ ys) := by
  rcases h with rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact (ne rfl).elim
  · exact .inr (.inl ⟨t ++ ys,rfl⟩)
  · exact .inr (.inr ⟨t ++ ys,by simp⟩)

theorem FreeK.free {ks : List Bool} (h : FreeK ks) : ¬ mvK <+: ks := by
  rcases h with rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact no_mv_nil
  · exact no_mv_true _
  · exact no_mv _

/-- The segment is the step followed by rows that are free. -/
def First (L : ℕ → Pat) (S : ℕ → Pat) : Prop :=
  ∀ j, ∃ X, S j = L j ++ X ∧ FreeK (X.map isNode)

theorem first_two (hK : StepK L) {S S' : ℕ → Pat} (h : First L S) (h' : ∀ j, L j <+: S' j) :
    First L (two S S') := fun j => by
  obtain ⟨X,eX,fX⟩ := h j
  refine ⟨X ++ S' (j + (S j).length),by rw [two,eX,List.append_assoc],?_⟩
  rw [List.map_append]
  by_cases ne : X.map isNode = []
  · rw [ne,List.nil_append]
    obtain ⟨t,et⟩ := h' (j + (S j).length)
    obtain ⟨u,eu⟩ := hK (j + (S j).length)
    exact .inr (.inr ⟨u ++ t.map isNode,by rw [← et,List.map_append,eu]; simp⟩)
  · exact fX.append ne _

theorem first_den (hK : StepK L) : ∀ e : Wd, First L (e.den (advAtoms L LX))
  | .atom none => fun j => ⟨[],(List.append_nil _).symm,.inl rfl⟩
  | .atom (some i) => fun j => by
    obtain ⟨t,et⟩ := kinds_head (ltr i)
    exact ⟨relI L j i,rfl,.inr (.inl ⟨t,by rw [relI_kinds,et]⟩)⟩
  | .cat x y => first_two hK (first_den hK x) (den_step y)
  | .rep x m => by
    change First L (many (x.den _) m)
    induction m with
    | zero => exact first_den hK x
    | succ m ih => exact first_two hK ih (den_step x)
  | .cap x => fun j => by
    obtain ⟨X,eX,fX⟩ := first_den hK x j
    refine ⟨X ++ [nodeRow j (j + (x.den (advAtoms L LX) j).length)],by
      change x.den _ j ++ [_] = _
      rw [eX,List.append_assoc],?_⟩
    rw [List.map_append]
    by_cases ne : X.map isNode = []
    · rw [ne,List.nil_append,List.map_cons,isNode_node]
      exact .inr (.inl ⟨_,rfl⟩)
    · exact fX.append ne _

/-- **The sources of the step are read from the segment of any word.** -/
theorem stepS_complete (p q : Src) (e : Wd) (j : ℕ) :
    stepS (e.den (advAtoms (gStep p q) LX) j) = some (p,q) := by
  obtain ⟨X,eX,fX⟩ := first_den (gStep_stepK p q) e j
  obtain ⟨tq,etq⟩ := kinds_head q
  have km : (e.den (advAtoms (gStep p q) LX) j).map isNode =
      blK ++ (kindsOf p ++ (kindsOf q ++ X.map isNode)) := by
    rw [eX,List.map_append,gStep_kinds]
    simp only [List.append_assoc]
  have le : (blK ++ (kindsOf p ++ (kindsOf q ++ X.map isNode))).length =
      (e.den (advAtoms (gStep p q) LX) j).length := by rw [← km,List.length_map]
  have d1 : ((e.den (advAtoms (gStep p q) LX) j).drop 6).map isNode =
      kindsOf p ++ (kindsOf q ++ X.map isNode) := by
    rw [List.map_drop,km]
    exact List.drop_left' rfl
  have d2 : ((e.den (advAtoms (gStep p q) LX) j).drop (6 + (kindsOf p).length)).map isNode =
      kindsOf q ++ X.map isNode := by
    rw [List.map_drop,km,← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append]; rfl)
  unfold stepS
  rw [d1,unK_complete p _ _ (by
    rw [← le]
    simp only [List.length_append]
    omega) (by rw [etq]; exact no_mv_true _),Option.bind_some]
  dsimp only
  rw [d2,unK_complete q _ _ (by
    rw [← le]
    simp only [List.length_append]
    omega) fX.free]
  rfl

/-! ## The clause -/

/-- **The one-function clause with no scan over sources**: the sources of the step and the
word are read from the rows. -/
def allWS : LimitCodeC := fun P n =>
  (stepS (segOf P)).bind fun pq =>
    (parseS (gStep pq.1 pq.2) ((segOf P).length + 1) (slot (baseOf P)) (segOf P) []).bind fun e =>
      tryAQ P n pq.1 pq.2 e

variable {n : ℕ} {P : Pat} {i : CutAddr}

/-- **Sound on every input, with no promise.** -/
theorem allWS_free (h : allWS P n = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  obtain ⟨pq,_,h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,_,he⟩ := Option.bind_eq_some_iff.mp h1
  exact tryA_freeQ he

theorem allWS_safe {x : Ordinal.{0}} (tg : Target P x) (h : allWS P n = some i) :
    denotesC epsStep i x := by
  obtain ⟨y,ry,dy⟩ := allWS_free h
  rwa [hasRankRaw_unique tg.2.1 ry]

theorem allWS_solves (K : AllW P) : ∃ k₀, ∀ n ≥ k₀, (allWS P n).isSome = true := by
  obtain ⟨U,p,q,e,lp,lq,eP,rc⟩ := K
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  have sg : segOf P = e.den (advAtoms (gStep p q) LX) (slot U) := by rw [eP,segOf_close]
  obtain ⟨e',pe,de⟩ := parseS_complete (gStep_head p q) (gStep_stepK p q) (j:=slot U)
    (by rw [slot_eq]; omega) e
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := all_namedQ (p:=p) (q:=q) e' k
  refine ⟨n₁,fun n hn => ?_⟩
  unfold allWS
  rw [sg,stepS_complete,Option.bind_some]
  dsimp only
  rw [bU,pe,Option.bind_some]
  unfold tryAQ
  rw [if_pos ⟨lp,lq,by rw [bU,de]; exact eP⟩,bU,k]
  change (((nameHeadQ epsStep 0 _ _ _ _).run n).map _).isSome = true
  rw [(nameHeadQ epsStep 0 _ _ _ _).stays hn hit]
  rfl

/-- **The clause with no scan is a law on the whole class `AllW`.** -/
theorem allWS_law : LimitLawOnC AllW allWS :=
  ⟨fun _ _ tg _ _ h => allWS_safe tg h,fun _ K => allWS_solves K⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.kinds_image
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.unK_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parseS_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.stepS_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWS_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWS_law
