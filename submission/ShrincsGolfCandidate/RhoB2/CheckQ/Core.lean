import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# RHO-B2 · Pure Lean 4 kernel checker core for `q ≤ 37` (zero Mathlib imports)

Isolates the computational `CheckQ` predicates (`chkStepScale`, `chkState`, `stepDPChecked`,
`checkQ`, `checkQFast`) and the pure equivalence `checkQ_of_fast : checkQFast q = true → checkQ q = true`
so that every `Cert_*` shard avoids loading Mathlib `.olean`s (~2.9 GiB baseline RSS).
-/

namespace ShrincsGolfCandidate.RhoB2.CheckQ

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Fable.T1.PairDP

abbrev DPState := List Nat × List (List Nat) × List (List Nat) × List (List Nat)

/-- Single `PairDP` layer step at load `q` with `densFor q`. -/
def stepDP (q : Nat) (st : DPState) : DPState :=
  let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
  stepLayer q dVs dTs dTd d32 dB8 dSat st

/-- Clamped `9 × 9` lookup in `Nat`, matching `mfun8`. -/
def mget (M : List (List Nat)) (a b : Nat) : Nat :=
  (M.getD (min a 8) []).getD (min b 8) 0

/-- Exact `9 × 9` matrix step corresponding to `worst30Op (mfun8 M)`. -/
def stepW30 (M : List (List Nat)) : List (List Nat) :=
  (List.range 9).map fun a =>
    (List.range 9).map fun b =>
      let m00 := mget M a b
      let m10 := mget M (a + 1) b
      let m01 := mget M a (b + 1)
      max (max (m10 + 31 * m00) (m01 + 31 * m00)) (32 * m00)

/-- Non-saturation check (`num ≤ SCALE_DP * den`) for all `stepLayer` cells at `q`. -/
def chkStepScale (q : Nat) (st : DPState) : Bool :=
  let (Vs, Vts, Vtd, VtdSat) := st
  let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
  let w1 := wins (step1 127) q 14 Vs
  let w2ts128 := wins (step2 126) q 14 Vts
  let w2td128 := wins (step2 126) q 14 Vtd
  let Wunsat := addMat3 Vts Vtd
  let wtdKE := scanRemTd q 14 Wunsat
  let wtd32 := wins (step2 30) q 14 Wunsat
  let w1sat := wins (step1 31) q 7 Vs
  let w2tss := wins (step2 30) q 7 Vts
  let w2tdss := wins (step2 30) q 7 VtdSat
  let sat1 := (w1sat.headD []).headD 0
  let satTs := ((w2tss.headD []).headD []).headD 0
  let satTd := ((w2tdss.headD []).headD []).headD 0
  let okVsMid := (List.range' 1 10).all fun n =>
    if n ≤ q then
      dot (tkD180_S2_4.getD n []) ((w1.getD n []).drop 1) +
        (dot2_11 (tkD180_SJts.getD n []) (w2ts128.getD n []) +
          dot2_11 (tkD180_SJtd.getD n []) (w2td128.getD n [])) ≤
      SCALE_DP * dVs.getD n 1
    else true
  let okVsSat := if 11 ≤ q then sat1 + 7 * satTs + 24 * satTd ≤ SCALE_DP * (32 * dSat) else true
  let okTriTs := (List.range 7).all fun i =>
    (List.range (7 - i)).all fun j =>
      let rem := 2 * (i + 1) + j
      if rem ≤ q then
        dot ((tkD180_M_tri.getD i []).getD j []) ((w1.getD rem []).drop 1) +
          (dot2_11 ((tkD180_Xts_tri.getD i []).getD j []) (w2ts128.getD rem []) +
            dot2_11 ((tkD180_Xtd_tri.getD i []).getD j []) (w2td128.getD rem [])) ≤
        SCALE_DP * (dTs.getD i []).getD j 1
      else true
  let okTriTd := (List.range 7).all fun i =>
    (List.range (7 - i)).all fun j =>
      let rem := 2 * (i + 1) + j
      if rem ≤ q then
        dot2_11 ((tkD180_P11_tri.getD i []).getD j []) (wtdKE.getD rem []) ≤
          SCALE_DP * (dTd.getD i []).getD j 1
      else true
  let okTriTds := (List.range 7).all fun i =>
    (List.range (7 - i)).all fun j =>
      let rem := 2 * (i + 1) + j
      if rem ≤ q then
        dot2_11 ((tkD180_P11_tri.getD i []).getD j []) (wtd32.getD rem []) ≤
          SCALE_DP * (d32.getD i []).getD j 1
      else true
  let okB8Ts := (List.range 7).all fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      dot (tkD180_S1a_1.getD n1 []) ((w1sat.getD n1 []).drop 1) +
        (dot2_10 (tkD180_XAs.getD n1 []) (w2tss.getD n1 []) +
          dot2_10 (tkD180_XAd.getD n1 []) (w2tdss.getD n1 [])) ≤
      SCALE_DP * (128 * dB8.getD i 1)
    else true
  let okB8Td := (List.range 7).all fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      dotS1Td (tkD180_S1_1.getD n1 []) (w2tss.getD n1 []) (w2tdss.getD n1 []) ≤
        SCALE_DP * (4 * dB8.getD i 1)
    else true
  let okSatDiff := if 16 ≤ q then satTs + 3 * satTd ≤ SCALE_DP * (4 * dSat) else true
  okVsMid && okVsSat && okTriTs && okTriTd && okTriTds && okB8Ts && okB8Td && okSatDiff

def chkM1 (B : Nat) (Vs : List Nat) : Bool :=
  (List.range (min B 11)).all fun c => Vs.getD c 0 ≤ Vs.getD (c + 1) 0

def chkM2 (B : Nat) (M : List (List Nat)) : Bool :=
  (List.range (min B 8)).all fun a =>
    (List.range (min (B - a) 9)).all fun b => mget M a b ≤ mget M (a + 1) b

def chkSkew2 (B : Nat) (M : List (List Nat)) : Bool :=
  (List.range (min B 9)).all fun a =>
    (List.range (min (B - a) 9)).all fun b =>
      2 * mget M a b ≤ mget M (a + 1) b + mget M a (b + 1)

def chkWorst30Pair (q : Nat) (Vts Vtd : List (List Nat)) : Bool :=
  (List.range' 2 (min q 14 - 1)).all fun rem =>
    let m := q - rem
    let lTs := iter stepW30 m Vts
    let lTd := iter stepW30 m Vtd
    let rMat := iter (step2 30) m (addMat3 Vts Vtd)
    (List.range' 1 7).all fun p =>
      (List.range' 1 7).all fun r =>
        if p + r ≤ rem then mget lTs p r + 3 * mget lTd p r ≤ mget rMat p r else true

def chkOneATdW30 (q : Nat) (Vts VtdSat : List (List Nat)) : Bool :=
  (List.range' 1 7).all fun n1 =>
    if n1 + 8 ≤ q then
      let m := q - n1
      let lTs := iter stepW30 m Vts
      let lTd := iter stepW30 m VtdSat
      let rTs := iter (step2 30) m Vts
      let rTd := iter (step2 30) m VtdSat
      (List.range' 1 n1).all fun p =>
        mget lTs p 0 + 3 * mget lTd p 0 ≤ mget rTs p 0 + 3 * mget rTd p 0
    else true

def chkOneATs10 (VtdSat : List (List Nat)) : Bool :=
  32 * mget (iter (step2 30) 8 VtdSat) 1 0 ≤ mget (iter (step2 30) 9 VtdSat) 1 0

def chkState (q : Nat) (st : DPState) : Bool :=
  let (Vs, Vts, Vtd, VtdSat) := st
  let okBase := chkM1 q Vs && chkM2 q Vts && chkSkew2 q Vts && chkSkew2 q Vtd
  let okExtra :=
    if 5 ≤ q && q ≤ 10 then
      chkWorst30Pair q Vts Vtd && chkWorst30Pair q Vts VtdSat &&
        chkOneATdW30 q Vts VtdSat && (if q == 10 then chkOneATs10 VtdSat else true)
    else chkM2 q Vtd && chkM2 q VtdSat
  okBase && okExtra

def checkChainFrom (q : Nat) : Nat → DPState → Bool
  | 0, _ => true
  | k + 1, st => chkStepScale q st && chkState q st && checkChainFrom q k (stepDP q st)

def checkQ (q : Nat) : Bool := checkChainFrom q 9 initSt

abbrev Dens := List Nat × List (List Nat) × List (List Nat) × List (List Nat) × List Nat × Nat

def stepDPChecked (q : Nat) (dens : Dens) (st : DPState) : Bool × DPState :=
  let (dVs, dTs, dTd, d32, dB8, denSat) := dens
  let (Vs, Vts, Vtd, VtdSat) := st
  let w1 := wins (step1 127) q 14 Vs
  let w2ts128 := wins (step2 126) q 14 Vts
  let w2td128 := wins (step2 126) q 14 Vtd
  let Wunsat := addMat3 Vts Vtd
  let wtdKE := scanRemTd q 14 Wunsat
  let wtd32 := wins (step2 30) q 14 Wunsat
  let w1sat := wins (step1 31) q 7 Vs
  let w2tss := wins (step2 30) q 7 Vts
  let w2tdss := wins (step2 30) q 7 VtdSat
  let sat1 := (w1sat.headD []).headD 0
  let satTs := ((w2tss.headD []).headD []).headD 0
  let satTd := ((w2tdss.headD []).headD []).headD 0
  let satSameNum := sat1 + 7 * satTs + 24 * satTd
  let satDiffNum := satTs + 3 * satTd
  let okVsSat := if 11 ≤ q then satSameNum ≤ SCALE_DP * (32 * denSat) else true
  let okSatDiff := if 16 ≤ q then satDiffNum ≤ SCALE_DP * (4 * denSat) else true
  let satSame := min SCALE_DP (divCeil satSameNum (32 * denSat))
  let satDiff := min SCALE_DP (divCeil satDiffNum (4 * denSat))
  let vsPairs := (List.range' 1 10).map fun n =>
    if n ≤ min q 10 then
      let num := dot (tkD180_S2_4.getD n []) ((w1.getD n []).drop 1) +
        (dot2_11 (tkD180_SJts.getD n []) (w2ts128.getD n []) +
          dot2_11 (tkD180_SJtd.getD n []) (w2td128.getD n []))
      (decide (num ≤ SCALE_DP * dVs.getD n 1), min SCALE_DP (divCeil num (dVs.getD n 1)))
    else (true, 0)
  let triTsPairs := (List.range 7).map fun i =>
    let n1 := i + 1
    let mRow := tkD180_M_tri.getD i []; let xtsRow := tkD180_Xts_tri.getD i []
    let xtdRow := tkD180_Xtd_tri.getD i []; let dRow := dTs.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let num := dot (mRow.getD j []) ((w1.getD rem []).drop 1) +
          (dot2_11 (xtsRow.getD j []) (w2ts128.getD rem []) +
            dot2_11 (xtdRow.getD j []) (w2td128.getD rem []))
        (decide (num ≤ SCALE_DP * dRow.getD j 1), min SCALE_DP (divCeil num (dRow.getD j 1)))
      else (true, 0)
  let triTdPairs := (List.range 7).map fun i =>
    let n1 := i + 1
    let pRow := tkD180_P11_tri.getD i []; let dRow := dTd.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let num := dot2_11 (pRow.getD j []) (wtdKE.getD rem [])
        (decide (num ≤ SCALE_DP * dRow.getD j 1), min SCALE_DP (divCeil num (dRow.getD j 1)))
      else (true, 0)
  let triTdsPairs := (List.range 7).map fun i =>
    let n1 := i + 1
    let pRow := tkD180_P11_tri.getD i []; let dRow := d32.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let num := dot2_11 (pRow.getD j []) (wtd32.getD rem [])
        (decide (num ≤ SCALE_DP * dRow.getD j 1), min SCALE_DP (divCeil num (dRow.getD j 1)))
      else (true, 0)
  let b8TsPairs := (List.range 7).map fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      let num := dot (tkD180_S1a_1.getD n1 []) ((w1sat.getD n1 []).drop 1) +
        (dot2_10 (tkD180_XAs.getD n1 []) (w2tss.getD n1 []) +
          dot2_10 (tkD180_XAd.getD n1 []) (w2tdss.getD n1 []))
      (decide (num ≤ SCALE_DP * (128 * dB8.getD i 1)), min SCALE_DP (divCeil num (128 * dB8.getD i 1)))
    else (true, 0)
  let b8TdPairs := (List.range 7).map fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      let num := dotS1Td (tkD180_S1_1.getD n1 []) (w2tss.getD n1 []) (w2tdss.getD n1 [])
      (decide (num ≤ SCALE_DP * (4 * dB8.getD i 1)), min SCALE_DP (divCeil num (4 * dB8.getD i 1)))
    else (true, 0)
  let ok :=
    vsPairs.all (·.1) && okVsSat &&
    triTsPairs.all (fun r => r.all (·.1)) &&
    triTdPairs.all (fun r => r.all (·.1)) &&
    triTdsPairs.all (fun r => r.all (·.1)) &&
    b8TsPairs.all (·.1) && b8TdPairs.all (·.1) && okSatDiff
  let nVs := 0 :: (vsPairs.map (·.2)) ++ [if 11 ≤ q then satSame else 0]
  let triTs := triTsPairs.map (fun r => r.map (·.2))
  let triTd := triTdPairs.map (fun r => r.map (·.2))
  let triTds := triTdsPairs.map (fun r => r.map (·.2))
  let b8Ts := b8TsPairs.map (·.2)
  let b8Td := b8TdPairs.map (·.2)
  let v88ts := if 16 ≤ q then satSame else 0
  let v88td := if 16 ≤ q then satDiff else 0
  (ok, (nVs, mkSym9 triTs b8Ts v88ts, mkSym9 triTd b8Td v88td, mkSym9 triTds b8Td v88td))

def checkChainChecked (q : Nat) (dens : Dens) : Nat → DPState → Bool
  | 0, _ => true
  | k + 1, st =>
      let p := stepDPChecked q dens st
      p.1 && chkState q st && checkChainChecked q dens k p.2

def checkQFast (q : Nat) : Bool := checkChainChecked q (densFor q) 9 initSt

private theorem prod_fst_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).1 = if c then a.1 else b.1 := by
  by_cases h : c <;> simp [h]

private theorem prod_snd_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).2 = if c then a.2 else b.2 := by
  by_cases h : c <;> simp [h]

private theorem list_all_congr {α : Type} : ∀ (l : List α) (f g : α → Bool),
    (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
      simp only [List.all_cons]
      rw [h x (List.mem_cons_self), list_all_congr xs f g (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem list_map_congr {α β : Type} : ∀ (l : List α) (f g : α → β),
    (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
      simp only [List.map_cons]
      rw [h x (List.mem_cons_self), list_map_congr xs f g (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem stepDPChecked_fst (q : Nat) (st : DPState) :
    (stepDPChecked q (densFor q) st).1 = chkStepScale q st := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  simp only [stepDPChecked, chkStepScale, List.all_map, Function.comp_def, prod_fst_ite]
  congr 7
  apply list_all_congr
  intro n hn
  rw [List.mem_range'] at hn
  by_cases hnq : n ≤ q
  · have hmin : n ≤ min q 10 := by omega
    simp [hnq, hmin]
  · have hmin : ¬ n ≤ min q 10 := by omega
    simp [hnq, hmin]

private theorem stepDPChecked_snd (q : Nat) (st : DPState) :
    (stepDPChecked q (densFor q) st).2 = stepDP q st := by
  rcases st with ⟨Vs, Vts, Vtd, VtdSat⟩
  simp only [stepDPChecked, stepDP, stepLayer, List.map_map, Function.comp_def, prod_snd_ite]

theorem checkChainChecked_eq (q : Nat) : ∀ (k : Nat) (st : DPState),
    checkChainChecked q (densFor q) k st = checkChainFrom q k st
  | 0, _ => rfl
  | k + 1, st => by
      unfold checkChainChecked checkChainFrom
      dsimp only
      rw [stepDPChecked_fst, stepDPChecked_snd, checkChainChecked_eq q k]

theorem checkQ_of_fast {q : Nat} (h : checkQFast q = true) : checkQ q = true := by
  unfold checkQFast at h
  rwa [checkChainChecked_eq] at h

end ShrincsGolfCandidate.RhoB2.CheckQ
