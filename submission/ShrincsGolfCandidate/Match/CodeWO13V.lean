import ShrincsGolfCandidate.Match.CodeWO13TSChkA
import ShrincsGolfCandidate.Match.CodeWO13TSChkB
import ShrincsGolfCandidate.Match.CodeWO13TSChkC
import ShrincsGolfCandidate.Match.CodeWTP
import ShrincsGolfCandidate.Match.CodeWP28bk
import ShrincsGolfCandidate.Match.CodeWP28bj
import ShrincsGolfCandidate.Match.CodeWPathFracTab
import ShrincsGolfCandidate.Match.CodeWTL
import ShrincsGolfCandidate.Match.CodeWPathCut
/-!
# `O13_min3` Leaf Table `V13_0`, `V13_1` & Shared Propagation (`CodeWO13V.lean`)

Precomputes and kernel-verifies the 29×9 packed 62-slot 275-bit leaf tables `V13_0` (`U = 16`)
and `V13_1` (`U = 32`) using `PWO13.TS_bb`, `PWO13.TS_1b`, `PWO13.TS_b1`, `PDW.MM.TS`, and `PWL.lu`,
and defines the shared Round 2..12 + Round 1 + Round 0 propagation programs used by
`CodeWO13PropA`, `CodeWO13PropB`, `CodeWO13PropC`, and `CodeWO13Prop`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 100000
set_option Elab.async false

namespace PWO13
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force1 force2 nth mp)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (ones)
open P512 (rnd)
open P512S (rl tss)
open P512E (ls rndE arr chT conv sumv bN eq3)
open PWE (KB KB28 JB28 wVal T0_0 T0_1 BS0 BS1 D_FRAC)

/-! ### Part 1: Weight tables, `O13B`, and fast leaf evaluator `v13One` -/

def w0L : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 4, 7, 11, 17, 25, 64]

def w1L : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 6, 9, 12, 17, 24, 34, 48, 64]

def a0L : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 18, 27, 48, 83, 131, 202, 302, 758, 1137, 1703, 2552, 3827, 5730, 8595, 12946, 19419, 29128, 43691, 65536]

def a1L : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 36, 54, 80, 120, 180, 269, 405, 607, 911, 1366, 2048, 3072, 4096, 6144, 9216, 12288, 17408, 24576, 34816, 49152, 65536]

def lsL : List ℕ := [0, 18, 6, 4, 3, 2, 2, 2, 0]

def wN (k u : ℕ) : ℕ :=
  if k = 0 then wVal D_FRAC T0_0 BS0 u else wVal D_FRAC T0_1 BS1 u

def wQ (k u : ℕ) : ℚ := (wN k u : ℚ) / 64

noncomputable def alphaN (k v : ℕ) : ℕ :=
  nth 0 (if k = 0 then a0L else a1L) v

def O13B : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43340811343652134250027660382770858386088303660105728, 91855447540238601069709551670275619120361356675514368, 188516559000016544148350299066711106670872093792403456, 375823948156070378466306631482349032631707282129813504, 729712272967369938124675340654008613287976444977217536, 1383013361105325461867444491736221424140712391691206656, 2563601736812713631625930065871233367308606591018729472, 4655409397153316538497894644674807194999964230211338240, 8294552638447210584968996596553416341055581800366080000, 14518653617675824404522083710237047586250088243573817344, 24995752349873308891229861317061516773306386804658667520, 42370918978498705865237760471880724166047190762318200832, 70785023647067356870969701690444276286944489280825720832, 116642727918820827731073762392770488167085845810943885312, 189737758107040842348933247152446261981626274631638843392, 304885674823185315420477922874669322294828012320094945280],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7980306817588401141436975610763527047058769779359744, 16883754677708375773482731515884370322054031565914112, 34632122473081756983303675508312530810196433817305088, 69074766450267701339549042392422309859935964549349376, 134296013774248541380499744034608472953420609816100864, 255051995981085413397661191264497930885944741136957440, 474035360059840740826454608253484320831239471792914432, 863580435425246265806721230785542230503129360696868864, 1544242218777477301615414875209637907885451884000968704, 2713875346073558520386826124423298430681988974013054976, 4692552749553264803396445749052465982384291553654865920, 7991100881076254101331601041760872350874253879385522176, 13414459092680405951591384585092824136378542696746188800, 22215856881312611373780698415298608383671723630100742144, 36324420651936561604089703409818895330725637975312433152, 58677896222313700725651128520856602305950194422423060480]]

noncomputable def o13B (k q : ℕ) : ℕ := nth 0 (nth [] O13B k) q

noncomputable def minN (a b : ℕ) : ℕ := if Nat.ble a b then a else b
noncomputable def minF (a b : ℕ) : ℕ := force a fun a => force b fun b => if Nat.ble a b then a else b

/-- Pack `n` 275-bit slots using Horner (`Nat.rec` + `force`). `packHorner n f 0 = pack 275 n f`. -/
noncomputable def packHorner (n : ℕ) (f : ℕ → ℕ) (acc : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun m ih acc => force acc fun acc => ih (Nat.add (Nat.shiftLeft acc 275) (f m))) n acc

/-- Pad 51-slot 275-bit downwards vector on the low side by 11 copies of slot 0 (`u = 50`). -/
noncomputable def pad11_dn (W maskW ones11 z : ℕ) : ℕ :=
  force z fun z => Nat.add (Nat.shiftLeft z (Nat.mul 11 W)) (Nat.mul (Nat.land z maskW) ones11)

/-- Pad 51-slot 313-bit upwards vector on the high side by 15 copies of slot 50 (`u = 50`). -/
noncomputable def pad15_up (W ones15 x : ℕ) : ℕ :=
  force x fun x => Nat.add x (Nat.shiftLeft (Nat.mul (Nat.shiftRight x (Nat.mul 50 W)) ones15) (Nat.mul 51 W))

/-- Fast kernel evaluator for one `(s, a)` cell of `V13_k` (packed 62-slot 275-bit downwards + `pad11_dn`). -/
noncomputable def v13One (wL aL : List ℕ) (s a mask256 mask64 add99 msk99 mask275 ones11 : ℕ) : ℕ :=
  let sRowTS := nth [] PDW.MM.TS s
  let sRowBB := nth [] TS_bb s
  let sRow1B := nth [] TS_1b s
  let sRowB1 := nth [] TS_b1 s
  let shTS := Nat.mul 256 (Nat.sub (minN s 8) a)
  let sh64 := Nat.mul 64 a
  let isA8 := Nat.beq a 8
  let isA4 := Nat.ble a 4
  let acc := sumv s fun x' =>
    let x := Nat.succ x'
    let zMax := Nat.sub s x
    if Nat.ble x zMax then
      let lux := nth 0 PWL.lu x
      let lx := nth 0 lsL (minN x 8)
      let xRowTS := nth [] sRowTS x
      let xRowBB := nth [] sRowBB x
      let xRow1B := nth [] sRow1B x
      let xRowB1 := nth [] sRowB1 x
      Nat.mul lux (sumv (Nat.succ (Nat.sub zMax x)) fun j =>
        let z := Nat.add x j
        force (Nat.land (Nat.shiftRight (nth 0 xRowTS j) shTS) mask256) fun t11 =>
        if Nat.beq t11 0 then 0 else
        let luz := nth 0 PWL.lu z
        let lz := nth 0 lsL (minN z 8)
        if isA8 then
          Nat.mul luz (packHorner 51 (fun m =>
            let u := Nat.sub 50 m
            let v1 := minN (Nat.add u lx) 50
            let v2 := minN (Nat.add u lz) 50
            let w1 := Nat.shiftLeft (nth 0 wL v1) 10
            let w2 := Nat.shiftLeft (nth 0 wL v2) 10
            if Nat.beq w1 0 then 0 else if Nat.beq w2 0 then 0 else
            Nat.mul (Nat.mul w1 w2) t11) 0)
        else if isA4 then
          force (Nat.land (Nat.shiftRight (nth 0 xRowBB j) sh64) mask64) fun tbb =>
          force (Nat.land (Nat.shiftRight (nth 0 xRow1B j) sh64) mask64) fun t1b =>
          force (Nat.land (Nat.shiftRight (nth 0 xRowB1 j) sh64) mask64) fun tb1 =>
          Nat.mul luz (packHorner 51 (fun m =>
            let u := Nat.sub 50 m
            let v1 := minN (Nat.add u lx) 50
            let v2 := minN (Nat.add u lz) 50
            let w1h := Nat.shiftLeft (nth 0 wL (minN (Nat.add v1 11) 50)) 10
            let w2h := Nat.shiftLeft (nth 0 wL (minN (Nat.add v2 11) 50)) 10
            if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else
            let m0 := Nat.mul (Nat.mul w1h w2h) t11
            let a1 := nth 0 aL v1
            let a2 := nth 0 aL v2
            let cbb := Nat.mul (Nat.mul a1 a2) tbb
            let c1b := Nat.mul (Nat.mul w1h a2) t1b
            let cb1 := Nat.mul (Nat.mul a1 w2h) tb1
            minF (minF m0 cbb) (minF c1b cb1)) 0)
        else
          Nat.mul luz (packHorner 51 (fun m =>
            let u := Nat.sub 50 m
            let v1 := minN (Nat.add u lx) 50
            let v2 := minN (Nat.add u lz) 50
            let w1h := Nat.shiftLeft (nth 0 wL (minN (Nat.add v1 11) 50)) 10
            let w2h := Nat.shiftLeft (nth 0 wL (minN (Nat.add v2 11) 50)) 10
            if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else
            Nat.mul (Nat.mul w1h w2h) t11) 0))
    else 0
  force acc fun acc =>
  force (Nat.land (Nat.shiftRight (Nat.add acc add99) 99) msk99) fun q51 =>
  pad11_dn 275 mask275 ones11 q51

noncomputable def alN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => cond (f i) ih false) n

/-- Check rows `s ∈ [sLo, sLo + n)` of a precomputed `V13` table against `v13One`. -/
noncomputable def v13CheckRange (wL aL : List ℕ) (V : List (List ℕ)) (sLo n : ℕ) : Bool :=
  force (Nat.sub (Nat.shiftLeft 1 256) 1) fun mask256 =>
  force (Nat.sub (Nat.shiftLeft 1 64) 1) fun mask64 =>
  force (Nat.sub (Nat.shiftLeft 1 275) 1) fun mask275 =>
  force (ones 275 11) fun ones11 =>
  force (ones 275 51) fun ones51 =>
  force (Nat.mul ones51 (Nat.sub (Nat.shiftLeft 1 99) 1)) fun add99 =>
  force (Nat.mul ones51 (Nat.sub (Nat.shiftLeft 1 176) 1)) fun msk99 =>
    alN n fun ds =>
      let s := Nat.add sLo ds
      let row := nth [] V s
      alN (Nat.succ (minN s 8)) fun a =>
        Nat.beq (nth 0 row a) (v13One wL aL s a mask256 mask64 add99 msk99 mask275 ones11)

/-! ### Part 3: Fast native elaborators `v13%` and `o13Mid6%` -/

section ElabHelpers
open Lean Elab Term Meta

private def rdNatE (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | _ =>
    match ← whnf e with
    | .lit (.natVal n) => return n
    | _ =>
      match ← reduce e with
      | .lit (.natVal n) => return n
      | _ => throwError "expected nat"

private def rdListE {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let mut cur := e; let mut acc : Array α := #[]
  while true do
    match (← whnf cur).getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, h, t]) => acc := acc.push (← f h); cur := t
    | _ => throwError "expected list"
  return acc.toList

private def rdTab3E (n : Name) : MetaM (List (List (List Nat))) := do
  let some ci := (← getEnv).find? n | throwError "missing {n}"
  rdListE (rdListE (rdListE rdNatE)) ci.value!

private def get3F (T : List (List (List Nat))) (a b c : Nat) : Nat := ((T.getD a []).getD b []).getD c 0
private def ts64F (T : List (List (List Nat))) (s x j a : Nat) : Nat := (get3F T s x j >>> (64 * a)) &&& ((1 <<< 64) - 1)
private def tssF (T : List (List (List Nat))) (s x j b : Nat) : Nat := (get3F T s x j >>> (256 * b)) &&& ((1 <<< 256) - 1)
private def onesF (W n : Nat) : Nat := ((1 <<< (W * n)) - 1) / ((1 <<< W) - 1)
private def pad11DnF (W maskW ones11 z : Nat) : Nat := (z <<< (11 * W)) + (z &&& maskW) * ones11
private def pkDF (W n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + (f (n - 1 - j) <<< (W * j))) 0

private def computeV13 (k : Nat) : MetaM (List (List Nat)) := do
  let tsL ← rdTab3E ``PDW.MM.TS
  let luA := PWL.lu.toArray
  let wA := (if k == 0 then w0L else w1L).toArray
  let aA := (if k == 0 then a0L else a1L).toArray
  let lsA := lsL.toArray
  let mask275 := (1 <<< 275) - 1
  let ones11 := onesF 275 11
  return (List.range 29).map fun s =>
    (List.range (min s 8 + 1)).map fun a =>
      let pk := pkDF 275 51 fun u =>
        let acc := (List.range (s + 1)).foldl (fun a1 x =>
          if x == 0 then a1 else
          (List.range (s + 1)).foldl (fun a2 z =>
            if x ≤ z && x + z ≤ s then
              let v1 := min (u + lsA[min x 8]!) 50
              let v2 := min (u + lsA[min z 8]!) 50
              let t11 := tssF tsL s x (z - x) (min s 8 - a)
              let term :=
                if a == 8 then (wA[v1]! * 1024) * (wA[v2]! * 1024) * t11
                else
                  let w1h := wA[min (v1 + 11) 50]! * 1024
                  let w2h := wA[min (v2 + 11) 50]! * 1024
                  let m := w1h * w2h * t11
                  if a < 5 then
                    let j := z - x
                    let cbb := aA[v1]! * aA[v2]! * ts64F TS_bb s x j a
                    let c1b := w1h * aA[v2]! * ts64F TS_1b s x j a
                    let cb1 := aA[v1]! * w2h * ts64F TS_b1 s x j a
                    min (min m cbb) (min c1b cb1)
                  else m
              a2 + luA[x]! * luA[z]! * term
            else a2) a1) 0
        (acc + (1 <<< 99) - 1) >>> 99
      pad11DnF 275 mask275 ones11 pk

private def binLF (q : Nat) : Array (Array Nat) :=
  (Array.range (q + 1)).map fun n => (Array.range (n + 1)).map fun k => Nat.choose n k * (7 ^ (n - k))

private def rndMidF (q : Nat) (bin : Array (Array Nat)) (rd : Nat → Nat)
    (KB_arr : Array (Array (Array Nat))) (V : Array (Array (Array Nat))) : Array (Array (Array Nat)) :=
  let lay : Array (Array (Array Nat)) := (Array.range (q + 1)).map fun o =>
    let mx := min (q - o) 8
    (Array.range (mx + 1)).map fun x =>
      (Array.range (q - o - x + 1)).map fun j =>
        (Array.range (o + 1)).foldl (fun acc k => acc + (bin[o]!)[k]! * ((V[x]!)[j]!)[k]!) 0
  let mc := min q 8
  (Array.range (mc + 1)).map fun c =>
    (Array.range (q - c + 1)).map fun b =>
      let s := c + b
      (Array.range (q - s + 1)).map fun h =>
        let o := q - s - h
        let lo := lay[o]!
        let tot := (Array.range (s + 1)).foldl (fun acc x =>
          let cx := min x 8; let dx := x - cx
          let inner := (Array.range (h + 1)).foldl (fun a2 j => a2 + (bin[h]!)[j]! * (lo[cx]!)[dx + j]!) 0
          acc + ((KB_arr[s]!)[c]!)[x]! * inner) 0
        rd tot

def computeMid6 (k q : Nat) : MetaM (List (List (List Nat))) := do
  let v13 ← computeV13 k
  let v13A := v13.toArray.map (·.toArray)
  let kbL ← rdTab3E ``PWE.KB
  let KB_arr := kbL.toArray.map fun a => a.toArray.map fun b => b.toArray
  let mask275 := (1 <<< 275) - 1
  let mask51_275 := (1 <<< (51 * 275)) - 1
  let ones11_275 := onesF 275 11
  let ones51_275 := onesF 275 51
  let bin := binLF q
  let shM := 3 * q + 24
  let addM := ones51_275 * ((1 <<< shM) - 1)
  let mskM := ones51_275 * ((1 <<< (275 - shM)) - 1)
  let rdM (z : Nat) : Nat :=
    let y := (z >>> (11 * 275)) &&& mask51_275
    let q51 := ((y + addM) >>> shM) &&& mskM
    pad11DnF 275 mask275 ones11_275 q51
  let mut V : Array (Array (Array Nat)) :=
    (Array.range (min q 8 + 1)).map fun c =>
      (Array.range (q - c + 1)).map fun b =>
        let val := (v13A[c + b]!)[c]!
        (Array.range (q - c - b + 1)).map fun _ => val
  for _ in [:6] do
    V := rndMidF q bin rdM KB_arr V
  return (V.map fun a => (a.map (·.toList)).toList).toList

end ElabHelpers
end PWO13

open Lean Elab Term in
elab "v13%" k:num : term => do
  let T ← PWO13.computeV13 k.getNat
  let nat := Lean.mkConst ``Nat
  let l1 := P512E.ltE nat
  return P512E.lsE l1 <| T.map fun row => P512E.lsE nat <| row.map MeanWGen.big

open Lean Elab Term in
elab "o13Mid6%" k:num q:num : term => do
  let T ← PWO13.computeMid6 k.getNat q.getNat
  let nat := Lean.mkConst ``Nat
  let l1 := P512E.ltE nat
  let l2 := P512E.ltE l1
  return P512E.lsE l2 <| T.map fun a => P512E.lsE l1 <| a.map fun b => P512E.lsE nat <| b.map MeanWGen.big

namespace PWO13
open ShrincsGolfCandidate.M167_2832.SplitFast (force force1 force2 nth mp)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (ones)
open P512 (rnd)
open P512S (rl)
open P512E (rndE arr chT conv sumv bN eq3)
open PWE (KB KB28 JB28)

noncomputable def V13_0 : List (List ℕ) := v13% 0
noncomputable def V13_1 : List (List ℕ) := v13% 1

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_0_a : v13CheckRange w0L a0L V13_0 0 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_0_b : v13CheckRange w0L a0L V13_0 16 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_0_c : v13CheckRange w0L a0L V13_0 23 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_1_a : v13CheckRange w1L a1L V13_1 0 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_1_b : v13CheckRange w1L a1L V13_1 16 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13_1_c : v13CheckRange w1L a1L V13_1 23 6 = true := by decide +kernel

/-! ### Part 4: Shared Round 2..12 + Round 1 + Round 0 propagation programs -/

noncomputable def rdRevMid (W q maskW mask51 ones11 addM mskM z : ℕ) : ℕ :=
  force z fun z =>
  force (Nat.land (Nat.shiftRight z (Nat.mul 11 W)) mask51) fun y =>
  let sh := Nat.add (Nat.mul 3 q) 24
  let q51 := Nat.land (Nat.shiftRight (Nat.add y addM) sh) mskM
  pad11_dn W maskW ones11 q51

noncomputable def iterMid (q : ℕ) (bin : List (List ℕ)) (rd : ℕ → ℕ) (K : List (List (List ℕ))) :
    ℕ → List (List (List ℕ)) → (List (List (List ℕ)) → ℕ) → ℕ
  | 0, V, k => k V
  | n + 1, V, k => rnd q bin rd K V fun V' => iterMid q bin rd K n V' k

noncomputable def cvRev (mask275 ones15 : ℕ) (V : List (List (List ℕ))) : List (List (List ℕ)) :=
  mp (mp (mp fun z => pad15_up 313 ones15 (conv 313 275 mask275 51 (Nat.shiftRight z (Nat.mul 11 275))))) V

noncomputable def rdRevE1 (q mask51 ones15 addE mskE z : ℕ) : ℕ :=
  force z fun z =>
  force (Nat.land (Nat.shiftRight z (Nat.mul 15 313)) mask51) fun y =>
  let sh := Nat.add (Nat.mul 4 q) 32
  let q51 := Nat.land (Nat.shiftRight (Nat.add y addE) sh) mskE
  pad15_up 313 ones15 q51

noncomputable def rdRevE0 (q mask313 z : ℕ) : ℕ :=
  force z fun z =>
  let sh := Nat.add (Nat.mul 4 q) 32
  let s15 := Nat.land (Nat.shiftRight z (Nat.mul 15 313)) mask313
  Nat.shiftRight (Nat.add s15 (Nat.sub (Nat.shiftLeft 1 sh) 1)) sh

noncomputable def startO13 (C : List (List ℕ)) (q bW cW : ℕ) (R0 : List (List (List ℕ))) : ℕ :=
  let cq := nth [] C q
  sumv (Nat.succ q) fun h =>
    let ch := nth 0 cq h
    let bh := Nat.pow bW h
    let rh := nth [] R0 h
    let cqh := nth [] C (Nat.sub q h)
    Nat.mul (Nat.mul ch bh) (sumv (Nat.succ (Nat.sub q h)) fun o =>
      Nat.mul (Nat.mul (nth 0 cqh o) (Nat.pow cW o)) (nth 0 (nth [] rh o) 0))

noncomputable def o13Init (V13 : List (List ℕ)) (q : ℕ) : List (List (List ℕ)) :=
  rl (Nat.succ (min q 8)) fun c => rl (Nat.succ (Nat.sub q c)) fun b =>
    let val := nth 0 (nth [] V13 (Nat.add c b)) c
    rl (Nat.succ (Nat.sub (Nat.sub q c) b)) fun _ => val

/-- Full 11 middle rounds + Round 1 + Round 0 + start check for `(k, q)`. -/
noncomputable def o13RunQ (k q : ℕ) : ℕ :=
  force2 (chT q) fun C =>
  force2 (P512.binL q) fun bin =>
  force (Nat.sub (Nat.shiftLeft 1 275) 1) fun mask275 =>
  force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 275)) 1) fun mask51_275 =>
  force (ones 275 11) fun ones11_275 =>
  force (ones 275 51) fun ones51_275 =>
  force (Nat.sub (Nat.shiftLeft 1 313) 1) fun mask313 =>
  force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 313)) 1) fun mask51_313 =>
  force (ones 313 15) fun ones15_313 =>
  force (ones 313 51) fun ones51_313 =>
  let shM := Nat.add (Nat.mul 3 q) 24
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 shM) 1)) fun addM =>
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 275 shM)) 1)) fun mskM =>
  let shE := Nat.add (Nat.mul 4 q) 32
  force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 shE) 1)) fun addE =>
  force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 313 shE)) 1)) fun mskE =>
  let V13 := if Nat.beq k 0 then V13_0 else V13_1
  let bW := if Nat.beq k 0 then 7 else 15
  let cW := if Nat.beq k 0 then 8 else 16
  let U := if Nat.beq k 0 then 16 else 32
  force3 (o13Init V13 q) fun V0 =>
  iterMid q bin (rdRevMid 275 q mask275 mask51_275 ones11_275 addM mskM) KB 11 V0 fun Vm =>
  force3 (cvRev mask275 ones15_313 Vm) fun V1 =>
  rndE (rdRevE1 q mask51_313 ones15_313 addE mskE) q 14 2 14 1 KB28 V1 fun R1 =>
  force3 (arr q R1) fun V0' =>
  rndE (rdRevE0 q mask313) q 12 4 12 3 JB28 V0' fun R0 =>
  let st := startO13 C q bW cW R0
  if Nat.ble (Nat.shiftLeft st 155) (Nat.mul (o13B k q) (Nat.pow U q)) then 1 else 0

/-- First 6 middle rounds from `o13Init`, checking equality against midpoint table `M`. -/
noncomputable def o13Half1 (k q : ℕ) (M : List (List (List ℕ))) : ℕ :=
  force2 (P512.binL q) fun bin =>
  force (Nat.sub (Nat.shiftLeft 1 275) 1) fun mask275 =>
  force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 275)) 1) fun mask51_275 =>
  force (ones 275 11) fun ones11_275 =>
  force (ones 275 51) fun ones51_275 =>
  let shM := Nat.add (Nat.mul 3 q) 24
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 shM) 1)) fun addM =>
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 275 shM)) 1)) fun mskM =>
  let V13 := if Nat.beq k 0 then V13_0 else V13_1
  force3 (o13Init V13 q) fun V0 =>
  iterMid q bin (rdRevMid 275 q mask275 mask51_275 ones11_275 addM mskM) KB 6 V0 fun R =>
  bN (eq3 R M)

/-- Remaining 5 middle rounds from midpoint table `M` + Round 1 + Round 0 + start check. -/
noncomputable def o13Half2 (k q : ℕ) (M : List (List (List ℕ))) : ℕ :=
  force2 (chT q) fun C =>
  force2 (P512.binL q) fun bin =>
  force (Nat.sub (Nat.shiftLeft 1 275) 1) fun mask275 =>
  force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 275)) 1) fun mask51_275 =>
  force (ones 275 11) fun ones11_275 =>
  force (ones 275 51) fun ones51_275 =>
  force (Nat.sub (Nat.shiftLeft 1 313) 1) fun mask313 =>
  force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 313)) 1) fun mask51_313 =>
  force (ones 313 15) fun ones15_313 =>
  force (ones 313 51) fun ones51_313 =>
  let shM := Nat.add (Nat.mul 3 q) 24
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 shM) 1)) fun addM =>
  force (Nat.mul ones51_275 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 275 shM)) 1)) fun mskM =>
  let shE := Nat.add (Nat.mul 4 q) 32
  force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 shE) 1)) fun addE =>
  force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 313 shE)) 1)) fun mskE =>
  let bW := if Nat.beq k 0 then 7 else 15
  let cW := if Nat.beq k 0 then 8 else 16
  let U := if Nat.beq k 0 then 16 else 32
  iterMid q bin (rdRevMid 275 q mask275 mask51_275 ones11_275 addM mskM) KB 5 M fun Vm =>
  force3 (cvRev mask275 ones15_313 Vm) fun V1 =>
  rndE (rdRevE1 q mask51_313 ones15_313 addE mskE) q 14 2 14 1 KB28 V1 fun R1 =>
  force3 (arr q R1) fun V0' =>
  rndE (rdRevE0 q mask313) q 12 4 12 3 JB28 V0' fun R0 =>
  let st := startO13 C q bW cW R0
  if Nat.ble (Nat.shiftLeft st 155) (Nat.mul (o13B k q) (Nat.pow U q)) then 1 else 0

end PWO13
