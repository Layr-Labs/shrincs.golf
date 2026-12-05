import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalData

/-!
# EXT-16 · `GTKernel2899`: kernel evaluation of guard-top excess `Num(n)` (`9L5`: `Fin 4`, `20 x 115 = 2300`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

def Pk (j c : Nat) : Nat := BgsLocal.tbLit.P j (min c 10)
def Qk45 : Nat := BgsLocal.tbLit.Q 4 5
def Qk50 : Nat := BgsLocal.tbLit.Q 5 0

def dblN (P : Nat) (l : List Nat) : List Nat := l ++ l.map (fun M => M &&& P)

def M4L (d : Nat → Nat) : List Nat :=
  dblN (Pk 3 (d 3)) (dblN (Pk 2 (d 2)) (dblN (Pk 1 (d 1)) (dblN (Pk 0 (d 0)) [BgsLocal.tbLit.ones])))

def U4L : List (List Nat) :=
  let step (j : Nat) (L : List (List Nat)) : List (List Nat) := L ++ L.map (fun s => j :: s)
  step 3 (step 2 (step 1 (step 0 [[]])))

def sgnL : List Int := U4L.map fun s => (-1 : Int) ^ s.length
def notMemL : List (List Bool) :=
  (List.range 16).map fun m => (List.range 5).map fun b => !(U4L.getD m []).contains b

def tkKm (n : Nat) (d : Nat → Nat) : Int :=
  if d 5 ≠ 0 then 0
  else
    let ms := M4L d
    (List.range 16).foldl (fun acc m =>
      let sg := sgnL.getD m 1
      let f7 := BgsLocal.pop (ms.getD m 0 &&& Qk45)
      if f7 = 0 then acc else
      let nm := notMemL.getD m []
      let dU := (List.range 5).foldl (fun dacc b =>
        if nm.getD b false then
          dacc + 2 ^ (4 - b) * BgsLocal.pop (ms.getD (m % 2 ^ b) 0)
        else dacc) 0
      acc + sg * (f7 : Int) * (dU : Int) ^ (n - 1)) 0

def dKD (x : Nat) (i : Nat) : Nat := (x >>> (4 * i)) % 16

def numKm (n : Nat) (xs : List Nat) : Int := (xs.map fun x => tkKm n (dKD x)).sum
def kdChunk (c : Nat) : List Nat := List.take 115 (List.drop (115 * c) BgsLocal.KD)
def numVec (xs : List Nat) : List Int := (List.range 10).map (fun i => numKm (i + 1) xs)

theorem KD_length : BgsLocal.KD.length = 2300 := by
  have h := congrArg List.length BgsLocal.KD_rank
  rw [List.length_map, BgsLocal.keptList_length] at h
  exact h

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
