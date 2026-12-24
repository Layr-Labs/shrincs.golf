import ShrincsGolfCandidate.Match.PairedGrossSimplex
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Reuse independent one-target rank summaries across different guest pairs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def independent (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  cond (separated l)
    (Nat.mul
      (materialize (left l) fun k =>
        fromBook (energy s rear) fun u => direct (energy 0 rear) (energy 1 rear) u (fun _ => 0) k)
      (materialize (right l) fun k =>
        fromBook (energy t rear) fun v => direct (energy 0 rear) (energy 1 rear) (fun _ => 0) v k))
    (Plans (choose l) fun p => sweep rear p l (record (energy s rear) (energy t rear) p))

theorem independent_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    independent rear s t l = lighter rear s t l := by
  simp only [independent,lighter,materialize_eq]

def fastClean (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  Nat.mul (direct (energy 0 rear) (energy 1 rear) (fun _ => 0) (fun _ => 0) (quiet l))
    (independent rear s t (loud l))

def fastActual (rear : Bool) (s t : Fin 2) (l : List Letter) :=
  materialize (arrange l) (fastClean rear s t)

def fastCode (rear : Bool) (s t : Fin 2) (l : List Letter) (m n : ℕ) (b : Bool) :=
  sumSub m b fun i c =>
    sumSub n c fun j d =>
      cond d 0 (fastActual rear s t (l.map (restrict i j)))

def fastMemo (rear : Bool) (s t : Fin 2) (b : Bool) (m n : ℕ) (l : List Letter) :=
  materialize (arrange (l.map (restrict m n))) fun k => fastCode rear s t k m n b

def fastAmount (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (l : List Guest) :=
  force (present l) fun v =>
  force (chosen false l) fun w =>
  cond (checkAt v w 0)
    (force (chosen true l) fun u =>
    cond (checkAt v u y)
      (force (pendingAt v w 0) fun m =>
       force (pendingAt v u y) fun n =>
       putAt (hitSum l 0) (hitSum l y) (fastMemo rear s t b m n (l.map (plain rear y)))) 0) 0

def fastGrid (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (cs : List Kind) :=
  run cs (fastAmount rear s t y b) []

def fastTwo (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (w : Batch) :=
  allBelow 3 fun i => allBelow (3-i) fun j => allBelow (3-i-j) fun z =>
    Nat.beq (fastGrid rear s t y b (jointLine 1 (i+1) (j+1) (j+1+z))) (read w true (i+1) (j+1) z)

theorem fastActual_eq (rear : Bool) (s t : Fin 2) (l : List Letter) :
    fastActual rear s t l = actual rear s t l := by
  simp only [fastActual,actual,fastClean,clean,independent_eq,materialize_eq]

theorem fastGrid_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (cs : List Kind) :
    fastGrid rear s t y b cs = grid rear s t y b cs := by
  have E : fastAmount rear s t y b = amount rear s t y b := by
    funext l
    simp only [fastAmount,amount,fastMemo,memo,materialize_eq,fastCode,code,fastActual_eq]
  rw [fastGrid,grid,E]

theorem fastTwo_eq (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (w : Batch) :
    fastTwo rear s t y b w = checkTwo rear s t y b w := by
  simp only [fastTwo,checkTwo,fastGrid_eq]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
