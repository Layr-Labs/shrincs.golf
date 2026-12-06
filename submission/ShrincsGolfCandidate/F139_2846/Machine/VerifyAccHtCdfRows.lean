import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdf
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdf
open private verifyDataChunks from ShrincsGolfCandidate.F139_2846.Machine.Images

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev dataBase : Nat := 0xfdef90
abbrev rowsBase : Nat := 0xfdf460
abbrev entriesBase : Nat := 0xfdffe0

private def chunkSlice (chunks : List Nat) (off size : Nat) : Nat :=
  let low := (chunks[0]?.getD 0) >>> (8 * off)
  let high := (chunks[1]?.getD 0) <<< (8 * (64 - off))
  (low + high) % 2 ^ (8 * size)

/-- Read a little-endian slice from the packed verifier image. The CDF
    metadata and entries contain at most 16 bytes, spanning at most two chunks. -/
def imageNat (addr size : Nat) : Nat :=
  let index := addr - dataBase
  chunkSlice (verifyDataChunks.toList.drop (index / 64)) (index % 64) size

/-- Advance through the image chunks during a row check. -/
private def checkEntries (w k size : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | n + 1, i, off, chunks =>
    decide ((chunkSlice chunks off size : Int) = closedCount w k (i + 1)) &&
      checkEntries w k size n (i + 1) ((off + size) % 64) (chunks.drop ((off + size) / 64))

private theorem checkEntries_spec (chunks : List Nat) (w k size n : Nat) (i a : Nat)
    (h : checkEntries w k size n i (a % 64) (chunks.drop (a / 64)) = true) :
    ∀ j < n,
      (chunkSlice (chunks.drop ((a + j * size) / 64)) ((a + j * size) % 64) size : Int) =
        closedCount w k (i + j + 1) := by
  induction n generalizing i a with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using h.1
    | succ j =>
      have hm : (a % 64 + size) % 64 = (a + size) % 64 := by omega
      have hd : (chunks.drop (a / 64)).drop ((a % 64 + size) / 64) =
          chunks.drop ((a + size) / 64) := by
        rw [List.drop_drop, show (a / 64 + (a % 64 + size) / 64) = (a + size) / 64 by omega]
      have hnext := h.2
      rw [hm, hd] at hnext
      have he := ih (i + 1) (a + size) hnext j (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he

def rowAddress (l : Fin 4) (k : Nat) : Nat := rowsBase + 736 * l.val + 32 * k

def offset (l : Fin 4) (k : Nat) : Nat := imageNat (rowAddress l k) 4
def first (l : Fin 4) (k : Nat) : Nat := imageNat (rowAddress l k + 4) 4
def size (l : Fin 4) (k : Nat) : Nat := imageNat (rowAddress l k + 8) 4
def total (l : Fin 4) (k : Nat) : Nat := imageNat (rowAddress l k + 16) 16

def maximum (l : Fin 4) (k : Nat) : Nat := k * (htW l - 1)
def lowerBound (l : Fin 4) (k : Nat) : Nat :=
  htTargetSum l - ((htL l - k) * (htW l - 1) + 1)
def upperBound (l : Fin 4) (k : Nat) : Nat := min (htTargetSum l) (maximum l k - 1)

def firstIndex (l : Fin 4) (k : Nat) : Nat :=
  min (lowerBound l k) (maximum l k - 1 - upperBound l k)
def lastIndex (l : Fin 4) (k : Nat) : Nat :=
  min (max (upperBound l k) (maximum l k - 1 - lowerBound l k)) ((maximum l k - 1) / 2)

def entryAddress (l : Fin 4) (k i : Nat) : Nat :=
  entriesBase + offset l k + (i - first l k) * size l k

def entry (l : Fin 4) (k i : Nat) : Nat :=
  imageNat (entryAddress l k i) (size l k)

def rowChecks (l : Fin 4) (k : Nat) : Bool :=
  let first := firstIndex l k
  let last := lastIndex l k
  let offset := offset l k
  let size := size l k
  decide (0 < size ∧ size ≤ 16 ∧ first ≤ last ∧
     entriesBase + offset + (last - first + 1) * size + 16 ≤ 0xfffff7) &&
  decide (VerifyAccHtCdfRows.first l k = first) &&
  decide (total l k = htW l ^ k) &&
  (let a := entriesBase + offset - dataBase
   checkEntries (htW l) k size (last - first + 1) first (a % 64)
     (verifyDataChunks.toList.drop (a / 64)))

theorem row_spec_of_check (l : Fin 4) (k : Nat) (h : rowChecks l k = true) :
    (0 < size l k ∧ size l k ≤ 16 ∧ firstIndex l k ≤ lastIndex l k ∧
      entriesBase + offset l k + (lastIndex l k - firstIndex l k + 1) * size l k + 16 ≤
        0xfffff7) ∧ first l k = firstIndex l k ∧ total l k = htW l ^ k ∧
    ∀ i, firstIndex l k ≤ i → i ≤ lastIndex l k →
      (entry l k i : Int) = closedCount (htW l) k (i + 1) := by
  simp only [rowChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmeta, hfirst⟩, htotal⟩, hentries⟩ := h
  refine ⟨hmeta, hfirst, htotal, fun i h₀ h₁ => ?_⟩
  have he := checkEntries_spec verifyDataChunks.toList (htW l) k (size l k) _
    (firstIndex l k) (entriesBase + offset l k - dataBase) hentries
      (i - firstIndex l k) (by omega)
  have ha : entriesBase + offset l k - dataBase + (i - firstIndex l k) * size l k =
      entryAddress l k i - dataBase := by
    rw [entryAddress, hfirst]
    have hb : dataBase ≤ entriesBase := by decide
    omega
  rw [ha, Nat.add_sub_of_le h₀] at he
  exact he

/-- An in-range input indexes either its own bound or the reflected bound. -/
theorem index_bounds (l : Fin 4) (k b : Nat)
    (hlo : lowerBound l k ≤ b) (hhi : b ≤ upperBound l k) :
    let i := min b (maximum l k - 1 - b)
    firstIndex l k ≤ i ∧ i ≤ lastIndex l k := by
  dsimp only [firstIndex, lastIndex]
  have hhi' := Nat.le_trans hhi (Nat.min_le_right ..)
  constructor
  · exact Nat.le_min.mpr ⟨(Nat.min_le_left ..).trans hlo,
      (Nat.min_le_right ..).trans (Nat.sub_le_sub_left hhi _)⟩
  · apply Nat.le_min.mpr
    constructor
    · exact Nat.le_trans (Nat.min_le_left ..) (hhi.trans (Nat.le_max_left ..))
    · have hsum : b + (maximum l k - 1 - b) = maximum l k - 1 := Nat.add_sub_of_le hhi'
      have h₀ := Nat.min_le_left b (maximum l k - 1 - b)
      have h₁ := Nat.min_le_right b (maximum l k - 1 - b)
      omega

/-- Model the inclusive bound of the image lookup, including zero and full rows. -/
def lookup (l : Fin 4) (k : Nat) (b : Int) : Nat :=
  if b < 0 then 0
  else if maximum l k ≤ b.toNat then total l k
  else
    let i := min b.toNat (maximum l k - 1 - b.toNat)
    if i = b.toNat then entry l k i else total l k - entry l k i

theorem lookup_eq_cumulative_of_check (l : Fin 4) (k : Nat) (b : Int)
    (hk : 0 < k) (hCheck : rowChecks l k = true) (hlo : lowerBound l k ≤ b.toNat)
    (hhi : b.toNat ≤ htTargetSum l) :
    lookup l k b = VerifyAccHtUnrank.cumulative (htW l) (htTargetSum l) k (b + 1).toNat := by
  obtain ⟨_, _, htotal, hentry⟩ := row_spec_of_check l k hCheck
  by_cases hn : b < 0
  · have hb : (b + 1).toNat = 0 := by omega
    simp [lookup, hn, hb, VerifyAccHtUnrank.cumulative]
  have hb : (b + 1).toNat = b.toNat + 1 := by omega
  rw [lookup, if_neg hn, hb, ← count_eq_cumulative _ _ _ _ (by omega)]
  by_cases hm : maximum l k ≤ b.toNat
  · rw [if_pos hm, htotal, count_full _ _ _ (by simpa only [maximum] using Nat.lt_succ_of_le hm)]
  rw [if_neg hm]
  let i := min b.toNat (maximum l k - 1 - b.toNat)
  have hib : i ≤ b.toNat := Nat.min_le_left ..
  obtain ⟨hi₀, hi₁⟩ := index_bounds l k b.toNat hlo (Nat.le_min.mpr ⟨hhi, by omega⟩)
  have he := hentry i hi₀ hi₁
  rw [closedCount_eq _ (htTargetSum l) _ _ hk (by omega),
    ← count_eq_cumulative _ _ _ _ (by omega)] at he
  have hi : entry l k i = count (htW l) k (i + 1) := Int.ofNat_inj.mp he
  change (if i = b.toNat then entry l k i else total l k - entry l k i) = _
  split
  · rename_i h
    simpa only [h] using hi
  · rename_i h
    have hir : i = maximum l k - 1 - b.toNat := by
      by_cases hh : b.toNat ≤ maximum l k - 1 - b.toNat
      · exact (h (Nat.min_eq_left hh)).elim
      · exact Nat.min_eq_right (by omega)
    have hm' : b.toNat < k * (htW l - 1) := by simpa only [maximum] using Nat.lt_of_not_ge hm
    have hi' : i + 1 = k * (htW l - 1) + 1 - (b.toNat + 1) := by
      unfold maximum at hir
      omega
    rw [htotal, hi, hi']
    exact (count_reflect _ _ (b.toNat + 1) (by omega)).symm

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
