import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev dataStart : Nat := 0xfdef90
abbrev weightBase : Nat := 0xfdf084
abbrev waysBase : Nat := 0xfdf150

def rowAddress (sh : Shape) (k : Nat) : Nat := waysBase + 170 * sh.val + 34 * k

def halfAddress (sh : Shape) (k sum : Nat) : Nat := rowAddress sh k + 2 * sum

private def dataByte (address : Nat) : Byte :=
  verifyImage.data.getD (address - dataStart) 0#8

private def dataHalf (address : Nat) : Nat :=
  (dataByte address).toNat + 256 * (dataByte (address + 1)).toNat

private theorem weight_cert : ∀ sh : Shape, (dataByte (weightBase + sh.val)).toNat = weight sh := by
  decide +kernel

/-- On each reachable row, the compiled table supplies the count of suffixes
with the remaining sum, including zero counts for impossible suffixes. -/
private theorem ways_cert : ∀ sh : Shape, ∀ k : Fin 5, ∀ sum : Fin 17,
    k.val < width sh → sum.val ≤ weight sh →
    dataHalf (halfAddress sh k.val sum.val) = ways sh (k.val + 1) sum.val := by
  decide +kernel

theorem roByte (s : MachineState) (hr : RodataAt verifyImage s) (a : Nat)
    (hlo : dataStart ≤ a) (hhi : a < dataStart + 135271) :
    s.getByte (BitVec.ofNat 64 a) = dataByte a := by
  have hlen : verifyImage.data.length = 135271 := by
    simp only [verifyImage, verifyRodataBytes_length]
  have ha := hr (a - dataStart) (by omega)
  rw [dataBase_verify, show 0xfdef90 + (a - dataStart) = a by change dataStart + (a - dataStart) = a; omega] at ha
  exact ha

theorem load_weight (s : MachineState) (hr : RodataAt verifyImage s) (sh : Shape) :
    (s.getByte (BitVec.ofNat 64 (weightBase + sh.val))).toNat = weight sh := by
  have hs := sh.isLt
  rw [roByte s hr _ (by change 0xfdef90 ≤ 0xfdf084 + sh.val; omega)
    (by change 0xfdf084 + sh.val < 0xfdef90 + 135271; omega), weight_cert]

private theorem half_bytes (w : Word) (j : Nat) (hj : j < 4) :
    (extractHalfword w j).toNat =
      (extractByte w (2 * j)).toNat + 256 * (extractByte w (2 * j + 1)).toNat := by
  have eq (k : Nat) : (extractByte w k).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
    simp [extractByte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm k]
  rw [eq, eq]
  interval_cases j <;>
    simp [extractHalfword, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
    omega

private theorem byteParts (s : MachineState) (a : Nat) (ha : a + 8 ≤ MEMORY_BYTES)
    (he : a % 2 = 0) : let p := BitVec.ofNat 64 a
    (extractHalfword (s.getMem (alignToDword p)) (byteOffset p / 2)).toNat =
      (s.getByte p).toNat + 256 * (s.getByte (BitVec.ofNat 64 (a + 1))).toNat := by
  dsimp only
  have hap : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)
  have han : (BitVec.ofNat 64 (a + 1)).toNat = a + 1 :=
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)
  have hbase : alignToDword (BitVec.ofNat 64 a) = alignToDword (BitVec.ofNat 64 (a + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, hap, han]
    omega
  have hb : byteOffset (BitVec.ofNat 64 a) = a % 8 := by
    rw [byteOffset_eq, hap]
  have hb' : byteOffset (BitVec.ofNat 64 (a + 1)) = (a + 1) % 8 := by
    rw [byteOffset_eq, han]
  rw [half_bytes _ _ (by omega)]
  simp only [MachineState.getByte, ← hbase, hb, hb']
  rw [show 2 * (a % 8 / 2) = a % 8 by omega, show a % 8 + 1 = (a + 1) % 8 by omega]

theorem load_count (s : MachineState) (hr : RodataAt verifyImage s) (sh : Shape)
    (k sum : Nat) (hk : k < width sh) (hs : sum ≤ weight sh) :
    let p := BitVec.ofNat 64 (halfAddress sh k sum)
    LoadKind.fromWord .hu (s.getMem (alignToDword p)) (byteOffset p) =
      BitVec.ofNat 64 (ways sh (k + 1) sum) := by
  have hsh := sh.isLt
  have hw : width sh ≤ 5 := by fin_cases sh <;> decide
  have hm : weight sh ≤ 16 := by fin_cases sh <;> decide
  let a := halfAddress sh k sum
  have hlo : dataStart ≤ a := by dsimp [a, halfAddress, rowAddress, waysBase, dataStart]; omega
  have hhi : a + 8 < dataStart + 135271 := by dsimp [a, halfAddress, rowAddress, waysBase, dataStart]; omega
  have he : a % 2 = 0 := by dsimp [a, halfAddress, rowAddress, waysBase, dataStart]; omega
  change LoadKind.fromWord .hu _ _ = _
  apply BitVec.eq_of_toNat_eq
  simp only [LoadKind.fromWord, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h := byteParts s a (by change a + 8 ≤ 2 ^ 24; change a + 8 < 0xfdef90 + 135271 at hhi; omega) he
  rw [Nat.mod_eq_of_lt (by have := (extractHalfword
    (s.getMem (alignToDword (BitVec.ofNat 64 a))) (byteOffset (BitVec.ofNat 64 a) / 2)).isLt; omega)]
  rw [h, roByte s hr _ hlo (by omega), roByte s hr _ (by omega) (by omega)]
  change dataHalf a = _
  have hc := ways_cert sh ⟨k, by omega⟩ ⟨sum, by omega⟩ hk hs
  change dataHalf a = ways sh (k + 1) sum at hc
  rw [← hc, Nat.mod_eq_of_lt]
  unfold dataHalf
  have h₀ := (dataByte a).isLt
  have h₁ := (dataByte (a + 1)).isLt
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable
