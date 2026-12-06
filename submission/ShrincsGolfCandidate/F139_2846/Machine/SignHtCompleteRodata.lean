import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorialPrepare

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRodata

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame (chooseAddress)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame (ParametersAt widthAddr lengthAddr weightAddr)

open private signDataChunks from ShrincsGolfCandidate.F139_2846.Machine.Images

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev imageByte (off : Nat) : Byte :=
  BitVec.ofNat 8 ((signDataChunks[off / 64]?.getD 0) >>> (8 * (off % 64)))

abbrev imageWord (k : Nat) : Word :=
  BitVec.ofNat 64 ((signDataChunks[k / 8]?.getD 0) >>> (64 * (k % 8)))

theorem byte {s : MachineState} (h : RodataAt signImage s) (off : Nat) (ho : off < 2264) :
    s.getByte (BitVec.ofNat 64 (0xfff720 + off)) = imageByte off := by
  have hh := h off (by simpa only [signImage, signRodataBytes_length] using ho)
  rw [dataBase_sign] at hh
  simpa only [signImage, signRodataBytes, List.getD, List.getElem?_map, List.getElem?_range ho,
    Option.map_some, Option.getD_some] using hh

private theorem imageWord_byte (k j : Nat) (hj : j < 8) :
    (imageWord k).extractLsb' (8 * j) 8 = imageByte (8 * k + j) := by
  have hd : (8 * k + j) / 64 = k / 8 := by omega
  have hm : (8 * k + j) % 64 = 8 * (k % 8) + j := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [imageWord, imageByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hi, hd, hm, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  have hbit' : 8 * j + i < 64 := by omega
  simp only [hbit', decide_true, Bool.true_and]
  exact congrArg (Nat.testBit _) (by omega)

theorem word {s : MachineState} (h : RodataAt signImage s) (k : Nat) (hk : k < 283) :
    s.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = imageWord k := by
  have hh := getMem_of_getByte (n := 8) s (BitVec.ofNat 64 (0xfff720 + 8 * k)) (imageWord k) ?_ ?_ ?_ 0 (by decide)
  · have he : (imageWord k).extractLsb' 0 64 = imageWord k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, he] using hh
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro j hj
    rw [bv_ofNat_add, Nat.add_assoc, byte h (8 * k + j) (by omega), imageWord_byte k j hj]

theorem inverse_high {s : MachineState} (h : RodataAt signImage s) :
    s.getMem 0xfff728#64 = 0x68bbc8b61389c8ab#64 := word h 1 (by decide)

theorem inverse_low {s : MachineState} (h : RodataAt signImage s) :
    s.getMem 0xfff730#64 = 0xb0afd7def309b427#64 := word h 2 (by decide)

theorem width {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) :
    s.getMem (widthAddr l) = BitVec.ofNat 64 (htW l) := by
  fin_cases l
  · exact word h 13 (by decide)
  · exact word h 14 (by decide)
  · exact word h 15 (by decide)
  · exact word h 16 (by decide)

theorem length {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) :
    s.getMem (lengthAddr l) = BitVec.ofNat 64 (htL l) := by
  fin_cases l
  · exact word h 9 (by decide)
  · exact word h 10 (by decide)
  · exact word h 11 (by decide)
  · exact word h 12 (by decide)

theorem height {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) :
    s.getMem (BitVec.ofNat 64 (0xfff748 + 8 * l.val)) = BitVec.ofNat 64 (htH l) := by
  fin_cases l
  · exact word h 5 (by decide)
  · exact word h 6 (by decide)
  · exact word h 7 (by decide)
  · exact word h 8 (by decide)

theorem parameters {s : MachineState} (h : RodataAt signImage s) (l : Fin 4) : ParametersAt s l := by
  refine ⟨?_, length h l, ?_⟩
  · rw [width h l]
    fin_cases l <;> decide
  · fin_cases l
    · exact congrArg (·.truncate 32) (word h 29 (by decide))
    · exact congrArg (·.truncate 32) (word h 30 (by decide))
    · exact congrArg (·.truncate 32) (word h 31 (by decide))
    · exact congrArg (·.truncate 32) (word h 32 (by decide))

private abbrev chooseWord (k j : Nat) := (0xfffb80 + 4 * (k * (k + 1) / 2 + j) - 0xfff720) / 8

private def chooseEval (k j : Nat) : BitVec 32 :=
  let a := chooseAddress k j
  (initialMachine.setMem (alignToDword a) (imageWord (chooseWord k j))).getWord32 a

private theorem choose_eval : ∀ k j : Fin 23, j.val ≤ k.val →
    chooseEval k.val j.val = BitVec.ofNat 32 (Nat.choose k.val j.val) := by decide

theorem choose {s : MachineState} (h : RodataAt signImage s) (k : Nat) (hk : k ≤ 22) (j : Nat) (hj : j ≤ k) :
    s.getWord32 (chooseAddress k j) = BitVec.ofNat 32 (Nat.choose k j) := by
  have hK : k * (k + 1) ≤ 22 * 23 := Nat.mul_le_mul hk (by omega)
  have he : alignToDword (chooseAddress k j) = BitVec.ofNat 64 (0xfff720 + 8 * chooseWord k j) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, chooseAddress, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by unfold chooseWord; omega)]
    unfold chooseWord
    omega
  have hu := choose_eval ⟨k, by omega⟩ ⟨j, by omega⟩ hj
  change chooseEval k j = _ at hu
  unfold MachineState.getWord32
  rw [he, word h (chooseWord k j) (by unfold chooseWord; omega)]
  simpa only [chooseEval, MachineState.getWord32, MachineState.getMem_setMem_eq] using hu

theorem prepare (s : MachineState) (hpc : s.pc = sign_pc_prepare_factorials) (h : RodataAt signImage s) :
    ∃ n c t, n ≤ 66000 ∧ c ≤ 76000 ∧ Steps signImage s n c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ SignWotsCumulativeFrame.TablesAt t ∧
      RegsPreserved SignWotsFactorialPrepare.clobbers s t ∧
      MemEqOutside SignWotsFactorialPrepare.frame s t :=
  SignWotsFactorialPrepare.run s hpc (inverse_high h) (inverse_low h) (choose h)

theorem of_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hr : RodataAt signImage s) (hm : MemEqOutside rs s t) (hBound : ∀ r ∈ rs, r.2 ≤ 0xfff720) :
    RodataAt signImage t := by
  intro i hi
  change t.getByte (BitVec.ofNat 64 (dataBase signImage + i)) = _
  rw [dataBase_sign]
  unfold MachineState.getByte
  rw [hm _ ?_]
  · have hh := hr i hi
    rw [dataBase_sign] at hh
    exact hh
  · have hI : i < 2264 := by simpa only [signImage, signRodataBytes_length] using hi
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
    intro r hR
    right
    have h := hBound r hR
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRodata
