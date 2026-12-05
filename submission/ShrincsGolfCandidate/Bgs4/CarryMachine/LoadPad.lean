import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.CarryMachine.LoadPad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Machine.Rv Machine.Base
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem getByte_writeBytesAsWords_padded (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + bs.length + 8 < 2 ^ 64)
    (i : Nat) (hi : i < 8*((bs.length+7)/8)) :
    (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = bs[i]?.getD 0 := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base i with
  | h bs ih =>
    cases bs with
    | nil => simp at hi
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      by_cases hi8 : i < 8
      · have haddr : base + BitVec.ofNat 64 i = BitVec.ofNat 64 (base.toNat + (8 * 0 + i)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega)]
        rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          rw [List.getElem?_take_of_lt hi8]
        · intro k hk
          simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq
          have h1 := congrArg BitVec.toNat heq
          have hklt : 8 + 8 * k < bs'.length + 1 + 8 := by omega
          have hsum : base.toNat + 8 + 8 * k < 2 ^ 64 := by omega
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl] at h1
          have h8k : 8 * k < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h8k, Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · simp only [List.length_cons] at hbound hi
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have hal8 : (base + 8).toNat % 8 = 0 := by rw [hbase8]; omega
        have hb8 : (base + 8).toNat + ((b :: bs').drop 8).length + 8 < 2 ^ 64 := by
          rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega
        have hi' : i - 8 < 8*((((b :: bs').drop 8).length+7)/8) := by simp; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]
          omega
        rw [haddr, ih _ hlen _ (base + 8) hal8 hb8 (i - 8) hi']
        rw [List.getElem?_drop]
        congr 2
        omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.LoadPad
