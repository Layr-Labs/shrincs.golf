import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

attribute [local irreducible] verifyRodataBytes

private theorem getMem_of_outside {n : Nat} (s : MachineState) (base addr : Word)
    (value : Bytes n) (hbound : base.toNat + n < 2 ^ 64)
    (hout : addr.toNat < base.toNat ∨ base.toNat + n ≤ addr.toNat) :
    (s.writeBytesAsWords base (bytes value)).getMem addr = s.getMem addr := by
  apply getMem_writeBytesAsWords_ne
  intro k hk he
  simp only [bytes, List.length_map, List.length_range] at hk
  have he' := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
  omega

private theorem getByte_of_outside {n : Nat} (s : MachineState) (base addr : Word)
    (value : Bytes n) (hbound : base.toNat + n < 2 ^ 64)
    (hout : (alignToDword addr).toNat < base.toNat ∨ base.toNat + n ≤ (alignToDword addr).toNat) :
    (s.writeBytesAsWords base (bytes value)).getByte addr = s.getByte addr := by
  unfold MachineState.getByte
  rw [getMem_of_outside s base _ value hbound hout]

private theorem align_toNat (addr : Word) : (alignToDword addr).toNat = addr.toNat / 8 * 8 := by
  rw [alignToDword_toNat]
  omega

structure Loaded (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) : Prop where
  message : ∀ i : Fin 4, s.getMem (48#64 + BitVec.ofNat 64 (8 * i.val)) = msg.extractLsb' (64 * i.val) 64
  publicKey : ∀ i : Fin 2, s.getMem (32#64 + BitVec.ofNat 64 (8 * i.val)) = pk.extractLsb' (64 * i.val) 64
  signature : ∀ i < SIG_BYTES, s.getByte (80#64 + BitVec.ofNat 64 i) = raw.extractLsb' (8 * i) 8
  data : RodataAt verifyImage s

theorem initial (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    let s := initialState submission .verify (msg, pk, raw)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = verifyDataBase ∧ Loaded s msg pk raw := by
  let base := initialMachine.writeBytesAsWords verifyDataBase verifyImage.data
  let m := base.writeBytesAsWords 48#64 (bytes msg)
  let p := m.writeBytesAsWords 32#64 (bytes pk)
  let w := p.writeBytesAsWords 80#64 (bytes raw)
  have he : initialState submission .verify (msg, pk, raw) = w.setReg .x2 verifyDataBase := by
    unfold initialState inputBuffers
    dsimp only [List.foldl, submission, f5Images, f5Layout]
    rw [dataBase_verifyT, verifyImageT_write]
  dsimp only
  have hm (i : Nat) (hi : i < 32) :
      m.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    getByte_writeBytesAsWords_bytes base 48#64 msg (by decide) (by decide) i hi
  have hp (i : Nat) (hi : i < 16) :
      p.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
    getByte_writeBytesAsWords_bytes m 32#64 pk (by decide) (by decide) i hi
  have hdb : dataBase verifyImage + verifyImage.data.length ≤ MEMORY_BYTES := by
    have hl : verifyImage.data.length = 135271 := verifyRodataBytes_length
    rw [dataBase_verify, hl]
    decide
  have hd : RodataAt verifyImage base := by
    have hb := RodataAt.of_writeBytesAsWords initialMachine verifyImage hdb
    rw [dataBase_verify] at hb
    exact hb
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [he]
    change w.pc = _
    rw [show w.pc = p.pc from pc_writeBytesAsWords ..,
      show p.pc = m.pc from pc_writeBytesAsWords ..,
      show m.pc = base.pc from pc_writeBytesAsWords ..,
      show base.pc = initialMachine.pc from pc_writeBytesAsWords ..]
    rfl
  · rw [he]; rfl
  · intro i
    rw [he]
    change w.getMem _ = _
    rw [getMem_of_outside p 80#64 _ raw (by decide) (by fin_cases i <;> decide),
      getMem_of_outside m 32#64 _ pk (by decide) (by fin_cases i <;> decide)]
    exact getMem_of_getByte m 48#64 msg (by decide) (by decide) hm i.val (by have := i.isLt; omega)
  · intro i
    rw [he]
    change w.getMem _ = _
    rw [getMem_of_outside p 80#64 _ raw (by decide) (by fin_cases i <;> decide)]
    exact getMem_of_getByte p 32#64 pk (by decide) (by decide) hp i.val (by have := i.isLt; omega)
  · intro i hi
    rw [he]
    exact getByte_writeBytesAsWords_bytes p 80#64 raw (by decide) (by decide) i hi
  · intro i hi
    rw [he]
    change w.getByte _ = _
    have hi' : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hi
    have ha : (alignToDword (BitVec.ofNat 64 (dataBase verifyImage + i))).toNat =
        (0xfdef90 + i) / 8 * 8 := by
      rw [align_toNat, dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
    rw [getByte_of_outside p 80#64 _ raw (by decide) (by
        rw [ha]; right; change 2926 ≤ (0xfdef90 + i) / 8 * 8; omega),
      getByte_of_outside m 32#64 _ pk (by decide) (by rw [ha]; right; simp only [BitVec.toNat_ofNat, SIG_BYTES]; omega),
      getByte_of_outside base 48#64 _ msg (by decide) (by rw [ha]; right; simp only [BitVec.toNat_ofNat, SIG_BYTES]; omega)]
    exact hd i hi

theorem Loaded.of_frame {s t : MachineState} {msg : Message} {pk : PublicKey} {raw : Bytes SIG_BYTES}
    {ranges : List (Nat × Nat)} (h : Loaded s msg pk raw) (frame : MemEqOutside ranges s t)
    (low : ∀ r ∈ ranges, 2926 ≤ r.1) (high : ∀ r ∈ ranges, r.2 ≤ 0xfdef90)
    (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0) : Loaded t msg pk raw := by
  have hm (a : Word) (ha : a.toNat < 2926) : t.getMem a = s.getMem a :=
    frame a (fun r hr => Or.inl (lt_of_lt_of_le ha (low r hr)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (hm _ (by fin_cases i <;> decide)).trans (h.message i)
  · intro i
    exact (hm _ (by fin_cases i <;> decide)).trans (h.publicKey i)
  · intro i hi
    have hi' : i < 2846 := hi
    exact (frame.getByte hal _ (fun r hr => Or.inl (lt_of_lt_of_le (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (low r hr)))).trans (h.signature i hi)
  · intro i hi
    have hi' : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hi
    have haddr : (BitVec.ofNat 64 (dataBase verifyImage + i)).toNat = 0xfdef90 + i := by
      rw [dataBase_verify, bv_ofNat_toNat_of_lt (by omega)]
    exact (frame.getByte hal _ (fun r hr => Or.inr (by rw [haddr]; exact le_trans (high r hr) (by omega)))).trans
      (h.data i hi)

theorem Loaded.of_mem {s t : MachineState} {msg : Message} {pk : PublicKey} {raw : Bytes SIG_BYTES}
    (h : Loaded s msg pk raw) (hm : t.mem = s.mem) : Loaded t msg pk raw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; simpa only [MachineState.getMem, hm] using h.message i
  · intro i; simpa only [MachineState.getMem, hm] using h.publicKey i
  · intro i hi; simpa only [MachineState.getByte, MachineState.getMem, hm] using h.signature i hi
  · intro i hi; simpa only [MachineState.getByte, MachineState.getMem, hm] using h.data i hi

end ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs
