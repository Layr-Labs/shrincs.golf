import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Verify.Initial
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
abbrev SIG : Nat := 2833
abbrev base : Word := 16337216#64
def ReadOnly (s : MachineState) := ∀ i<440000,s.getByte (base+BitVec.ofNat 64 i)=verifyData.getD i 0

theorem form (m : Message) (pk : PublicKey) (raw : Bytes SIG) :
    initialState submission .verify (m,pk,raw)=
    ((((Riscv.initialMachine.writeBytesAsWords base verifyData).writeBytesAsWords 48#64 (bytes m)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords 80#64 (bytes raw)).setReg .x2 base := by
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImageT)) verifyImageT.data).writeBytesAsWords 48#64 (bytes m)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords 80#64 (bytes raw)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImageT))=_
  rw [c33trim_load_verify, verify_dataBase, verifyT_dataBase]

theorem ReadOnly.loaded (s : MachineState) : ReadOnly (s.writeBytesAsWords base verifyData) := by
  intro i hi
  change i<440000 at hi
  have I : i<verifyData.length:=by rw [verifyData_length];exact hi
  rw [getByte_writeBytesAsWords_eq s base verifyData (by decide)
    (by rw [verifyData_length];decide) i I]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem I];rfl

theorem ReadOnly.preserve {s t : MachineState} (ro : ReadOnly s)
    (unchanged : ∀ a : Word,16337216≤a.toNat → t.getMem a=s.getMem a) : ReadOnly t := by
  intro i hi;change i<440000 at hi
  rw [← ro i hi];unfold MachineState.getByte; rw [unchanged]
  rw [alignToDword_toNat,BitVec.toNat_add,show base.toNat=16337216 from rfl,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega)]
  omega

theorem ReadOnly.write_below {s : MachineState} (ro : ReadOnly s) (b : Word) (bs : List (BitVec 8))
    (below : b.toNat+bs.length≤16337216) : ReadOnly (s.writeBytesAsWords b bs) := by
  apply ro.preserve;intro a above
  apply getMem_writeBytesAsWords_ne
  intro k hk he
  have eq:=congrArg BitVec.toNat he
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*k<2^64),Nat.mod_eq_of_lt (by omega)] at eq
  omega

theorem initial_table (m : Message) (pk : PublicKey) (raw : Bytes SIG) :
    ReadOnly (initialState submission .verify (m,pk,raw)) := by
  rw [form]
  have x:=ReadOnly.loaded Riscv.initialMachine
  have y:=x.write_below 48#64 (bytes m) (by simp [bytes] <;> decide)
  have z:=y.write_below 32#64 (bytes pk) (by simp [bytes] <;> decide)
  have t:=z.write_below 80#64 (bytes raw) (by simp [bytes,SIG] <;> decide)
  exact t.preserve (fun _ _ => MachineState.getMem_setReg)

theorem state (msg : Message) (pk : PublicKey) (raw : Bytes SIG) :
    let s0 := initialState submission .verify (msg, pk, raw)
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = base ∧
    ReadOnly s0 ∧
    readBuffer s0 80 SIG = raw ∧
    s0.getMem 0x20#64 = pk.extractLsb' 0 64 ∧
    s0.getMem 0x28#64 = pk.extractLsb' 64 64 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  have hfold : s0 = ((((Riscv.initialMachine.writeBytesAsWords base verifyData).writeBytesAsWords
      48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
      80#64 (bytes raw)).setReg .x2 base := form msg pk raw
  set sA := Riscv.initialMachine.writeBytesAsWords base verifyData
  set sB := sA.writeBytesAsWords 48#64 (bytes msg)
  set sC := sB.writeBytesAsWords 32#64 (bytes pk)
  set sD := sC.writeBytesAsWords 80#64 (bytes raw)
  have hs0_eq : s0 = sD.setReg .x2 base := hfold
  have hpc0 : s0.pc = 0x1000#64 := by
    rw [hs0_eq]; change sD.pc = 0x1000#64
    simp only [sD, sC, sB, sA, pc_writeBytesAsWords]; rfl
  have hraw0 : readBuffer s0 80 SIG = raw := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD s0 80 SIG bit hbit]
    have hbyte : s0.getByte (BitVec.ofNat 64 (80 + bit / 8)) = raw.extractLsb' (8 * (bit / 8)) 8 := by
      rw [hs0_eq]; change sD.getByte (BitVec.ofNat 64 (80 + bit / 8)) = _
      have := getByte_writeBytesAsWords_bytes sC 80#64 raw (by decide) (by decide) (bit / 8) (by unfold SIG at hbit ⊢; omega)
      simpa only [show (80#64 : Word) + BitVec.ofNat 64 (bit / 8) = BitVec.ofNat 64 (80 + bit / 8) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SIG at hbit; omega] using this
    rw [hbyte, BitVec.getLsbD_extractLsb']
    simp only [show bit % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (bit / 8) + bit % 8 = bit by omega]
  have hmemCD : ∀ a : Word, a.toNat < 80 → s0.getMem a = sC.getMem a := fun a ha => by
    rw [hs0_eq]; change sD.getMem a = sC.getMem a
    exact getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes, SIG] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hmemBC : ∀ a : Word, 48 ≤ a.toNat → a.toNat < 80 → sC.getMem a = sB.getMem a := fun a h1 h2 =>
    getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hpk_b : ∀ i < 16, sC.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sB 32#64 pk (by decide) (by decide) i hi
  have hmsg_b : ∀ i < 32, sB.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sA 48#64 msg (by decide) (by decide) i hi
  refine ⟨hpc0, by rw [hs0_eq,MachineState.getReg_setReg_eq (by decide)], initial_table msg pk raw, hraw0,
    by rw [hmemCD 0x20#64 (by decide)]; simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 0 (by decide),
    by rw [hmemCD 0x28#64 (by decide)]; simpa using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 1 (by decide),
    by rw [hmemCD 0x30#64 (by decide), hmemBC 0x30#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide),
    by rw [hmemCD 0x38#64 (by decide), hmemBC 0x38#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide),
    by rw [hmemCD 0x40#64 (by decide), hmemBC 0x40#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide),
    by rw [hmemCD 0x48#64 (by decide), hmemBC 0x48#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide)⟩

#print axioms state
end ShrincsGolfCandidate.Caps2833.Verify.Initial
