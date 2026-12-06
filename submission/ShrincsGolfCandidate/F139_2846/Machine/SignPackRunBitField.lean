import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailBytes

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def bitAddress (j : Nat) : Word := BitVec.ofNat 64 (2675 + j)

shrincs_block clear := pathRun {} signImage 0x28ec#64 74 0x28cc#64 SymState.init

private theorem clearFrame (s : MachineState) :
    MemEqOutside [(2672, 2696)] s (clear.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have h := ha (2672, 2696) (by simp)
  have hc : clear.res.st.mem.all (fun kv =>
    kv.1.base.isNone && decide (2672 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 2696)) = true := rfl
  have hh := List.all_eq_true.mp hc kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hnil := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hnil] using he
  rw [he'] at h
  omega

private theorem zero_byte (s : MachineState) (j : Fin 17) :
    (clear.res.toState s).getByte (bitAddress j.val) = 0#8 := by
  have hx (v : Word) (i j : Nat) (hi : i < 8) (hj : j < 8) :
      extractByte (replaceByte v i 0#8) j = if i = j then 0#8 else extractByte v j := by
    by_cases h : i = j
    · subst j
      simp [extractByte_replaceByte_eq v i 0#8 hi]
    · simp [extractByte_replaceByte_ne v i j 0#8 hi hj h, h]
  fin_cases j <;> simp (config := {decide := true}) [MachineState.getByte, clear.res,
    bitAddress, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, hx,
    alignToDword, byteOffset]

theorem clear_bytes (s : MachineState) (hp : s.pc = 0x28cc#64) :
    let t := clear.res.toState s
    Steps signImage s 72 72 t ∧ t.pc = 0x28ec#64 ∧
      (∀ j : Fin 17, t.getByte (bitAddress j.val) = 0#8) ∧
      RegsPreserved [.x10, .x11] s t ∧ MemEqOutside [(2672, 2696)] s t := by
  have hs := (pathRun_sound {} signImage 0x28ec#64 s 74 0x28cc#64 SymState.init
    clear.res clear (by simp [clear.res])).1
  rw [← hp, SymState.init_toState] at hs
  exact ⟨hs, rfl, zero_byte s, Base.SymState.regsPreserved rfl s _, clearFrame s⟩

/-- After tail emission, the one-bit-per-chain-node field is cleared before
the chain-slot loop fills it. The tail bytes survive the clear. -/
theorem emit_and_clear (s : MachineState) (hp : s.pc = 0x288c#64)
    (hsp : s.getReg .x2 = limbsBase) :
    ∃ t, Steps signImage s 1991 1991 t ∧ t.pc = 0x28ec#64 ∧
      (∀ i < SignPackRunTailBytes.size, t.getByte (SignPackRunTailBytes.target i) =
        s.getByte (SignPackRunTailBytes.source i)) ∧
      (∀ j : Fin 17, t.getByte (bitAddress j.val) = 0#8) := by
  obtain ⟨u, hstep, hpu, hu, _⟩ := SignPackRunTailBytes.emit s hp hsp
  obtain ⟨hclear, hpc, hzero, _, hframe⟩ := clear_bytes u hpu
  refine ⟨clear.res.toState u, hstep.trans hclear, hpc, ?_, hzero⟩
  intro i hi
  rw [hframe.getByte (by simp) _ ?_, hu i hi]
  intro rg hrg
  simp only [List.mem_singleton] at hrg
  subst rg
  right
  change i < 174 at hi
  change 2696 ≤ (BitVec.ofNat 64 (2752 + i)).toNat
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField
