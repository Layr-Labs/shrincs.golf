import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSalt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private def init : SymState := { SymState.init with regs := RegFile.init.set .x9 (.c 0x2cc8#64) }

shrincs_block copySalt := pathRun {} signImage 0x2a50#64 90 0x2a00#64 init

def outputAddress (i : Nat) : Word := BitVec.ofNat 64 (2660 + i)

def saltByte (s : MachineState) (i : Nat) : Byte :=
  if i < 8 then extractByte (s.getMem WireSlots.saltAddr) i
  else extractByte (s.getMem (WireSlots.saltAddr + 8#64)) (i - 8)

private theorem extract_store (w : Word) (b : Byte) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    extractByte (replaceByte w i b) j = if i = j then b else extractByte w j := by
  by_cases h : i = j
  · subst j
    simp [extractByte_replaceByte_eq w i b hi]
  · simp [extractByte_replaceByte_ne w i j b hi hj h, h]

private theorem salt_bytes (s : MachineState) (j : Fin 15) :
    (copySalt.res.toState s).getByte (outputAddress j.val) = saltByte s j.val := by
  fin_cases j <;> simp (config := {decide := true}) [MachineState.getByte, copySalt.res, outputAddress,
    saltByte, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, extract_store,
    alignToDword, byteOffset, WireSlots.saltAddr] <;>
    simp [extractByte]

private theorem frame (s : MachineState) :
    MemEqOutside [(2656, 2680)] s (copySalt.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have hc : copySalt.res.st.mem.all (fun kv => kv.1.base.isNone &&
      decide (2656 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 2680)) = true := rfl
  have hh := List.all_eq_true.mp hc kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hn := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hn] using he
  have h := ha (2656, 2680) (by simp)
  rw [he'] at h
  omega

private theorem exact_frame (s : MachineState) :
    SignPackRunFrame.ByteFrame [(2660, 2675)] s (copySalt.res.toState s) := by
  intro a ha
  have hw := ha (2660, 2675) (by simp)
  by_cases he : a.toNat < 2656 ∨ 2680 ≤ a.toNat
  · exact (frame s).getByte (by simp) _ (by simpa using he)
  · change a.toNat < 2660 ∨ 2675 ≤ a.toNat at hw
    have hc : a.toNat = 2656 ∨ a.toNat = 2657 ∨ a.toNat = 2658 ∨ a.toNat = 2659 ∨
        a.toNat = 2675 ∨ a.toNat = 2676 ∨ a.toNat = 2677 ∨ a.toNat = 2678 ∨ a.toNat = 2679 := by omega
    have heq : a = BitVec.ofNat 64 a.toNat := by simp
    rw [heq]
    rcases hc with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp (config := {decide := true}) [MachineState.getByte, copySalt.res, outputAddress,
        memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, extract_store, alignToDword, byteOffset] <;> rfl

/-- Copy the salt's 120 low bits and return through the packer's saved
return address. The salt bit and radix digit belong to the separate tail. -/
theorem finish_framed (s : MachineState) (ra : Word)
    (hp : s.pc = 0x2a00#64) (hsp : s.getReg .x2 = limbsBase)
    (hs : s.getReg .x9 = 0x2cc8#64)
    (hra : s.getMem 0xfff5d8#64 = ra) (hal : ra &&& (~~~1#64) = ra) :
    ∃ t, Steps signImage s (copySalt.res.steps + 14) (copySalt.res.cycles + 14) t ∧
      t.pc = ra ∧ t.getReg .x2 = SignStart.stack ∧
      (∀ j : Fin 15, t.getByte (outputAddress j.val) = saltByte s j.val) ∧
      MemEqOutside [(2656, 2680)] s t ∧ t.getReg .x1 = ra ∧
      SignPackRunFrame.ByteFrame [(2660, 2675)] s t := by
  let u := copySalt.res.toState s
  have hInit : init.toState s 0x2a00#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hs.symm
  have hstep := (pathRun_sound {} signImage 0x2a50#64 s 90 0x2a00#64 init copySalt.res
    copySalt (by simp [copySalt.res])).1
  rw [hInit] at hstep
  have hReturn : u.getMem 0xfff5d8#64 = ra :=
    (frame s 0xfff5d8#64 (by simp (config := {decide := true}))).trans hra
  obtain ⟨hret, hpc, hra', hsp', hMem⟩ := restore u ra rfl hsp hReturn hal
  refine ⟨restoreBlock.res.toState u, hstep.trans hret, hpc, hsp', ?_, ?_, hra', ?_⟩
  · intro j
    have hh : (restoreBlock.res.toState u).getByte (outputAddress j.val) =
        u.getByte (outputAddress j.val) := by simp only [MachineState.getByte, hMem]
    exact hh.trans (salt_bytes s j)
  · intro a ha
    exact (hMem a).trans (frame s a ha)
  · intro a ha
    simpa only [MachineState.getByte, hMem] using exact_frame s a ha

theorem finish (s : MachineState) (ra : Word)
    (hp : s.pc = 0x2a00#64) (hsp : s.getReg .x2 = limbsBase)
    (hs : s.getReg .x9 = 0x2cc8#64)
    (hra : s.getMem 0xfff5d8#64 = ra) (hal : ra &&& (~~~1#64) = ra) :
    ∃ t, Steps signImage s (copySalt.res.steps + 14) (copySalt.res.cycles + 14) t ∧
      t.pc = ra ∧ t.getReg .x2 = SignStart.stack ∧
      (∀ j : Fin 15, t.getByte (outputAddress j.val) = saltByte s j.val) ∧
      MemEqOutside [(2656, 2680)] s t := by
  obtain ⟨t, hsteps, hpc, hsp', hbytes, hframe, _, _⟩ := finish_framed s ra hp hsp hs hra hal
  exact ⟨t, hsteps, hpc, hsp', hbytes, hframe⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSalt
