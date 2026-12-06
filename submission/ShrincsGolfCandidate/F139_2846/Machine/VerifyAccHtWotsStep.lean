import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStart
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open private w_extend from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64
abbrev stack := VerifyAccHtChain.stack
abbrev input := VerifyAccHtChain.input
abbrev output := VerifyAccHtChain.output
abbrev ranges : List (Nat × Nat) := [(input.toNat, output.toNat)]
abbrev clobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16]

private def readCode := (verifyCode.drop 1375).take 3

private theorem readCodeAt : CodeAt verifyImage 0x257c#64 readCode :=
  verify_codeAt_slice 1375 3 (by rw [verifyCode_length]; decide)

shrincs_block readBlock := symRun {} readCode 0x257c#64 4

/-- Load the selected chain's digit and compute the address of its signature element. -/
theorem read (s : MachineState) (c : Nat) (digits nodes : Word)
    (hpc : s.pc = 0x257c#64) (h20 : s.getReg .x20 = nodes) (h21 : s.getReg .x21 = digits)
    (h24 : s.getReg .x24 = word c) (h27 : s.getReg .x27 = 24#64)
    (ha : accessValid (digits + word c) 1 = true) :
    ∃ t, Steps verifyImage s 4 7 t ∧ t.pc = 0x258c#64 ∧
      t.getReg .x10 = nodes + word (24 * c) ∧
      t.getReg .x11 = (s.getByte (digits + word c)).zeroExtend 64 ∧
      t.mem = s.mem ∧ RegsPreserved [.x10, .x11] s t := by
  let u := readBlock.res.toState s
  have hsu := symRun_sound readBlock readCodeAt s hpc (by simp [readBlock.res, Result.obligs, Oblig.all])
  have hd : u.getReg .x11 = digits + word c := by
    change s.getReg .x21 + s.getReg .x24 = _
    rw [h21, h24]
  have hn : u.getReg .x10 = nodes + word (24 * c) := by
    change s.getReg .x20 + (s.getReg .x24 * s.getReg .x27) = _
    rw [h20, h24, h27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_mul_mod, Nat.mul_comm]
  have hf : fetch verifyImage u = some (.base (.LBU .x11 .x11 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_257c 3 _ rfl u rfl).trans rfl
  let v := (u.setReg .x11 ((u.getByte (digits + word c)).zeroExtend 64)).setPC 0x258c#64
  have hv : Steps verifyImage u 1 1 v := by
    have hs := Steps.of_lbu hf (by
      simpa only [hd, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero] using ha)
    simpa only [hd, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      show u.pc + 4#64 = 0x258c#64 from rfl] using hs
  have hur : RegsPreserved [.x10, .x11] s u := SymState.regsPreserved (st := readBlock.res.st) rfl s _
  have hvr : RegsPreserved [.x10, .x11] u v :=
    (setReg_regsPreserved (by simp) _ _).trans (setPC_regsPreserved [.x10, .x11] _ _)
      (fun _ x => x) (fun _ x => x)
  refine ⟨v, hsu.trans hv, rfl, ?_, rfl, rfl, hur.trans hvr (fun _ x => x) (fun _ x => x)⟩
  change u.getReg .x10 = _
  exact hn

private def code := (verifyCode.drop 1379).take 16
private theorem codeAt : CodeAt verifyImage 0x258c#64 code :=
  verify_codeAt_slice 1379 16 (by rw [verifyCode_length]; decide)

private def seed : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block chainCall := symRunAux {} code 0x258c#64 17 seed

private theorem w_sub (n d : Nat) (hd : d ≤ n) (hn : n < 128) :
    BinOp.eval (.w .sub) (word n) (word d) = word (n - d) := by
  have he (k : Nat) (hk : k < 128) : (word k).truncate 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hs : BitVec.ofNat 32 n - BitVec.ofNat 32 d = BitVec.ofNat 32 (n - d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  change (((word n).truncate 32 - (word d).truncate 32).signExtend 64) = _
  rw [he n hn, he d (by omega), hs, w_extend _ (by omega)]

private theorem chain_header (l : Fin 4) (lf c : Nat) (hlf : lf < 4096) (hc : c < 23) :
    (word c <<< 24) ||| w0WotsStep l.val lf 0 0 = w0WotsStep l.val lf c 0 := by
  have hl := l.isLt
  have he : l.val % 16 = l.val := Nat.mod_eq_of_lt (by omega)
  have hc' : c % 256 = c := Nat.mod_eq_of_lt (by omega)
  unfold w0WotsStep
  simp only [he, hc', Nat.mod_eq_of_lt hlf, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  exact congrArg word (by omega)

/-- Load a chain signature element into the chain routine's input slot
    and set its start and stop indices from the recovered digit. -/
theorem call (s : MachineState) (l : Fin 4) (lf c d : Nat) (tree addr : Word) (node : NodeC)
    (hlf : lf < 4096) (hc : c < htL l) (hd : d < htW l)
    (hpc : s.pc = 0x258c#64) (hsp : s.getReg .x2 = stack)
    (h10 : s.getReg .x10 = addr) (h11 : s.getReg .x11 = word d)
    (h8 : s.getReg .x8 = tree) (h22 : s.getReg .x22 = word (htW l - 1))
    (h23 : s.getReg .x23 = 0x100000000#64) (h24 : s.getReg .x24 = word c)
    (h26 : s.getReg .x26 = w0WotsStep l.val lf 0 0) (haddr : SlotValid addr)
    (hnode : SlotAt s addr node) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = verify_pc_chain ∧ t.getReg .x1 = 0x25cc#64 ∧
      t.getReg .x2 = stack ∧
      t.getReg .x10 = output ∧ t.getReg .x11 = input ∧ t.getReg .x12 = w0WotsStep l.val lf c 0 ∧
      t.getReg .x13 = tree ∧ t.getReg .x14 = 0x100000000#64 ∧
      t.getReg .x15 = word (htW l - 1 - d) ∧ t.getReg .x16 = word (htW l - 1) ∧
      SlotAt t input node ∧ RegsPreserved clobbers s t ∧ MemEqOutside ranges s t := by
  let t := chainCall.res.toState s
  have hvalid (off : Nat) (hm : off % 8 = 0) (hb : off ≤ 16) : accessValid (addr + word off) 8 = true := by
    obtain ⟨_, hal, hm'⟩ := haddr
    change addr.toNat + 24 ≤ 2 ^ 24 at hm'
    have hb' : addr.toNat + off < 2 ^ 64 := by omega
    have he : (addr + word off).toNat = addr.toNat + off := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hb']
    apply accessValid_of_nat
    · rw [he]
      exact (by omega : addr.toNat + off + 8 ≤ 2 ^ 24)
    · rw [he]
      omega
  have ho : ∀ o ∈ chainCall.res.st.obl, o.holds s := by
    intro o hm
    simp only [chainCall.res, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      simp only [Oblig.holds, E.eval, Addr.eval, h10] <;>
      first
      | exact hvalid 16 (by decide) (by decide)
      | exact hvalid 8 (by decide) (by decide)
      | simpa using hvalid 0 (by decide) (by decide)
  have hs := (symRunAux_sound {} verifyImage s code 0x258c#64 17 seed
    chainCall.res chainCall codeAt ho).1
  have he : seed.toState s 0x258c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  rw [he] at hs
  have hf : MemEqOutside ranges s t := by
    apply SymState.memEqOutside s
    intro kv hk p hp
    have hr := hp (input.toNat, output.toNat) (by simp)
    simp only [chainCall.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> intro he' <;> rw [he'] at hr <;>
      simp only [Addr.eval] at hr <;> exact (by decide : ¬ _) hr
  have hr : RegsPreserved (.x2 :: clobbers) s t :=
    SymState.regsPreserved (st := chainCall.res.st) rfl s _
  refine ⟨t, hs, rfl, rfl, rfl, rfl, rfl, ?_, h8, h23, ?_, h22, ?_, ?_, hf⟩
  · change ((s.getReg .x24 <<< 24) ||| s.getReg .x26) = _
    rw [h24, h26]
    exact chain_header l lf c hlf (hc.trans_le (htL_le_23 l))
  · change BinOp.eval (.w .sub) (s.getReg .x22) (s.getReg .x11) = _
    rw [h22, h11]
    exact w_sub _ _ (by omega) (by fin_cases l <;> decide)
  · obtain ⟨h0, h1, h2⟩ := hnode
    exact ⟨by change s.getMem (s.getReg .x10) = _; rwa [h10],
      by change s.getMem (s.getReg .x10 + 8#64) = _; rwa [h10],
      by change s.getMem (s.getReg .x10 + 16#64) = _; rwa [h10]⟩
  · intro r hr'
    by_cases h : r = .x2
    · subst r
      exact hsp.symm
    · exact hr r (by simp [h, hr'])

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStep
