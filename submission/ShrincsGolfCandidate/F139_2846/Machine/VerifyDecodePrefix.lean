import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatches

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePrefix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Read the wire tail and remove the first 172 digits, preserving the
    caller's return slots and the loaded inputs. -/
theorem batches (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hpc : s.pc = verify_pc_unpack_signature) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hret : s.getReg .x1 = 0x1050#64)
    (hSaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (h : Loaded s msg pk raw) :
    let tail := (unpackRegions raw).tail.toNat
    ∃ steps cycles t quot, steps ≤ cycles ∧ cycles ≤ 24444 ∧
      Steps verifyImage s steps cycles t ∧ VerifyDecodeBatches.At t tail 43 quot ∧
      t.getMem savedReturn = 0x1050#64 ∧ t.getMem (VerifyStart.stack + 264#64) = 0x1008#64 ∧
      Loaded t msg pk raw := by
  let words := VerifyDecodeLoadTop.wireLimbs raw
  let tail := (unpackRegions raw).tail.toNat
  obtain ⟨u, hsu, huPc, huSp, hu8, hu9, hu18, hu19, hu21, hu22, hu20, huCnt, huRet, huLimbs, hu, huMem⟩ :=
    VerifyDecodeLoadTop.enter s msg pk raw hpc hsp h
  have hlen : words.length = 44 := VerifyDecodeLoadTop.wireLimbs_length raw
  have hstate : VerifyDecodeBatches.At u tail 0 words :=
    ⟨huPc, hu8, hu9, hu18, hu19, hu21, hu22, hu20,
      ⟨huSp, hlen.le, by rw [hlen]; exact huCnt, huLimbs⟩,
      by simpa only [Nat.mul_zero, pow_zero, Nat.div_one] using VerifyDecodeLoadTop.wireLimbs_value raw,
      by intro he; simp [he] at hlen, fun hn => (Nat.lt_irrefl _ hn).elim,
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  obtain ⟨k, c, t, quot, hkc, hc, hut, _, ht, htMem⟩ :=
    VerifyDecodeBatches.loop u tail 0 43 rfl (unpackRegions raw).tail.isLt words hstate
  have hb : 1667 + c ≤ 24444 := by
    rw [hlen] at hc
    have hlim : 17 * VerifyDecodeBatches.limbWork 0 43 + 86 * 43 = 22381 := by decide
    rw [hlim] at hc
    omega
  exact ⟨1667 + k, 1667 + c, t, quot, by omega, hb, hsu.trans hut, ht,
    (htMem _ (by decide)).trans (huRet.trans hret),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans hSaved),
    hu.of_frame htMem (by decide) (by decide) (by decide)⟩

private def frameState : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block finalDigit := symRunAux {} verify_block_156c 0x156c#64 9 frameState
shrincs_block saltBit := symRunAux {} verify_block_158c 0x158c#64 8 frameState

private theorem frame_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc) (hsp : s.getReg .x2 = stack) :
    frameState.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem write_last (s : MachineState) (digit : Nat) (h0 : s.getReg .x10 = BitVec.ofNat 64 digit) :
    (saltBit.res.toState s).mem = (s.setByte (addr 172) (BitVec.ofNat 8 digit)).mem := by
  have htr : (BitVec.ofNat 64 digit).truncate 8 = BitVec.ofNat 8 digit := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (by decide)
  funext a
  change memEval s saltBit.res.st.mem a = (s.setByte (addr 172) _).mem a
  simp only [saltBit.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    MachineState.setByte, MachineState.setMem, MachineState.getMem, beq_iff_eq, h0, htr]
  rfl

/-- Store digit 172 and decode the salt bit before the five carried quotients. -/
theorem finish (s : MachineState) (tail : Nat) (words : List (BitVec 32))
    (hTail : tail < 2 ^ 1392) (hs : VerifyDecodeBatches.At s tail 43 words) :
    ∃ steps cycles t quot, steps ≤ cycles ∧ cycles ≤ 311 ∧
      Steps verifyImage s steps cycles t ∧ t.pc = 0x15a8#64 ∧ VerifyDecodePop.At t quot ∧
      quot.length ≤ 6 ∧ quot ≠ [] ∧ VerifyTailValue.Normalized quot ∧
      limbValue quot = tail / 139 ^ 173 / 2 ∧
      t.getReg .x10 = BitVec.ofNat 64 (tail / 139 ^ 173 % 2) ∧
      t.getReg .x18 = 0xa60#64 ∧ t.getReg .x19 = 8589934584#64 ∧
      t.getReg .x20 = 0xffffffff#64 ∧ t.getReg .x8 = BitVec.ofNat 64 (tail / 139 ^ 172 % 139) ∧
      (∀ j < 173, t.getByte (addr j) = BitVec.ofNat 8 (tail / 139 ^ j % 139)) ∧
      MemEqOutside VerifyDecodeBatches.ranges s t := by
  have hlen : words.length ≤ 6 :=
    VerifyTailRadix.batch_limbs tail hTail 43 (by decide) words (hs.norm (by decide))
      (by rw [VerifyTailRadix.prefix_product 43 (by decide)]; exact hs.value)
  let u := finalDigit.res.toState s
  have hsu := (symRunAux_sound {} verifyImage s verify_block_156c 0x156c#64 9 frameState
    finalDigit.res finalDigit codeAt_verify_block_156c (by simp [finalDigit.res])).1
  have hpc : s.pc = 0x156c#64 :=
    hs.pc.trans (if_pos (show (43 : Nat) = 43 from rfl))
  rw [frame_eq s 0x156c#64 hpc hs.limbsAt.stackReg] at hsu
  have hu : VerifyDecodePop.At u words := ⟨rfl, hs.limbsAt.size, hs.limbsAt.countWord, hs.limbsAt.wordsAt⟩
  obtain ⟨ks, cs, v, mid, hks, hcs, huv, hvPc, hv0, hvVal, hvLen, hvNe, _, hv, hvr, hvm⟩ :=
    VerifyDecodePop.run u words 139 0x158c#64 hu rfl (by decide) rfl rfl rfl rfl rfl
  let w := saltBit.res.toState v
  have hvw := (symRunAux_sound {} verifyImage v verify_block_158c 0x158c#64 8 frameState
    saltBit.res saltBit codeAt_verify_block_158c (by simp [saltBit.res])).1
  rw [frame_eq v _ hvPc hv.stackReg] at hvw
  have hwMem := write_last v (limbValue words % 139) hv0
  have hwFrame := VerifyDecodeDigits.frame v w 172 (by decide) _ hwMem
  have hw := hv.of_frame (t := w) rfl hwFrame
    (by intro r hr; simp only [VerifyDecodeDigits.ranges, List.mem_singleton] at hr; subst r; exact .inl (by omega))
    (by
      intro a ha _ r hr
      simp only [VerifyDecodeDigits.ranges, List.mem_singleton] at hr
      subst r
      exact .inr ha)
  obtain ⟨kt, ct, t, quot, hkt, hct, hwt, htPc, ht0, htVal, htLen, htNe, htNorm, ht, htr, htm⟩ :=
    VerifyDecodePop.run w mid 2 0x15a8#64 hw rfl (by decide) rfl rfl rfl rfl rfl
  have hvVal' : limbValue mid = tail / 139 ^ 173 := by
    rw [hvVal, hs.value, Nat.div_div_eq_div_mul]
    rfl
  have hframeU : MemEqOutside VerifyDecodePop.ranges s v := hvm
  have hframeW := hframeU.append hwFrame
  refine ⟨8 + ks + 7 + kt, 8 + cs + 7 + ct, t, quot, by omega, by omega,
    ((hsu.trans huv).trans hvw).trans hwt, htPc, ht, by omega, htNe (hvNe hs.nonempty), htNorm,
    by rw [htVal, hvVal'], by rw [ht0, hvVal'], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv18 : v.getReg .x18 = s.getReg .x18 := hvr .x18 (by decide)
    have hw18 : w.getReg .x18 = v.getReg .x18 := rfl
    exact (htr .x18 (by decide)).trans (hw18.trans (hv18.trans hs.saltSrc))
  · have hv19 : v.getReg .x19 = 8589934584#64 := hvr .x19 (by decide)
    have hw19 : w.getReg .x19 = v.getReg .x19 := rfl
    exact (htr .x19 (by decide)).trans (hw19.trans hv19)
  · have hv20 : v.getReg .x20 = s.getReg .x20 := hvr .x20 (by decide)
    have hw20 : w.getReg .x20 = v.getReg .x20 := rfl
    exact (htr .x20 (by decide)).trans (hw20.trans (hv20.trans hs.mask32))
  · have hw8 : w.getReg .x8 = v.getReg .x10 := rfl
    rw [htr .x8 (by decide), hw8, hv0, hs.value]
  · intro j hj
    rw [VerifyDecodeBatches.pop_frame htm j hj]
    by_cases h : j < 172
    · rw [VerifyDecodeDigits.prior v w 172 j (by decide) h _ hwMem,
        VerifyDecodeBatches.pop_frame hframeU j hj]
      exact hs.written j h
    · have he : j = 172 := by omega
      subst j
      let a := addr 172
      let b := BitVec.ofNat 8 (limbValue words % 139)
      have hget : w.getByte a = (v.setByte a b).getByte a :=
        congrArg (fun mem : Word → Word => extractByte (mem (alignToDword a)) (byteOffset a)) hwMem
      calc
        w.getByte a = b := hget.trans (getByte_setByte_eq v a b)
        _ = BitVec.ofNat 8 (tail / 139 ^ 172 % 139) :=
          congrArg (fun n => BitVec.ofNat 8 (n % 139)) hs.value
  · exact hframeW.trans (htm.mono (fun _ ha r hr => ha r (List.mem_append.mpr (.inl hr))))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePrefix
