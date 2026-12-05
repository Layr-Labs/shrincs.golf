import ShrincsGolfCandidate.V3.CarryShuffle

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 60000

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

shrincs_block packTail := pathRun {} Images.signImage 0x1298 36 0x1cc0 SymState.init
shrincs_block signHalt := pathRun {} Images.signImage 0 42 0x1298 SymState.init
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x12a4 SymState.init

structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  ftsTop : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) ((Spec.sigWotsTop sig l).setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)

private theorem t0 (w0 : BitVec 21) (w2 : BitVec 20) (c0 : BitVec 23) :
    w0.setWidth 64 ||| (w2.setWidth 64 <<< 21) ||| (c0.setWidth 64 <<< 41) =
      (c0 ++ (w2 ++ w0)).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]


private theorem t1 (w1 w3 : BitVec 22) (c1 : BitVec 23) :
    w1.setWidth 64 ||| (w3.setWidth 64 <<< 22) ||| (c1.setWidth 64 <<< 44) =
      (c1.extractLsb' 0 20 ++ (w3 ++ w1)).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]


private theorem t2 (c1 c2 : BitVec 23) (c3 : BitVec 22) (cf : BitVec 25) :
    (c1.setWidth 64 >>> 20) ||| (c2.setWidth 64 <<< 3) |||
        (c3.setWidth 64 <<< 26) ||| (cf.setWidth 64 <<< 48) =
      (cf.extractLsb' 0 16 ++ (c3 ++ (c2 ++ c1.extractLsb' 20 3))).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]


private theorem t3 (ft : BitVec 55) (cf : BitVec 25) :
    ft.setWidth 64 ||| ((cf.setWidth 64 >>> 16) <<< 55) =
      (cf.extractLsb' 16 9 ++ ft).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]


private theorem packTail_word0 (s : MachineState) :
    (packTail.res.toState s).getMem 0xbe0 =
      s.getMem 0x2410 ||| (s.getMem 0x2420 <<< 21) ||| (s.getMem 0x23e0 <<< 41) := rfl

private theorem packTail_word1 (s : MachineState) :
    (packTail.res.toState s).getMem 0xbe8 =
      s.getMem 0x2418 ||| (s.getMem 0x2428 <<< 22) ||| (s.getMem 0x23e8 <<< 44) := rfl

private theorem packTail_word2 (s : MachineState) :
    (packTail.res.toState s).getMem 0xbf0 =
      (s.getMem 0x23e8 >>> 20) ||| (s.getMem 0x23f0 <<< 3) |||
        (s.getMem 0x23f8 <<< 26) ||| (s.getMem 0x2400 <<< 48) := rfl

private theorem packTail_word3 (s : MachineState) :
    (packTail.res.toState s).getMem 0xbf8 =
      s.getMem 0x2408 ||| ((s.getMem 0x2400 >>> 16) <<< 55) := rfl

attribute [local irreducible] Spec.sigWotsTop Spec.sigFtsTop

private theorem widen_cast {n m : Nat} (x : BitVec n) (he : n = m) :
    (x.cast he).setWidth 64 = x.setWidth 64 := by
  cases he
  rfl

private theorem tailWord0 (s : MachineState) (sig : Spec.Sig) (hs : TailFields s sig) :
    (packTail.res.toState s).getMem 0xbe0 = Spec.sigTailWord sig ⟨0, by decide⟩ := by
  have hw0 : s.getMem 0x2410 = _ := hs.wotsTop ⟨0, by decide⟩
  have hw2 : s.getMem 0x2420 = _ := hs.wotsTop ⟨2, by decide⟩
  have hc0 : s.getMem 0x23e0 = _ := hs.wotsCounter ⟨0, by decide⟩
  rw [packTail_word0, hw0, hw2, hc0]
  simp only [Spec.sigTailWord]
  have he := t0 ((Spec.sigWotsTop sig ⟨0, by decide⟩).cast (by decide))
    ((Spec.sigWotsTop sig ⟨2, by decide⟩).cast (by decide)) ((sig.ht ⟨0, by decide⟩).ctr.cast (by decide))
  simpa only [widen_cast] using he

private theorem tailWord1 (s : MachineState) (sig : Spec.Sig) (hs : TailFields s sig) :
    (packTail.res.toState s).getMem 0xbe8 = Spec.sigTailWord sig ⟨1, by decide⟩ := by
  have hw1 : s.getMem 0x2418 = _ := hs.wotsTop ⟨1, by decide⟩
  have hw3 : s.getMem 0x2428 = _ := hs.wotsTop ⟨3, by decide⟩
  have hc1 : s.getMem 0x23e8 = _ := hs.wotsCounter ⟨1, by decide⟩
  rw [packTail_word1, hw1, hw3, hc1]
  simp only [Spec.sigTailWord]
  have he := t1 ((Spec.sigWotsTop sig ⟨1, by decide⟩).cast (by decide))
    ((Spec.sigWotsTop sig ⟨3, by decide⟩).cast (by decide)) ((sig.ht ⟨1, by decide⟩).ctr.cast (by decide))
  simpa only [widen_cast] using he

private theorem tailWord2 (s : MachineState) (sig : Spec.Sig) (hs : TailFields s sig) :
    (packTail.res.toState s).getMem 0xbf0 = Spec.sigTailWord sig ⟨2, by decide⟩ := by
  have hc1 : s.getMem 0x23e8 = _ := hs.wotsCounter ⟨1, by decide⟩
  have hc2 : s.getMem 0x23f0 = _ := hs.wotsCounter ⟨2, by decide⟩
  have hc3 : s.getMem 0x23f8 = _ := hs.wotsCounter ⟨3, by decide⟩
  have hcf : s.getMem 0x2400 = _ := hs.ftsCounter
  rw [packTail_word2, hc1, hc2, hc3, hcf]
  simp only [Spec.sigTailWord]
  have he := t2 ((sig.ht ⟨1, by decide⟩).ctr.cast (by decide))
    ((sig.ht ⟨2, by decide⟩).ctr.cast (by decide)) ((sig.ht ⟨3, by decide⟩).ctr.cast (by decide)) sig.ctrFts
  simpa only [widen_cast] using he

private theorem tailWord3 (s : MachineState) (sig : Spec.Sig) (hs : TailFields s sig) :
    (packTail.res.toState s).getMem 0xbf8 = Spec.sigTailWord sig ⟨3, by decide⟩ := by
  have hcf : s.getMem 0x2400 = _ := hs.ftsCounter
  have hft : s.getMem 0x2408 = _ := hs.ftsTop
  rw [packTail_word3, hft, hcf]
  simp only [Spec.sigTailWord]
  exact t3 (Spec.sigFtsTop sig) sig.ctrFts

private theorem tail_frame (s : MachineState) :
    Frame s (packTail.res.toState s) (fun a => 3040 ≤ a ∧ a < 3072) :=
  Frame.of_constant_writes s packTail.res _ (by decide +kernel)

theorem packTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x1cc0)
    (hs : TailFields s sig) :
    let t := packTail.res.toState s
    Steps Images.signImage s 35 35 t ∧ t.pc = 0x1298 ∧
      (∀ i : Fin 4, MemWord t (3040 + 8 * i.val) (Spec.sigTailWord sig i)) ∧
      Frame s t (fun a => 3040 ≤ a ∧ a < 3072) :=
  ⟨blockSteps packTail hp trivial, rfl,
    by
      intro i
      rcases i with ⟨i, hi⟩
      interval_cases i
      · exact tailWord0 s sig hs
      · exact tailWord1 s sig hs
      · exact tailWord2 s sig hs
      · exact tailWord3 s sig hs,
    tail_frame s⟩

theorem packedBuffer {s : MachineState} {b : Bytes 2944} (input : readBuffer s 128 2944 = b) :
    readBuffer (signHalt.res.toState s) 128 2938 = CarryWire.pack b := by
  have before : CarryShuffle.Words s b := by
    intro i hi
    have rb := readBuffer_extract_word s 128 2944 i (by omega)
    rw [input, readBuffer_word _ _ (by omega) (by omega)] at rb
    exact rb.symm
  have output := CarryShuffle.packWords before
  apply buffer_ext
  intro i hi
  have hr : 128+i = 128+8*(i/8)+i%8 := by omega
  rw [readBuffer_byte _ _ _ _ hi, hr, getByte_at_word _ _ _ (by omega) (by omega) (by omega)]
  have wd : (signHalt.res.toState s).getMem (BitVec.ofNat 64 (128+8*(i/8))) =
      CarryWire.atWord (CarryWire.pack b) (i/8) := output (i/8) (by omega)
  rw [wd, CarryWire.atWord, RvCommon.extract_extract _ _ _ _ _ (by omega),
    show 64*(i/8)+8*(i%8) = 8*i by omega]

theorem signHalt_exec {s : MachineState} (hp : s.pc = 0x1298) (fuel : Nat) :
    execute Images.signImage (fuel + (signHalt.res.steps + 1)) s =
      pure ⟨.success, signHalt.res.toState s, signHalt.res.cycles + 1, 0⟩ := by
  have hs := blockSteps signHalt (s := s) hp trivial
  rw [show fuel + (signHalt.res.steps + 1) = fuel + 1 + signHalt.res.steps by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signHalt s trivial rfl) (by rfl)]
  have he : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, he, Nat.add_comm]

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x12a4) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignTailRefinement
