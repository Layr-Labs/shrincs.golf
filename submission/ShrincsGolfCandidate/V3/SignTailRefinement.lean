import ShrincsGolfCandidate.V3.SignWire

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

shrincs_block packTail := pathRun {} Images.signImage 0x1298 80 0x1cc0 SymState.init
shrincs_block signHalt := pathRun {} Images.signImage 0 3 0x1298 SymState.init
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x12a4 SymState.init

structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  ftsTop : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) ((Spec.sigWotsTop sig l).setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)


open Spec CounterWire SignWire

private def half {n : Nat} (x : BitVec n) : Word := x.setWidth 64 >>> (1 : Nat)
private def third {n : Nat} (x : BitVec n) : Word := rv64_divu (x.setWidth 64) 3
private def rankWord (g1 g2 g3 : Word) : Word :=
  (((g3 >>> (17 : Nat)) * 3 + (g2 >>> (20 : Nat))) * 13 + (g1 >>> (18 : Nat)))

private def machineGroups (r : Raw) : Groups :=
  let f := third r.fts
  let g0 := third r.ht0
  let g1 := half r.ht1
  let g2 := half r.ht2
  let g3 := half r.ht3
  ⟨f.setWidth 23, g0.setWidth 21, g1.setWidth 18, g2.setWidth 20, g3.setWidth 17,
   (rankWord g1 g2 g3).setWidth 9⟩

private theorem half_nat {n : Nat} (x : BitVec n) (hn : n ≤ 64) : (half x).toNat = x.toNat / 2 := by
  rw [half, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn))]

private theorem third_nat {n : Nat} (x : BitVec n) (hn : n ≤ 64) : (third x).toNat = x.toNat / 3 := by
  have eq : (x.setWidth 64).toNat = x.toNat := (BitVec.toNat_setWidth _ _).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)))
  exact (RvCommon.wordDiv_toNat (x.setWidth 64) 3 (by decide) (by decide)).trans (congrArg (· / 3) eq)

private theorem machine_groups (r : Raw) : machineGroups r = compress r := by
  have h1 : r.ht1.toNat < 8388608 := r.ht1.isLt
  have h2 : r.ht2.toNat < 8388608 := r.ht2.isLt
  have h3 : r.ht3.toNat < 4194304 := r.ht3.isLt
  have rank : (rankWord (half r.ht1) (half r.ht2) (half r.ht3)).toNat =
      r.ht1.toNat / 2 / 262144 + 13 * (r.ht2.toNat / 2 / 1048576 + 3 * (r.ht3.toNat / 2 / 131072)) := by
    simp (discharger := decide) only [rankWord, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, half_nat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show (3 : Word).toNat = 3 by decide, show (13 : Word).toNat = 13 by decide]
    omega
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq <;>
    simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      half_nat, third_nat, rank, Nat.reducePow]

private def word2 (g0 g1 g2 g3 : Word) : Word :=
  ((((g0 >>> (20 : Nat)) &&& 1 ||| ((g1 <<< (46 : Nat)) >>> (45 : Nat))) |||
      ((g2 <<< (44 : Nat)) >>> (25 : Nat))) ||| ((g3 <<< (47 : Nat)) >>> (8 : Nat))) |||
    (rankWord g1 g2 g3 <<< (56 : Nat))

private def word3 (bgs g1 g2 g3 : Word) : Word :=
  bgs ||| (((rankWord g1 g2 g3 >>> (8 : Nat)) &&& 1) <<< (55 : Nat))

private def tailValue (s : MachineState) : Fin 4 → Word
  | 0 => s.getMem 0x2410 ||| (s.getMem 0x2420 <<< (21 : Nat)) |||
          (rv64_divu (s.getMem 0x2400) 3 <<< (41 : Nat))
  | 1 => s.getMem 0x2418 ||| (s.getMem 0x2428 <<< (22 : Nat)) |||
          (rv64_divu (s.getMem 0x23e0) 3 <<< (44 : Nat))
  | 2 => word2 (rv64_divu (s.getMem 0x23e0) 3) (s.getMem 0x23e8 >>> (1 : Nat))
      (s.getMem 0x23f0 >>> (1 : Nat)) (s.getMem 0x23f8 >>> (1 : Nat))
  | 3 => word3 (s.getMem 0x2408) (s.getMem 0x23e8 >>> (1 : Nat))
      (s.getMem 0x23f0 >>> (1 : Nat)) (s.getMem 0x23f8 >>> (1 : Nat))

private theorem machine_word (s : MachineState) (i : Fin 4) :
    (packTail.res.toState s).getMem (BitVec.ofNat 64 (3040 + 8*i.val)) = tailValue s i := by
  fin_cases i <;> rfl

private theorem bitOne (i : Nat) : (1 : Word).getLsbD i = decide (i = 0) := by
  change (1#64).getLsbD i = _
  rw [BitVec.getLsbD_one]
  rfl

private theorem form0 (w0 : BitVec 21) (w2 : BitVec 20) (f : Word) :
    w0.setWidth 64 ||| (w2.setWidth 64 <<< (21 : Nat)) ||| (f <<< (41 : Nat)) =
      f.setWidth 23 ++ (w2 ++ w0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form1 (w1 w3 : BitVec 22) (g0 : Word) :
    w1.setWidth 64 ||| (w3.setWidth 64 <<< (22 : Nat)) ||| (g0 <<< (44 : Nat)) =
      (g0.setWidth 21).extractLsb' 0 20 ++ (w3 ++ w1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form2 (g0 g1 g2 g3 rank : Word) :
    (((((g0 >>> (20 : Nat)) &&& 1) ||| ((g1 <<< (46 : Nat)) >>> (45 : Nat))) |||
       ((g2 <<< (44 : Nat)) >>> (25 : Nat))) ||| ((g3 <<< (47 : Nat)) >>> (8 : Nat))) |||
      (rank <<< (56 : Nat)) =
    (rank.setWidth 9).extractLsb' 0 8 ++ (g3.setWidth 17 ++
      (g2.setWidth 20 ++ (g1.setWidth 18 ++ (g0.setWidth 21).extractLsb' 20 1))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form3 (bgs : BitVec 55) (rank : Word) :
    bgs.setWidth 64 ||| (((rank >>> (8 : Nat)) &&& 1) <<< (55 : Nat)) =
      ((rank.setWidth 9).extractLsb' 8 1 ++ bgs).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem tail_correct (s : MachineState) (sig : Sig) (hs : TailFields s sig) (i : Fin 4) :
    MemWord (packTail.res.toState s) (3040 + 8*i.val)
      (shortWord (sigPayload sig) (compress (sigRaw sig)) i) := by
  unfold MemWord
  rw [machine_word, ← machine_groups]
  have cf : s.getMem 0x2400 = _ := hs.ftsCounter
  have ft : s.getMem 0x2408 = _ := hs.ftsTop
  have c0 : s.getMem 0x23e0 = _ := hs.wotsCounter 0
  have c1 : s.getMem 0x23e8 = _ := hs.wotsCounter 1
  have c2 : s.getMem 0x23f0 = _ := hs.wotsCounter 2
  have c3 : s.getMem 0x23f8 = _ := hs.wotsCounter 3
  have w0 : s.getMem 0x2410 = _ := hs.wotsTop 0
  have w1 : s.getMem 0x2418 = _ := hs.wotsTop 1
  have w2 : s.getMem 0x2420 = _ := hs.wotsTop 2
  have w3 : s.getMem 0x2428 = _ := hs.wotsTop 3
  fin_cases i
  · simp only [tailValue, cf, w0, w2]
    exact form0 _ _ _
  · simp only [tailValue, c0, w1, w3]
    exact form1 _ _ _
  · simp only [tailValue, c0, c1, c2, c3]
    exact form2 _ _ _ _ _
  · simp only [tailValue, ft, c1, c2, c3]
    exact form3 _ _

private theorem tail_frame (s : MachineState) :
    Frame s (packTail.res.toState s) (fun a => 3040 ≤ a ∧ a < 3072) :=
  Frame.of_constant_writes s packTail.res _ (by decide +kernel)

theorem packTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x1cc0)
    (hs : TailFields s sig) :
    let t := packTail.res.toState s
    Steps Images.signImage s 61 73 t ∧ t.pc = 0x1298 ∧
      (∀ i : Fin 4, MemWord t (3040 + 8 * i.val)
        (shortWord (sigPayload sig) (compress (sigRaw sig)) i)) ∧
      Frame s t (fun a => 3040 ≤ a ∧ a < 3072) :=
  ⟨blockSteps packTail hp trivial, rfl, tail_correct s sig hs, tail_frame s⟩

theorem signHalt_exec {s : MachineState} (hp : s.pc = 0x1298) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.success, signHalt.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signHalt.res.toState s) := blockSteps signHalt hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signHalt s trivial rfl) (by rfl)]
  have he : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x12a4) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignTailRefinement
