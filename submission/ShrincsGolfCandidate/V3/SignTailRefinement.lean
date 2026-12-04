import ShrincsGolfCandidate.V3.SignWire

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

shrincs_block packTail := pathRun {} Images.signImage 0x2178 100 0x1bcc hashBases
shrincs_block signHalt := pathRun {} Images.signImage 0 3 0x128c SymState.init
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x1298 SymState.init

structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  ftsTop : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) ((Spec.sigWotsTop sig l).setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)


open Spec CounterWire SignWire


private def seventh {n : Nat} (x : BitVec n) : Word := rv64_divu (x.setWidth 64) 7

private def rankWord (f a b c d : Word) : Word :=
  (((((f >>> (15 : Nat))*17 + (d >>> (15 : Nat)))*26 + (c >>> (15 : Nat)))*27 + (b >>> (15 : Nat)))*25 +
    (a >>> (15 : Nat)))

private def machineGroups (r : Raw) : Groups :=
  let f := seventh r.fts
  let a := seventh r.ht0
  let b := seventh r.ht1
  let c := seventh r.ht2
  let d := seventh r.ht3
  ⟨f.setWidth 15,a.setWidth 15,b.setWidth 15,c.setWidth 15,d.setWidth 15,(rankWord f a b c d).setWidth 25⟩

private theorem seventh_nat {n : Nat} (x : BitVec n) (hn : n ≤ 64) : (seventh x).toNat = x.toNat / 7 := by
  have eq : (x.setWidth 64).toNat = x.toNat := (BitVec.toNat_setWidth _ _).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)))
  exact (RvCommon.wordDiv_toNat (x.setWidth 64) 7 (by decide) (by decide)).trans (congrArg (· / 7) eq)

private theorem machine_groups (r : Raw) : machineGroups r = compress r := by
  have hf : r.fts.toNat < 33554432 := r.fts.isLt
  have h0 : r.ht0.toNat < 8388608 := r.ht0.isLt
  have h1 : r.ht1.toNat < 8388608 := r.ht1.isLt
  have h2 : r.ht2.toNat < 8388608 := r.ht2.isLt
  have h3 : r.ht3.toNat < 4194304 := r.ht3.isLt
  have rank : (rankWord (seventh r.fts) (seventh r.ht0) (seventh r.ht1) (seventh r.ht2) (seventh r.ht3)).toNat =
      mixedRank (r.fts.toNat/7/32768) (r.ht0.toNat/7/32768) (r.ht1.toNat/7/32768)
        (r.ht2.toNat/7/32768) (r.ht3.toNat/7/32768) := by
    simp (discharger := decide) only [rankWord, mixedRank, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, seventh_nat, Nat.reducePow,
      show (17 : Word).toNat = 17 by decide, show (26 : Word).toNat = 26 by decide,
      show (27 : Word).toNat = 27 by decide, show (25 : Word).toNat = 25 by decide]
    omega
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq <;>
    simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, seventh_nat, rank]

private def word0 (w0 w2 f a : Word) : Word :=
  w0 ||| (w2 <<< (21 : Nat)) ||| ((f <<< (49 : Nat)) >>> (8 : Nat)) ||| (a <<< (56 : Nat))

private def word1 (w1 w3 a b : Word) : Word :=
  w1 ||| (w3 <<< (22 : Nat)) ||| (((a >>> (8 : Nat)) &&& 127) <<< (44 : Nat)) ||| (b <<< (51 : Nat))

private def word2 (b c d rank flags : Word) : Word :=
  ((b >>> (13 : Nat)) &&& 3) ||| ((c <<< (49 : Nat)) >>> (47 : Nat)) |||
    ((d <<< (49 : Nat)) >>> (32 : Nat)) ||| ((rank <<< (39 : Nat)) >>> (7 : Nat)) ||| (flags <<< (57 : Nat))

private def tailValue (s : MachineState) (i : Fin 4) : Word :=
  let f := rv64_divu (s.getMem 0x2400) 7
  let a := rv64_divu (s.getMem 0x23e0) 7
  let b := rv64_divu (s.getMem 0x23e8) 7
  let c := rv64_divu (s.getMem 0x23f0) 7
  let d := rv64_divu (s.getMem 0x23f8) 7
  match i with
  | 0 => word0 (s.getMem 0x2410) (s.getMem 0x2420) f a
  | 1 => word1 (s.getMem 0x2418) (s.getMem 0x2428) a b
  | 2 => word2 b c d (rankWord f a b c d) (s.getMem 0x2408)
  | 3 => s.getMem 0x2408 >>> (7 : Nat)

private theorem machine_word (s : MachineState) (i : Fin 4) :
    (packTail.res.toState s).getMem (BitVec.ofNat 64 (3040 + 8*i.val)) = tailValue s i := by
  fin_cases i <;> rfl

private theorem bits3 (i : Nat) : (3 : Word).getLsbD i = decide (i < 2) := by
  rw [show (3 : Word) = (BitVec.allOnes 2).setWidth 64 by decide,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases small : i<2
  · simp [small, show i<64 by omega]
  · simp [small]

private theorem bits127 (i : Nat) : (127 : Word).getLsbD i = decide (i < 7) := by
  rw [show (127 : Word) = (BitVec.allOnes 7).setWidth 64 by decide,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases small : i<7
  · simp [small, show i<64 by omega]
  · simp [small]

private theorem form0 (w0 : BitVec 21) (w2 : BitVec 20) (f a : Word) :
    word0 (w0.setWidth 64) (w2.setWidth 64) f a =
      (a.setWidth 15).extractLsb' 0 8 ++ (f.setWidth 15 ++ (w2 ++ w0)) := by
  unfold word0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form1 (w1 w3 : BitVec 22) (a b : Word) :
    word1 (w1.setWidth 64) (w3.setWidth 64) a b =
      (b.setWidth 15).extractLsb' 0 13 ++ ((a.setWidth 15).extractLsb' 8 7 ++ (w3 ++ w1)) := by
  unfold word1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form2 (b c d rank : Word) (flags : BitVec 55) :
    word2 b c d rank (flags.setWidth 64) =
      flags.extractLsb' 0 7 ++ (rank.setWidth 25 ++ (d.setWidth 15 ++ (c.setWidth 15 ++ (b.setWidth 15).extractLsb' 13 2))) := by
  unfold word2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem form3 (flags : BitVec 55) :
    flags.setWidth 64 >>> (7 : Nat) =
      (flags.extractLsb' 7 48).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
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
  · simp only [tailValue, cf, c0, w0, w2]
    exact form0 _ _ _ _
  · simp only [tailValue, c0, c1, w1, w3]
    exact form1 _ _ _ _
  · simp only [tailValue, cf, c0, c1, c2, c3, ft]
    exact form2 _ _ _ _ _
  · simp only [tailValue, ft]
    exact form3 _

private theorem tail_frame (s : MachineState) :
    Frame s (packTail.res.toState s) (fun a => 3040 ≤ a ∧ a < 3072) :=
  Frame.of_constant_writes s packTail.res _ (by decide +kernel)

theorem packTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x1bcc)
    (hin : s.getReg .x31 = 0x2000) (hout : s.getReg .x3 = 0x2200) (hs : TailFields s sig) :
    let t := packTail.res.toState s
    Steps Images.signImage s 71 98 t ∧ t.pc = 0x2178 ∧
      (∀ i : Fin 4, MemWord t (3040 + 8 * i.val)
        (shortWord (sigPayload sig) (compress (sigRaw sig)) i)) ∧
      Frame s t (fun a => 3040 ≤ a ∧ a < 3072) :=
  ⟨hashBasesSteps packTail hp hin hout trivial, rfl, tail_correct s sig hs, tail_frame s⟩

theorem signHalt_exec {s : MachineState} (hp : s.pc = 0x128c) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.success, signHalt.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signHalt.res.toState s) := blockSteps signHalt hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signHalt s trivial rfl) (by rfl)]
  have he : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x1298) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignTailRefinement
