import ShrincsGolfCandidate.V3.SignWire

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

shrincs_block packTail := pathRun {} Images.signImage 0x11ec 100 0x1a54 SymState.init
shrincs_block signHalt := pathRun {} Images.signImage 0 3 0x11ec SymState.init
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x11f8 SymState.init

structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  ftsTop : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) ((Spec.sigWotsTop sig l).setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)


open Spec CounterWire SignWire

open Compact2942.CounterGroups

private def q0 (x : Word) : Word := x >>> (3 : Nat)
private def q7 (x : Word) : Word := rv64_divu x 7
private def highWord (a b c d f : Word) : Word :=
  ((((f >>> (12 : Nat)) * 143 + (d >>> (12 : Nat))) * 229 + (c >>> (12 : Nat))) * 230 +
    (b >>> (12 : Nat))) * 193 + (a >>> (12 : Nat))

private def fieldsW (a b c d f : Word) : CounterWire.Groups :=
  ⟨a.setWidth 12, b.setWidth 12, c.setWidth 12, d.setWidth 12, f.setWidth 12,
    (highWord a b c d f).setWidth 40⟩

private theorem widened_nat {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))]

private theorem q7_nat {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (q7 (x.setWidth 64)).toNat = x.toNat / 7 :=
  (RvCommon.wordDiv_toNat _ 7 (by decide) (by decide)).trans (congrArg (· / 7) (widened_nat x hw))

private theorem q0_nat {w : Nat} (x : BitVec w) (hw : w ≤ 64) :
    (q0 (x.setWidth 64)).toNat = x.toNat / 8 := by
  rw [q0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, widened_nat _ hw]

private theorem fieldsW_raw (r : CounterWire.Raw) :
    fieldsW (q0 (r.ht0.setWidth 64)) (q7 (r.ht1.setWidth 64)) (q7 (r.ht2.setWidth 64))
      (q7 (r.ht3.setWidth 64)) (q7 (r.fts.setWidth 64)) = compress r := by
  have h0 := r.ht0.isLt
  have h1 := r.ht1.isLt
  have h2 := r.ht2.isLt
  have h3 := r.ht3.isLt
  have hf := r.fts.isLt
  simp only [fieldsW, compress, rawGroups, Compact2942.CounterGroups.pack, highRank, Fields.mk.injEq]
  repeat' apply And.intro
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp (discharger := decide) only [highWord, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, q0_nat, q7_nat,
    show (143 : Word).toNat = 143 by decide, show (229 : Word).toNat = 229 by decide,
    show (230 : Word).toNat = 230 by decide, show (193 : Word).toNat = 193 by decide, Nat.reducePow]
  all_goals omega

private def slice (x : Word) (off width place : Nat) : Word :=
  (((x <<< (64-off-width)) >>> (64-width)) <<< place)

private def values (w0 w1 w2 w3 bgs a b c d f rank : Word) : Fin 4 → Word
  | 0 => (w0 ||| (w2 <<< (21 : Nat)) ||| slice a 0 12 41) ||| slice b 0 11 53
  | 1 => ((w1 ||| (w3 <<< (22 : Nat)) ||| slice b 11 1 44) ||| slice c 0 12 45) ||| slice d 0 7 57
  | 2 => (bgs ||| slice d 7 5 55) ||| slice f 0 4 60
  | 3 => ((f <<< (52 : Nat)) >>> (56 : Nat)) ||| slice rank 0 40 8

private def memoryValues (s : MachineState) : Fin 4 → Word :=
  let a := q0 (s.getMem 0x23e0)
  let b := q7 (s.getMem 0x23e8)
  let c := q7 (s.getMem 0x23f0)
  let d := q7 (s.getMem 0x23f8)
  let f := q7 (s.getMem 0x2400)
  values (s.getMem 0x2410) (s.getMem 0x2418) (s.getMem 0x2420) (s.getMem 0x2428)
    (s.getMem 0x2408) a b c d f (highWord a b c d f)

private theorem machine_word (s : MachineState) (i : Fin 4) :
    (packTail.res.toState s).getMem (BitVec.ofNat 64 (3040 + 8*i.val)) = memoryValues s i := by
  fin_cases i <;> rfl

private theorem parts (nodes : BitVec 23296) (w0 : BitVec 21) (w1 : BitVec 22) (w2 : BitVec 20) (w3 : BitVec 22)
    (tops : BitVec 55) (a b c d f r : Word) (i : Fin 4) :
    values (w0.setWidth 64) (w1.setWidth 64) (w2.setWidth 64) (w3.setWidth 64) (tops.setWidth 64)
      a b c d f r i = shortWord ⟨nodes, w2 ++ w0, w3 ++ w1, tops⟩
      ⟨a.setWidth 12, b.setWidth 12, c.setWidth 12, d.setWidth 12, f.setWidth 12, r.setWidth 40⟩ i := by
  let bits := (((((r.setWidth 40 ++ f.setWidth 12) ++ d.setWidth 12) ++ c.setWidth 12) ++ b.setWidth 12) ++ a.setWidth 12)
  have bitseq : Compact2942.CounterGroups.wire.symm
      ⟨a.setWidth 12, b.setWidth 12, c.setWidth 12, d.setWidth 12, f.setWidth 12, r.setWidth 40⟩ = bits := rfl
  simp only [shortWord, bitseq, splitAt, bits]
  fin_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;> interval_cases k <;>
    simp (discharger := decide) only [values, slice, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false] <;>
    repeat' first | rw [BitVec.getLsbD_append] | simp (config := { failIfUnchanged := true }) (discharger := decide) only [BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
  all_goals rfl

attribute [local irreducible] Spec.sigFtsTop Spec.sigWotsTop Spec.encodeSigLong

private theorem tail_correct (s : MachineState) (sig : Sig) (hs : TailFields s sig) (i : Fin 4) :
    MemWord (packTail.res.toState s) (3040 + 8*i.val) (shortWord (sigPayload sig) (compress (sigRaw sig)) i) := by
  have cf := hs.ftsCounter
  have ft := hs.ftsTop
  have c0 := hs.wotsCounter 0
  have c1 := hs.wotsCounter 1
  have c2 := hs.wotsCounter 2
  have c3 := hs.wotsCounter 3
  have w0 := hs.wotsTop 0
  have w1 := hs.wotsTop 1
  have w2 := hs.wotsTop 2
  have w3 := hs.wotsTop 3
  simp only [MemWord] at cf ft c0 c1 c2 c3 w0 w1 w2 w3
  change s.getMem 0x2400 = _ at cf
  change s.getMem 0x2408 = _ at ft
  change s.getMem 0x23e0 = _ at c0
  change s.getMem 0x23e8 = _ at c1
  change s.getMem 0x23f0 = _ at c2
  change s.getMem 0x23f8 = _ at c3
  change s.getMem 0x2410 = _ at w0
  change s.getMem 0x2418 = _ at w1
  change s.getMem 0x2420 = _ at w2
  change s.getMem 0x2428 = _ at w3
  let a := q0 ((sig.ht 0).ctr.setWidth 64)
  let b := q7 ((sig.ht 1).ctr.setWidth 64)
  let c := q7 ((sig.ht 2).ctr.setWidth 64)
  let d := q7 ((sig.ht 3).ctr.setWidth 64)
  let f := q7 (sig.ctrFts.setWidth 64)
  have g : fieldsW a b c d f = compress (sigRaw sig) := fieldsW_raw (sigRaw sig)
  have frame := parts (sigPayload sig).nodes (sigWotsTop sig 0) (sigWotsTop sig 1) (sigWotsTop sig 2)
    (sigWotsTop sig 3) (sigFtsTop sig) a b c d f (highWord a b c d f) i
  change values _ _ _ _ _ a b c d f (highWord a b c d f) i =
    shortWord (sigPayload sig) (fieldsW a b c d f) i at frame
  change (packTail.res.toState s).getMem _ = _
  refine (machine_word s i).trans (?_ : memoryValues s i = _) 
  rw [← g, ← frame]
  unfold memoryValues
  rw [cf, ft, c0, c1, c2, c3, w0, w1, w2, w3]

private theorem tail_frame (s : MachineState) :
    Frame s (packTail.res.toState s) (fun a => 3040 ≤ a ∧ a < 3072) :=
  Frame.of_constant_writes s packTail.res _ (by decide +kernel)

theorem packTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x1a54)
    (hs : TailFields s sig) :
    let t := packTail.res.toState s
    Steps Images.signImage s 79 103 t ∧ t.pc = 0x11ec ∧
      (∀ i : Fin 4, MemWord t (3040 + 8 * i.val)
        (shortWord (sigPayload sig) (compress (sigRaw sig)) i)) ∧
      Frame s t (fun a => 3040 ≤ a ∧ a < 3072) :=
  ⟨blockSteps packTail hp trivial, rfl, tail_correct s sig hs, tail_frame s⟩

theorem signHalt_exec {s : MachineState} (hp : s.pc = 0x11ec) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.success, signHalt.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signHalt.res.toState s) := blockSteps signHalt hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signHalt s trivial rfl) (by rfl)]
  have he : (signHalt.res.toState s).getReg .x10 = 0 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x11f8) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignTailRefinement
