import ShrincsGolfCandidate.V3.CarryViews
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.CarryShuffle

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv CarryWire
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

shrincs_block packBlock := pathRun {} Images.signImage 0x129c 50 0x1298 SymState.init
shrincs_block unpackBlock := pathRun {} Images.verifyImage 0x1004 50 0x1000 SymState.init

def Words {n : Nat} (s : MachineState) (b : Bytes n) : Prop :=
  ∀ j < 368, MemWord s (128 + 8*j) (atWord b j)

private def changed (a : Nat) : Prop :=
  a = 1424 ∨ a = 1920 ∨ a = 2400 ∨ a = 2896 ∨ a = 3040 ∨ a = 3048 ∨ a = 3056 ∨ a = 3064
private instance : DecidablePred changed := fun a => by unfold changed; infer_instance

theorem packFrame (s : MachineState) : Frame s (packBlock.res.toState s) changed :=
  Frame.of_constant_writes s packBlock.res _ (by decide +kernel)

theorem unpackFrame (s : MachineState) : Frame s (unpackBlock.res.toState s) changed :=
  Frame.of_constant_writes s unpackBlock.res _ (by decide +kernel)

macro "carry_bits" : tactic => `(tactic|
   (apply BitVec.eq_of_getLsbD_eq
    intro i hi
    repeat rw [BitVec.getLsbD_setWidth]
    repeat rw [BitVec.getLsbD_append]
    interval_cases i <;>
      simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
        BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
        BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
      (try (repeat rw [BitVec.getLsbD_append])) <;>
      try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
        Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false, BitVec.getLsbD_zero] <;> first | rfl | decide | exact BitVec.getLsbD_zero.symm))

private theorem packBits0 (a : Limbs) : (((a.x1 >>> (13 : Nat)) <<< (52 : Nat)) ||| (a.x0 >>> (12 : Nat))) = trailer (upper a) 0 := by
  dsimp only [trailer, upper, CounterWire.splitAt]
  carry_bits

private theorem packBits1 (a : Limbs) : (((a.x1 >>> (13 : Nat)) >>> (12 : Nat)) ||| ((a.x2 >>> (12 : Nat)) <<< (39 : Nat))) = trailer (upper a) 1 := by
  dsimp only [trailer, upper, CounterWire.splitAt]
  carry_bits

private theorem packBits2 (a : Limbs) : (((a.x2 >>> (12 : Nat)) >>> (25 : Nat)) ||| ((a.x3 >>> (11 : Nat)) <<< (27 : Nat))) = trailer (upper a) 2 := by
  dsimp only [trailer, upper, CounterWire.splitAt]
  carry_bits

private theorem packBits3 (a : Limbs) : ((a.x3 >>> (11 : Nat)) >>> (37 : Nat)) = trailer (upper a) 3 := by
  dsimp only [trailer, upper, CounterWire.splitAt]
  carry_bits

private theorem unpackBits0 (a : Upper) : ((trailer a 0) <<< (12 : Nat)) = (cleared a).x0 := by
  dsimp only [trailer, cleared]
  carry_bits
  all_goals decide

private theorem unpackBits1 (a : Upper) : ((((trailer a 0) >>> (52 : Nat)) ||| ((trailer a 1) <<< (12 : Nat))) <<< (13 : Nat)) = (cleared a).x1 := by
  dsimp only [trailer, cleared]
  carry_bits
  all_goals decide

private theorem unpackBits2 (a : Upper) : ((((trailer a 1) >>> (39 : Nat)) ||| ((trailer a 2) <<< (25 : Nat))) <<< (12 : Nat)) = (cleared a).x2 := by
  dsimp only [trailer, cleared]
  carry_bits
  all_goals decide

private theorem unpackBits3 (a : Upper) : ((((trailer a 2) >>> (27 : Nat)) ||| ((trailer a 3) <<< (37 : Nat))) <<< (11 : Nat)) = (cleared a).x3 := by
  dsimp only [trailer, cleared]
  carry_bits
  all_goals decide

private theorem packMoved0 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 1424 (atWord (pack b) 162) := by
  rw [pack_moved0]
  exact hs 364 (by decide)

private theorem packMoved1 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 1920 (atWord (pack b) 224) := by
  rw [pack_moved1]
  exact hs 365 (by decide)

private theorem packMoved2 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 2400 (atWord (pack b) 284) := by
  rw [pack_moved2]
  exact hs 366 (by decide)

private theorem packMoved3 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 2896 (atWord (pack b) 346) := by
  rw [pack_moved3]
  exact hs 367 (by decide)

private theorem packFragment0 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 3040 (atWord (pack b) 364) := by
  change ((((s.getMem 1920) >>> (13 : Nat)) <<< (52 : Nat)) ||| ((s.getMem 1424) >>> (12 : Nat))) = _
  rw [show atWord (pack b) 364 = _ from pack_trailer b 0]
  rw [show s.getMem 1424 = _ from (hs 162 (by decide)).trans (long_limb0 b).symm]
  rw [show s.getMem 1920 = _ from (hs 224 (by decide)).trans (long_limb1 b).symm]
  exact packBits0 _

private theorem packFragment1 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 3048 (atWord (pack b) 365) := by
  change ((((s.getMem 1920) >>> (13 : Nat)) >>> (12 : Nat)) ||| (((s.getMem 2400) >>> (12 : Nat)) <<< (39 : Nat))) = _
  rw [show atWord (pack b) 365 = _ from pack_trailer b 1]
  rw [show s.getMem 1920 = _ from (hs 224 (by decide)).trans (long_limb1 b).symm]
  rw [show s.getMem 2400 = _ from (hs 284 (by decide)).trans (long_limb2 b).symm]
  exact packBits1 _

private theorem packFragment2 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 3056 (atWord (pack b) 366) := by
  change ((((s.getMem 2400) >>> (12 : Nat)) >>> (25 : Nat)) ||| (((s.getMem 2896) >>> (11 : Nat)) <<< (27 : Nat))) = _
  rw [show atWord (pack b) 366 = _ from pack_trailer b 2]
  rw [show s.getMem 2400 = _ from (hs 284 (by decide)).trans (long_limb2 b).symm]
  rw [show s.getMem 2896 = _ from (hs 346 (by decide)).trans (long_limb3 b).symm]
  exact packBits2 _

private theorem packFragment3 {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    MemWord (packBlock.res.toState s) 3064 (atWord (pack b) 367) := by
  change (((s.getMem 2896) >>> (11 : Nat)) >>> (37 : Nat)) = _
  rw [show atWord (pack b) 367 = _ from pack_trailer b 3]
  rw [show s.getMem 2896 = _ from (hs 346 (by decide)).trans (long_limb3 b).symm]
  exact packBits3 _

theorem packWords {s : MachineState} {b : Bytes 2944} (hs : Words s b) :
    Words (packBlock.res.toState s) (pack b) := by
  intro j hj
  by_cases h162 : j = 162
  · subst j; exact packMoved0 hs
  by_cases h224 : j = 224
  · subst j; exact packMoved1 hs
  by_cases h284 : j = 284
  · subst j; exact packMoved2 hs
  by_cases h346 : j = 346
  · subst j; exact packMoved3 hs
  by_cases h364 : j = 364
  · subst j; exact packFragment0 hs
  by_cases h365 : j = 365
  · subst j; exact packFragment1 hs
  by_cases h366 : j = 366
  · subst j; exact packFragment2 hs
  by_cases h367 : j = 367
  · subst j; exact packFragment3 hs
  have below : j < 364 := by omega
  rw [pack_ordinary b j below h162 h224 h284 h346]
  exact ((packFrame s) _ (by omega) (by unfold changed; omega)).trans (hs _ hj)

private theorem unpackMoved0 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 3040 (atWord (unpack b) 364) := by
  rw [unpack_moved0]
  exact hs 162 (by decide)

private theorem unpackMoved1 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 3048 (atWord (unpack b) 365) := by
  rw [unpack_moved1]
  exact hs 224 (by decide)

private theorem unpackMoved2 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 3056 (atWord (unpack b) 366) := by
  rw [unpack_moved2]
  exact hs 284 (by decide)

private theorem unpackMoved3 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 3064 (atWord (unpack b) 367) := by
  rw [unpack_moved3]
  exact hs 346 (by decide)

private theorem unpackFragment0 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 1424 (atWord (unpack b) 162) := by
  change ((s.getMem 3040) <<< (12 : Nat)) = _
  rw [unpack_limb0]
  rw [show s.getMem 3040 = _ from (hs 364 (by decide)).trans (short_trailer b 0).symm]
  exact unpackBits0 _

private theorem unpackFragment1 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 1920 (atWord (unpack b) 224) := by
  change ((((s.getMem 3040) >>> (52 : Nat)) ||| ((s.getMem 3048) <<< (12 : Nat))) <<< (13 : Nat)) = _
  rw [unpack_limb1]
  rw [show s.getMem 3040 = _ from (hs 364 (by decide)).trans (short_trailer b 0).symm]
  rw [show s.getMem 3048 = _ from (hs 365 (by decide)).trans (short_trailer b 1).symm]
  exact unpackBits1 _

private theorem unpackFragment2 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 2400 (atWord (unpack b) 284) := by
  change ((((s.getMem 3048) >>> (39 : Nat)) ||| ((s.getMem 3056) <<< (25 : Nat))) <<< (12 : Nat)) = _
  rw [unpack_limb2]
  rw [show s.getMem 3048 = _ from (hs 365 (by decide)).trans (short_trailer b 1).symm]
  rw [show s.getMem 3056 = _ from (hs 366 (by decide)).trans (short_trailer b 2).symm]
  exact unpackBits2 _

private theorem unpackFragment3 {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    MemWord (unpackBlock.res.toState s) 2896 (atWord (unpack b) 346) := by
  change ((((s.getMem 3056) >>> (27 : Nat)) ||| ((s.getMem 3064) <<< (37 : Nat))) <<< (11 : Nat)) = _
  rw [unpack_limb3]
  rw [show s.getMem 3056 = _ from (hs 366 (by decide)).trans (short_trailer b 2).symm]
  rw [show s.getMem 3064 = _ from (hs 367 (by decide)).trans (short_trailer b 3).symm]
  exact unpackBits3 _

theorem unpackWords {s : MachineState} {b : Bytes 2938} (hs : Words s b) :
    Words (unpackBlock.res.toState s) (unpack b) := by
  intro j hj
  by_cases h364 : j = 364
  · subst j; exact unpackMoved0 hs
  by_cases h365 : j = 365
  · subst j; exact unpackMoved1 hs
  by_cases h366 : j = 366
  · subst j; exact unpackMoved2 hs
  by_cases h367 : j = 367
  · subst j; exact unpackMoved3 hs
  by_cases h162 : j = 162
  · subst j; exact unpackFragment0 hs
  by_cases h224 : j = 224
  · subst j; exact unpackFragment1 hs
  by_cases h284 : j = 284
  · subst j; exact unpackFragment2 hs
  by_cases h346 : j = 346
  · subst j; exact unpackFragment3 hs
  have below : j < 364 := by omega
  rw [unpack_ordinary b j below h162 h224 h284 h346]
  exact ((unpackFrame s) _ (by omega) (by unfold changed; omega)).trans (hs _ hj)


theorem packSteps (s : MachineState) (pc : s.pc = 0x1298) :
    Steps Images.signImage s packBlock.res.steps packBlock.res.cycles (packBlock.res.toState s) :=
  blockSteps packBlock pc trivial

theorem unpackSteps (s : MachineState) (pc : s.pc = 0x1000) :
    Steps Images.verifyImage s unpackBlock.res.steps unpackBlock.res.cycles (unpackBlock.res.toState s) :=
  RvCommon.path_steps unpackBlock trivial (RvCommon.init_entry s pc)

theorem unpackInputFrame (s : MachineState) (a : Nat) (ha : a < 128) :
    (unpackBlock.res.toState s).getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  unpackFrame s a (by omega) (by unfold changed; omega)

end ShrincsGolfCandidate.V3.CarryShuffle
