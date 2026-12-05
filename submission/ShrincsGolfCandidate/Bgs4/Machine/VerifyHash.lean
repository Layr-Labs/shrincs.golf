import ShrincsGolfCandidate.Bgs4.Machine.BgsTree
namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.Images
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
private def pairPrepCode : List (BitVec 32) := [0x00001337#32, 0x004f9293#32, 0x005303b3#32, 0x01c3b823#32, 0x01d3bc23#32, 0x405303b3#32, 0x02e3b023#32, 0x02f3b423#32, 0x01ff1f33#32, 0x001fcf93#32, 0x01f813b3#32, 0x007f6f33#32, 0x028f1f13#32, 0x01e56533#32, 0x00a33023#32, 0x00b33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x20030613#32]

private theorem highBitSmall (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit
  split <;> decide

private theorem pairHi (left right : Node) :
    hiMaskOf [left, right] = nodeHiBit left + 2 * nodeHiBit right := by
  simp [hiMaskOf, Nat.mul_comm]

private theorem smallMaskOr (low mask : Nat) (lowLt : low < 2 ^ 40) (maskLt : mask < 4) :
    BitVec.ofNat 64 low ||| (BitVec.ofNat 64 mask <<< 40) =
      BitVec.ofNat 64 (low + (mask % 2 ^ 24) * 2 ^ 40) := by
  have maskProd : mask * 2 ^ 40 < 2 ^ 64 := by
    calc mask * 2 ^ 40 ≤ 3 * 2 ^ 40 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ maskLt)
      _ < 2 ^ 64 := by norm_num
  have maskMod : mask % 2 ^ 24 = mask := Nat.mod_eq_of_lt (lt_trans maskLt (by norm_num))
  rw [maskMod]
  exact bv_or_shift_eq_add lowLt (by decide) maskProd

private def headerLow (kind layer idx height : Nat) : Nat :=
  TAG_CIRCUIT % 256 + kind % 16 * 2 ^ 8 + layer % 16 * 2 ^ 12 +
    idx % 4096 * 2 ^ 16 + height % 32 * 2 ^ 28 + (0 % 128) * 2 ^ 33

private theorem headerLowLt (kind layer idx height : Nat) : headerLow kind layer idx height < 2 ^ 40 := by
  have hk : kind % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt kind (by decide : 0 < 16))
  have hl : layer % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt layer (by decide : 0 < 16))
  have hi : idx % 4096 ≤ 4095 := Nat.le_of_lt_succ (Nat.mod_lt idx (by decide : 0 < 4096))
  have hh : height % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt height (by decide : 0 < 32))
  unfold headerLow
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, Nat.zero_add, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
  exact lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right (2 ^ 8) hk) (Nat.mul_le_mul_right (2 ^ 12) hl))
        (Nat.mul_le_mul_right (2 ^ 16) hi))
      (Nat.mul_le_mul_right (2 ^ 28) hh))
      (by norm_num)

private theorem headerMask (kind layer idx height mask : Nat) :
    packHdr0 TAG_CIRCUIT kind layer idx height 0 mask =
      BitVec.ofNat 64 (headerLow kind layer idx height + (mask % 2 ^ 24) * 2 ^ 40) := rfl

private theorem headerBase (kind layer idx height : Nat) :
    packHdr0 TAG_CIRCUIT kind layer idx height 0 0 = BitVec.ofNat 64 (headerLow kind layer idx height) := by
  have hm : (0 : Nat) % 2 ^ 24 * 2 ^ 40 = 0 :=
    (congrArg (fun n : Nat => n * 2 ^ 40) (Nat.zero_mod (2 ^ 24))).trans (Nat.zero_mul (2 ^ 40))
  exact (headerMask kind layer idx height 0).trans
    (congrArg (BitVec.ofNat 64)
      ((congrArg (headerLow kind layer idx height + ·) hm).trans (Nat.add_zero _)))

private theorem pairSmall (left right : Node) : hiMaskOf [left, right] < 4 := by
  rw [pairHi]
  exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ (highBitSmall left))
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (highBitSmall right))))

private theorem packHi (kind layer idx height : Nat) (left right : Node) :
    packHdr0 TAG_CIRCUIT kind layer idx height 0 0 |||
      (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40) =
    packHdr0 TAG_CIRCUIT kind layer idx height 0 (hiMaskOf [left, right]) := by
  let mask := hiMaskOf [left, right]
  have maskSmall : mask < 4 := pairSmall left right
  calc
    _ = BitVec.ofNat 64 (headerLow kind layer idx height) ||| (BitVec.ofNat 64 mask <<< 40) :=
      congrArg (fun w : Word => w ||| (BitVec.ofNat 64 mask <<< 40)) (headerBase kind layer idx height)
    _ = BitVec.ofNat 64 (headerLow kind layer idx height + (mask % 2 ^ 24) * 2 ^ 40) :=
      smallMaskOr _ mask (headerLowLt kind layer idx height) maskSmall
    _ = _ := (headerMask kind layer idx height mask).symm

private theorem orPair (left right : Node) :
    BitVec.ofNat 64 (nodeHiBit left) ||| (BitVec.ofNat 64 (nodeHiBit right) <<< 1) =
      BitVec.ofNat 64 (hiMaskOf [left, right]) := by
  rw [pairHi]
  have hl := highBitSmall left
  have hr := highBitSmall right
  rw [Nat.mul_comm 2 (nodeHiBit right)]
  simpa only [pow_one] using bv_or_shift_eq_add (a := nodeHiBit left) (b := nodeHiBit right)
    (k := 1) hl (by decide) (by omega)

def pairClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

private theorem packFrame {s t : MachineState}
    (h : ∀ a : Word,
      a ≠ 0x1000#64 → a ≠ 0x1008#64 → a ≠ 0x1010#64 → a ≠ 0x1018#64 →
      a ≠ 0x1020#64 → a ≠ 0x1028#64 → a ≠ 0x1030#64 → a ≠ 0x1038#64 →
      t.getMem a = s.getMem a) :
    MemEqOutside [(0x1000, 0x1040)] s t := by
  intro a ha
  have ha' := ha (0x1000, 0x1040) List.mem_cons_self
  apply h a <;> (intro he; rw [he] at ha'; revert ha'; decide)

shrincs_block pairPrepRun := symRun {} pairPrepCode 0x1000#64 23

private theorem pairPre_spec {image : Image} {base : Word}
    (code : CodeAt image base pairPrepCode)
    (s : MachineState) (pc : s.pc = base)
    (kind layer idx height word1 b : Nat) (hb : b < 2) (c sib : Node)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 b)
    (h10 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx height 0 0)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (h28 : s.getReg .x28 = nodeLo0 c)
    (h29 : s.getReg .x29 = nodeLo1 c)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit c))
    (h14 : s.getReg .x14 = nodeLo0 sib)
    (h15 : s.getReg .x15 = nodeLo1 sib)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib)) :
    ∃ t : MachineState, Steps image s 22 22 t ∧
      t.pc = base + 88#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
      hashArgumentsValid t = true ∧
      hashInput t = wireCircuit 1 (by decide) kind layer word1 idx height 0
        (if b = 0 then [c, sib] else [sib, c]) ∧
      RegsPreserved pairClob s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have valid : pairPrepRun.res.obligs s := by
    interval_cases b <;>
      simp only [Result.obligs, pairPrepRun.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval, h31] <;> decide
  have run := symRun_reloc pairPrepRun rfl code s pc valid
  set t := pairPrepRun.res.st.toState s (pairPrepRun.res.pc.eval s + (base - 0x1000#64))
  have p : t.pc = base + 88#64 := bv_reloc_pc0 base 88#64
  have v5 : t.getReg .x5 = 0#64 := rfl
  have v10 : t.getReg .x10 = ADDR_HBUF := rfl
  have v11 : t.getReg .x11 = 64#64 := rfl
  have v12 : t.getReg .x12 = ADDR_HOUT := rfl
  refine ⟨t, run, p, v5, v12, hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 v10 v11 v12
    (by decide) (by decide) (by decide) (by decide) (by decide), ?_,
    SymState.regsPreserved (st := pairPrepRun.res.st) rfl s _, ?_⟩
  · rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl v10 v11 (by decide) (by decide)]
    unfold wireCircuit
    apply mkQuery_congr
    intro w hw
    have maskL := orPair c sib
    have maskR : (BitVec.ofNat 64 (nodeHiBit c) <<< 1) ||| BitVec.ofNat 64 (nodeHiBit sib) =
        BitVec.ofNat 64 (hiMaskOf [sib, c]) := by
      rw [BitVec.or_comm]; exact orPair sib c
    interval_cases b <;> interval_cases w <;>
      simp [t, SymState.toState_getMem, pairPrepRun.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h31, h10, h11, h28, h29, h30, h14, h15, h16, ADDR_HBUF, nodesPayloadWord,
        maskL, maskR, packHi]
  · apply packFrame
    intro a ha0 ha8 ha16 ha24 ha32 ha40 ha48 ha56
    interval_cases b <;>
      simp [t, SymState.toState_getMem, pairPrepRun.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h31, ha0, ha8, ha16, ha24, ha32, ha40, ha48, ha56]


private def pairReduceMove : List (BitVec 32) := [0x00068513#32]
shrincs_block pairMoveRun := symRun {} pairReduceMove 0x1000#64 2

def reducePair (isMerkle : Bool) (a : BitVec 256) : Node :=
  if isMerkle then merkleNodeOf a else chainNodeOf a

private theorem pairTail_spec {image : Image} {entry reduceBase : Word} {jump : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image entry (pairReduceMove ++ [jump]))
    (hjump : decodeInstruction jump = some (.base (.JAL .x0 off)))
    (target : entry + 4#64 + signExtend21 off = reduceBase)
    (hreduce : CodeAt image reduceBase compactHoutRedCode)
    (v : MachineState) (pc : v.pc = entry) (m : Bool)
    (hv13 : v.getReg .x13 = if m then 56#64 else 57#64)
    (a : BitVec 256)
    (hm0 : v.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : v.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : v.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64) :
    ∃ t : MachineState, Steps image v 15 18 t ∧ t.pc = v.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (reducePair m a) ∧ t.getReg .x15 = nodeLo1 (reducePair m a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (reducePair m a)) ∧
      RegsPreserved pairClob v t ∧ (∀ addr, t.getMem addr = v.getMem addr) := by
  have moveCode : CodeAt image entry pairReduceMove := by
    simpa [pairReduceMove] using CodeAt.sub hcode 0 1 (by simp [pairReduceMove])
  have mv := symRun_reloc pairMoveRun rfl moveCode v pc trivial
  set w := pairMoveRun.res.st.toState v (pairMoveRun.res.pc.eval v + (entry - 0x1000#64))
  have wp : w.pc = entry + 4#64 := bv_reloc_pc0 entry 4#64
  have wr : RegsPreserved [.x10] v w := SymState.regsPreserved (st := pairMoveRun.res.st) rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil (st := pairMoveRun.res.st) rfl v _
  have w10 : w.getReg .x10 = if m then 56#64 else 57#64 := hv13
  have jf : fetch image w = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode 1 jump rfl w wp, hjump]
  set u := w.setPC reduceBase with hu
  have jstep : ordinaryStep w (.base (.JAL .x0 off)) = some u := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hu, wp, target]
  have jumpStep : Steps image w 1 1 u := Steps.step jf jstep (Steps.refl _)
  have um : ∀ a, u.getMem a = v.getMem a := fun a => by rw [hu, MachineState.getMem_setPC, wm]
  have ur : RegsPreserved [.x10] v u := fun r hr => by rw [hu, MachineState.getReg_setPC, wr _ hr]
  have u10 : u.getReg .x10 = if m then 56#64 else 57#64 := by rw [hu, MachineState.getReg_setPC, w10]
  have run : ∃ t, Steps image u 13 16 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (reducePair m a) ∧ t.getReg .x15 = nodeLo1 (reducePair m a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (reducePair m a)) ∧
      RegsPreserved houtRedClob u t ∧ (∀ addr, t.getMem addr = u.getMem addr) := by
    cases m
    · exact compactHoutRed_chain_spec hreduce u rfl a (by rw [um, hm0]) (by rw [um, hm8]) (by rw [um, hm16]) u10
    · exact compactHoutRed_merkle_spec hreduce u rfl a (by rw [um, hm0]) (by rw [um, hm8]) (by rw [um, hm16]) u10
  obtain ⟨t, hst, tp, t14, t15, t16, tr, tm⟩ := run
  exact ⟨t, Steps.of_eq ((mv.trans jumpStep).trans hst) rfl rfl, by rw [tp, ur .x1 (by decide)],
    t14, t15, t16, ur.trans tr (by decide) (by decide), fun addr => (tm addr).trans (um addr)⟩

theorem pairHash_spec {image : Image} {base reduceBase : Word} {jump : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (pairPrepCode ++ [0x00000073#32] ++ pairReduceMove ++ [jump]))
    (hjump : decodeInstruction jump = some (.base (.JAL .x0 off)))
    (target : base + 96#64 + signExtend21 off = reduceBase)
    (hreduce : CodeAt image reduceBase compactHoutRedCode)
    (s : MachineState) (pc : s.pc = base)
    (kind layer idx height word1 b : Nat) (hb : b < 2) (c sib : Node) (m : Bool)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 b)
    (h10 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx height 0 0)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (h13 : s.getReg .x13 = if m then 56#64 else 57#64)
    (h28 : s.getReg .x28 = nodeLo0 c)
    (h29 : s.getReg .x29 = nodeLo1 c)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit c))
    (h14 : s.getReg .x14 = nodeLo0 sib)
    (h15 : s.getReg .x15 = nodeLo1 sib)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib)) :
    SimRun image s (qQuery (wireCircuit 1 (by decide) kind layer word1 idx height 0
        (if b = 0 then [c, sib] else [sib, c]))) 38
      (fun t ans cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (reducePair m ans) ∧ t.getReg .x15 = nodeLo1 (reducePair m ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (reducePair m ans)) ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved pairClob s t ∧ MemEqOutside runChainMem s t ∧ cost = ⟨38, 170, 1, 1⟩) := by
  have preCode : CodeAt image base pairPrepCode := by
    simpa [pairPrepCode] using CodeAt.sub hcode 0 22 (by simp [pairPrepCode, pairReduceMove])
  have tailCode : CodeAt image (base + 92#64) (pairReduceMove ++ [jump]) :=
    CodeAt.sub hcode 23 2 (by simp [pairPrepCode, pairReduceMove])
  obtain ⟨u, hPre, up, u5, u12, uv, uq, ur, um⟩ :=
    pairPre_spec preCode s pc kind layer idx height word1 b hb c sib h31 h10 h11 h28 h29 h30 h14 h15 h16
  have hfEcall : fetch image u = some (.base .ECALL) :=
    (CodeAt.fetch_at hcode 22 0x00000073#32 rfl u up).trans decode_ecall
  have hash := SimRun.steps_then hPre (SimRun.of_hash hfEcall u5 uv uq)
  have tail := SimRun.then_exists (k := 15) (cyc := 18) hash
    (Q := fun v a _ t =>
       t.pc = v.getReg .x1 &&& ~~~1#64 ∧
       t.getReg .x14 = nodeLo0 (reducePair m a) ∧ t.getReg .x15 = nodeLo1 (reducePair m a) ∧
       t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (reducePair m a)) ∧
       RegsPreserved pairClob v t ∧ (∀ addr, t.getMem addr = v.getMem addr))
    (fun v a cost ⟨_, ⟨hv, _⟩, _, _⟩ _ => by
      subst hv
      have pv : (writeHash u a).pc = base + 92#64 := by
        rw [writeHash_pc, up, BitVec.add_assoc]; rfl
      have vm := writeHash_getMem_words u a
      rw [u12] at vm
      exact pairTail_spec tailCode hjump (by simpa [BitVec.add_assoc] using target) hreduce
        (writeHash u a) pv m (by rw [writeHash_getReg, ur .x13 (by decide), h13]) a vm.1 vm.2.1 vm.2.2.1)
  refine tail.conseq (by decide) ?_
  rintro t a cost ⟨v, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨tp, t14, t15, t16, tr, tm⟩, rfl⟩ _
  have vm := writeHash_getMem_words u a
  rw [u12] at vm
  refine ⟨by rw [tp, writeHash_getReg, ur .x1 (by decide)], t14, t15, t16,
    (tm _).trans vm.1, (tm _).trans vm.2.1, (tm _).trans vm.2.2.1, (tm _).trans vm.2.2.2,
    (ur.trans (writeHash_regsPreserved [] u a) (fun _ q => q) (by simp)).trans tr (fun _ q => q) (fun _ q => q),
    ?_, ?_⟩
  · intro addr ha
    have h0 := ha (0x1000, 0x1040) (by simp [runChainMem])
    have h1 := ha (0x1200, 0x1220) (by simp [runChainMem])
    rw [tm, writeHash_getMem_ne u a addr
      (by rw [u12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [u12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [u12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [u12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)]
    exact um addr (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact h0)
  · simp [wireCircuit, mkQuery_blocks, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]

def verifyPairHashPC : Word := 0x1ea0#64

set_option maxRecDepth 100000 in
private theorem codeAt_verifyPairHash :
    CodeAt verifyImage verifyPairHashPC (pairPrepCode ++ [0x00000073#32] ++ pairReduceMove ++ [0xaa9ff06f#32]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem verifyPairHash_spec
    (s : MachineState) (pc : s.pc = verifyPairHashPC)
    (kind layer idx height word1 b : Nat) (hb : b < 2) (c sib : Node) (m : Bool)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 b)
    (h10 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx height 0 0)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (h13 : s.getReg .x13 = if m then 56#64 else 57#64)
    (h28 : s.getReg .x28 = nodeLo0 c)
    (h29 : s.getReg .x29 = nodeLo1 c)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit c))
    (h14 : s.getReg .x14 = nodeLo0 sib)
    (h15 : s.getReg .x15 = nodeLo1 sib)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib)) :
    SimRun verifyImage s (qQuery (wireCircuit 1 (by decide) kind layer word1 idx height 0
        (if b = 0 then [c, sib] else [sib, c]))) 38
      (fun t ans cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (reducePair m ans) ∧ t.getReg .x15 = nodeLo1 (reducePair m ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (reducePair m ans)) ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved pairClob s t ∧ MemEqOutside runChainMem s t ∧ cost = ⟨38, 170, 1, 1⟩) :=
  pairHash_spec codeAt_verifyPairHash (off := 0x1ffaa8#21) rfl rfl codeAt_houtRed_verify
    s pc kind layer idx height word1 b hb c sib m h31 h10 h11 h13 h28 h29 h30 h14 h15 h16

end ShrincsGolfCandidate.Bgs4.Machine.VerifyHash
