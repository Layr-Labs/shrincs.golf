import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeRow

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (leafHeader capBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (prefixSlot shape)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (sibling)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)

set_option maxRecDepth 25000
set_option maxHeartbeats 1500000
set_option maxErrors 8

abbrev guard (r : Fin 12) : Nat := if rowHasGuard r.val then 1 else 0

def baseHeader (tag r o : Nat) : Word := BitVec.ofNat 64 (tag + 256 * r + 4096 * o)

private theorem or_tag (tag r o : Nat) (htag : tag < 256) (hr : r < 12) (ho : o < 256) :
    leafHeader r o 0 ||| BitVec.ofNat 64 tag = baseHeader tag r o := by
  have he : leafHeader r o 0 = BitVec.ofNat 64 (r + 16 * o) <<< 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [leafHeader, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [he, BitVec.or_comm]
  change BitVec.ofNat 64 tag ||| (BitVec.ofNat 64 (r + 16 * o) <<< 8) = _
  rw [bv_or_shift_eq_add htag (by decide : 8 ≤ 64) (by omega)]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem edge_header (r o d : Nat) (hr : r < 12) (ho : o < 256) (hd : d < 4) :
    (BitVec.ofNat 64 d <<< 20) ||| baseHeader 12 r o = w0BgsEdge r o d 0 0 := by
  rw [BitVec.or_comm]
  unfold baseHeader
  rw [bv_or_shift_eq_add (by omega : 12 + 256 * r + 4096 * o < 2 ^ 20) (by decide) (by omega)]
  unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by omega : d < 8)]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem merge_header (r o d : Nat) (hr : r < 12) (ho : o < 256) (hd : d < 4) :
    (BitVec.ofNat 64 d <<< 20) ||| baseHeader 16 r o = w0BgsMerge r o d 0 := by
  rw [BitVec.or_comm]
  unfold baseHeader
  rw [bv_or_shift_eq_add (by omega : 16 + 256 * r + 4096 * o < 2 ^ 20) (by decide) (by omega)]
  unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by omega : d < 8)]
  exact congrArg (BitVec.ofNat 64) (by omega)

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

private theorem init_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hsp : s.getReg .x2 = treeStack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

shrincs_block primeBlock := symRunAux {} sign_block_2eb8 0x2eb8#64 11 init
shrincs_block branchBlock := symRun {} sign_block_2ee0 0x2ee0#64 3
shrincs_block preLeaf := symRunAux {} (sign_block_2ee8.take 7) 0x2ee8#64 8 init
shrincs_block preCap := symRunAux {} ((sign_block_2ee8.drop 8).take 12) 0x2f08#64 13 init
shrincs_block postCap := symRunAux {} (sign_block_2ee8.drop 21) 0x2f3c#64 13 init
shrincs_block mergeBlock := symRunAux {} sign_block_3064 0x3064#64 11 init
shrincs_block advanceBlock := symRunAux {} sign_block_3138 0x3138#64 4 init

theorem prime (s : MachineState) (r : Fin 12) (o : Nat) (ho : o < 256)
    (hpc : s.pc = 0x2eb8#64) (hsp : s.getReg .x2 = treeStack)
    (hdepth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val))
    (hheader : s.getMem 0xfff1c8#64 = leafHeader r.val o 0) :
    let t := primeBlock.res.toState s
    Steps signImage s 10 10 t ∧ t.pc = 0x2ee0#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x10 = BitVec.ofNat 64 (rowDepth r.val) ∧ t.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val) ∧
      t.getMem 0xfff178#64 = 0x1800000000#64 ∧ t.getMem 0xfff180#64 = baseHeader 16 r.val o ∧
      t.getMem 0xfff188#64 = baseHeader 12 r.val o ∧
      t.getMem 0xfff1a8#64 = BitVec.ofNat 64 (rowDepth r.val) ∧
      MemEqOutside [(0xfff178, 0xfff190), (0xfff1a8, 0xfff1b0)] s t := by
  have hs := (symRunAux_sound {} signImage s sign_block_2eb8 0x2eb8#64 11 init primeBlock.res primeBlock
    codeAt_sign_block_2eb8 (by simp [primeBlock.res])).1
  rw [init_eq _ _ hpc hsp] at hs
  refine ⟨hs, rfl, rfl, hdepth, hdepth, rfl, ?_, ?_, hdepth, fixed_frame s _ _ rfl⟩
  · change s.getMem 0xfff1c8#64 ||| 16#64 = _
    rw [hheader]
    exact or_tag 16 r.val o (by decide) r.isLt ho
  · change s.getMem 0xfff1c8#64 ||| 12#64 = _
    rw [hheader]
    exact or_tag 12 r.val o (by decide) r.isLt ho

theorem branch (s : MachineState) (d : Nat) (hd : d ≤ 4)
    (hpc : s.pc = 0x2ee0#64) (h : s.getReg .x10 = BitVec.ofNat 64 d) :
    let t := branchBlock.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = (if d = 0 then 0x3144#64 else 0x2ee8#64) ∧
      RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨symRun_sound branchBlock codeAt_sign_block_2ee0 s hpc
    (by simp [Result.obligs, branchBlock.res, Oblig.all]), ?_,
    Base.SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, branchBlock.res, E.eval, CmpOp.eval, BinOp.eval, h]
  interval_cases d <;> decide

structure Inputs (s : MachineState) (r : Fin 12) (o d leaf : Nat) : Prop where
  pc : s.pc = 0x2ee8#64
  stack : s.getReg .x2 = treeStack
  remaining : s.getReg .x10 = BitVec.ofNat 64 (d + 1)
  depth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val)
  answer : s.getReg .x20 = 0x1180#64
  digestReg : s.getReg .x24 = digest
  multiplier : s.getMem 0xfff178#64 = 0x1800000000#64
  edgeBase : s.getMem 0xfff188#64 = baseHeader 12 r.val o
  digits : s.getMem 0xfff190#64 = digitAddr r.val 0
  caps : s.getMem 0xfff198#64 = capBase r
  guarded : s.getMem 0xfff1a0#64 = BitVec.ofNat 64 (guard r)
  saved : s.getMem 0xfff1b0#64 = prefixSlot r 0
  leafBase : s.getMem 0xfff1b8#64 = digest + BitVec.ofNat 64 r.val
  leafByte : s.getByte (leafAddr r.val) = BitVec.ofNat 8 leaf

abbrev setupFrame : List (Nat × Nat) := [(0xfff1c0, 0xfff1d0), (0xfff1d8, 0xfff1e0)]

private theorem target_word (r : Fin 12) (d leaf : Nat)
    (hd : d < rowDepth r.val) (hl : leaf < 16) :
    (wordResult .srl ((BitVec.ofNat 64 leaf).truncate 32)
      ((BitVec.ofNat 64 (rowDepth r.val) - BitVec.ofNat 64 (d + 1)).truncate 32)).signExtend 64 =
      BitVec.ofNat 64 (sibling r.val d leaf) ^^^ 1#64 := by
  have hd' : d < 4 := Nat.lt_of_lt_of_le hd (by fin_cases r <;> decide)
  fin_cases r <;> interval_cases d <;> first | (exfalso; exact (by decide : ¬ _) hd) |
    (interval_cases leaf <;> rfl)

private theorem prefix_word (r : Fin 12) (d : Nat) (hd : d < 4) :
    prefixSlot r 0 +
      rv64_mulhu ((BitVec.ofNat 64 d + BitVec.ofNat 64 (guard r)) <<< 32) 0x1800000000#64 =
      prefixSlot r (d + guard r) := by
  fin_cases r <;> interval_cases d <;> rfl

private theorem digit_word (r : Fin 12) (d : Nat) (hd : d < 4) :
    digitAddr r.val 0 + (BitVec.ofNat 64 d <<< 32 >>> 32) = digitAddr r.val d := by
  fin_cases r <;> interval_cases d <;> rfl

private def loadLeaf (s : MachineState) : MachineState :=
  let u := preLeaf.res.toState s
  (u.setReg .x12 ((u.getByte (u.getReg .x12 + signExtend12 24#12)).zeroExtend 64)).setPC (u.pc + 4#64)

private def loadCap (s : MachineState) : MachineState :=
  let w := preCap.res.toState (loadLeaf s)
  (w.setReg .x21 ((w.getByte (w.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (w.pc + 4#64)

private structure Loaded (y : MachineState) (s : MachineState) (leaf cap : Nat) : Prop where
  pc : y.pc = 0x2f3c#64
  stack : y.getReg .x2 = treeStack
  counter : y.getReg .x25 = 0#64
  offset : y.getReg .x27 = 0#64
  answer : y.getReg .x20 = s.getReg .x20
  dig : y.getReg .x24 = s.getReg .x24
  leafReg : y.getReg .x12 = BitVec.ofNat 64 leaf
  capReg : y.getReg .x21 = BitVec.ofNat 64 cap
  delta : y.getReg .x10 = s.getReg .x8 - s.getReg .x10
  headerBits : y.getReg .x9 = (s.getReg .x10 + 0xffffffffffffffff#64) <<< 32 >>> 12
  scale : y.getReg .x13 =
    ((wordResult .sll 2#32 ((s.getReg .x10 + 0xffffffffffffffff#64).truncate 32)).signExtend 64) <<< 32
  index : y.getReg .x14 = (s.getReg .x10 + 0xffffffffffffffff#64) <<< 32 >>> 32
  prefixOffset : y.getReg .x19 =
    rv64_mulhu (((s.getReg .x10 + 0xffffffffffffffff#64) + s.getMem 0xfff1a0#64) <<< 32)
      (s.getMem 0xfff178#64)
  digitBase : y.getMem 0xfff190#64 = s.getMem 0xfff190#64
  edgeBase : y.getMem 0xfff188#64 = s.getMem 0xfff188#64
  prefixBase : y.getMem 0xfff1b0#64 = s.getMem 0xfff1b0#64
  level : y.getMem 0xfff1c8#64 = s.getReg .x10 + 0xffffffffffffffff#64
  mem : MemEqOutside [(0xfff1c8, 0xfff1d0)] s y

private theorem load_inputs (s : MachineState) (r : Fin 12) (o d leaf : Nat)
    (hd : d < rowDepth r.val) (hl : leaf < 2 ^ rowDepth r.val)
    (hcap : s.getByte (capBase r + BitVec.ofNat 64 d) = BitVec.ofNat 8 (rowCap r.val d))
    (hcapBound : rowCap r.val d ≤ 12) (h : Inputs s r o d leaf) :
    ∃ y, Steps signImage s 21 (preLeaf.res.cycles + 1 + preCap.res.cycles + 1) y ∧
      Loaded y s leaf (rowCap r.val d) := by
  have hdepth : rowDepth r.val ≤ 4 := by fin_cases r <;> decide
  have hd' : d < 4 := by omega
  have hl' : leaf < 16 := lt_of_lt_of_le hl (pow_le_pow_right₀ (by decide) hdepth)
  let u := preLeaf.res.toState s
  have hs := (symRunAux_sound {} signImage s (sign_block_2ee8.take 7) 0x2ee8#64 8 init
    preLeaf.res preLeaf (CodeAt.sub codeAt_sign_block_2ee8 0 7 (by decide))
    (by simp [preLeaf.res])).1
  rw [init_eq _ _ h.pc h.stack] at hs
  have hu : u.getReg .x12 + signExtend12 24#12 = leafAddr r.val := by
    change s.getMem 0xfff1b8#64 + 24#64 = _
    rw [h.leafBase]
    fin_cases r <;> rfl
  have hfetch : fetch signImage u = some (.base (.LBU .x12 .x12 24#12)) :=
    CodeAt.fetch_at codeAt_sign_block_2ee8 7 0x01864603#32 rfl u rfl
  let v := loadLeaf s
  have hv := Steps.of_lbu hfetch
    (by rw [hu]; fin_cases r <;> decide : accessValid (u.getReg .x12 + signExtend12 24#12) 1 = true)
  let w := preCap.res.toState v
  have hvw := (symRunAux_sound {} signImage v ((sign_block_2ee8.drop 8).take 12) 0x2f08#64 13 init
    preCap.res preCap (CodeAt.sub codeAt_sign_block_2ee8 8 12 (by decide))
    (by simp [preCap.res])).1
  rw [init_eq _ _ (by rfl) (by rfl)] at hvw
  have hvLeaf : v.getReg .x12 = BitVec.ofNat 64 leaf := by
    change (s.getByte (u.getReg .x12 + signExtend12 24#12)).zeroExtend 64 = _
    rw [hu, h.leafByte]
    interval_cases leaf <;> rfl
  have hwAddr : w.getReg .x11 + signExtend12 0#12 = capBase r + BitVec.ofNat 64 d := by
    change s.getMem 0xfff198#64 + ((s.getReg .x10 + 0xffffffffffffffff#64) <<< 32 >>> 32) + 0#64 = _
    rw [h.caps, h.remaining, BitVec.add_zero]
    interval_cases d <;> rfl
  have hfetch' : fetch signImage w = some (.base (.LBU .x21 .x11 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_2ee8 20 0x0005ca83#32 rfl w rfl
  let y := loadCap s
  have hwy := Steps.of_lbu hfetch' (by rw [hwAddr]; fin_cases r <;> interval_cases d <;> decide)
  have hvwMem : MemEqOutside [(0xfff1c8, 0xfff1d0)] v w := fixed_frame v _ _ rfl
  have hyCap : y.getReg .x21 = BitVec.ofNat 64 (rowCap r.val d) := by
    change (w.getByte (w.getReg .x11 + signExtend12 0#12)).zeroExtend 64 = _
    rw [hwAddr, hvwMem.getByte (by decide) _ (by fin_cases r <;> interval_cases d <;> decide)]
    change (s.getByte _).zeroExtend 64 = _
    rw [hcap]
    generalize rowCap r.val d = a at hcapBound ⊢
    interval_cases a <;> rfl
  exact ⟨y, ((hs.trans hv).trans hvw).trans hwy, rfl, rfl, rfl, rfl, rfl, rfl, hvLeaf, hyCap,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvwMem⟩

theorem start (s : MachineState) (r : Fin 12) (o d leaf : Nat) (ta : Word)
    (ho : o < 256) (hd : d < rowDepth r.val) (hl : leaf < 2 ^ rowDepth r.val)
    (hcap : s.getByte (capBase r + BitVec.ofNat 64 d) = BitVec.ofNat 8 (rowCap r.val d))
    (hcapBound : rowCap r.val d ≤ 12) (hpos : s.getMem digest = ta)
    (h : Inputs s r o d leaf) :
    ∃ t, Steps signImage s 33 36 t ∧
      SignBgsRunEdgeFirst.Cursor t r.val o d 0 (sibling r.val d leaf) (rowCap r.val d)
        (2 ^ (d + 1)) (prefixSlot r (d + guard r)) ta ∧
      t.getMem SignBgsRunEdgeFirst.digitPtr = digitAddr r.val d ∧
      t.getMem 0xfff1c0#64 = BitVec.ofNat 64 d <<< 20 ∧
      t.getMem 0xfff1c8#64 = BitVec.ofNat 64 d ∧ MemEqOutside setupFrame s t := by
  have hdepth : rowDepth r.val ≤ 4 := by fin_cases r <;> decide
  have hd' : d < 4 := by omega
  have hl' : leaf < 16 := lt_of_lt_of_le hl (pow_le_pow_right₀ (by decide) hdepth)
  obtain ⟨y, hloads, hy⟩ := load_inputs s r o d leaf hd hl hcap hcapBound h
  let t := postCap.res.toState y
  have hyt := (symRunAux_sound {} signImage y (sign_block_2ee8.drop 21) 0x2f3c#64 13 init
    postCap.res postCap (CodeAt.sub codeAt_sign_block_2ee8 21 12 (by decide))
    (by simp [postCap.res])).1
  rw [init_eq _ _ hy.pc hy.stack] at hyt
  have htMem : MemEqOutside [(0xfff1c0, 0xfff1c8), (0xfff1d8, 0xfff1e0)] y t := fixed_frame y _ _ rfl
  have hframe : MemEqOutside setupFrame s t := by
    have hh : MemEqOutside ([(0xfff1c8, 0xfff1d0)] ++ [(0xfff1c0, 0xfff1c8), (0xfff1d8, 0xfff1e0)]) s t :=
      (show MemEqOutside [(0xfff1c8, 0xfff1d0)] s y from hy.mem).append htMem
    apply SignBgsRunMem.widen_frame hh
    intro rg hrg
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl
    · exact ⟨(0xfff1c0, 0xfff1d0), by simp [setupFrame], by decide, by decide⟩
    · exact ⟨(0xfff1c0, 0xfff1d0), by simp [setupFrame], by decide, by decide⟩
    · exact ⟨(0xfff1d8, 0xfff1e0), by simp [setupFrame], by decide, by decide⟩
  have hlevel : (s.getReg .x10 + 0xffffffffffffffff#64) = BitVec.ofNat 64 d := by
    rw [h.remaining]
    interval_cases d <;> rfl
  have hboundary : t.getReg .x18 = BitVec.ofNat 64 (8388608 * 2 ^ (d + 1)) := by
    change y.getReg .x13 >>> 9 = _
    rw [hy.scale, hlevel]
    interval_cases d <;> rfl
  have hshift : (BitVec.ofNat 64 d <<< 32 >>> 12) = BitVec.ofNat 64 d <<< 20 := by
    interval_cases d <;> rfl
  have htarget : t.getReg .x8 = BitVec.ofNat 64 (sibling r.val d leaf) ^^^ 1#64 := by
    change (wordResult .srl ((y.getReg .x12).truncate 32)
      ((y.getReg .x10).truncate 32)).signExtend 64 = _
    rw [hy.leafReg, hy.delta, h.depth, h.remaining]
    exact target_word r d leaf hd hl' 
  refine ⟨t, (hloads.trans hyt), ⟨?_, rfl, hy.counter, rfl, hy.offset,
    htarget, ?_, hboundary, ?_, hy.answer.trans h.answer, hy.capReg, hy.dig.trans h.digestReg, (hframe _ (by decide)).trans hpos⟩,
    ?_, ?_, ?_, hframe⟩
  · rw [if_pos (by positivity : 0 < 2 ^ (d + 1))]
    change (if t.getReg .x18 == 0#64 then 0x3064#64 else 0x2f6c#64) = _
    rw [hboundary]
    interval_cases d <;> rfl
  · change y.getReg .x9 ||| y.getMem 0xfff188#64 = _
    rw [hy.headerBits, hy.edgeBase, hlevel, hshift, h.edgeBase]
    exact edge_header r.val o d r.isLt ho hd'
  · change y.getMem 0xfff1b0#64 + y.getReg .x19 = _
    rw [hy.prefixBase, hy.prefixOffset, h.saved, hlevel, h.guarded, h.multiplier]
    exact prefix_word r d hd'
  · change y.getMem 0xfff190#64 + y.getReg .x14 = _
    rw [hy.digitBase, hy.index, h.digits, hlevel]
    exact digit_word r d hd'
  · change y.getReg .x9 = _
    rw [hy.headerBits, hlevel, hshift]
  · change y.getMem 0xfff1c8#64 = _
    exact hy.level.trans hlevel

theorem start_merge (s : MachineState) (r : Fin 12) (o d : Nat) (ta : Word)
    (ho : o < 256) (hd : d < 4)
    (hpc : s.pc = 0x3064#64) (hsp : s.getReg .x2 = treeStack)
    (hanswer : s.getReg .x20 = 0x1180#64) (hreg : s.getReg .x24 = digest)
    (hpos : s.getMem digest = ta) (hbase : s.getMem 0xfff180#64 = baseHeader 16 r.val o)
    (hshift : s.getMem 0xfff1c0#64 = BitVec.ofNat 64 d <<< 20)
    (hlevel : s.getMem 0xfff1c8#64 = BitVec.ofNat 64 d)
    (hmask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64) :
    let t := mergeBlock.res.toState s
    Steps signImage s 10 10 t ∧ SignBgsRunMergeRow.Cursor t r.val o d 0 ta ∧
      t.getReg .x2 = treeStack ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := (symRunAux_sound {} signImage s sign_block_3064 0x3064#64 11 init
    mergeBlock.res mergeBlock codeAt_sign_block_3064 (by simp [mergeBlock.res])).1
  rw [init_eq _ _ hpc hsp] at hs
  refine ⟨hs, ⟨rfl, rfl, rfl, ?_, hanswer, hmask, rfl, rfl, hreg, rfl, hlevel, hpos, rfl⟩,
    rfl, fun _ => rfl⟩
  change s.getMem 0xfff1c0#64 ||| s.getMem 0xfff180#64 = _
  rw [hshift, hbase]
  exact merge_header r.val o d r.isLt ho hd

theorem advance (s : MachineState) (r : Fin 12) (o d : Nat) (ta : Word)
    (hd : d < 4) (h : SignBgsRunMergeRow.Cursor s r.val o d (2 ^ d) ta)
    (hsp : s.getReg .x2 = treeStack)
    (hdepth : s.getMem 0xfff1a8#64 = BitVec.ofNat 64 (rowDepth r.val)) :
    let u := SignBgsRunMergeRow.test.res.toState s
    let t := advanceBlock.res.toState u
    Steps signImage s 5 5 t ∧ t.pc = 0x2ee0#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x8 = BitVec.ofNat 64 (rowDepth r.val) ∧ t.getReg .x10 = BitVec.ofNat 64 d ∧
      t.getReg .x20 = 0x1180#64 ∧ t.getReg .x24 = digest ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨hs, hp, hr, hm⟩ := SignBgsRunMergeRow.branch s r.val o d (2 ^ d) ta hd le_rfl h
  rw [if_neg (Nat.lt_irrefl _)] at hp
  let u := SignBgsRunMergeRow.test.res.toState s
  have hh := (symRunAux_sound {} signImage u sign_block_3138 0x3138#64 4 init
    advanceBlock.res advanceBlock codeAt_sign_block_3138 (by simp [advanceBlock.res])).1
  rw [init_eq _ _ hp ((hr .x2 (by decide)).trans hsp)] at hh
  exact ⟨hs.trans hh, rfl, rfl, (hm _).trans hdepth, (hr .x26 (by decide)).trans h.level,
    (hr .x20 (by decide)).trans h.ansReg, (hr .x24 (by decide)).trans h.posReg, hm⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup
