import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterTables
import ShrincsGolfCandidate.F139_2846.Machine.RvPath

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option maxErrors 8

abbrev savedAuthLow : Word := 0xfff5f8#64
abbrev savedAuthHigh : Word := 0xfff5f0#64
abbrev usedAddr : Word := 0xfff628#64
abbrev lengthSlot : Word := 0xfff618#64
abbrev lastSlot : Word := 0xfff610#64
abbrev stepSlot : Word := 0xfff5e8#64
abbrev digitsSlot : Word := 0xfff635#64

structure ChildAt (s : MachineState) (a : BitVec 256) : Prop where
  low : s.getReg .x25 = a.extractLsb' 0 64
  second : s.getReg .x26 = a.extractLsb' 64 64
  third : s.getReg .x27 = a.extractLsb' 128 64
  high : s.getReg .x18 = a.extractLsb' 192 64

theorem ChildAt.of_regs {s t : MachineState} {a : BitVec 256} {rs : List Reg}
    (h : ChildAt s a) (hr : RegsPreserved rs s t)
    (h25 : .x25 ∉ rs) (h26 : .x26 ∉ rs) (h27 : .x27 ∉ rs) (h18 : .x18 ∉ rs) : ChildAt t a :=
  ⟨(hr _ h25).trans h.low, (hr _ h26).trans h.second, (hr _ h27).trans h.third,
    (hr _ h18).trans h.high⟩

/-- Registers populated by the shared outlined table-address routine. -/
structure Head (s : MachineState) (l : Fin 4) : Prop where
  pc : s.pc = 0x12c0#64
  bound : s.getReg .x10 = 4#64
  height : s.getReg .x11 = 0xfff748#64
  width : s.getReg .x12 = 0xfff788#64
  shift : s.getReg .x13 = 0xfff73c#64
  len : s.getReg .x14 = 0xfff768#64
  mask : s.getReg .x15 = (-1#64)
  layer : s.getReg .x17 = word l.val
  top : s.getReg .x24 = 3#64
  query : s.getReg .x20 = 0x1000#64
  quotient : s.getMem 0xfff620#64 = 0x2f20#64

private def stackInit : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block initBlock := pathRun {} signImage 0x12c0#64 40 0x1290#64 stackInit

theorem start (s : MachineState) (hpc : s.pc = 0x1290#64) (hsp : s.getReg .x2 = stack) :
    let t := initBlock.res.toState s
    Steps signImage s 23 23 t ∧ Head t 0 ∧ t.getReg .x2 = stack ∧
      t.getMem usedAddr = 0#64 ∧ t.getMem savedAuthLow = s.getReg .x21 ∧
      t.getMem savedAuthHigh = s.getReg .x23 ∧
      RegsPreserved [.x2, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x24] s t ∧
      MemEqOutside [(0xfff5e0, 0xfff630)] s t := by
  have he : stackInit.toState s 0x1290#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have hs := (pathRun_sound {} signImage 0x12c0#64 s 40 0x1290#64 stackInit _ initBlock
    (by simp [initBlock.res])).1
  rw [he] at hs
  exact ⟨hs, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    SymState.regsPreserved (st := initBlock.res.st) rfl s _, fixedStores s 0xfff5e0 0xfff630 rfl⟩

abbrev leafWord (pos : Nat) (l : Fin 4) := word (htLeafIdx pos l)
abbrev treeWord (pos : Nat) (l : Fin 4) := htTreeAddr pos l

theorem leaf_bound (p : Nat) (l : Fin 4) : htLeafIdx p l < 4096 := by
  have h := Nat.mod_lt (p / 2 ^ htShift l) (show 0 < 2 ^ htH l by positivity)
  have hc : 2 ^ htH l ≤ 4096 := by fin_cases l <;> decide
  exact h.trans_le hc

private theorem shifted (p k : Nat) (hp : p < 2 ^ 64) :
    word p >>> k = word (p / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hp, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt hp)]

private theorem leaf_bits (p : Nat) (l : Fin 4) (hp : p < 2 ^ 64) :
    (word p >>> htShift l) &&& word (2 ^ htH l - 1) = leafWord p l := by
  rw [shifted p _ hp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt hp),
    bv_ofNat_toNat_of_lt (by fin_cases l <;> decide), Nat.and_two_pow_sub_one_eq_mod]
  exact (bv_ofNat_toNat_of_lt ((leaf_bound p l).trans (by decide))).symm

theorem xor_leaf_word (p : Nat) (l : Fin 4) :
    leafWord p l ^^^ 1#64 = word (htLeafIdx p l ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hl := leaf_bound p l
  have hx : htLeafIdx p l ^^^ 1 < 2 ^ 12 := Nat.xor_lt_two_pow hl (by decide)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (hl.trans (by decide)),
    bv_ofNat_toNat_of_lt (hx.trans (by decide))]
  rfl

private def headerInit (l : Fin 4) : SymState := { SymState.init with regs :=
  { RegFile.init with
    r2 := .c stack
    r11 := .c 0xfff748#64
    r12 := .c 0xfff788#64
    r13 := .c 0xfff73c#64
    r14 := .c 0xfff768#64
    r15 := .c (-1#64)
    r17 := .c (word l.val)
    r24 := .c 3#64 } }

def headerStop (l : Fin 4) : Word := if l = 3 then 0x1344#64 else 0x1318#64

shrincs_block header0 := pathRun {} signImage (headerStop 0) 24 0x12c0#64 (headerInit 0)
shrincs_block header1 := pathRun {} signImage (headerStop 1) 24 0x12c0#64 (headerInit 1)
shrincs_block header2 := pathRun {} signImage (headerStop 2) 24 0x12c0#64 (headerInit 2)
shrincs_block header3 := pathRun {} signImage (headerStop 3) 24 0x12c0#64 (headerInit 3)

private def headerResult (l : Fin 4) : Result := ![header0.res, header1.res, header2.res, header3.res] l

private theorem header_cert (l : Fin 4) :
    pathRun {} signImage (headerStop l) 24 0x12c0#64 (headerInit l) = some (headerResult l) := by
  fin_cases l
  · exact header0
  · exact header1
  · exact header2
  · exact header3

structure Selected (s : MachineState) (l : Fin 4) (pos : Nat) : Prop where
  layer : s.getReg .x23 = word l.val
  leaf : s.getReg .x22 = leafWord pos l
  tree : s.getReg .x19 = treeWord pos l
  offset : s.getReg .x9 = word (8 * l.val)
  len : s.getMem lengthSlot = word (htL l)
  last : s.getMem lastSlot = word (htW l - 1)
  top : s.getReg .x24 = 3#64

abbrev headerClobbers : List Reg :=
  [.x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x17, .x19, .x22, .x23, .x24]

theorem select (s : MachineState) (l : Fin 4) (pos : Nat) (hp : pos < BgsCode.BGS_POS)
    (h : Head s l) (hsp : s.getReg .x2 = stack) (hpos : s.getMem digest = word pos)
    (hr : RodataAt signImage s) :
    ∃ t, Steps signImage s 22 22 t ∧ t.pc = headerStop l ∧ Selected t l pos ∧
      t.getReg .x2 = stack ∧ t.getReg .x11 = s.getReg .x23 ∧
      RegsPreserved headerClobbers s t ∧ MemEqOutside [(0xfff610, 0xfff620)] s t := by
  let r := headerResult l
  let t := r.toState s
  have he : (headerInit l).toState s 0x12c0#64 = s := by
    refine MachineState.ext' ?_ rfl rfl h.pc.symm rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact hsp.symm | exact h.height.symm | exact h.width.symm |
      exact h.shift.symm | exact h.len.symm | exact h.mask.symm | exact h.layer.symm | exact h.top.symm
  have hs := (pathRun_sound {} signImage (headerStop l) s 24 0x12c0#64 (headerInit l) r
    (header_cert l) (by fin_cases l <;> simp [r, headerResult, header0.res, header1.res, header2.res, header3.res])).1
  rw [he] at hs
  have hst : r.steps = 22 ∧ r.cycles = 22 := by fin_cases l <;> decide
  rw [hst.1, hst.2] at hs
  have ht := tables s hr l
  have hz : pos < 2 ^ 64 := by change pos < 2 ^ 37 at hp; omega
  have hleaf := leaf_bits pos l hz
  have htree := shifted pos (htShift l + htH l) hz
  change _ = (treeWord pos l) at htree
  have hsh : (s.getByte (word (0xfff73c + l.val))).zeroExtend 64 = word (htShift l) := by
    rw [ht.shift]
    fin_cases l <;> decide
  have hmask : BinOp.eval (.w .sll) (-1#64) (word (htH l)) ^^^ (-1#64) =
      word (2 ^ htH l - 1) := by fin_cases l <;> decide
  have hwidth : BinOp.eval (.w .add) (LoadKind.w.fromWord (word (htW l)) 0) (-1#64) =
      word (htW l - 1) := by fin_cases l <;> decide
  have hlen : LoadKind.w.fromWord (word (htL l)) 0 = word (htL l) := by fin_cases l <;> decide
  have hlf : t.getReg .x22 = BinOp.eval .srl (s.getMem digest)
      ((s.getByte (word (0xfff73c + l.val))).zeroExtend 64) &&&
        (BinOp.eval (.w .sll) (-1#64) (s.getMem (heightAddr l)) ^^^ (-1#64)) := by
    fin_cases l <;> rfl
  have htr : t.getReg .x19 = BinOp.eval .srl (s.getMem digest)
      (s.getMem (heightAddr l) + ((s.getByte (word (0xfff73c + l.val))).zeroExtend 64)) := by
    fin_cases l <;> rfl
  have hLast : t.getMem lastSlot =
      BinOp.eval (.w .add) (LoadKind.w.fromWord (s.getMem (widthAddr l)) 0) (-1#64) := by
    fin_cases l <;> rfl
  have hLen : t.getMem lengthSlot = LoadKind.w.fromWord (s.getMem (lengthAddr l)) 0 := by
    fin_cases l <;> rfl
  have ha : (word (htShift l)).toNat % 64 = htShift l := by fin_cases l <;> decide
  have hb : (word (htH l) + word (htShift l)).toNat % 64 = htShift l + htH l := by fin_cases l <;> decide
  have hreg : RegsPreserved headerClobbers s t :=
    SymState.regsPreserved (st := r.st) (by fin_cases l <;> decide) s _
  have hm := fixedStores (r := r) s 0xfff610 0xfff620 (by fin_cases l <;> decide)
  refine ⟨t, hs, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hreg, hm⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · rw [hlf, hpos, hsh, ht.height, hmask, BinOp.eval, ha]
    exact hleaf
  · rw [htr, hpos, hsh, ht.height, BinOp.eval, hb]
    exact htree
  · fin_cases l <;> rfl
  · rw [hLen, ht.len, hlen]
  · rw [hLast, ht.width, hwidth]
  · have hh : (headerResult l).st.regs.get .x24 = .c 3#64 := by
      fin_cases l <;> simp [headerResult, header0.res, header1.res, header2.res, header3.res, RegFile.get]
    exact congrArg (fun e => E.eval s e) hh
  · have hh : (headerResult l).st.regs.get .x2 = .c stack := by
      fin_cases l <;> simp [headerResult, header0.res, header1.res, header2.res, header3.res, RegFile.get]
    exact congrArg (fun e => E.eval s e) hh
  · have hh : (headerResult l).st.regs.get .x11 = .reg .x23 := by
      fin_cases l <;> simp [headerResult, header0.res, header1.res, header2.res, header3.res, RegFile.get]
    exact congrArg (fun e => E.eval s e) hh

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
