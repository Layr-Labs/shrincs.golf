-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeLoad

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
variable {im : Image} {s : MachineState} {p z q n b : Nat} {prev cnt : Word} {d : Shape}

structure Ports (s : MachineState) (p z q n : Nat) : Prop where
  src : s.getReg .x3 = w p
  data : s.getReg .x4 = w z
  stop : s.getReg .x5 = w (p+n)
  dst : s.getReg .x6 = w q

structure Phase0 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = prev
  r8 : s.getReg .x8 = cnt
  r10 : s.getReg .x10 = w d.addr
  r11 : s.getReg .x11 = w d.kids
  r12 : s.getReg .x12 = w d.cap
  r13 : s.getReg .x13 = w d.info

structure Phase1 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = d.base prev
  r8 : s.getReg .x8 = d.count cnt
  r11 : s.getReg .x11 = w d.kids
  r12 : s.getReg .x12 = w d.cap
  r13 : s.getReg .x13 = w d.info
  r14 : s.getReg .x14 = d.gap

def adjust : Code := [.SRLI .x14 .x10 32,.SLTU .x15 .x0 .x14,.MUL .x7 .x7 .x15,
    .MUL .x8 .x8 .x15,.SLLI .x10 .x10 32,.SRLI .x10 .x10 32,
    .ADD .x7 .x7 .x10]
theorem adjust_ok (loc : Located im b adjust) (a : Ports s p z q n) (h : Phase0 s d prev cnt) :
    ∃ t, Goes im b (b+7) s t 13 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase1 t d prev cnt := by
  refine ⟨run s adjust,straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,
    ⟨a.src,a.data,a.stop,a.dst⟩,?_ ,?_ ,h.r11,h.r12,h.r13,?_ ⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change ((s.getReg .x7 * (if ((0:Word)).ult ((s.getReg .x10 >>> 32)) then (1:Word) else 0)) + ((s.getReg .x10 <<< 32) >>> 32)) = _
    rw [h.r7,h.r10]
    try rfl
  · change (s.getReg .x8 * (if ((0:Word)).ult ((s.getReg .x10 >>> 32)) then (1:Word) else 0)) = _
    rw [h.r8,h.r10]
    try rfl
  · change (s.getReg .x10 >>> 32) = _
    rw [h.r10]
    try rfl

structure Phase2 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = d.base prev
  r8 : s.getReg .x8 = d.count cnt
  r11 : s.getReg .x11 = w d.kids
  r12 : s.getReg .x12 = w d.cap
  r13 : s.getReg .x13 = w d.info
  r14 : s.getReg .x14 = d.w0 prev
  r15 : s.getReg .x15 = d.leaf

def tag : Code := [.SUB .x14 .x7 .x14,.SLLI .x14 .x14 32,.ADD .x14 .x14 .x7,
    .SLLI .x15 .x12 32,.SLTIU .x15 .x15 1]
theorem R14 (s : MachineState) : (run s tag).getReg .x14 = ((s.getReg .x7 - s.getReg .x14) <<< 32) + s.getReg .x7 := rfl
theorem R15 (s : MachineState) : (run s tag).getReg .x15 = (if (s.getReg .x12 <<< 32).ult 1 then 1 else 0) := by
  simp only [run,List.foldl_cons,List.foldl_nil,tag,flat,execInstrBr,MachineState.getReg_setPC,
    read_write,show signExtend12 1 = 1 from rfl]
  simp
theorem tag_ok (loc : Located im b tag) (a : Ports s p z q n) (h : Phase1 s d prev cnt) :
    ∃ t, Goes im b (b+5) s t 5 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase2 t d prev cnt := by
  refine ⟨run s tag,straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,
    ⟨a.src,a.data,a.stop,a.dst⟩,h.r7,h.r8,h.r11,h.r12,h.r13,?_,?_⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · rw [R14,h.r7,h.r14]; rfl
  · rw [R15,h.r12]; rfl
structure Phase3 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = d.base prev
  r8 : s.getReg .x8 = d.count cnt
  r11 : s.getReg .x11 = d.w1 prev cnt
  r12 : s.getReg .x12 = w d.cap
  r13 : s.getReg .x13 = w d.info
  r14 : s.getReg .x14 = d.w0 prev
  r15 : s.getReg .x15 = d.leaf

def offsets : Code := [.SLLI .x16 .x8 6,.SUB .x16 .x16 .x7,.MUL .x16 .x16 .x15,
    .ADD .x16 .x16 .x7,.ADD .x11 .x11 .x16,.SLLI .x16 .x16 32,
    .ADD .x11 .x11 .x16]
theorem offsets_ok (loc : Located im b offsets) (a : Ports s p z q n) (h : Phase2 s d prev cnt) :
    ∃ t, Goes im b (b+7) s t 10 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase3 t d prev cnt := by
  refine ⟨run s offsets,straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,
    ⟨a.src,a.data,a.stop,a.dst⟩,h.r7,h.r8,?_ ,h.r12,h.r13,h.r14,h.r15⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change ((s.getReg .x11 + ((((s.getReg .x8 <<< 6) - s.getReg .x7) * s.getReg .x15) + s.getReg .x7)) + (((((s.getReg .x8 <<< 6) - s.getReg .x7) * s.getReg .x15) + s.getReg .x7) <<< 32)) = _
    rw [h.r11,h.r8,h.r7,h.r15]
    try rfl

structure Phase4 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = d.base prev
  r8 : s.getReg .x8 = d.count cnt
  r11 : s.getReg .x11 = d.w1 prev cnt
  r12 : s.getReg .x12 = w d.cap
  r13 : s.getReg .x13 = w d.info
  r14 : s.getReg .x14 = d.w0 prev
  r15 : s.getReg .x15 = d.leaf
  r16 : s.getReg .x16 = d.w3
  r17 : s.getReg .x17 = d.idx cnt

def ordinal : Code := [.SLLI .x16 .x13 49,.SRLI .x16 .x16 49,.SLLI .x17 .x13 32,
    .SRLI .x17 .x17 54,.SUB .x17 .x8 .x17,.SRLI .x18 .x13 16,
    .SRL .x17 .x17 .x18]
theorem ordinal_ok (loc : Located im b ordinal) (a : Ports s p z q n) (h : Phase3 s d prev cnt) :
    ∃ t, Goes im b (b+7) s t 7 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase4 t d prev cnt := by
  refine ⟨run s ordinal,straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,
    ⟨a.src,a.data,a.stop,a.dst⟩,h.r7,h.r8,h.r11,h.r12,h.r13,h.r14,h.r15,?_ ,?_ ⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change ((s.getReg .x13 <<< 49) >>> 49) = _
    rw [h.r13]
    try rfl
  · change ((s.getReg .x8 - ((s.getReg .x13 <<< 32) >>> 54)) >>> (((s.getReg .x13 >>> 16)).toNat % 64)) = _
    rw [h.r8,h.r13]
    try rfl

structure Phase5 (s : MachineState) (d : Shape) (prev cnt : Word) : Prop where
  r7 : s.getReg .x7 = d.base prev
  r8 : s.getReg .x8 = d.count cnt
  r11 : s.getReg .x11 = d.w1 prev cnt
  r12 : s.getReg .x12 = w d.cap
  r14 : s.getReg .x14 = d.w0 prev
  r15 : s.getReg .x15 = d.leaf
  r16 : s.getReg .x16 = d.w3
  r17 : s.getReg .x17 = d.w4 cnt
  r18 : s.getReg .x18 = d.w5 cnt

def finish : Code := [.SRLI .x18 .x13 15,.ANDI .x18 .x18 1,.MUL .x18 .x17 .x18,
    .SLLI .x18 .x18 48,.SLLI .x17 .x17 16,.SRLI .x13 .x13 32,
    .ADD .x17 .x13 .x17]
theorem finish_ok (loc : Located im b finish) (a : Ports s p z q n) (h : Phase4 s d prev cnt) :
    ∃ t, Goes im b (b+7) s t 10 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase5 t d prev cnt := by
  refine ⟨run s finish,straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,
    ⟨a.src,a.data,a.stop,a.dst⟩,h.r7,h.r8,h.r11,h.r12,h.r14,h.r15,h.r16,?_ ,?_ ⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change ((s.getReg .x13 >>> 32) + (s.getReg .x17 <<< 16)) = _
    rw [h.r13,h.r17]
    try rfl
  · change ((s.getReg .x17 * ((s.getReg .x13 >>> 15) &&& 1)) <<< 48) = _
    rw [h.r17,h.r13]
    try rfl

def calculate := adjust ++ (tag ++ (offsets ++ (ordinal ++ (finish))))
theorem calc_ok (loc : Located im b calculate) (a : Args s p z q n prev cnt) (h : Loaded s d) :
    ∃ t, Goes im b (b+33) s t 45 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Ports t p z q n ∧ Phase5 t d prev cnt := by
  unfold calculate at loc
  have a0 : Ports s p z q n := ⟨a.src,a.data,a.stop,a.dst⟩
  have h0 : Phase0 s d prev cnt := ⟨a.last,a.count,h.addr,h.kids,h.cap,h.info⟩
  have loc1 := after loc
  obtain ⟨_,g1,k1,m1,a1,h1⟩ := adjust_ok (front loc) a0 h0
  have loc2 := after loc1
  obtain ⟨_,g2,k2,m2,a2,h2⟩ := tag_ok (front loc1) a1 h1
  have loc3 := after loc2
  obtain ⟨_,g3,k3,m3,a3,h3⟩ := offsets_ok (front loc2) a2 h2
  have loc4 := after loc3
  obtain ⟨_,g4,k4,m4,a4,h4⟩ := ordinal_ok (front loc3) a3 h3
  obtain ⟨_,g5,k5,m5,a5,h5⟩ := finish_ok loc4 a4 h4
  exact ⟨_,((((g1.trans g2).trans g3).trans g4).trans g5),((((k1.trans k2).trans k3).trans k4).trans k5),((((m5.trans m4).trans m3).trans m2).trans m1),a5,h5⟩
end Trees
end A156.Compact
