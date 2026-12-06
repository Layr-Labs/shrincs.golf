import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainCall
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 8

abbrev input : Word := treeStack + 0xa0#64
abbrev output : Word := treeStack + 0xb8#64
abbrev digitPtr : Word := treeStack + 0x68#64
abbrev ownerPtr : Word := treeStack + 0x80#64
abbrev selectedPtr : Word := treeStack + 0x70#64

def Hits (o selected i target : Nat) : Prop := o = selected ∧ i = target
instance (o selected i target : Nat) : Decidable (Hits o selected i target) := inferInstanceAs (Decidable (_ ∧ _))

def stop (o selected i target cap digit : Nat) : Nat :=
  cap - if Hits o selected i target then digit else 0

def testWord (o selected i target : Nat) : Word :=
  (BitVec.ofNat 64 o ^^^ BitVec.ofNat 64 selected) |||
    ((BitVec.ofNat 64 target ^^^ 1#64) ^^^ BitVec.ofNat 64 i ^^^ 1#64)

structure Cursor (s : MachineState) (r o d i target cap count : Nat) (p ta : Word) : Prop where
  pc : s.pc = if i < count then 0x2f6c#64 else 0x3064#64
  stack : s.getReg .x2 = treeStack
  counter : s.getReg .x25 = BitVec.ofNat 64 i
  node : s.getReg .x26 = nodeSlot i
  offset : s.getReg .x27 = BitVec.ofNat 64 (8388608 * i)
  targetReg : s.getReg .x8 = BitVec.ofNat 64 target ^^^ 1#64
  header : s.getReg .x9 = w0BgsEdge r o d 0 0
  boundary : s.getReg .x18 = BitVec.ofNat 64 (8388608 * count)
  saved : s.getReg .x19 = p
  answer : s.getReg .x20 = 0x1180#64
  capReg : s.getReg .x21 = BitVec.ofNat 64 cap
  posReg : s.getReg .x24 = digest
  pos : s.getMem digest = ta

structure Digit (s : MachineState) (o selected digit : Nat) (addr : Word) : Prop where
  owner : s.getMem ownerPtr = BitVec.ofNat 64 o
  selectedOwner : s.getMem selectedPtr = BitVec.ofNat 64 selected
  pointer : s.getMem digitPtr = addr
  value : s.getByte addr = BitVec.ofNat 8 digit

private theorem eq_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    simpa only [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] using congrArg BitVec.toNat h
  · rintro rfl
    rfl

private theorem xor_zero (a b : Word) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have hh := congrArg (· ^^^ b) h
    simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] using hh
  · rintro rfl
    simp

private theorem or_zero (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    have hz (i : Nat) : (0#64).getLsbD i = false := by simp
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have hh := congrArg (fun x : Word => x.getLsbD i) h <;>
      rw [BitVec.getLsbD_or, hz] at hh <;> rw [hz]
    · cases ha : a.getLsbD i <;> simp_all
    · cases hb : b.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    decide

theorem test_zero (o selected i target : Nat)
    (ho : o < 256) (hs : selected < 256) (hi : i < 16) (ht : target < 16) :
    testWord o selected i target = 0#64 ↔ Hits o selected i target := by
  have he (a b : Word) : (a ^^^ 1#64) ^^^ b ^^^ 1#64 = a ^^^ b := by
    rw [BitVec.xor_assoc a, BitVec.xor_comm (1#64 : Word) b, BitVec.xor_assoc, BitVec.xor_assoc b,
      BitVec.xor_self, BitVec.xor_zero]
  rw [testWord, he, or_zero, xor_zero, xor_zero, eq_nat (by omega) (by omega),
    eq_nat (by omega) (by omega), eq_comm (a := target)]
  rfl

theorem header_or (r o d i : Nat) (hr : r < 12) (ho : o < 256) (hd : d < 4) (hi : i < 16) :
    BitVec.ofNat 64 (8388608 * i) ||| w0BgsEdge r o d 0 0 = w0BgsEdge r o d i 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, w0BgsEdge, Nat.mod_eq_of_lt (show r < 16 by omega),
    Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (show d < 8 by omega),
    Nat.mod_eq_of_lt (show i < 32 by omega), Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  simp only [bv_ofNat_toNat_of_lt (show 8388608 * i < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show 12 + 2 ^ 8 * r + 2 ^ 12 * o + 2 ^ 20 * d < 2 ^ 64 by omega),
    bv_ofNat_toNat_of_lt (show 12 + 2 ^ 8 * r + 2 ^ 12 * o + 2 ^ 20 * d + 2 ^ 23 * i < 2 ^ 64 by omega)]
  rw [Nat.or_comm, show 8388608 * i = i <<< 23 by simp [Nat.shiftLeft_eq, Nat.mul_comm]]
  have hh : 12 + 256 * r + 4096 * o + 1048576 * d < 2 ^ 23 := by omega
  have he := nat_lor_eq_add_of_shift (b := i) hh
  simpa only [Nat.shiftLeft_eq, Nat.reducePow, Nat.mul_comm i 8388608] using he

private def init : SymState :=
  { SymState.init with regs := { RegFile.init with r2 := .c treeStack } }

shrincs_block chooseStop := symRunAux {} sign_block_2f6c 0x2f6c#64 9 init
private def loadCode := sign_block_2f8c.take 1
private def subCode := sign_block_2f8c.drop 2
private theorem loadAt : CodeAt signImage 0x2f8c#64 loadCode :=
  CodeAt.sub codeAt_sign_block_2f8c 0 1 (by decide)
private theorem subAt : CodeAt signImage 0x2f94#64 subCode :=
  CodeAt.sub codeAt_sign_block_2f8c 2 1 (by decide)
shrincs_block loadPtr := symRunAux {} loadCode 0x2f8c#64 2 init
shrincs_block subtract := symRun {} subCode 0x2f94#64 2
shrincs_block call := pathRun { noAlias := true } signImage sign_pc_chain 18 0x2f98#64 init

private theorem init_eq (s : MachineState) (pc : Word) (hp : s.pc = pc)
    (hsp : s.getReg .x2 = treeStack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext g
  cases g <;> first | rfl | exact hsp.symm

abbrev testClobbers : List Reg := [.x10, .x11, .x12, .x22]

private theorem choose (s : MachineState) (r o selected d i target cap count digit : Nat)
    (p ta addr : Word) (ho : o < 256) (hsel : selected < 256) (hi : i < 16) (ht : target < 16)
    (hit : i < count) (hdigit : digit ≤ cap) (hcap : cap ≤ 12)
    (ha : accessValid addr 1 = true)
    (h : Cursor s r o d i target cap count p ta) (hd : Digit s o selected digit addr) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 11 ∧ t.pc = 0x2f98#64 ∧
      t.getReg .x10 = testWord o selected i target ∧
      t.getReg .x22 = BitVec.ofNat 64 (stop o selected i target cap digit) ∧
      RegsPreserved testClobbers s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := chooseStop.res.toState s
  have h₁ := (symRunAux_sound {} signImage s sign_block_2f6c 0x2f6c#64 9 init
    chooseStop.res chooseStop codeAt_sign_block_2f6c (by simp [chooseStop.res])).1
  rw [init_eq _ _ (h.pc.trans (if_pos hit)) h.stack] at h₁
  have hu10 : u.getReg .x10 = testWord o selected i target := by
    change (s.getMem ownerPtr ^^^ s.getMem selectedPtr) |||
      (s.getReg .x8 ^^^ s.getReg .x25 ^^^ 1#64) = _
    rw [hd.owner, hd.selectedOwner, h.targetReg, h.counter]
    rfl
  have huBranch : u.pc = (if testWord o selected i target != 0#64 then 0x2f98#64 else 0x2f8c#64) := by
    have howner : s.getMem 16773616#64 = BitVec.ofNat 64 o := hd.owner
    have hsel' : s.getMem 16773600#64 = BitVec.ofNat 64 selected := hd.selectedOwner
    simp only [u, Result.toState_pc, chooseStop.res, E.eval, BinOp.eval, CmpOp.eval,
      h.counter, h.targetReg, howner, hsel', testWord]
    rfl
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 cap := h.capReg
  have huMem (a : Word) : u.getMem a = s.getMem a := rfl
  have huReg : RegsPreserved (testClobbers ++ [.x2]) s u :=
    Base.SymState.regsPreserved rfl s _
  have huR : RegsPreserved testClobbers s u := by
    intro g hg
    by_cases he : g = .x2
    · subst g
      exact h.stack.symm
    · exact huReg g (by simpa [he] using hg)
  have he := test_zero o selected i target ho hsel hi ht
  by_cases hh : Hits o selected i target
  · have hh' := he.mpr hh
    have huPc : u.pc = 0x2f8c#64 := by
      simp [huBranch, hh']
    let v := loadPtr.res.toState u
    have h₂ := (symRunAux_sound {} signImage u loadCode 0x2f8c#64 2 init
      loadPtr.res loadPtr loadAt (by simp [loadPtr.res])).1
    rw [init_eq _ _ huPc (by rfl)] at h₂
    have hv11 : v.getReg .x11 = addr := hd.pointer
    have hfetch : fetch signImage v = some (.base (.LBU .x11 .x11 0#12)) :=
      CodeAt.fetch_at codeAt_sign_block_2f8c 1 0x0005c583#32 rfl v rfl
    let w := (v.setReg .x11 ((v.getByte (v.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC
      (v.pc + 4#64)
    have h₃ : Steps signImage v 1 1 w := Steps.of_lbu hfetch
      (by simpa only [hv11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero] using ha)
    have h₄ := symRun_sound subtract subAt w (by rfl) (by simp [subtract.res, Result.obligs, Oblig.all])
    have hw11 : w.getReg .x11 = BitVec.ofNat 64 digit := by
      change (v.getByte (v.getReg .x11 + signExtend12 0#12)).zeroExtend 64 = _
      rw [hv11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      have hbyte : v.getByte addr = s.getByte addr := rfl
      rw [hbyte, hd.value]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    let t := subtract.res.toState w
    refine ⟨t, 11, ((h₁.trans h₂).trans h₃).trans h₄, le_rfl, rfl, hu10, ?_, ?_, fun _ => rfl⟩
    · change u.getReg .x22 - w.getReg .x11 = _
      rw [hu22, hw11, stop, if_pos hh, bv_ofNat_sub hdigit (by omega)]
    · intro g hg
      exact (show t.getReg g = u.getReg g from by
        cases g <;> first | rfl | exact False.elim (hg (by decide))).trans (huR g hg)
  · have huPc : u.pc = 0x2f98#64 := by
      have hh' : testWord o selected i target ≠ 0#64 := fun hz => hh (he.mp hz)
      simp [huBranch, hh']
    exact ⟨u, 8, h₁, by decide, huPc, hu10, by simpa only [stop, if_neg hh, Nat.sub_zero] using hu22,
      huR, huMem⟩

abbrev callFrame : List (Nat × Nat) := [(0xfff210, 0xfff228)]

abbrev callClobbers : List Reg := testClobbers ++
  [.x1, .x2, .x13, .x14, .x15, .x16, .x23, .x24]

theorem first_call (s : MachineState) (r o selected d i target cap count digit : Nat)
    (p ta addr : Word) (x : NodeC) (hr : r < 12) (ho : o < 256) (hsel : selected < 256)
    (hd : d < 4) (hi : i < 16) (ht : target < 16) (hit : i < count)
    (hdigit : digit ≤ cap) (hcap : cap ≤ 12) (ha : accessValid addr 1 = true)
    (h : Cursor s r o d i target cap count p ta) (hz : Digit s o selected digit addr)
    (hx : SlotAt s (nodeSlot i) x) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 28 ∧ t.pc = sign_pc_chain ∧
      t.getReg .x1 = 0x2fdc#64 ∧
      t.getReg .x23 = w0BgsEdge r o d i 0 ∧
      t.getReg .x24 = (if Hits o selected i target then 1#64 else 0#64) ∧
      t.getReg .x22 = BitVec.ofNat 64 (stop o selected i target cap digit) ∧
      SignChainEnter.Args t input output treeStack (w0BgsEdge r o d i 0)
        SignBgsRunChain.edgeStride ta 0 (stop o selected i target cap digit) x ∧
      RegsPreserved callClobbers s t ∧ MemEqOutside callFrame s t := by
  obtain ⟨u, n, hsu, hn, huPc, hu10, hu22, huReg, huMem⟩ :=
    choose s r o selected d i target cap count digit p ta addr ho hsel hi ht hit hdigit hcap ha h hz
  let t := call.res.toState u
  have huSp := (huReg .x2 (by decide)).trans h.stack
  have hu26 := (huReg .x26 (by decide)).trans h.node
  have hu24 := (huReg .x24 (by decide)).trans h.posReg
  have hobl : ∀ a ∈ call.res.st.obl, a.holds u := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [call.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        hu26, hu24, nodeSlot]
  have hs := (pathRun_sound { noAlias := true } signImage sign_pc_chain u 18 0x2f98#64 init
    call.res call hobl).1
  rw [init_eq _ _ huPc huSp] at hs
  have hh : t.getReg .x23 = w0BgsEdge r o d i 0 := by
    change u.getReg .x27 ||| u.getReg .x9 = _
    rw [huReg .x27 (by decide), huReg .x9 (by decide), h.offset, h.header]
    exact header_or r o d i hr ho hd hi
  have hflag : t.getReg .x24 = (if Hits o selected i target then 1#64 else 0#64) := by
    change (if BitVec.ult (u.getReg .x10) 1#64 then 1#64 else 0#64) = _
    rw [hu10]
    have he := test_zero o selected i target ho hsel hi ht
    have hu : BitVec.ult (testWord o selected i target) 1#64 = true ↔ Hits o selected i target := by
      rw [← he, BitVec.ult_eq_decide, decide_eq_true_eq]
      constructor
      · intro hh
        apply BitVec.eq_of_toNat_eq
        change (testWord o selected i target).toNat = 0
        change (testWord o selected i target).toNat < 1 at hh
        omega
      · rintro h
        rw [h]
        decide
    simp [hu]
  have hslot : SlotAt t input x := by
    obtain ⟨h0, h1, h2⟩ := hx
    refine ⟨?_, ?_, ?_⟩ <;> interval_cases i <;>
      simp (config := {decide := true}) [t, call.res, memEval, E.eval, Addr.eval, hu26, huMem, input,
        nodeSlot] <;> first | exact h0 | exact h1 | exact h2
  have htPos : t.getReg .x13 = ta := by
    change u.getMem (u.getReg .x24) = _
    rw [hu24, huMem, h.pos]
  have htReg : RegsPreserved callClobbers u t := Base.SymState.regsPreserved rfl u _
  exact ⟨t, n + 17, hsu.trans hs, by omega, rfl, rfl, hh, hflag, hu22,
    ⟨rfl, rfl, rfl, hh, htPos, rfl, rfl, hu22, hslot⟩,
    huReg.trans htReg (fun _ hg => List.mem_append_left _ hg) (fun _ hg => hg),
    (SignBgsRunMem.no_stores huMem _).trans (fixed_frame u call.res _ rfl)⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst
