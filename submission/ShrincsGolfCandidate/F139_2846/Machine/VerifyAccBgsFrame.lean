import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeMain

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain (stack)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial (KeyAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

abbrev digest := VerifyBgsEntry.decoded
abbrev saved : Word := VerifyStart.stack + 264#64
abbrev payloadSlot := VerifyBgsEntry.payloadAddr

abbrev bodyRanges : List (Nat × Nat) :=
  VerifyAccBgsChain.ranges ++
    [(stack.toNat + 32, stack.toNat + 40), (stack.toNat + 48, stack.toNat + 88),
      (stack.toNat + 104, stack.toNat + 112)]

abbrev stackRanges : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), ((stack - 16#64).toNat, VerifyStart.stack.toNat)]

structure Saved (s : MachineState) : Prop where
  sp : s.getReg .x2 = stack
  ret : s.getMem (stack + 0x118#64) = 0x10cc#64
  base : s.getMem (stack + 0x110#64) = 0x1000#64
  answer : s.getMem (stack + 0x100#64) = 0x1180#64
  mask : s.getMem (stack + 0xb8#64) = 0xffffffff#64
  code : s.getMem (stack + 0xe0#64) = 1#64
  decoded : s.getMem (stack + 88#64) = digest
  lowMask : s.getMem (stack + 96#64) = 0x00ffffffffffffff#64
  owners : s.getMem (stack + 16#64) = digest + 12#64
  leaves : s.getMem (stack + 24#64) = digest + 24#64
  digits : s.getMem (stack + 8#64) = digest + 36#64
  stride : s.getMem (stack + 40#64) = 0x1800000000#64

theorem Saved.of_frame {s t : MachineState} (h : Saved s)
    (hf : MemEqOutside bodyRanges s t) (hsp : t.getReg .x2 = stack) : Saved t :=
  ⟨hsp, (hf _ (by decide)).trans h.ret, (hf _ (by decide)).trans h.base,
    (hf _ (by decide)).trans h.answer, (hf _ (by decide)).trans h.mask,
    (hf _ (by decide)).trans h.code, (hf _ (by decide)).trans h.decoded,
    (hf _ (by decide)).trans h.lowMask, (hf _ (by decide)).trans h.owners,
    (hf _ (by decide)).trans h.leaves, (hf _ (by decide)).trans h.digits,
    (hf _ (by decide)).trans h.stride⟩

theorem chain_frame {s t : MachineState} (hf : MemEqOutside VerifyAccBgsChain.ranges s t) :
    MemEqOutside bodyRanges s t := hf.mono fun _ h _ hr => h _ (List.mem_append_left _ hr)

private theorem stack_nat : stack.toNat = 0xfded60 := rfl
private theorem spill_nat : (stack - 16#64).toNat = 0xfded50 := rfl
private theorem caller_nat : VerifyStart.stack.toNat = 0xfdee80 := rfl

theorem body_frame {s t : MachineState} (hf : MemEqOutside bodyRanges s t) :
    MemEqOutside stackRanges s t := by
  apply hf.mono
  intro a ha rg hrg
  have hreq := ha (0x1000, 0x1040) (by simp [stackRanges])
  have hans := ha (0x1180, 0x11a0) (by simp [stackRanges])
  have hstack := ha ((stack - 16#64).toNat, VerifyStart.stack.toNat) (by simp [stackRanges])
  simp only [bodyRanges, VerifyAccBgsChain.ranges, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hreq | exact hans | (simp only [stack_nat, spill_nat, caller_nat] at hstack ⊢; omega)

theorem rodata_frame {s t : MachineState} {ranges : List (Nat × Nat)}
    (hf : MemEqOutside ranges s t) (hi : ∀ r ∈ ranges, r.2 ≤ 0xfdef90)
    (ha : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0) (h : RodataAt verifyImage s) :
    RodataAt verifyImage t := by
  intro i hmem
  rw [← h i hmem, dataBase_verify]
  have hb : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hmem
  exact hf.getByte ha _ fun r hr => Or.inr
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact (hi r hr).trans (by omega))

theorem digest_frame {s t : MachineState} {d : HMsgDecoded}
    (h : At s d) (hf : MemEqOutside stackRanges s t) : At t d := by
  have hw (a : Word) (ha : VerifyStart.stack.toNat ≤ a.toNat) : t.getMem a = s.getMem a := by
    apply hf
    intro rg hrg
    simp only [stackRanges, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl <;> right <;> simp only [caller_nat] at ha ⊢ <;> omega
  have hb (a : Word) (ha : VerifyStart.stack.toNat ≤ a.toNat) : t.getByte a = s.getByte a := by
    apply hf.getByte (by decide)
    intro rg hrg
    simp only [stackRanges, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl <;> right <;> simp only [caller_nat] at ha ⊢ <;> omega
  refine ⟨(hw _ (by decide)).trans h.pos, fun j => (hb _ (by fin_cases j <;> decide)).trans
    (h.initialOwner j), fun r => ⟨?_, ?_, ?_⟩⟩
  · rw [hb _ (by rw [VerifyAccBgsDecodeFields.owner_addr_nat, caller_nat]; omega)]
    exact (h.round r).owner
  · rw [hb _ (by rw [VerifyAccBgsDecodeFields.leaf_addr_nat, caller_nat]; omega)]
    exact (h.round r).leaf
  · intro j hj
    have hj' : j < 5 := by
      have hh : VerifyAccBgsDecodeModel.width (VerifyAccBgsDecodeModel.shape r.val) ≤ 5 :=
        by fin_cases r <;> decide
      omega
    rw [hb _ (by rw [VerifyAccBgsDecodeDigitLoop.addr_nat _ _ r.isLt hj', caller_nat]; omega)]
    exact (h.round r).values j hj

def seed (regs : List (Reg × Word)) (mem : List (Word × Word) := []) : SymState :=
  { regs := regs.foldl (fun rf kv => rf.set kv.1 (.c kv.2)) RegFile.init
    mem := mem.map fun kv => (⟨none, kv.1⟩, .c kv.2)
    obl := [] }

theorem seed_mem (s : MachineState) (regs : List (Reg × Word)) (mem : List (Word × Word))
    (h : ∀ kv ∈ mem, s.getMem kv.1 = kv.2) (a : Word) :
    memEval s (seed regs mem).mem a = s.getMem a := by
  induction mem with
  | nil => rfl
  | cons kv tail ih =>
    change (if a = kv.1 then kv.2 else memEval s (seed regs tail).mem a) = s.getMem a
    split
    · rename_i he
      rw [he, h kv (by simp)]
    · exact ih (fun kv hk => h kv (List.mem_cons_of_mem _ hk))

def writesIn (ranges : List (Nat × Nat)) (known : List (Word × Word)) (st : SymState) : Bool :=
  st.mem.all fun kv => kv.1.base.isNone &&
    (ranges.any (fun r => decide (r.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < r.2)) ||
      known.any (fun eq => Addr.beq kv.1 ⟨none, eq.1⟩ && E.beq kv.2 (.c eq.2)))

theorem result_frame (ranges : List (Nat × Nat)) (known : List (Word × Word))
    (res : Result) (s : MachineState) (hr : writesIn ranges known res.st = true)
    (hk : ∀ kv ∈ known, s.getMem kv.1 = kv.2) : MemEqOutside ranges s (res.toState s) := by
  intro a ha
  rw [Result.toState_getMem]
  have hel (ks : SymMem) (hks : ks ⊆ res.st.mem) : memEval s ks a = s.getMem a := by
    induction ks with
    | nil => rfl
    | cons kv ks ih =>
      rw [memEval]
      split
      · rename_i he
        have h := List.all_eq_true.mp hr kv (hks (by simp))
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
          decide_eq_true_eq] at h
        rcases h.2 with ⟨r, hr, h₁, h₂⟩ | ⟨v, hv, hAddr, hVal⟩
        · rw [Addr.eval, Option.isNone_iff_eq_none.mp h.1] at he
          change a = kv.1.off at he
          have hh := ha r hr
          rw [he] at hh
          omega
        · rw [Addr.beq_eq hAddr] at he
          rw [E.beq_eq hVal, E.eval, he]
          exact (hk v hv).symm
      · exact ih (fun _ hx => hks (List.mem_cons_of_mem _ hx))
  exact hel _ (List.Subset.refl _)

private def prologueState : SymState :=
  { SymState.init with regs := ((RegFile.init.set .x2 (.c VerifyStart.stack))
    |>.set .x10 (.c digest)).set .x1 (.c 0x10cc#64) }

shrincs_block prologue := pathRun {} verifyImage 0x1df0#64 36 verify_pc_bgs_verify prologueState

theorem start (s : MachineState) (hpc : s.pc = verify_pc_bgs_verify)
    (hsp : s.getReg .x2 = VerifyStart.stack) (ha : s.getReg .x10 = digest)
    (hra : s.getReg .x1 = 0x10cc#64) (h8 : s.getReg .x8 = 0x1000#64)
    (h18 : s.getReg .x18 = 0x1180#64) (h22 : s.getReg .x22 = 1#64)
    (h27 : s.getReg .x27 = 0xffffffff#64) :
    ∃ t, Steps verifyImage s 35 35 t ∧ t.pc = 0x1df0#64 ∧ Saved t ∧
      t.getReg .x19 = 12#64 ∧ t.getReg .x15 = 24#64 ∧ t.getReg .x17 = 0x2000#64 ∧
      t.getReg .x27 = (chainSlot zeroNodeC).1 ∧ t.getReg .x23 = (chainSlot zeroNodeC).2.1 ∧
      t.getReg .x24 = (chainSlot zeroNodeC).2.2 ∧ MemEqOutside stackRanges s t := by
  let t := prologue.res.toState s
  have he : prologueState.toState s verify_pc_bgs_verify = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact ha.symm | exact hra.symm
  have hs := (pathRun_sound {} verifyImage 0x1df0#64 s 36 verify_pc_bgs_verify prologueState
    prologue.res prologue (by simp [prologue.res])).1
  rw [he] at hs
  refine ⟨t, hs, rfl, ⟨rfl, rfl, h8, h18, h27, h22, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have hh := ha ((stack - 16#64).toNat, VerifyStart.stack.toNat) (by simp [stackRanges])
  have hs : prologue.res.st.mem.all (fun kv =>
    kv.1.base.isNone && decide ((stack - 16#64).toNat ≤ kv.1.off.toNat ∧
      kv.1.off.toNat < VerifyStart.stack.toNat)) = true := rfl
  have hk' := List.all_eq_true.mp hs kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
  rw [he, Addr.eval, Option.isNone_iff_eq_none.mp hk'.1] at hh
  change kv.1.off.toNat < (stack - 16#64).toNat ∨ VerifyStart.stack.toNat ≤ kv.1.off.toNat at hh
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
