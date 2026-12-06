import ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter (Args)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev source (p : Word) : Word := p + 32#64
abbrev target (p : Word) : Word := p + 56#64
abbrev seedSlot (p : Word) (ch : Nat) : Word := p + BitVec.ofNat 64 (80 + 24 * ch)

theorem slotted (p : Word) (hp : StackValid p) (d : Nat) (hd : d + 24 ≤ 736)
    (ha : d % 8 = 0) : SlotValid (p + BitVec.ofNat 64 d) := by
  have ⟨hl, hm, hh⟩ := hp
  unfold SlotValid
  rw [address_toNat _ _ (by omega)]
  omega

theorem word_valid (p : Word) (hp : StackValid p) (d : Nat) (hd : d + 8 ≤ 736)
    (ha : d % 8 = 0) : accessValid (p + BitVec.ofNat 64 d) 8 = true := by
  have ⟨_, hm, hh⟩ := hp
  apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega

theorem chainSaved (p : Word) (hp : StackValid p) (hl : 0x1320 + 8 ≤ p.toNat) :
    accessValid (SignChainEnter.saved p) 8 = true ∧
    0x1320 ≤ (SignChainEnter.saved p).toNat ∧
    (SignChainEnter.saved p).toNat < (source p).toNat := by
  have ⟨_, hm, hh⟩ := hp
  have hs := SignChainEnter.saved_toNat p (by omega)
  refine ⟨?_, by omega, ?_⟩
  · apply accessValid_of_nat <;> rw [hs] <;> omega
  · rw [hs, address_toNat p 32 (by omega)]
    omega

theorem chainBase (l : Fin 4) (lf ch : Nat) (hlf : lf < 4096) (hch : ch < 23) :
    (BitVec.ofNat 64 ch <<< 24 ||| BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24)) =
      w0WotsStep l.val lf ch 0 := by
  have hl := l.isLt
  rw [BitVec.or_comm, bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega)]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hlf,
    Nat.mod_eq_of_lt (by omega : ch < 256)]
  congr 1
  omega

private def noDigits : SymState := { SymState.init with regs := RegFile.init.set .x22 (.c 0#64) }

private def unsigned : SymState :=
  { noDigits with regs := noDigits.regs.set .x19 (.c 0#64) }

shrincs_block firstBlock := pathRun {} signImage sign_pc_chain 24 0x1f50#64 noDigits
shrincs_block secondBlock := pathRun {} signImage sign_pc_chain 18 0x1fb8#64 unsigned

private theorem noDigits_eq (s : MachineState) (hpc : s.pc = 0x1f50#64)
    (hd : s.getReg .x22 = 0#64) : noDigits.toState s 0x1f50#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hd.symm

private theorem unsigned_eq (s : MachineState) (hpc : s.pc = 0x1fb8#64)
    (hd : s.getReg .x22 = 0#64) (hf : s.getReg .x19 = 0#64) :
    unsigned.toState s 0x1fb8#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hd.symm | exact hf.symm

abbrev firstClobbers : List Reg :=
  [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x26, .x27]
abbrev secondClobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x19, .x22]
abbrev writes (p : Word) : List (Nat × Nat) := [(p.toNat + 32, p.toNat + 56)]

theorem first (s : MachineState) (p : Word) (l : Fin 4) (lf ch last : Nat)
    (tree : Word) (node : NodeC) (hp : StackValid p) (hlf : lf < 4096) (hch : ch < 23)
    (hpc : s.pc = 0x1f50#64) (hsp : s.getReg .x2 = p)
    (hidx : s.getReg .x18 = BitVec.ofNat 64 ch)
    (hbase : s.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24))
    (hLast : s.getReg .x23 = BitVec.ofNat 64 last) (hTree : s.getReg .x8 = tree)
    (hStride : s.getReg .x25 = 0x100000000#64) (hDigits : s.getReg .x22 = 0#64)
    (hSeed : SlotAt s (seedSlot p ch) node) :
    ∃ t, Steps signImage s 23 26 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x1fb8#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 last ∧ t.getReg .x27 = w0WotsStep l.val lf ch 0 ∧
      t.getReg .x22 = 0#64 ∧
      Args t (source p) (target p) p (w0WotsStep l.val lf ch 0) 0x100000000#64 tree 0 last node ∧
      RegsPreserved firstClobbers s t ∧ MemEqOutside (writes p) s t := by
  let t := firstBlock.res.toState s
  have hMul : BitVec.ofNat 64 ch * 24#64 = BitVec.ofNat 64 (24 * ch) := by
    change BitVec.ofNat 64 ch * BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm ch]
  have hAddr : p + 80#64 + BitVec.ofNat 64 ch * 24#64 = seedSlot p ch := by
    rw [hMul, BitVec.add_assoc,
      show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add]
  have hv (d : Nat) (hd : d = 0 ∨ d = 8 ∨ d = 16) :
      accessValid (seedSlot p ch + BitVec.ofNat 64 d) 8 = true := by
    rw [BitVec.add_assoc, bv_ofNat_add]
    apply word_valid p hp _ (by rcases hd with rfl | rfl | rfl <;> omega)
    rcases hd with rfl | rfl | rfl <;> omega
  have ho : ∀ o ∈ firstBlock.res.st.obl, o.holds s := by
    intro o ho
    simp only [firstBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, hidx, hAddr, BitVec.add_zero]
    all_goals first
      | simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hv 0 (by decide)
      | exact hv 8 (by decide)
      | exact hv 16 (by decide)
      | exact word_valid p hp 32 (by decide) (by decide)
      | exact word_valid p hp 40 (by decide) (by decide)
      | exact word_valid p hp 48 (by decide) (by decide)
  obtain ⟨hs, _, _⟩ := pathRun_sound {} signImage sign_pc_chain s 24 0x1f50#64
    noDigits firstBlock.res firstBlock ho
  rw [noDigits_eq s hpc hDigits] at hs
  have hHeader : t.getReg .x27 = w0WotsStep l.val lf ch 0 := by
    change s.getReg .x18 <<< 24 ||| s.getReg .x20 = _
    rw [hidx, hbase]
    exact chainBase l lf ch hlf hch
  have hSlot : SlotAt t (source p) node := by
    have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    obtain ⟨h0, h1, h2⟩ := hSeed
    simp only [seedSlot, BitVec.add_assoc] at h1 h2
    unfold SlotAt
    simp (config := {decide := true}) [t, Result.toState_getMem, firstBlock.res, Addr.eval, E.eval,
      BinOp.eval, memEval, hsp, hidx, hAddr, BitVec.add_assoc, hAdd, h0, h1, h2]
  refine ⟨t, hs, rfl, rfl, hLast, hHeader, rfl, ⟨?_, ?_, hsp, hHeader, hTree, hStride, rfl, hLast, hSlot⟩,
    SymState.regsPreserved (st := firstBlock.res.st) rfl s _, ?_⟩
  · exact congrArg (· + 32#64) hsp
  · exact congrArg (· + 56#64) hsp
  · have hh := hp.2.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (p.toNat + 32, p.toNat + 56) (by simp [writes])
    rw [he] at hout
    simp only [firstBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
        MEMORY_BYTES] at * <;> omega

theorem second (s : MachineState) (p hdr tree : Word) (last : Nat) (node : NodeC)
    (hp : StackValid p) (hpc : s.pc = 0x1fb8#64) (hsp : s.getReg .x2 = p)
    (hHdr : s.getReg .x27 = hdr) (hTree : s.getReg .x8 = tree)
    (hLast : s.getReg .x23 = BitVec.ofNat 64 last)
    (hSplit : s.getReg .x26 = BitVec.ofNat 64 last) (hStride : s.getReg .x25 = 0x100000000#64)
    (hDigits : s.getReg .x22 = 0#64) (hFull : s.getReg .x19 = 0#64)
    (hNode : SlotAt s (target p) node) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = sign_pc_chain ∧ t.getReg .x1 = 0x201c#64 ∧
      t.getReg .x22 = 0#64 ∧ t.getReg .x19 = 0#64 ∧
      Args t (source p) (target p) p hdr 0x100000000#64 tree last last node ∧
      RegsPreserved secondClobbers s t ∧ MemEqOutside (writes p) s t := by
  let t := secondBlock.res.toState s
  have ho : ∀ o ∈ secondBlock.res.st.obl, o.holds s := by
    intro o ho
    simp only [secondBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, hsp]
    all_goals first
      | exact word_valid p hp 32 (by decide) (by decide)
      | exact word_valid p hp 40 (by decide) (by decide)
      | exact word_valid p hp 48 (by decide) (by decide)
      | exact word_valid p hp 56 (by decide) (by decide)
      | exact word_valid p hp 64 (by decide) (by decide)
      | exact word_valid p hp 72 (by decide) (by decide)
  obtain ⟨hs, _, _⟩ := pathRun_sound {} signImage sign_pc_chain s 18 0x1fb8#64
    unsigned secondBlock.res secondBlock ho
  rw [unsigned_eq s hpc hDigits hFull] at hs
  have hSlot : SlotAt t (source p) node := by
    have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    obtain ⟨h0, h1, h2⟩ := hNode
    simp only [target, BitVec.add_assoc] at h0 h1 h2
    change s.getMem (p + 64#64) = _ at h1
    change s.getMem (p + 72#64) = _ at h2
    simp (config := {decide := true}) [SlotAt, t, Result.toState_getMem, secondBlock.res, Addr.eval, E.eval,
      memEval, BinOp.eval, hsp, BitVec.add_assoc, hAdd, h0, h1, h2]
  refine ⟨t, hs, rfl, rfl, rfl, rfl,
    ⟨congrArg (· + 32#64) hsp, congrArg (· + 56#64) hsp, hsp, hHdr, hTree, hStride, hSplit, hLast, hSlot⟩,
    SymState.regsPreserved (st := secondBlock.res.st) rfl s _, ?_⟩
  have hh := hp.2.2
  apply SymState.memEqOutside
  intro kv hk a ha he
  have hout := ha (p.toNat + 32, p.toNat + 56) (by simp [writes])
  rw [he] at hout
  simp only [secondBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;>
    simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
      MEMORY_BYTES] at * <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
