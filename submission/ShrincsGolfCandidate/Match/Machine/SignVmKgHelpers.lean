import ShrincsGolfCandidate.Match.Machine.SignVmSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.ULoop
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmKgHelpers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolfCandidate.S2769.Machine.Sr.Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
theorem VmAmt.of_native_steps {hostIm guestIm : Image} {retPC enterPC targetPC : Word}
    {E : VmEngine hostIm guestIm retPC enterPC}
    {g : MachineState} {k cyc K : Nat} {α : Type} {val : α}
    {Q : MachineState → α → Nat → Nat → Prop}
    (hcall : CallNativeAt guestIm g.pc targetPC)
    (hK : (cyc + 90 + 29) / 30 ≤ K) (hkc : k ≤ cyc)
    (hstep : ∀ h : MachineState,
      h.pc = targetPC → h.getReg .x1 = retPC →
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r) →
      (∀ a : Word, SafeWord a → h.getMem a = g.getMem a) →
      ∃ h', Steps hostIm h k cyc h' ∧ h'.pc = retPC ∧ PreservesVM h h' ∧
        Q (mkGuestState g h') val ((cyc + 90 + 29) / 30) 0) :
    VmAmt E g (Pure.pure val) K Q := by
  let keq := (cyc + 90 + 29) / 30
  have hbr : NativeBridge hostIm retPC targetPC g (pure val) k
      (fun g' a c => a = val ∧ c.steps = k ∧ c.cycles = cyc ∧ c.blocks = 0 ∧ c.calls = 0 ∧
        Q g' a keq 0) :=
    NativeBridge.of_steps fun h hpc hra hregs hmem => by
      obtain ⟨h', hst, hret, hpvm, hq⟩ := hstep h hpc hra hregs hmem
      exact ⟨h', hst, hret, hpvm, rfl, rfl, rfl, rfl, rfl, hq⟩
  refine (VmRun.of_native (E := E) hcall hbr).conseq (by omega) ?_
  rintro g' a c ⟨c_nat, ⟨rfl, hcns, hcnc, hcnb, _, hq⟩, hcs, hcc, hcb, _⟩ _
  refine ⟨keq, hK, by omega, by rw [hcb, hcnb]; omega, ?_⟩
  simpa [hcb, hcnb] using hq
theorem VmAmt.of_native_steps_le {hostIm guestIm : Image} {retPC enterPC targetPC : Word}
    {E : VmEngine hostIm guestIm retPC enterPC}
    {g : MachineState} {maxCyc K : Nat} {α : Type} {val : α}
    {Q : MachineState → α → Nat → Nat → Prop}
    (hcall : CallNativeAt guestIm g.pc targetPC)
    (hK : (maxCyc + 90 + 29) / 30 ≤ K)
    (hstep : ∀ h : MachineState,
      h.pc = targetPC → h.getReg .x1 = retPC →
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r) →
      (∀ a : Word, SafeWord a → h.getMem a = g.getMem a) →
      ∃ h' k cyc, k ≤ cyc ∧ cyc ≤ maxCyc ∧ Steps hostIm h k cyc h' ∧
        h'.pc = retPC ∧ PreservesVM h h' ∧
        Q (mkGuestState g h') val ((maxCyc + 90 + 29) / 30) 0) :
    VmAmt E g (Pure.pure val) K Q := by
  let keq := (maxCyc + 90 + 29) / 30
  have hbr : NativeBridge hostIm retPC targetPC g (pure val) maxCyc
      (fun g' a c => a = val ∧ c.steps ≤ maxCyc ∧ c.cycles ≤ maxCyc ∧ c.blocks = 0 ∧ c.calls = 0 ∧
        Q g' a keq 0) := by
    intro h hpc hra hregs hmem
    obtain ⟨h', k, cyc, hkc, hcm, hst, hret, hpvm, hq⟩ := hstep h hpc hra hregs hmem
    refine (SimRun.of_steps_val val hst).conseq (by omega) ?_
    rintro h_out _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨hret, hpvm, mkGuestState g h_out, rfl, mkGuestState_getReg_x1 g h_out,
      fun _ h0 h1 => mkGuestState_getReg_ne g h_out h0 h1,
      fun _ ha => mkGuestState_getMem_safe g h_out ha,
      rfl, by omega, hcm, rfl, rfl, hq⟩
  refine (VmRun.of_native (E := E) hcall hbr).conseq (by omega) ?_
  rintro g' a c ⟨c_nat, ⟨rfl, hcns, hcnc, hcnb, _, hq⟩, hcs, hcc, hcb, _⟩ _
  refine ⟨keq, hK, by omega, by rw [hcb, hcnb]; omega, ?_⟩
  simpa [hcb, hcnb] using hq
section LazyEndVm
variable {hostIm guestIm : Image} {retPC enterPC pc : Word}
theorem reduce_at_safe (hc : HashBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 340)
    (a : BitVec 256) (addr : s.getReg .x12 = 0x1040) (m : s.getReg .x23 = 135)
    (w0 : s.getMem 0x1040 = a.extractLsb' 0 64)
    (w1 : s.getMem 0x1048 = a.extractLsb' 64 64)
    (w2 : s.getMem 0x1050 = a.extractLsb' 128 64) :
    ∃ t, SafeSteps guestIm s 8 11 t ∧ t.pc = pc + 372 ∧
      t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x6, .x13, .x14] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have hsf := symRun_safe_reloc reduceBlock rfl hc.red s hp (by
    simp only [obligsSafe, reduceBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, addr]; decide)
  obtain ⟨t, hst, hpost⟩ := reduce_at hc s hp a addr m w0 w1 w2
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem hash_at_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : HashBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    VmAmt E s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc + 372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14] s t ∧
      MemEqOutside [(0x1040, 0x1060)] s t := by
  obtain ⟨w, rfl, words⟩ := pkt
  have ru := symRun_safe_reloc askBlock rfl hc.ask s hp trivial
  let u := askBlock.res.st.toState s (askBlock.res.pc.eval s + (pc + 320 - 4096#64))
  have pu : u.pc = pc + 336 := bv_reloc_off pc 320 4112 336 rfl
  have g : RegsPreserved [.x5, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have x10 : u.getReg .x10 = 0x1000#64 := base
  have x11 : u.getReg .x11 = 64#64 := rfl
  have x12 : u.getReg .x12 = 0x1040#64 := by change s.getReg .x22 + 64#64 = _; rw [base]; rfl
  have hf : fetch guestIm u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.ec 0 0x00000073#32 rfl u (by simpa using pu)).trans decode_ecall
  have hv := hashArgumentsValid_of u _ _ 1 x10 x11 x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash u := by unfold SafeHash; rw [x10, x11, x12]; constructor <;> left <;> decide
  have hq := hashInput_eq_mkQuery u _ 1 le_rfl w x10 x11 (by decide) (by decide) words
  have hqb : (mkQuery 1 (by decide) w).blocks = 1 := mkQuery_blocks 1 (by decide) w
  refine VmAmt.steps (k1 := 4) (K := 11) ru le_rfl le_rfl ?_
  refine (VmRun.then_steps_var (M := 8) (VmRun.of_hash (E := E) hf rfl hv hsafe hq) ?_).conseq
    (by decide) (fun _ _ _ a _ => a)
  rintro _ a c ⟨rfl, hc_s, hc_c, hc_b, _⟩ _
  rw [hqb, Nat.mul_one] at hc_c
  rw [hqb] at hc_b
  have hw := writeHash_getMem_words u a
  rw [x12] at hw
  obtain ⟨t, z, pt, lo, hi, gt, mt⟩ := reduce_at_safe hc (writeHash u a)
    (by rw [writeHash_pc, pu, BitVec.add_assoc]; rfl) a (by rw [writeHash_getReg, x12]; rfl)
    (by rw [writeHash_getReg, g _ (by decide), m]) hw.1 hw.2.1 hw.2.2.1
  refine ⟨8, 11, t, le_rfl, z, fun c_tail hts htc htb _ => ?_⟩
  refine ⟨9, by decide, by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, htb, Nat.add_zero, hc_b]; omega,
    by simp only [ExecCost.add, htb, Nat.add_zero, hc_b], pt, lo, hi, ?_, ?_⟩
  · intro r hr
    have a1 : r ∉ [Reg.x6, .x13, .x14] := fun h => hr ((by decide : ∀ i ∈ [Reg.x6, .x13, .x14], i ∈ [Reg.x5, .x6, .x10, .x11, .x12, .x13, .x14]) r h)
    have a2 : r ∉ [Reg.x5, .x10, .x11, .x12] := fun h => hr ((by decide : ∀ i ∈ [Reg.x5, .x10, .x11, .x12], i ∈ [Reg.x5, .x6, .x10, .x11, .x12, .x13, .x14]) r h)
    rw [gt r a1, writeHash_getReg, g r a2]
  · intro x hx
    have hh := hx (0x1040, 0x1060) (by simp)
    rw [mt, writeHash_getMem_ne u a x]
    · rfl
    all_goals rw [x12]; intro eq; have := congrArg BitVec.toNat eq; simp at this; omega
theorem hash_core_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : JoinBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    VmAmt E s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc + 372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14] s t ∧
      MemEqOutside [(0x1040, 0x1060)] s t :=
  hash_at_vm E hc.hash s hp base m pkt
theorem packet_at_safe (hc : JoinBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 264)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x % 8 = 0) (lx : 0x700000 ≤ x) (bx : x + 16 ≤ VM_LO)
    (ay : y % 8 = 0) (ly : 0x700000 ≤ y) (by' : y + 16 ≤ VM_LO)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i + 16)) =
      packHdr0 0 KIND_H_HT layer j (k - 1) 0 0) :
    ∃ t, SafeSteps guestIm s 14 14 t ∧ t.pc = (if i = 1 then pc + 584 else pc + 320) ∧
      RegsPreserved [.x6, .x7, .x28, .x29] s t ∧ MemEqOutside [(0x1000, 0x1008), (0x1010, 0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k - 1) 0 v w)) := by
  have hvm : VM_LO = 0xfa4000 := rfl
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsf := symRun_safe_reloc packetBlock rfl hc.pkt s hp (by
    simp only [obligsSafe, packetBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      node.row, base, l, r, stateAddr, safeAccessValid, safeWordBool, accessValid, rangeValid,
      MEMORY_BYTES, VM_LO, VM_HI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat' apply And.intro
    all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  obtain ⟨t, hst, hpost⟩ := packet_at hc s hp hi node base l r ax lx (by omega) ay ly (by omega) tree vl vr header
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem packet_core_safe (hc : JoinBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 264)
    {i x y : Nat} (hi : i < 412) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x % 8 = 0) (lx : 0x700000 ≤ x) (bx : x + 16 ≤ VM_LO)
    (ay : y % 8 = 0) (ly : 0x700000 ≤ y) (by' : y + 16 ≤ VM_LO)
    (tree : s.getMem 0x1008 = 0)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i + 16)) =
      packHdr0 0 KIND_H_HT 3 j (k - 1) 0 0) :
    ∃ t, SafeSteps guestIm s 14 14 t ∧ t.pc = (if i = 1 then pc + 584 else pc + 320) ∧
      RegsPreserved [.x6, .x7, .x28, .x29] s t ∧ MemEqOutside [(0x1000, 0x1008), (0x1010, 0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN 3 0 j (k - 1) 0 v w)) :=
  packet_at_safe (layer := 3) (treeId := 0) hc s hp (by omega) node base l r ax lx bx ay ly by'
    tree vl vr header
theorem count_run_safe (hc : CodeAt guestIm pc countCode) (s : MachineState) (hp : s.pc = pc)
    (c eb j : Nat) (ca : c % 8 = 0) (cz : c + 64 ≤ 0x60000)
    (reg : s.getReg .x9 = BitVec.ofNat 64 c) (cnt : countAt s c = j)
    (ptr : (extractWord32 (s.getMem (BitVec.ofNat 64 (c + 8))) 0).toNat = eb)
    (small : j < 65535) :
    ∃ t, SafeSteps guestIm s 9 9 t ∧ t.pc = pc + 36 ∧ RegsPreserved [.x6, .x7, .x15, .x16] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 (eb + 24 * j) ∧ t.getReg .x15 = BitVec.ofNat 64 (j + 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 eb ∧ countAt t c = j + 1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c + 24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c + 24))) 1 ∧
      MemEqOutside [(c + 24, c + 32)] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsf := symRun_safe_reloc countBlock rfl hc s hp (by
    simp only [obligsSafe, countBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, reg,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := count_run hc s hp c eb j ca cz reg cnt ptr small
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem save_run_safe (hc : CodeAt guestIm pc saveCode) (s : MachineState) (hp : s.pc = pc)
    (eb j : Nat) (ea : eb % 8 = 0) (ez : eb + 24 * (j + 1) ≤ VM_LO)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb + 24 * j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, SafeSteps guestIm s 5 5 t ∧ t.pc = pc + 20 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb + 24 * j, eb + 24 * (j + 1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsf := symRun_safe_reloc saveBlock rfl hc s hp (by
    simp only [obligsSafe, saveBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, ptr,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := save_run hc s hp eb j ea (by omega) e ptr lo hi top l r hl hr
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
end LazyEndVm
section ReadVm
variable {im : Image} {pc : Word}
theorem index_run_safe (hc : CodeAt im pc indexCode) (s : MachineState) (hp : s.pc = pc)
    (a m b side : Nat) (hm : 0 < m) (hu : m ≤ 2 ^ 20) (hs : side < 2)
    (ha_vm : a + 56 ≤ VM_LO)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (v : Node) (hv : InMerkle v ∨ m = 1)
    (lo : s.getReg .x13 = nodeLo0 v) (hi : s.getReg .x14 = nodeLo1 v) :
    ∃ t, SafeSteps im s 14 26 t ∧ t.pc = pc + 56 ∧
      t.getReg .x6 = BitVec.ofNat 64 (slot b (v.toNat % m) (1 - side)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (slot b (v.toNat % m) side) ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x28] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have ha := row.align; have hb := row.bound
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsf := symRun_safe_reloc indexBlock (by decide) hc s hp (by
    simp only [obligsSafe, indexBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, base,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := index_run hc s hp a m b side hm hu hs row base par v hv lo hi
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem head_run_safe (hc : CodeAt im pc headCode) (s : MachineState) (hp : s.pc = pc)
    (p : Nat) (reg : s.getReg .x6 = BitVec.ofNat 64 p) (ha : p % 2 = 0)
    (hz : p + 2 ≤ VM_LO) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = pc + 4 ∧
      (t.getReg .x7).toNat = (s.getHalfword (BitVec.ofNat 64 p)).toNat ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hf : fetch im s = some (.base (.LHU .x7 .x6 0)) :=
    (CodeAt.fetch_at hc 0 0x00035383#32 rfl s (by simpa using hp)).trans rfl
  have acc : accessValid (s.getReg .x6) 2 = true := by
    rw [reg]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hsafe : SafeInstr s (.base (.LHU .x7 .x6 0)) := by
    simp only [SafeInstr, memAccess, reg, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have step : ordinaryStep s (.base (.LHU .x7 .x6 0)) =
      some ((s.setReg .x7 ((s.getHalfword (s.getReg .x6)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, acc]
  refine ⟨_, SafeSteps.step hf step hsafe (SafeSteps.refl _), congrArg (· + 4) hp, ?_, ?_, fun _ => rfl⟩
  · change ((s.getHalfword (s.getReg .x6)).zeroExtend 64).toNat = _
    rw [reg]; simp; omega
  · intro r hr; exact MachineState.getReg_setReg_ne s .x7 r _ (fun h => hr (by simp [h]))
theorem state_run_safe (hc : CodeAt im pc stateCode) (s : MachineState) (hp : s.pc = pc)
    (a side : Nat) (ha : a % 8 = 0) (hb : a + 64 ≤ 0x60000) (hs : side < 2)
    (base : s.getReg .x9 = BitVec.ofNat 64 a) (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (small : (s.getReg .x7).toNat < 2 ^ 16) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = pc + 12 ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 32))) 0).toNat = (s.getReg .x7).toNat ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 1).toNat = 1 - side ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a + 24))) 0 ∧
      RegsPreserved [.x17] s t ∧ MemEqOutside [(a + 24, a + 40)] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsf := symRun_safe_reloc stateBlock (by decide) hc s hp (by
    simp only [obligsSafe, stateBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, base,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := state_run hc s hp a side ha hb hs base par small
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem read_prefix_safe (hc : CodeAt im pc readCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb : Nat) (hm : 0 < m) (hu : m ≤ 2 ^ 20)
    (ba : b % 8 = 0) (hiB : b + 8 * m ≤ VM_LO)
    (loE : 0x700000 ≤ eb) (bound : eb + 24 * 65536 ≤ 2 ^ 64)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (X Y : List PEnt) (st nl nr : Nat)
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (he : st / 2 < if st % 2 = 0 then nl else nr)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st % 2))
    (small : st / 2 < 65535)
    (queues : Queues s b m (1 - st % 2) eb (if st % 2 = 0 then Y else X)
      (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl)) :
    let v := ((if st % 2 = 0 then X else Y).getD (st / 2) default).v
    InMerkle v ∨ m = 1 → s.getReg .x13 = nodeLo0 v → s.getReg .x14 = nodeLo1 v →
    ∃ t, SafeSteps im s 18 30 t ∧ t.pc = pc + 72 ∧
      t.getReg .x28 = BitVec.ofNat 64 (slot b (v.toNat % m) (st % 2)) ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 1).toNat = (st + 1) % 2 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a + 24))) 0 ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x17, .x28] s t ∧ MemEqOutside [(a + 24, a + 40)] s t ∧
      ∃ xs, (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 32))) 0).toNat = hd1 xs ∧
        Chain 32 t eb xs ∧ newP m (X.take nl) (Y.take nr) st = xs.map
          (fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2)) := by
  intro v hv lo hi
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have ci : CodeAt im pc indexCode := by
    have h := CodeAt.sub hc 0 14 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have ch : CodeAt im (pc + 56) headCode := CodeAt.sub hc 14 1 (by decide)
  have cs : CodeAt im (pc + 60) stateCode := CodeAt.sub hc 15 3 (by decide)
  have hrowb := row.bound
  obtain ⟨u, ru, pu, opp, _, gu, mu⟩ := index_run_safe ci s hp a m b (st % 2) hm hu
    (by omega) (by omega) row base par v hv lo hi
  have lt := Nat.mod_lt v.toNat hm
  obtain ⟨w, rw', pw, head, gw, mw⟩ := head_run_safe ch u pu _ opp (by unfold Packed.slot; omega)
    (by unfold Packed.slot; omega)
  have h16 : (w.getReg .x7).toNat < 2 ^ 16 := by rw [head]; exact BitVec.isLt _
  have hg := gu.trans gw (fun _ h => h) (by decide)
  rw [BitVec.add_assoc] at pw
  obtain ⟨t1, rt, _⟩ := state_run_safe cs w pw a (st % 2) row.align row.bound
    (by omega) ((hg _ (by decide)).trans base) ((hg _ (by decide)).trans par) h16
  have hsf : SafeSteps im s 18 30 t1 := (ru.trans rw').trans rt
  obtain ⟨t2, hst, hpost⟩ := read_prefix hc s hp a m b eb hm hu ba (by omega) loE bound row base
    X Y st nl nr hl hr he par small queues hv lo hi
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
private theorem loadHalf_safe {off : BitVec 12} (s : MachineState)
    (hf : fetch im s = some (.base (.LHU .x6 .x28 off)))
    {a : Nat} (addr : s.getReg .x28 + signExtend12 off = BitVec.ofNat 64 a)
    (ha : a % 2 = 0) (hz : a + 2 ≤ VM_LO) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = s.pc + 4 ∧
      t.getReg .x6 = BitVec.ofNat 64 (s.getHalfword (BitVec.ofNat 64 a)).toNat ∧
      RegsPreserved [.x6] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hsafe : SafeInstr s (.base (.LHU .x6 .x28 off)) := by
    simp only [SafeInstr, memAccess, addr]; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have step : ordinaryStep s (.base (.LHU .x6 .x28 off)) =
      some ((s.setReg .x6 ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  refine ⟨_, SafeSteps.step hf step hsafe (SafeSteps.refl _), rfl, ?_, ?_, fun _ => rfl⟩
  · change (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = _
    apply BitVec.eq_of_toNat_eq; simp
  · intro r hr; exact MachineState.getReg_setReg_ne s .x6 r _ (fun h => hr (by simp [h]))
private theorem storeWord_safe {off : BitVec 12} {r d : Reg} (s : MachineState)
    (hf : fetch im s = some (.base (.SW r d off)))
    {p v : Nat} (addr : s.getReg r + signExtend12 off = BitVec.ofNat 64 p)
    (val : s.getReg d = BitVec.ofNat 64 v) (ha : p % 4 = 0) (hz : p + 4 ≤ VM_LO) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = s.pc + 4 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      ∀ q : Word, q.toNat < p - p % 8 ∨ p - p % 8 + 8 ≤ q.toNat → t.getMem q = s.getMem q := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hsafe : SafeInstr s (.base (.SW r d off)) := by
    simp only [SafeInstr, memAccess, addr]; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have e : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq; simp
  have step : ordinaryStep s (.base (.SW r d off)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc, val, e]
  refine ⟨_, SafeSteps.step hf step hsafe (SafeSteps.refl _), rfl, fun _ => rfl, ?_⟩
  intro q hq
  apply MachineState.getMem_setMem_ne
  rw [ne_eq, ← BitVec.toNat_inj, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
  omega
theorem publish_data_safe (hc : CodeAt im pc publishCode) (s : MachineState)
    (hp : s.pc = pc) (p eb j : Nat) (xs : List Nat)
    (pa : p % 4 = 0) (ea : eb % 8 = 0) (sep : eb + 24 * (j + 1) ≤ p) (hz : p + 4 ≤ VM_LO)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 p) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x15 = BitVec.ofNat 64 (j + 1)) (hj : j < 65535)
    (q : Queue s p eb xs) (le : ∀ k ∈ xs, k < j) :
    ∃ t, SafeSteps im s (if xs = [] then 7 else 13) (if xs = [] then 7 else 13) t ∧
      t.pc = pc + 56 ∧ RegsPreserved [.x6, .x7, .x29] s t ∧
      MemEqOutside [(eb, eb + 24 * j), (p - p % 8, p - p % 8 + 8)] s t ∧ Publish s t p eb j ∧ Payload s t eb (j + 1) := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  let k := hd1 xs.reverse
  let h := hd1 xs
  have hk : k ≤ j := hd1_lt fun i hi => le i (List.mem_reverse.mp hi)
  have hh : h ≤ j := hd1_lt le
  have z (l : List Nat) : hd1 l = 0 ↔ l = [] := by cases l <;> simp [hd1]
  have z1 : k = 0 ↔ xs = [] := by simp [k, z]
  have z2 : h = 0 ↔ xs = [] := z xs
  have hf0 : fetch im s = some (.base (.LHU .x6 .x28 2)) :=
    (CodeAt.fetch_at hc 0 0x002e5303#32 rfl s (by simpa using hp)).trans rfl
  obtain ⟨u, ru, pu, ru6, gu, mu⟩ := loadHalf_safe s hf0 (a := p + 2)
    (by rw [ptr]; exact bv_ofNat_add _ 2) (by omega) (by omega)
  rw [q.2.1] at ru6; rw [hp] at pu
  have hf1 : fetch im u = some (.base (.BEQ .x6 .x0 32)) :=
    (CodeAt.fetch_at hc 1 0x02030063#32 rfl u pu).trans rfl
  let w := u.setPC (if k = 0 then pc + 36 else pc + 8)
  have br : SafeSteps im u 1 1 w := by
    have eq : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]; rfl
    refine SafeSteps.step hf1 ?_ (by simp [SafeInstr, memAccess]) (SafeSteps.refl _)
    change some (if (u.getReg .x6 == 0#64) = true then u.setPC (u.pc + 32) else u.setPC (u.pc + 4)) = some w
    have ru6' : u.getReg .x6 = BitVec.ofNat 64 k := ru6
    by_cases hk0 : k = 0
    · simp only [ru6', beq_iff_eq, eq, hk0, ite_true, pu, w, BitVec.add_assoc]; rfl
    · simp only [ru6', beq_iff_eq, eq, hk0, ite_false, pu, w, BitVec.add_assoc]; rfl
  have hlink : ∃ v, SafeSteps im s (if xs = [] then 2 else 9) (if xs = [] then 2 else 9) v ∧
      v.pc = pc + 36 ∧ v.getReg .x6 = BitVec.ofNat 64 h ∧
      v.getReg .x28 = BitVec.ofNat 64 p ∧ v.getReg .x15 = BitVec.ofNat 64 (j + 1) := by
    by_cases hxs : xs = []
    · have hk0 : k = 0 := z1.mpr hxs
      have hh0 : h = 0 := z2.mpr hxs
      refine ⟨w, by simpa [hxs] using ru.trans br, by simp only [w, hk0, ite_true]; rfl, ?_, ?_, ?_⟩
      · change u.getReg .x6 = BitVec.ofNat 64 h; rw [ru6]; exact congrArg (BitVec.ofNat 64) (hk0.trans hh0.symm)
      · exact (gu _ (by decide)).trans ptr
      · exact (gu _ (by decide)).trans idx
    · have hk0 : k ≠ 0 := fun e => hxs (z1.mp e)
      have pw : w.pc = pc + 8 := by simp only [w, hk0, ite_false]; rfl
      have rtail := symRun_safe_reloc tailPtr rfl (CodeAt.sub hc 2 5 (by decide)) w pw trivial
      let x := tailPtr.res.st.toState w (tailPtr.res.pc.eval w + (pc + 8 - 4096#64))
      have px : x.pc = pc + 28 := (bv_reloc_pc0 (pc + 8) 20).trans (BitVec.add_assoc ..)
      have gx : RegsPreserved [.x7, .x29] w x := SymState.regsPreserved rfl w _
      have x7 : x.getReg .x7 = BitVec.ofNat 64 (eb + 24 * (k - 1)) := by
        change u.getReg .x16 + (((u.getReg .x6 <<< 1) + u.getReg .x6) <<< 3) + 18446744073709551592#64 = _
        have w6 : u.getReg .x6 = BitVec.ofNat 64 ((k - 1) + 1) := by
          rw [ru6, show hd1 xs.reverse = k from rfl, Nat.sub_add_cancel (by omega)]
        rw [w6, (gu _ (by decide)).trans base, bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
          bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add,
          show eb + ((k - 1 + 1) * 2 ^ 1 + (k - 1 + 1)) * 2 ^ 3 = eb + 24 * (k - 1) + 24 by omega,
          ← bv_ofNat_add, BitVec.add_assoc, show (24#64 : Word) + 18446744073709551592#64 = 0#64 from rfl,
          BitVec.add_zero]
      have hf2 : fetch im x = some (.base (.SW .x7 .x15 20)) :=
        (CodeAt.fetch_at hc 7 0x00f3aa23#32 rfl x px).trans rfl
      have gsx : RegsPreserved [.x6, .x7, .x29] s x := gu.trans gx (by decide) (by decide)
      obtain ⟨y, ry, py, gy, my⟩ := storeWord_safe x hf2 (p := eb + 24 * (k - 1) + 20)
        (by rw [x7]; exact bv_ofNat_add _ 20) ((gsx _ (by decide)).trans idx) (by omega) (by omega)
      rw [px, BitVec.add_assoc] at py
      have hf3 : fetch im y = some (.base (.LHU .x6 .x28 0)) :=
        (CodeAt.fetch_at hc 8 0x000e5303#32 rfl y py).trans rfl
      obtain ⟨v, rv, pv, v6, gv, _⟩ := loadHalf_safe y hf3 (a := p)
        (by rw [gy, gsx _ (by decide), ptr]; exact BitVec.add_zero _) (by omega) (by omega)
      have yhp : y.getHalfword (BitVec.ofNat 64 p) = s.getHalfword (BitVec.ofNat 64 p) := by
        simp only [MachineState.getHalfword]
        rw [my]; · exact congrArg (fun m => extractHalfword m _) (mu _)
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
        omega
      refine ⟨v, by simpa [hxs] using ((((ru.trans br).trans rtail).trans ry).trans rv).of_eq (by decide) (by decide),
        by rw [pv, py, BitVec.add_assoc]; rfl, ?_, ?_, ?_⟩
      · rw [v6, yhp, q.1]
      · exact (gv _ (by decide)).trans ((gy _).trans ((gsx _ (by decide)).trans ptr))
      · exact (gv _ (by decide)).trans ((gy _).trans ((gsx _ (by decide)).trans idx))
  obtain ⟨v, rv, pv, v6, v28, v15⟩ := hlink
  have rpack := symRun_safe_reloc packSlot rfl (CodeAt.sub hc 9 3 (by decide)) v pv trivial
  let u2 := packSlot.res.st.toState v (packSlot.res.pc.eval v + (pc + 36 - 4096#64))
  have gu2 : RegsPreserved [.x7] v u2 := SymState.regsPreserved rfl v _
  have pu2 : u2.pc = if h = 0 then pc + 48 else pc + 52 := by
    simp only [u2, SymState.toState_pc, packSlot.res, E.eval, CmpOp.eval, v6, bne_iff_ne, ne_eq]
    have eq : BitVec.ofNat 64 h = 0#64 ↔ h = 0 := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h0 : h = 0
    · rw [if_neg (by simp [h0]), if_pos h0]; exact (bv_reloc_pc0 (pc + 36) 12).trans (BitVec.add_assoc ..)
    · rw [if_pos (mt eq.mp h0), if_neg h0]; exact (bv_reloc_pc0 (pc + 36) 16).trans (BitVec.add_assoc ..)
  have hslot : ∃ v2, SafeSteps im v (if xs = [] then 4 else 3) (if xs = [] then 4 else 3) v2 ∧
      v2.pc = pc + 52 ∧ v2.getReg .x28 = BitVec.ofNat 64 p := by
    by_cases hxs : xs = []
    · have hh0 : h = 0 := z2.mpr hxs
      rw [if_pos hh0] at pu2
      have rset := symRun_safe_reloc setHead rfl (CodeAt.sub hc 12 1 (by decide)) u2 pu2 trivial
      let v2 := setHead.res.st.toState u2 (setHead.res.pc.eval u2 + (pc + 48 - 4096#64))
      have gv2 : RegsPreserved [.x7] u2 v2 := SymState.regsPreserved rfl u2 _
      refine ⟨v2, by rw [if_pos hxs]; exact (rpack.trans rset).of_eq (by decide) (by decide),
        (bv_reloc_pc0 (pc + 48) 4).trans (BitVec.add_assoc ..),
        (gv2 _ (by decide)).trans ((gu2 _ (by decide)).trans v28)⟩
    · have hh0 : h ≠ 0 := fun e => hxs (z2.mp e)
      rw [if_neg hh0] at pu2
      exact ⟨u2, by rw [if_neg hxs]; exact rpack.of_eq (by decide) (by decide), pu2, (gu2 _ (by decide)).trans v28⟩
  obtain ⟨v2, rv2, pv2, v2_28⟩ := hslot
  have hf13 : fetch im v2 = some (.base (.SW .x28 .x7 0)) :=
    (CodeAt.fetch_at hc 13 0x007e2023#32 rfl v2 pv2).trans rfl
  obtain ⟨t1, rt1, _⟩ := storeWord_safe v2 hf13 (p := p) (v := (v2.getReg .x7).toNat)
    (by rw [v2_28]; exact BitVec.add_zero _) (by simp) pa hz
  have hsf : SafeSteps im s (if xs = [] then 7 else 13) (if xs = [] then 7 else 13) t1 := by
    have hcomb := (rv.trans rv2).trans rt1
    by_cases hxs : xs = []
    · simp only [hxs, ite_true] at hcomb ⊢; exact hcomb.of_eq (by omega) (by omega)
    · simp only [hxs, ite_false] at hcomb ⊢; exact hcomb.of_eq (by omega) (by omega)
  obtain ⟨t2, hst, hpost⟩ := publish_data hc s hp p eb j xs pa ea sep (by omega) ptr base idx hj q le
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem read_publish_data_safe (hc : CodeAt im pc readPublishCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb other : Nat) (hm : 0 < m) (hu : m ≤ 2 ^ 20)
    (ba : b % 8 = 0) (hi : b + 8 * m ≤ VM_LO)
    (ea : eb % 8 = 0) (lo : 0x700000 ≤ eb) (lo' : 0x700000 ≤ other)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (X Y : List PEnt) (st nl nr : Nat)
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (he : st / 2 < if st % 2 = 0 then nl else nr)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st % 2))
    (ptr : s.getReg .x16 = BitVec.ofNat 64 eb) (idx : s.getReg .x15 = BitVec.ofNat 64 (st / 2 + 1))
    (small : st / 2 < 65535) (fresh : fld 32 s eb (st / 2) = 0) :
    let es := if st % 2 = 0 then X else Y
    let ds := if st % 2 = 0 then Y else X
    let n := if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl
    let v := (es.getD (st / 2) default).v
    let x := v.toNat % m
    let p := slot b x (st % 2)
    eb + 24 * (st / 2 + 1) ≤ b → other + 24 * (if st % 2 = 0 then nr else nl) ≤ b →
    (eb + 24 * (st / 2 + 1) ≤ other ∨ other + 24 * (if st % 2 = 0 then nr else nl) ≤ eb) →
    Queues s b m (st % 2) eb es (st / 2) → Queues s b m (1 - st % 2) other ds n →
    InMerkle v ∨ m = 1 → s.getReg .x13 = nodeLo0 v → s.getReg .x14 = nodeLo1 v →
    ∃ t k, (k = 7 ∨ k = 13) ∧ SafeSteps im s (18 + k) (30 + k) t ∧ t.pc = pc + 128 ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x17, .x28, .x29] s t ∧
      MemEqOutside [(a + 24, a + 40), (eb, eb + 24 * (st / 2)), (p - p % 8, p - p % 8 + 8)] s t ∧
      Queues t b m (st % 2) eb es (st / 2 + 1) ∧ Queues t b m (1 - st % 2) other ds n ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 1).toNat = (st + 1) % 2 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a + 24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a + 24))) 0 ∧
      Payload s t eb (st / 2 + 1) ∧
      ∃ xs, (extractWord32 (t.getMem (BitVec.ofNat 64 (a + 32))) 0).toNat = hd1 xs ∧
        Chain 32 t other xs ∧ newP m (X.take nl) (Y.take nr) st = xs.map
          (fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2)) := by
  intro es ds n v x p be be' sep own opp hv low high
  have hvm : VM_LO = 0xfa4000 := rfl; have mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha := row.bound
  have hn : n ≤ if st % 2 = 0 then nr else nl := by unfold n; split <;> omega
  have lt : x < m := Nat.mod_lt _ hm
  have bp : b ≤ p ∧ p + 4 ≤ b + 8 * m ∧ p % 4 = 0 := by unfold p Packed.slot; omega
  have ci : CodeAt im pc readCode := by
    have h := CodeAt.sub hc 0 18 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cp : CodeAt im (pc + 72) publishCode := CodeAt.sub hc 18 14 (by decide)
  obtain ⟨u, ru, pu, sel, par', cnt, gu, mu, xs, head, links, eq⟩ :=
    read_prefix_safe ci s hp a m b other hm hu ba hi lo' (by omega) row base X Y st nl nr hl hr he
      par small opp hv low high
  have keep (q : Word) (hq : 0x700000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    mu q (by simp; omega)
  have own' := own.low lo (by omega) (by omega) (by omega) keep
  have opp' := opp.low lo' (by omega) (by omega) (by omega) keep
  obtain ⟨t, rt, pt, gt, mt, write, data⟩ := publish_data_safe cp u pu p eb (st / 2) _ bp.2.2 ea (by omega)
    (by omega) sel ((gu _ (by decide)).trans ptr) ((gu _ (by decide)).trans idx)
    small (own' x lt) (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
  have far (i : Nat) (hi' : i < if st % 2 = 0 then nr else nl) :
      fld 32 t other i = fld 32 u other i := by
    unfold fld Sr.lw
    rw [mt]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have below (d : Nat) (hd : d ≤ 32) :
      t.getMem (BitVec.ofNat 64 (a + d)) = u.getMem (BitVec.ofNat 64 (a + d)) := by
    apply mt
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t, _, by split <;> simp, ru.trans rt, by rw [pt, BitVec.add_assoc]; rfl,
    gu.trans gt (by decide) (by decide), ?_, publish_queues ba (by omega) be (by omega) hm own' ?_ write,
    write.sibling opp' ba (by omega) (by omega) be (fun i h => far i (by omega)),
    by rw [below _ (by decide), par'], by rw [below _ (by decide), cnt], ?_, xs,
    by rw [below _ (by decide), head], Chain.congr ?_ links, eq⟩
  · intro q h
    exact (mt q (fun r hr => h r (List.mem_cons_of_mem _ hr))).trans
      (mu q (fun r hr => h r (by simp only [List.mem_singleton] at hr; subst r; simp)))
  · unfold fld Sr.lw at fresh ⊢
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), fresh]
  · refine Payload.trans (payload_of_mem ?_) data
    intro a' h' z'
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro i h
    apply far
    have hh := mem_newP (b := m) (X := X.take nl) (Y := Y.take nr) (s := st)
      (p := if st % 2 = 0 then (st / 2, i) else (i, st / 2)) (by rw [eq]; exact List.mem_map_of_mem h)
    split <;> rename_i h0 <;> simp [h0] at hh <;> omega
end ReadVm
section TopBlkVm
variable {image : Image} {pc : Word}
theorem batch_left_prepare_run_safe (hc : CodeAt image pc batchLeftPrepareCode) (s : MachineState)
    (hp : s.pc = pc) {eb x : Nat} (l : PSt)
    (align : eb % 8 = 0) (bound : eb + 24 * l.es.length ≤ VM_LO) (valid : x < l.es.length)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x + 1))
    (ents : EntsAt s eb l.es) :
    ∃ t, SafeSteps image s 8 8 t ∧ t.pc = pc + 32 ∧ t.getReg .x4 = BitVec.ofNat 64 (eb + 24 * x) ∧
      t.getReg .x13 = nodeLo0 (l.at' x) ∧ t.getReg .x14 = nodeLo1 (l.at' x) ∧
      RegsPreserved [.x4, .x13, .x14, .x15, .x16] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have first : CodeAt image pc batchLeftLoadCode := by
    have h := CodeAt.sub hc 0 7 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have addr : s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (eb + 24 * x) := by
    rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64)),
      base, idx, show BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x by
        rw [← bv_ofNat_add x 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
      show ((1#64 : Word).toNat % 64) = 1 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl,
      bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
    congr 1; omega
  have h1 := symRun_safe_reloc rootLoadBlock rfl first s hp (by
    simp only [obligsSafe, rootLoadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
    rw [addr]
    simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let u := rootLoadBlock.res.st.toState s (rootLoadBlock.res.pc.eval s + (pc - 4096#64))
  have h2 := symRun_safe_reloc leftSelectBlock rfl (CodeAt.sub hc 7 1 (by decide)) u (bv_reloc_pc0 pc 28) trivial
  have hsf := h1.trans h2
  obtain ⟨t, hst, hpost⟩ := batch_left_prepare_run hc s hp l align (by omega) valid base idx ents
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_left_advance_run_safe (hc : CodeAt image pc batchLeftAdvanceCode) (s : MachineState)
    (hp : s.pc = pc) {eb x : Nat} (L : List Nat)
    (align : eb % 8 = 0) (bound : eb + 24 * (x + 1) ≤ VM_LO)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x + 1))
    (chain : Chain 32 s eb (x :: L)) :
    ∃ t, SafeSteps image s 6 6 t ∧ t.pc = pc + 24 ∧ t.getReg .x12 = BitVec.ofNat 64 (hd1 L) ∧
      Chain 32 t eb L ∧ RegsPreserved [.x12, .x15, .x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have addr : s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (eb + 24 * x) := by
    rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64)),
      base, idx, show BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x by
        rw [← bv_ofNat_add x 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
      show ((1#64 : Word).toNat % 64) = 1 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl,
      bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
    congr 1; omega
  have hsf := symRun_safe_reloc leftAdvanceBlock rfl hc s hp (by
    simp only [obligsSafe, leftAdvanceBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
    rw [addr]
    simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := batch_left_advance_run hc s hp L align (by omega) base idx chain
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_left_resume_run_safe {entry gate : Word} {w : BitVec 32} {off : BitVec 21}
    (reload : CodeAt image entry batchLeftReloadCode)
    (advance : CodeAt image (entry + 4) batchLeftAdvanceCode)
    (back : CodeAt image (entry + 28) [w])
    (dec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (target : entry + 28 + signExtend21 off = gate)
    (s : MachineState) (hp : s.pc = entry) {eb x : Nat} (L : List Nat)
    (align : eb % 8 = 0) (bound : eb + 24 * (x + 1) ≤ VM_LO)
    (base : s.getReg .x3 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x + 1))
    (chain : Chain 32 s eb (x :: L)) :
    ∃ t, SafeSteps image s 8 8 t ∧ t.pc = gate ∧
      t.getReg .x10 = BitVec.ofNat 64 eb ∧ t.getReg .x12 = BitVec.ofNat 64 (hd1 L) ∧
      Chain 32 t eb L ∧ RegsPreserved [.x10, .x12, .x15, .x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have load := symRun_safe_reloc batchLeftReload rfl reload s hp trivial
  let u := batchLeftReload.res.st.toState s (batchLeftReload.res.pc.eval s + (entry - 4096#64))
  have gu : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
  have x10 : u.getReg .x10 = s.getReg .x3 := rfl
  obtain ⟨v, run, pv, head, tail, gv, mem⟩ := batch_left_advance_run_safe advance u (bv_reloc_pc0 entry 4)
    L align bound (x10.trans base) ((gu _ (by decide)).trans idx)
    (Chain.congr (s := s) (fun _ _ => rfl) chain)
  have pc' : v.pc = entry + 28 := pv.trans (BitVec.add_assoc ..)
  have fetch' : fetch image v = some (.base (.JAL .x0 off)) :=
    (CodeAt.fetch_at back 0 w rfl v (by simpa using pc')).trans dec
  have jump : ordinaryStep v (.base (.JAL .x0 off)) = some (v.setPC gate) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, pc']
    exact congrArg v.setPC target
  exact ⟨_, (load.trans run).trans (SafeSteps.step fetch' jump trivial (SafeSteps.refl _)), rfl,
    (gv _ (by decide)).trans (x10.trans base), head, Chain.congr (s := v) (fun _ _ => rfl) tail,
    gu.trans gv (by decide) (by decide), mem⟩
private theorem row_mark_step_safe {entry : Word}
    (hc : CodeAt image entry batchRowMarkCode) (s : MachineState) (hp : s.pc = entry + 4)
    {eb links marks count rights j : Nat} {F : List PEnt}
    (e8 : eb % 8 = 0) (l8 : links % 8 = 0) (m8 : marks % 8 = 0)
    (eB : eb + 24 * count ≤ VM_LO) (lB : links + 8 * count ≤ VM_LO)
    (mB : marks + 8 * rights ≤ VM_LO)
    (hj : j < count) (valid : j < F.length) (hy : (F.getD j default).ri < rights)
    (head : s.getReg .x5 = BitVec.ofNat 64 (j + 1))
    (entries : s.getReg .x11 = BitVec.ofNat 64 eb)
    (next : s.getReg .x16 = BitVec.ofNat 64 links)
    (base : s.getReg .x25 = BitVec.ofNat 64 marks)
    (stored : Lws s eb F) :
    ∃ t, SafeSteps image s 17 17 t ∧ t.pc = entry ∧
      t.getReg .x5 = s.getMem (BitVec.ofNat 64 (links + 8 * j)) ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 (marks + 8 * (F.getD j default).ri)
        then s.getReg .x5 &&& s.getReg .x27 else s.getMem p := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have code : CodeAt image (entry + 4) (batchRowMarkCode.drop 1) := CodeAt.sub hc 1 17 (by decide)
  have addr : s.getReg .x11 + ((((s.getReg .x5 + 18446744073709551615#64) <<< 1) +
        s.getReg .x5 + 18446744073709551615#64) <<< 3) + 16#64 = BitVec.ofNat 64 (eb + 24 * j + 16) := by
    have assoc : (((s.getReg .x5 + 18446744073709551615#64) <<< (1 : Nat)) +
        s.getReg .x5) + 18446744073709551615#64 =
        ((s.getReg .x5 + 18446744073709551615#64) <<< (1 : Nat)) +
          (s.getReg .x5 + 18446744073709551615#64) := BitVec.add_assoc ..
    rw [assoc, head, entries, show BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j by
        rw [← bv_ofNat_add j 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
      bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  have ma : s.getReg .x25 + (((s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) <<< 32) >>> 48) <<< 3) =
      BitVec.ofNat 64 (marks + 8 * (F.getD j default).ri) := by
    obtain ⟨v, lo, _⟩ := stored j valid
    have hri : ((s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) <<< 32) >>> 48) =
        BitVec.ofNat 64 (F.getD j default).ri := by
      unfold Sr.lw at v
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have hlt := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).isLt
      omega
    rw [base, hri, bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
    congr 1; omega
  have na : s.getReg .x16 + ((s.getReg .x5 + 18446744073709551615#64) <<< 3) =
      BitVec.ofNat 64 (links + 8 * j) := by
    rw [next, head, show BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j by
        rw [← bv_ofNat_add j 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
      bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
    congr 1; omega
  have hsf := symRun_safe_reloc rowMarkStep rfl code s hp (by
    simp only [obligsSafe, rowMarkStep.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, show (32#64 : Word).toNat % 64 = 32 from rfl,
      show (48#64 : Word).toNat % 64 = 48 from rfl]
    rw [addr, ma, na]
    exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by omega)),
      safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by omega)),
      safeAccessValid_of_align8 (by omega) (by omega) (Or.inl (by omega))⟩)
  let t := rowMarkStep.res.st.toState s (rowMarkStep.res.pc.eval s + ((entry + 4) - 4096#64))
  refine ⟨t, hsf, ?_, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · rw [SymState.toState_pc]
    change 4092#64 + (entry + 4 - 4096#64) = entry
    rw [show 4092#64 = 4096#64 + -4#64 by decide, bv_reloc_pc0, BitVec.add_assoc]; simp
  · simp only [t, SymState.toState_getReg, rowMarkStep.res, RegFile.get, E.eval, BinOp.eval,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [na]
  · intro p
    simp only [t, SymState.toState_getMem, rowMarkStep.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, show (32#64 : Word).toNat % 64 = 32 from rfl,
      show (48#64 : Word).toNat % 64 = 48 from rfl]
    rw [addr, ma]
theorem batch_row_marks_safe {entry : Word} (hc : CodeAt image entry batchRowMarkCode)
    {eb links marks rights x : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (he_vm : eb + 24 * F.length ≤ VM_LO) (hl_vm : links + 8 * F.length ≤ VM_LO)
    (hm_vm : marks + 8 * rights ≤ VM_LO)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) {on : Bool}
    (s : MachineState) (hp : s.pc = entry) (state : BatchMarkAt s eb links marks F (withL F x) on)
    (old : Wds s marks rights (if on then fun _ => 0 else mark F x)) :
    ∃ t, SafeSteps image s (18 * (withL F x).length + 1) (18 * (withL F x).length + 1) t ∧
      t.pc = entry + 72 ∧ RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ t.getReg .x5 = 0#64 ∧
      Wds t marks rights (if on then mark F x else fun _ => 0) ∧
      MemEqOutside [(marks, marks + 8 * rights)] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have aux : ∀ (xs : List Nat) (valid : ∀ j ∈ xs, j < F.length) (s : MachineState),
      s.pc = entry → BatchMarkAt s eb links marks F xs on →
      ∃ t, SafeSteps image s (18 * xs.length + 1) (18 * xs.length + 1) t := by
    intro xs
    induction xs with
    | nil =>
      intro _ s hp st
      have cg : CodeAt image entry (batchRowMarkCode.take 1) := by
        simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub hc 0 1 (by decide)
      have hg := symRun_safe_reloc rowMarkGate rfl cg s hp trivial
      exact ⟨_, hg⟩
    | cons j xs ih =>
      intro valid s hp st
      have cg : CodeAt image entry (batchRowMarkCode.take 1) := by
        simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub hc 0 1 (by decide)
      have hg := symRun_safe_reloc rowMarkGate rfl cg s hp trivial
      let u := rowMarkGate.res.st.toState s (rowMarkGate.res.pc.eval s + (entry - 4096#64))
      have pu : u.pc = entry + 4 := by
        have hne : s.getReg .x5 ≠ 0#64 := by
          rw [st.head, hd1, ne_eq, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by have := valid j List.mem_cons_self; omega)]
          simp
        simp only [u, SymState.toState_pc, rowMarkGate.res, E.eval, CmpOp.eval, beq_iff_eq, hne, ite_false]
        exact bv_reloc_pc0 entry 4
      have gu : RegsPreserved [] s u := SymState.regsPreserved rfl s _
      have mu : ∀ p, u.getMem p = s.getMem p := fun _ => rfl
      have hj := valid j List.mem_cons_self
      have hri := right j hj
      obtain ⟨v, hstep, pv, vhead, gv, mv⟩ := row_mark_step_safe hc u pu
        space.entryAlign space.linkAlign space.markAlign he_vm hl_vm hm_vm hj hj hri
        ((gu .x5 (by simp)).trans st.head) ((gu .x11 (by simp)).trans st.entries)
        ((gu .x16 (by simp)).trans st.next) ((gu .x25 (by simp)).trans st.base)
        (fun k hk => by obtain ⟨a, b, c⟩ := st.stored k hk; exact ⟨by unfold Sr.lw; rw [mu]; exact a, b, c⟩)
      have regs : RegsPreserved [.x5, .x6, .x7, .x28] s v := gu.trans gv (by decide) (by decide)
      have out_mv : MemEqOutside [(marks, marks + 8 * rights)] s v := by
        intro p hp'
        have hp0 := hp' _ (List.mem_cons_self ..)
        rw [mv, if_neg, mu]
        rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hp0; omega
      have keepE (k : Nat) (hk : k < F.length) :
          v.getMem (BitVec.ofNat 64 (eb + 24 * k + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k + 16)) := by
        apply out_mv; intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]
        rcases space.entrySeparate with h | h <;> dsimp only <;> omega
      have keepL (k : Nat) (hk : k < F.length) :
          v.getMem (BitVec.ofNat 64 (links + 8 * k)) = s.getMem (BitVec.ofNat 64 (links + 8 * k)) := by
        apply out_mv; intro r hr; rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]
        rcases space.linkSeparate with h | h <;> dsimp only <;> omega
      have tail := st.chain.2
      have hhead_tail : (s.getMem (BitVec.ofNat 64 (links + 8 * j))).toNat = hd1 xs := by
        cases xs with | nil => exact tail | cons _ _ => exact tail.1
      have hchain_v : BatchMarkLinks v links (hd1 xs) xs := by
        have auxC : ∀ (ys : List Nat) (h : Nat), (∀ k ∈ ys, k < F.length) →
            BatchMarkLinks s links h ys → BatchMarkLinks v links h ys := by
          intro ys; induction ys with
          | nil => exact fun _ _ h => h
          | cons a rest ihc =>
            intro h hv ⟨h1, h2⟩
            exact ⟨h1, by rw [keepL a (hv a List.mem_cons_self)]; exact ihc _ (fun k hk => hv k (List.mem_cons_of_mem _ hk)) h2⟩
        exact hhead_tail ▸ auxC xs _ (fun k hk => valid k (List.mem_cons_of_mem _ hk)) tail
      have st' : BatchMarkAt v eb links marks F xs on :=
        ⟨by rw [vhead, mu, ← hhead_tail, BitVec.ofNat_toNat, BitVec.setWidth_eq],
         (regs _ (by decide)).trans st.entries, (regs _ (by decide)).trans st.next,
         (regs _ (by decide)).trans st.base, (regs _ (by decide)).trans st.mask,
         fun k hk => by obtain ⟨a, b, c⟩ := st.stored k hk; exact ⟨by unfold Sr.lw; rw [keepE k hk]; exact a, b, c⟩,
         hchain_v⟩
      obtain ⟨t, hrest⟩ := ih (fun k hk => valid k (List.mem_cons_of_mem _ hk)) v pv st'
      have hg1 : rowMarkGate.res.steps = 1 := rfl
      have hg2 : rowMarkGate.res.cycles = 1 := rfl
      exact ⟨t, ((hg.trans hstep).trans hrest).of_eq (by simp only [hg1, List.length_cons]; omega) (by simp only [hg2, List.length_cons]; omega)⟩
  obtain ⟨t_sf, hsf⟩ := aux (withL F x) (fun _ hj => (mem_withL.1 hj).1) s hp state
  obtain ⟨t, hst, hpost⟩ := batch_row_marks hc space right distinct s hp state old
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_usable_run_safe (hc : CodeAt image pc batchUsableCode)
    {src out eb : Nat} {es : List PEnt} (L : List Nat) (g : UsableLayout src out eb L.length es.length)
    (hsrc_vm : src + 8 * L.length ≤ VM_LO) (hout_vm : out + 2 * L.length + 8 ≤ VM_LO)
    (heb_vm : eb + 24 * es.length ≤ VM_LO)
    (small : es.length < 65536) (distinct : L.Nodup) (valid : ∀ j ∈ L, j < es.length)
    (s : MachineState) (hp : s.pc = pc) (last : s.getReg .x22 = BitVec.ofNat 64 (src + 8 * L.length))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src + 8 * k)) = BitVec.ofNat 64 L[k])
    (marks : ∀ j < es.length, fld 48 s eb j = 0 ↔ ¬ Twin es j) :
    let U := loneP es L
    ∃ t, SafeSteps image s (10 * L.length + 5 * U.length + 1) (10 * L.length + 5 * U.length + 1) t ∧
      t.pc = pc + 60 ∧ t.getReg .x22 = BitVec.ofNat 64 src ∧ t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
      t.getReg .x20 = BitVec.ofNat 64 (out + 2 * U.length) ∧
      RegsPreserved [.x6, .x7, .x12, .x20, .x22, .x24] s t ∧
      MemEqOutside [(out, out + 2 * L.length + 8), (eb, eb + 24 * es.length)] s t ∧ Payload s t eb es.length ∧
      (∀ j ∈ U, fld 48 t eb j = 0) ∧ Chain 32 t eb U ∧
      ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out + 2 * i))).toNat = U.reverse.getD i 0 + 1 := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have cg : CodeAt image pc (batchUsableCode.take 1) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub hc 0 1 (by decide)
  have cr : CodeAt image (pc + 4) ((batchUsableCode.drop 1).take 2) := CodeAt.sub hc 1 2 (by decide)
  have ct : CodeAt image (pc + 12) ((batchUsableCode.drop 3).take 7) := CodeAt.sub hc 3 7 (by decide)
  have cl : CodeAt image (pc + 40) ((batchUsableCode.drop 10).take 2) := CodeAt.sub hc 10 2 (by decide)
  have ce : CodeAt image (pc + 48) (batchUsableCode.drop 12) := CodeAt.sub hc 12 3 (by decide)
  have ca : CodeAt image (pc + 52) (batchUsableCode.drop 13) := CodeAt.sub hc 13 2 (by decide)
  have aux : ∀ (n : Nat) (s : MachineState) (done : Nat) (hn : n ≤ L.length), done + n ≤ L.length →
      s.pc = pc → s.getReg .x22 = BitVec.ofNat 64 (src + 8 * n) →
      s.getReg .x23 = BitVec.ofNat 64 src → s.getReg .x21 = BitVec.ofNat 64 eb →
      s.getReg .x20 = BitVec.ofNat 64 (out + 2 * done) →
      (s.getReg .x24).toNat < 65536 →
      (∀ k (hk : k < n), s.getMem (BitVec.ofNat 64 (src + 8 * k)) = BitVec.ofNat 64 (L[k]'(by omega))) →
      (∀ j < es.length, fld 48 s eb j = 0 ↔ ¬ Twin es j) →
      ∃ t, SafeSteps image s (10 * n + 5 * (loneP es (L.take n)).length + 1)
        (10 * n + 5 * (loneP es (L.take n)).length + 1) t := by
    intro n
    induction n with
    | zero =>
      intro s _ _ _ hp _ _ _ _ _ _ _
      exact ⟨_, symRun_safe_reloc usableGateBlock rfl cg s hp trivial⟩
    | succ n ih =>
      intro s done hn hdn hp r22 r23 r21 r20 h24 hidx hmk
      have hg := symRun_safe_reloc usableGateBlock rfl cg s hp trivial
      let u1 := usableGateBlock.res.st.toState s (usableGateBlock.res.pc.eval s + (pc - 4096#64))
      have hne22 : s.getReg .x22 ≠ s.getReg .x23 := by
        rw [r22, r23, ne_eq, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
      have pu1 : u1.pc = pc + 4 := by
        simp only [u1, SymState.toState_pc, usableGateBlock.res, E.eval, CmpOp.eval, beq_iff_eq, hne22, ite_false]
        exact bv_reloc_pc0 pc 4
      have ptrR : u1.getReg .x22 + 18446744073709551608#64 = BitVec.ofNat 64 (src + 8 * n) := by
        change s.getReg .x22 + 18446744073709551608#64 = _
        rw [r22, show src + 8 * (n + 1) = (src + 8 * n) + 8 by omega, ← bv_ofNat_add, BitVec.add_assoc,
          show (8#64 : Word) + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]
      have hr := symRun_safe_reloc usableReadBlock rfl cr u1 pu1 (by
        simp only [obligsSafe, usableReadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, ptrR, and_true]
        exact safeAccessValid_of_align8 (by have := g.srcAlign; omega) (by omega) (Or.inl (by omega)))
      let u2 := usableReadBlock.res.st.toState u1 (usableReadBlock.res.pc.eval u1 + ((pc + 4) - 4096#64))
      have pu2 : u2.pc = pc + 12 := (bv_reloc_pc0 (pc + 4) 8).trans (BitVec.add_assoc pc 4 8)
      set j := L[n]'(by omega)
      have hj : j < es.length := valid j (List.getElem_mem _)
      have u2_21 : u2.getReg .x21 = BitVec.ofNat 64 eb := r21
      have u2_22 : u2.getReg .x22 = BitVec.ofNat 64 (src + 8 * n) := ptrR
      have u2_12 : u2.getReg .x12 = BitVec.ofNat 64 j := by
        change s.getMem (u1.getReg .x22 + 18446744073709551608#64) = _; rw [ptrR]; exact hidx n (by omega)
      have ptrT : u2.getReg .x21 + ((u2.getReg .x12 <<< 1) + u2.getReg .x12) <<< 3 =
          BitVec.ofNat 64 (eb + 24 * j) := by
        rw [u2_21, u2_12, bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
          bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]; congr 1; omega
      have cellT : u2.getReg .x21 + ((u2.getReg .x12 <<< 1) + u2.getReg .x12) <<< 3 + 16#64 =
          BitVec.ofNat 64 (eb + 24 * j + 16) := by rw [ptrT, bv_ofNat_add]
      have ht := symRun_safe_reloc usableTwinBlock rfl ct u2 pu2 (by
        simp only [obligsSafe, usableTwinBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
        change safeAccessValid (u2.getReg .x21 + ((u2.getReg .x12 <<< 1) + u2.getReg .x12) <<< 3 + 16#64) 8 = true
        rw [cellT]; exact safeAccessValid_of_align8 (by have := g.entryAlign; omega) (by omega) (Or.inl (by omega)))
      let u3 := usableTwinBlock.res.st.toState u2 (usableTwinBlock.res.pc.eval u2 + ((pc + 12) - 4096#64))
      have htake : L.take (n + 1) = L.take n ++ [j] := List.take_succ_eq_append_getElem (by omega)
      have hlp : (loneP es (L.take (n + 1))).length =
          (loneP es (L.take n)).length + if fld 48 s eb j = 0 then 1 else 0 := by
        have hf0 : fld 48 s eb j = 0 ↔ ((es.map PEnt.v).count (es.getD j default).v == 1) = true := by
          rw [hmk j hj]; unfold Twin
          have hpos : 0 < (es.map PEnt.v).count (es.getD j default).v :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨es.getD j default, getD_mem hj, rfl⟩)
          rw [beq_iff_eq]; omega
        unfold loneP
        rw [htake, List.filter_append, List.length_append]
        by_cases hz : fld 48 s eb j = 0
        · rw [if_pos hz]; simp only [List.filter_cons, hf0.mp hz, ite_true, List.filter_nil, List.length_singleton]
        · rw [if_neg hz]; simp only [List.filter_cons, Bool.eq_false_iff.mpr (mt hf0.mpr hz), Bool.false_eq_true, ite_false, List.filter_nil, List.length_nil]
      have hmark_iff : s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) >>> 48 = 0#64 ↔ fld 48 s eb j = 0 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        unfold fld Sr.lw; have := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).isLt; change _ = 0 ↔ _; omega
      by_cases hz : fld 48 s eb j = 0
      · have pu3 : u3.pc = pc + 40 := by
          simp only [u3, SymState.toState_pc, usableTwinBlock.res, E.eval, BinOp.eval]
          change (if s.getMem (u2.getReg .x21 + ((u2.getReg .x12 <<< 1) + u2.getReg .x12) <<< 3 + 16#64) >>> 48 != 0#64
            then 4084#64 else 4124#64) + (pc + 12 - 4096#64) = _
          rw [cellT, hmark_iff.mpr hz]; simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
          exact (bv_reloc_pc0 (pc + 12) 28).trans (BitVec.add_assoc pc 12 28)
        have u3_6 : u3.getReg .x6 = BitVec.ofNat 64 (eb + 24 * j) := ptrT
        have hlnk := symRun_safe_reloc usableLinkBlock rfl cl u3 pu3 (by
          simp only [obligsSafe, usableLinkBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
            u3_6, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : eb + 24 * j < 2 ^ 64)]
          refine ⟨by have := g.entryAlign; omega, ?_⟩
          exact safeAccessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := g.entryAlign; omega)
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
        let u4 := usableLinkBlock.res.st.toState u3 (usableLinkBlock.res.pc.eval u3 + ((pc + 40) - 4096#64))
        have pu4 : u4.pc = pc + 48 := (bv_reloc_pc0 (pc + 40) 8).trans (BitVec.add_assoc pc 40 8)
        have u4_20 : u4.getReg .x20 = BitVec.ofNat 64 (out + 2 * done) := r20
        have hfsh : fetch image u4 = some (.base (.SH .x20 .x24 0)) :=
          (CodeAt.fetch_at ce 0 0x018a1023#32 rfl u4 (by simpa using pu4)).trans rfl
        have hv2 : accessValid (BitVec.ofNat 64 (out + 2 * done)) 2 = true :=
          accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; have := g.outAlign; omega)
        have hsf_sh : SafeInstr u4 (.base (.SH .x20 .x24 0)) := by
          simp only [SafeInstr, memAccess, u4_20, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
          left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        let u5 := (u4.setHalfword (BitVec.ofNat 64 (out + 2 * done)) ((u4.getReg .x24).truncate 16)).setPC (pc + 52)
        have hstep_sh : ordinaryStep u4 (.base (.SH .x20 .x24 0)) = some u5 := by
          simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, u4_20, hv2, u5, pu4,
            BitVec.add_assoc, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hsh : SafeSteps image u4 1 1 u5 := SafeSteps.step hfsh hstep_sh hsf_sh (SafeSteps.refl _)
        have hadv := symRun_safe_reloc usableAdvanceBlock rfl ca u5 rfl trivial
        let u6 := usableAdvanceBlock.res.st.toState u5 (usableAdvanceBlock.res.pc.eval u5 + ((pc + 52) - 4096#64))
        have pu6 : u6.pc = pc := (bv_reloc_off pc 52 4044 0 rfl).trans (BitVec.add_zero pc)
        have u6_20 : u6.getReg .x20 = BitVec.ofNat 64 (out + 2 * (done + 1)) := by
          change u4.getReg .x20 + 2#64 = _; rw [u4_20, bv_ofNat_add]; exact congrArg _ (by omega)
        have u6_idx : ∀ k (hk : k < n), u6.getMem (BitVec.ofNat 64 (src + 8 * k)) = BitVec.ofNat 64 (L[k]'(by omega)) := by
          intro k hk
          have hne_out : alignToDword (BitVec.ofNat 64 (out + 2 * done)) ≠ BitVec.ofNat 64 (src + 8 * k) := by
            intro eq; have := congrArg BitVec.toNat eq
            rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
            rcases g.srcOut with h | h <;> omega
          have hne_eb : BitVec.ofNat 64 (src + 8 * k) ≠ BitVec.ofNat 64 (eb + 24 * j + 16) := by
            intro eq; have := congrArg BitVec.toNat eq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
            rcases g.srcEntry with h | h <;> omega
          change (u4.setHalfword _ _).getMem _ = _
          rw [MachineState.setHalfword, MachineState.getMem_setMem_ne hne_out.symm]
          simp only [u4, SymState.toState_getMem, usableLinkBlock.res, memEval, Addr.eval, E.eval, u3_6, bv_ofNat_add]
          rw [if_neg hne_eb]; exact hidx k (by omega)
        have u6_mk : ∀ k < es.length, fld 48 u6 eb k = 0 ↔ ¬ Twin es k := by
          intro k hk
          have hne_out : alignToDword (BitVec.ofNat 64 (out + 2 * done)) ≠ BitVec.ofNat 64 (eb + 24 * k + 16) := by
            intro eq; have := congrArg BitVec.toNat eq
            rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
            rcases g.outEntry with h | h <;> omega
          have hmemk : u6.getMem (BitVec.ofNat 64 (eb + 24 * k + 16)) =
              if BitVec.ofNat 64 (eb + 24 * k + 16) = BitVec.ofNat 64 (eb + 24 * j + 16)
              then replaceWord32 (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) 1 ((u3.getReg .x24).truncate 32)
              else s.getMem (BitVec.ofNat 64 (eb + 24 * k + 16)) := by
            change (u4.setHalfword _ _).getMem _ = _
            rw [MachineState.setHalfword, MachineState.getMem_setMem_ne hne_out.symm]
            simp only [u4, SymState.toState_getMem, usableLinkBlock.res, memEval, Addr.eval, E.eval,
              BinOp.eval, StoreKind.merge, u3_6, bv_ofNat_add]
            split <;> rename_i heq
            · rfl
            · rfl
          by_cases hkj : k = j
          · subst k; rw [← hmk j hj]
            have : fld 48 u6 eb j = 0 ↔ True := by
              unfold fld Sr.lw; rw [hmemk, if_pos rfl]
              have hlt24 : (u3.getReg .x24).toNat < 2 ^ 16 := h24
              have hm1 : (~~~(0xFFFFFFFF#64 <<< (1 * 32))).toNat = 0x00000000ffffffff := by decide
              have ha1 : ((s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).toNat &&&
                  (~~~(0xFFFFFFFF#64 <<< (1 * 32))).toNat) < 2 ^ 32 := by
                rw [hm1]
                have := Nat.and_le_right (n := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).toNat) (m := 0x00000000ffffffff)
                omega
              have ha2 : (((((u3.getReg .x24).truncate 32).zeroExtend 64) <<< (1 * 32))).toNat < 2 ^ 48 := by
                simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
                  Nat.one_mul, Nat.shiftLeft_eq]
                have hmod : (u3.getReg .x24).toNat % 2 ^ 32 % 2 ^ 64 = (u3.getReg .x24).toNat := by omega
                rw [hmod]; omega
              have hor : (replaceWord32 (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) 1
                  ((u3.getReg .x24).truncate 32)).toNat < 2 ^ 48 := by
                unfold replaceWord32; rw [BitVec.toNat_or, BitVec.toNat_and]
                exact Nat.or_lt_two_pow (by omega) ha2
              exact iff_true_intro (by omega)
            exact this.trans (iff_true_intro hz).symm
          · have hne : BitVec.ofNat 64 (eb + 24 * k + 16) ≠ BitVec.ofNat 64 (eb + 24 * j + 16) := by
              intro eq; have := congrArg BitVec.toNat eq
              rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
            unfold fld Sr.lw; rw [hmemk, if_neg hne]; exact hmk k hk
        have u6_24 : (u6.getReg .x24).toNat < 65536 := by
          have h24' : u6.getReg .x24 = BitVec.ofNat 64 (j + 1) := by
            change u3.getReg .x12 + 1#64 = _; rw [show u3.getReg .x12 = BitVec.ofNat 64 j from u2_12, bv_ofNat_add]
          rw [h24', bv_ofNat_toNat_of_lt (by omega)]; omega
        obtain ⟨t, hrest⟩ := ih u6 (done + 1) (by omega) (by omega) pu6 u2_22 r23 r21 u6_20 u6_24 u6_idx u6_mk
        have hgs : usableGateBlock.res.steps = 1 := rfl
        have hgc : usableGateBlock.res.cycles = 1 := rfl
        have hrs : usableReadBlock.res.steps = 2 := rfl
        have hrc : usableReadBlock.res.cycles = 2 := rfl
        have hts : usableTwinBlock.res.steps = 7 := rfl
        have htc : usableTwinBlock.res.cycles = 7 := rfl
        have hls : usableLinkBlock.res.steps = 2 := rfl
        have hlc : usableLinkBlock.res.cycles = 2 := rfl
        have has : usableAdvanceBlock.res.steps = 2 := rfl
        have hac : usableAdvanceBlock.res.cycles = 2 := rfl
        exact ⟨t, (((((hg.trans hr).trans ht).trans hlnk).trans hsh).trans hadv).trans hrest |>.of_eq
          (by rw [hlp, if_pos hz, hgs, hrs, hts, hls, has]; omega)
          (by rw [hlp, if_pos hz, hgc, hrc, htc, hlc, hac]; omega)⟩
      · have pu3 : u3.pc = pc := by
          simp only [u3, SymState.toState_pc, usableTwinBlock.res, E.eval, BinOp.eval]
          change (if s.getMem (u2.getReg .x21 + ((u2.getReg .x12 <<< 1) + u2.getReg .x12) <<< 3 + 16#64) >>> 48 != 0#64
            then 4084#64 else 4124#64) + (pc + 12 - 4096#64) = _
          have hnz : (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) >>> 48 != 0#64) = true := by
            rw [bne_iff_ne]; exact mt hmark_iff.mp hz
          rw [cellT, hnz]; simp only [↓reduceIte]
          exact (bv_reloc_off pc 12 4084 0 rfl).trans (BitVec.add_zero pc)
        obtain ⟨t, hrest⟩ := ih u3 done (by omega) (by omega) pu3 u2_22 r23 r21 r20 h24
          (fun k hk => hidx k (by omega)) hmk
        have hgs : usableGateBlock.res.steps = 1 := rfl
        have hgc : usableGateBlock.res.cycles = 1 := rfl
        have hrs : usableReadBlock.res.steps = 2 := rfl
        have hrc : usableReadBlock.res.cycles = 2 := rfl
        have hts : usableTwinBlock.res.steps = 7 := rfl
        have htc : usableTwinBlock.res.cycles = 7 := rfl
        exact ⟨t, (((hg.trans hr).trans ht).trans hrest).of_eq
          (by rw [hlp, if_neg hz, hgs, hrs, hts]; omega)
          (by rw [hlp, if_neg hz, hgc, hrc, htc]; omega)⟩
  obtain ⟨t_sf, hsf⟩ := aux L.length s 0 le_rfl (by omega) hp last base slab dst (by rw [empty]; decide) (by simpa using indices) marks
  rw [List.take_length] at hsf
  obtain ⟨t, hst, hpost⟩ := batch_usable_run hc L g small distinct valid s hp last base slab dst empty indices marks
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_prepend_run_safe (hc : CodeAt image pc batchPrependCode)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8 * m ≤ VM_LO)
    (ha_vm : a + 56 ≤ VM_LO)
    (ea : eb % 8 = 0) (r : PSt) (R : List Nat) (j : Nat)
    (room : eb + 24 * r.es.length ≤ b) (hj : j < r.es.length) (hj' : j + 1 < 65536)
    (hr : ∀ k ∈ R, k < r.es.length) (fresh : j ∉ R)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (j + 1))
    (ents : EntsAt s eb r.es) (hv : InMerkle (r.at' j) ∨ m = 1)
    (buckets : BatchBuckets s b m eb r R) :
    let z := (r.at' j).toNat % m
    ∃ t, SafeSteps image s 34 49 t ∧ t.pc = pc + 136 ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
      MemEqOutside [(eb + 24 * j + 16, eb + 24 * (j + 1)), (b + 8 * z, b + 8 * (z + 1))] s t ∧
      Payload s t eb r.es.length ∧ fld 48 t eb j = 0 ∧
      BatchBuckets t b m eb r (j :: R) := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have cL : CodeAt image pc batchLeftLoadCode := by
    have h := CodeAt.sub hc 0 7 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cI : CodeAt image (pc + 28) indexCode := CodeAt.sub hc 7 14 (by decide)
  have cB : CodeAt image (pc + 84) ((batchPrependCode.drop 21).take 1) := CodeAt.sub hc 21 1 (by decide)
  have cP1 : CodeAt image (pc + 88) ((batchPrependCode.drop 22).take 4) := CodeAt.sub hc 22 4 (by decide)
  have cP2 : CodeAt image (pc + 104) (batchPrependCode.drop 26) := CodeAt.sub hc 26 8 (by decide)
  have addr : s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (eb + 24 * j) := by
    rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64)),
      slab, idx, show BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j by
        rw [← bv_ofNat_add j 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
      show ((1#64 : Word).toNat % 64) = 1 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl,
      bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
    congr 1; omega
  have h1 := symRun_safe_reloc rootLoadBlock rfl cL s hp (by
    simp only [obligsSafe, rootLoadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
    rw [addr]
    simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let s1 := rootLoadBlock.res.st.toState s (rootLoadBlock.res.pc.eval s + (pc - 4096#64))
  have ps1 : s1.pc = pc + 28 := bv_reloc_pc0 pc 28
  have s1_15 : s1.getReg .x15 = BitVec.ofNat 64 (eb + 24 * j) := by
    simp only [s1, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]; exact addr
  have eEnt := (ents j hj).1
  have s1_13 : s1.getReg .x13 = nodeLo0 (r.at' j) := by
    simp only [s1, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]; rw [addr]; exact eEnt.1
  have s1_14 : s1.getReg .x14 = nodeLo1 (r.at' j) := by
    simp only [s1, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]
    rw [addr, bv_ofNat_add]; exact eEnt.2.1
  have row1 : RowAt s1 a m b := ⟨row.align, row.bound, row.modulus, row.buckets, row.radix⟩
  obtain ⟨s2, h2, ps2, s2_6, _, g2, m2⟩ := index_run_safe cI s1 ps1 a m b 1 hm hu (by decide) ha_vm
    row1 base side (r.at' j) hv s1_13 s1_14
  have h3 := symRun_safe_reloc bucketBaseBlock rfl cB s2 (ps2.trans (BitVec.add_assoc ..)) trivial
  let s3 := bucketBaseBlock.res.st.toState s2 (bucketBaseBlock.res.pc.eval s2 + ((pc + 84) - 4096#64))
  have ps3 : s3.pc = pc + 88 := (bv_reloc_pc0 (pc + 84) 4).trans (BitVec.add_assoc ..)
  set z := (r.at' j).toNat % m
  have hz : z < m := Nat.mod_lt _ hm
  have s3_28 : s3.getReg .x28 = BitVec.ofNat 64 (b + 8 * z) := by
    change s2.getReg .x6 = _; rw [s2_6]; unfold Packed.slot; simp
  have s3_15 : s3.getReg .x15 = BitVec.ofNat 64 (eb + 24 * j) := (g2 .x15 (by decide)).trans s1_15
  have h4 := symRun_safe_reloc prependLinkBlock rfl cP1 s3 ps3 (by
    simp only [obligsSafe, prependLinkBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      s3_28, s3_15, safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let s4 := prependLinkBlock.res.st.toState s3 (prependLinkBlock.res.pc.eval s3 + ((pc + 88) - 4096#64))
  have ps4 : s4.pc = pc + 104 := (bv_reloc_pc0 (pc + 88) 16).trans (BitVec.add_assoc ..)
  have h5 := symRun_safe_reloc prependSlotBlock rfl cP2 s4 ps4 (by
    simp only [obligsSafe, prependSlotBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      show s4.getReg .x28 = BitVec.ofNat 64 (b + 8 * z) from s3_28,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  have hsf : SafeSteps image s 34 49 _ := ((((h1.trans h2).trans h3).trans h4).trans h5).of_eq (by decide) (by decide)
  obtain ⟨t, hst, hpost⟩ := batch_prepend_run hc s hp hm hu ba (by omega) ea r R j room hj hj' hr fresh row base slab side idx ents hv buckets
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_build_run_safe (hc : CodeAt image pc batchBuildCode) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8 * m ≤ VM_LO)
    (ea : eb % 8 = 0) (r : PSt) (room : eb + 24 * r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a + 56 ≤ eb)
    (todo done : List Nat) (distinct : (todo.reverse ++ done).Nodup)
    (valid : ∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m = 1))
    (old : ∀ j ∈ done, j < r.es.length)
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start % 2 = 0) (sz : start + 2 * todo.length = stop)
    (bound : stop ≤ VM_LO) (sep : stop ≤ eb ∨ b + 8 * m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < todo.length,
      (s.getHalfword (BitVec.ofNat 64 (start + 2 * j))).toNat = todo.getD j 0 + 1)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (ents : EntsAt s eb r.es) (buckets : BatchBuckets s b m eb r done) :
    ∃ t, SafeSteps image s (38 * todo.length + 1) (53 * todo.length + 1) t ∧ t.pc = pc + 152 ∧
      RegsPreserved [.x6, .x7, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
      MemEqOutside [(eb, eb + 24 * r.es.length), (b, b + 8 * m)] s t ∧ Payload s t eb r.es.length ∧
      t.getReg .x11 = BitVec.ofNat 64 stop ∧ BatchBuckets t b m eb r (todo.reverse ++ done) := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have cg : CodeAt image pc (batchBuildCode.take 1) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub hc 0 1 (by decide)
  have cl : CodeAt image (pc + 4) ((batchBuildCode.drop 1).take 1) := CodeAt.sub hc 1 1 (by decide)
  have cp : CodeAt image (pc + 8) batchPrependCode := CodeAt.sub hc 2 34 (by decide)
  have ca : CodeAt image (pc + 144) (batchBuildCode.drop 36) := CodeAt.sub hc 36 2 (by decide)
  have aux : ∀ (todo done : List Nat) (s : MachineState) (start : Nat),
      (todo.reverse ++ done).Nodup → (∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m = 1)) →
      (∀ j ∈ done, j < r.es.length) → s.pc = pc → start % 2 = 0 → start + 2 * todo.length = stop →
      (stop ≤ eb ∨ b + 8 * m ≤ start) → s.getReg .x11 = BitVec.ofNat 64 start →
      s.getReg .x20 = BitVec.ofNat 64 stop →
      (∀ j < todo.length, (s.getHalfword (BitVec.ofNat 64 (start + 2 * j))).toNat = todo.getD j 0 + 1) →
      RowAt s a m b → s.getReg .x9 = BitVec.ofNat 64 a → s.getReg .x10 = BitVec.ofNat 64 eb →
      s.getReg .x17 = 1 → EntsAt s eb r.es → BatchBuckets s b m eb r done →
      ∃ t, SafeSteps image s (38 * todo.length + 1) (53 * todo.length + 1) t := by
    intro todo
    induction todo with
    | nil =>
      intro done s start _ _ _ hp _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨_, symRun_safe_reloc buildGateBlock rfl cg s hp trivial⟩
    | cons j todo ih =>
      intro done s start hnd hval hold hp hal hsz hsep hscan hlast hidx hrow hbase hslab hside hents hbk
      have h0 := hval j List.mem_cons_self
      have hnd' : (todo.reverse ++ j :: done).Nodup := by simpa using hnd
      have hfresh : j ∉ done := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hg := symRun_safe_reloc buildGateBlock rfl cg s hp trivial
      let u := buildGateBlock.res.st.toState s (buildGateBlock.res.pc.eval s + (pc - 4096#64))
      have hne : s.getReg .x11 ≠ s.getReg .x20 := by
        rw [hscan, hlast, ne_eq, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp at hsz; omega
      have pu : u.pc = pc + 4 := by
        simp only [u, SymState.toState_pc, buildGateBlock.res, E.eval, CmpOp.eval, beq_iff_eq, hne, ite_false]
        exact bv_reloc_pc0 pc 4
      have hfl : fetch image u = some (.base (.LHU .x12 .x11 0)) :=
        (CodeAt.fetch_at cl 0 0x0005d603#32 rfl u (by simpa using pu)).trans rfl
      have hv2 : accessValid (BitVec.ofNat 64 start) 2 = true :=
        accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp at hsz; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hsf_l : SafeInstr u (.base (.LHU .x12 .x11 0)) := by
        simp only [SafeInstr, memAccess, show u.getReg .x11 = BitVec.ofNat 64 start from hscan,
          show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        left; rw [bv_ofNat_toNat_of_lt (by omega)]; simp at hsz; omega
      let v := (u.setReg .x12 ((u.getHalfword (BitVec.ofNat 64 start)).zeroExtend 64)).setPC (pc + 8)
      have hstep_l : ordinaryStep u (.base (.LHU .x12 .x11 0)) = some v := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
          show u.getReg .x11 = BitVec.ofNat 64 start from hscan, hv2, v, pu,
          BitVec.add_assoc, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have hl : SafeSteps image u 1 1 v := SafeSteps.step hfl hstep_l hsf_l (SafeSteps.refl _)
      have v12 : v.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        have hj0 := hidx 0 (by simp)
        simp only [Nat.mul_zero, Nat.add_zero] at hj0
        have : (v.getReg .x12).toNat = (s.getHalfword (BitVec.ofNat 64 start)).toNat := by
          simp only [v, MachineState.getReg_setPC, BitVec.zeroExtend]
          rw [MachineState.getReg_setReg_eq (by decide), BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (lt_trans (s.getHalfword (BitVec.ofNat 64 start)).isLt (by decide : 2 ^ 16 < 2 ^ 64))
        rw [this, hj0, bv_ofNat_toNat_of_lt (by omega)]; rfl
      have hvmem : ∀ p, v.getMem p = s.getMem p := fun _ => rfl
      have hrow_v : RowAt v a m b := ⟨hrow.align, hrow.bound, hrow.modulus, hrow.buckets, hrow.radix⟩
      have hents_v : EntsAt v eb r.es := hents.congr fun _ _ _ => rfl
      have hbk_v : BatchBuckets v b m eb r done := fun k hk => by
        obtain ⟨a1, a2, a3⟩ := hbk k hk
        exact ⟨a1, a2, Chain.congr (s := s) (fun _ _ => rfl) a3⟩
      obtain ⟨w, hp', pw, gw, mw, pay, _, hbk'⟩ := batch_prepend_run_safe cp v rfl hm hu ba be (by omega)
        ea r done j room h0.1 (by omega) hold hfresh hrow_v hbase hslab hside v12 hents_v h0.2 hbk_v
      have ha' := symRun_safe_reloc buildAdvanceBlock rfl ca w (pw.trans (BitVec.add_assoc ..)) trivial
      let y := buildAdvanceBlock.res.st.toState w (buildAdvanceBlock.res.pc.eval w + ((pc + 144) - 4096#64))
      have py : y.pc = pc := (bv_reloc_off pc 144 3952 0 rfl).trans (BitVec.add_zero pc)
      have my : ∀ p, y.getMem p = w.getMem p := fun _ => rfl
      have m_out : MemEqOutside [(eb, eb + 24 * r.es.length), (b, b + 8 * m)] s y := by
        intro p hp0
        have hp1 := hp0 _ (List.mem_cons_self ..)
        have hp2 := hp0 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [my, mw p ?_]; exact hvmem p
        intro rng hrng
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · dsimp only at hp1 ⊢; omega
        · have := Nat.mod_lt (r.at' j).toNat hm; dsimp only at hp2 ⊢; omega
      have keep_a (off : Nat) (hoff : off < 56) : y.getMem (BitVec.ofNat 64 (a + off)) = s.getMem (BitVec.ofNat 64 (a + off)) :=
        m_out _ (by intro rng hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp at hrng; rcases hrng with rfl | rfl <;> omega)
      have hrow_y : RowAt y a m b :=
        ⟨hrow.align, hrow.bound, by rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl, keep_a 0 (by decide)]; exact hrow.modulus,
         by rw [keep_a 8 (by decide)]; exact hrow.buckets, by rw [keep_a 48 (by decide)]; exact hrow.radix⟩
      have hents_y : EntsAt y eb r.es := by
        intro k hk; obtain ⟨h1, h2, h3, _⟩ := pay k hk
        have hmy : Sr.lw y eb k = Sr.lw w eb k := rfl
        have hmv : Sr.lw v eb k = Sr.lw s eb k := rfl
        simpa only [EntAt, Val, my, hmy, h1, h2, h3, hmv, hvmem] using hents k hk
      have hidx_y : ∀ k < todo.length, (y.getHalfword (BitVec.ofNat 64 (start + 2 + 2 * k))).toNat = todo.getD k 0 + 1 := by
        intro k hk
        have haddr : start + 2 + 2 * k = start + 2 * (k + 1) := by omega
        rw [haddr]
        have hmem_a : y.getMem (alignToDword (BitVec.ofNat 64 (start + 2 * (k + 1)))) =
            s.getMem (alignToDword (BitVec.ofNat 64 (start + 2 * (k + 1)))) := by
          apply m_out; intro rng hrng
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by simp at hsz; omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> rcases hsep with h | h <;> simp at hsz <;> omega
        have hget : y.getHalfword (BitVec.ofNat 64 (start + 2 * (k + 1))) =
            s.getHalfword (BitVec.ofNat 64 (start + 2 * (k + 1))) := by
          simp only [MachineState.getHalfword, hmem_a]
        rw [hget]; simpa [List.getD] using hidx (k + 1) (by simp; omega)
      have y11 : y.getReg .x11 = BitVec.ofNat 64 (start + 2) := by
        change w.getReg .x11 + 2#64 = _; rw [gw .x11 (by decide), show v.getReg .x11 = BitVec.ofNat 64 start from hscan, bv_ofNat_add]
      have hbk_y : BatchBuckets y b m eb r (j :: done) := fun k hk => by
        obtain ⟨a1, a2, a3⟩ := hbk' k hk
        exact ⟨by simpa [MachineState.getHalfword, my] using a1,
          by simpa [MachineState.getHalfword, my] using a2,
          Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [my]) a3⟩
      obtain ⟨t, hrest⟩ := ih (j :: done) y (start + 2) hnd'
        (fun k hk => hval k (List.mem_cons_of_mem _ hk))
        (fun k hk => by rcases List.mem_cons.mp hk with rfl | hk; exact h0.1; exact hold k hk)
        py (by omega) (by simp at hsz; omega) (by rcases hsep with h | h; exact Or.inl h; exact Or.inr (by omega))
        y11 ((gw .x20 (by decide)).trans hlast) hidx_y hrow_y ((gw .x9 (by decide)).trans hbase)
        ((gw .x10 (by decide)).trans hslab) ((gw .x17 (by decide)).trans hside) hents_y hbk_y
      have hbg1 : buildGateBlock.res.steps = 1 := rfl
      have hbg2 : buildGateBlock.res.cycles = 1 := rfl
      have hba1 : buildAdvanceBlock.res.steps = 2 := rfl
      have hba2 : buildAdvanceBlock.res.cycles = 2 := rfl
      exact ⟨t, ((((hg.trans hl).trans hp').trans ha').trans hrest).of_eq
        (by simp only [hbg1, hba1, List.length_cons]; omega)
        (by simp only [hbg2, hba2, List.length_cons]; omega)⟩
  obtain ⟨t_sf, hsf⟩ := aux todo done s start distinct valid old hp al sz sep scan last indices row base slab side ents buckets
  obtain ⟨t, hst, hpost⟩ := batch_build_run hc hm hu ba (by omega) ea r room small rowRoom todo done distinct valid old s hp start stop al sz (by omega) sep scan last indices row base slab side ents buckets
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batch_root_run_safe (hc : CodeAt image pc batchRootCode) {a m b eb other : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8 * m ≤ VM_LO)
    (ha_vm : a + 56 ≤ VM_LO)
    (ea : eb % 8 = 0) (l r : PSt) (L R : List Nat) (s : MachineState) (hp : s.pc = pc)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (left : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 0)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (hd1 L))
    (bound : eb + 24 * l.es.length ≤ VM_LO)
    (ents : EntsAt s eb l.es) (links : Chain 32 s eb L)
    (valid : ∀ x ∈ L, x < l.es.length ∧ (InMerkle (l.at' x) ∨ m = 1) ∧ fld 48 s eb x = 0)
    (buckets : BatchBuckets s b m other r R) :
    ∃ t n c, SafeSteps image s n c t ∧ c ≤ 38 * L.length + 1 ∧
      RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      match (pairsP m l r L R).head? with
      | none => t.pc = pc + 104
      | some p => t.pc = pc + 108 ∧ t.getReg .x12 = BitVec.ofNat 64 (p.1 + 1) ∧
          (t.getReg .x7).toNat = p.2 + 1 := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have cg : CodeAt image pc (batchRootCode.take 1) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using CodeAt.sub hc 0 1 (by decide)
  have cl : CodeAt image (pc + 4) batchLeftLoadCode := CodeAt.sub hc 1 7 (by decide)
  have cm : CodeAt image (pc + 32) batchLookupCode := CodeAt.sub hc 8 15 (by decide)
  have cc : CodeAt image (pc + 92) ((batchRootCode.drop 23).take 1) := CodeAt.sub hc 23 1 (by decide)
  have cn : CodeAt image (pc + 96) (batchRootCode.drop 24) := CodeAt.sub hc 24 2 (by decide)
  have aux : ∀ (L : List Nat) (s : MachineState), s.pc = pc →
      RowAt s a m b → s.getReg .x9 = BitVec.ofNat 64 a → s.getReg .x10 = BitVec.ofNat 64 eb →
      s.getReg .x17 = 0 → s.getReg .x12 = BitVec.ofNat 64 (hd1 L) →
      EntsAt s eb l.es → Chain 32 s eb L →
      (∀ x ∈ L, x < l.es.length ∧ (InMerkle (l.at' x) ∨ m = 1) ∧ fld 48 s eb x = 0) →
      BatchBuckets s b m other r R →
      ∃ t n c, SafeSteps image s n c t ∧ c ≤ 38 * L.length + 1 ∧
        RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
        match (pairsP m l r L R).head? with
        | none => t.pc = pc + 104
        | some p => t.pc = pc + 108 ∧ t.getReg .x12 = BitVec.ofNat 64 (p.1 + 1) ∧
            (t.getReg .x7).toNat = p.2 + 1 := by
    intro L
    induction L with
    | nil =>
      intro s hp _ _ _ _ h12 _ _ _ _
      have hg := symRun_safe_reloc rootGateBlock rfl cg s hp trivial
      refine ⟨_, 1, 1, hg, by omega, SymState.regsPreserved (clob := []) rfl s _ |>.mono (by decide), fun _ => rfl, ?_⟩
      simp only [pairsP, List.flatMap_nil, List.head?_nil]
      simp only [SymState.toState_pc, rootGateBlock.res, E.eval, CmpOp.eval, h12, hd1, beq_self_eq_true, ite_true]
      exact bv_reloc_pc0 pc 104
    | cons x L ih =>
      intro s hp hrow hbase hleft hside h12 hents hchain hval hbk
      have hx := hval x List.mem_cons_self
      have hg := symRun_safe_reloc rootGateBlock rfl cg s hp trivial
      let s1 := rootGateBlock.res.st.toState s (rootGateBlock.res.pc.eval s + (pc - 4096#64))
      have hne12 : s.getReg .x12 ≠ 0#64 := by
        rw [h12, hd1, ne_eq, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]; simp
      have ps1 : s1.pc = pc + 4 := by
        simp only [s1, SymState.toState_pc, rootGateBlock.res, E.eval, CmpOp.eval, beq_iff_eq, hne12, ite_false]
        exact bv_reloc_pc0 pc 4
      have addr : s1.getReg .x10 + (((s1.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
          s1.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (eb + 24 * x) := by
        change s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
          s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = _
        rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64)),
          hleft, h12, hd1, show BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x by
            rw [← bv_ofNat_add x 1, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero],
          show ((1#64 : Word).toNat % 64) = 1 from rfl, show ((3#64 : Word).toNat % 64) = 3 from rfl,
          bv_shl_ofNat_eq _ 1 (by omega) (by omega), bv_ofNat_add,
          bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]
        congr 1; omega
      have hld := symRun_safe_reloc rootLoadBlock rfl cl s1 ps1 (by
        simp only [obligsSafe, rootLoadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
        rw [addr]
        simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      let s2 := rootLoadBlock.res.st.toState s1 (rootLoadBlock.res.pc.eval s1 + ((pc + 4) - 4096#64))
      have ps2 : s2.pc = pc + 32 := (bv_reloc_pc0 (pc + 4) 28).trans (BitVec.add_assoc ..)
      have s2_15 : s2.getReg .x15 = BitVec.ofNat 64 (eb + 24 * x) := by
        simp only [s2, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]; exact addr
      have eEnt := (hents x hx.1).1
      have s2_13 : s2.getReg .x13 = nodeLo0 (l.at' x) := by
        simp only [s2, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]; rw [addr]; exact eEnt.1
      have s2_14 : s2.getReg .x14 = nodeLo1 (l.at' x) := by
        simp only [s2, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]
        rw [addr, bv_ofNat_add]; exact eEnt.2.1
      have ci : CodeAt image (pc + 32) indexCode := by
        have h := CodeAt.sub cm 0 14 (by decide)
        rwa [show (pc + 32) + BitVec.ofNat 64 (4 * 0) = pc + 32 from BitVec.add_zero _] at h
      have ch : CodeAt image (pc + 88) headCode := by
        have h := CodeAt.sub cm 14 1 (by decide); rwa [BitVec.add_assoc] at h
      have hrow2 : RowAt s2 a m b := ⟨hrow.align, hrow.bound, hrow.modulus, hrow.buckets, hrow.radix⟩
      obtain ⟨s3, hi, ps3, s3_6, _, g3, m3⟩ := index_run_safe ci s2 ps2 a m b 0 hm hu (by decide) ha_vm
        hrow2 hbase hside (l.at' x) hx.2.1 s2_13 s2_14
      have hz := Nat.mod_lt (l.at' x).toNat hm
      obtain ⟨s4, hh, ps4, s4_7, g4, m4⟩ := head_run_safe ch s3 (ps3.trans (BitVec.add_assoc ..))
        (Packed.slot b ((l.at' x).toNat % m) 1) s3_6 (by unfold Packed.slot; omega) (by unfold Packed.slot; omega)
      have hq := hbk ((l.at' x).toNat % m) hz
      have h7 : (s4.getReg .x7).toNat = hd1 (inResidue m r.es R ((l.at' x).toNat % m)) := by
        rw [s4_7, MachineState.getHalfword, m3]; exact hq.1
      have hc' := symRun_safe_reloc rootChooseBlock rfl cc s4 (ps4.trans (BitVec.add_assoc ..)) trivial
      let s5 := rootChooseBlock.res.st.toState s4 (rootChooseBlock.res.pc.eval s4 + ((pc + 92) - 4096#64))
      have g_pre : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s s5 := by
        have hg1 : RegsPreserved [] s s1 := SymState.regsPreserved rfl s _
        have hgl : RegsPreserved [.x13, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved rfl s1 _
        have hg0 : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s s2 :=
          fun reg hreg => (hgl reg (fun h => hreg (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))).trans (hg1 reg (by simp))
        have hg3 : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s2 s3 :=
          fun reg hreg => g3 reg (fun h => hreg (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
        have hg5 : RegsPreserved [] s4 s5 := SymState.regsPreserved rfl s4 _
        have hg4 : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s3 s5 :=
          fun reg hreg => (hg5 reg (by simp)).trans
            (g4 reg (fun h => hreg (by simp at h ⊢; exact Or.inr (Or.inl h))))
        exact fun reg hreg => (hg4 reg hreg).trans ((hg3 reg hreg).trans (hg0 reg hreg))
      have m_pre : ∀ p, s5.getMem p = s.getMem p := fun p => (m4 p).trans (m3 p)
      have hrun5 : SafeSteps image s 24 36 s5 :=
        ((((hg.trans hld).trans hi).trans hh).trans hc').of_eq (by decide) (by decide)
      rw [batch_head_step]
      by_cases hhit : hd1 (inResidue m r.es R ((l.at' x).toNat % m)) = 0
      · rw [if_pos hhit]
        have h7z : s4.getReg .x7 = 0#64 := by rw [← BitVec.toNat_inj, h7, hhit]; rfl
        have ps5 : s5.pc = pc + 96 := by
          simp only [s5, SymState.toState_pc, rootChooseBlock.res, E.eval, CmpOp.eval, h7z, bne_self_eq_false, ite_false]
          exact (bv_reloc_pc0 (pc + 92) 4).trans (BitVec.add_assoc ..)
        have s5_15 : s5.getReg .x15 = BitVec.ofNat 64 (eb + 24 * x) :=
          (g4 .x15 (by decide)).trans ((g3 .x15 (by decide)).trans s2_15)
        have hn' := symRun_safe_reloc rootNextBlock rfl cn s5 ps5 (by
          simp only [obligsSafe, rootNextBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, s5_15,
            safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        let s6 := rootNextBlock.res.st.toState s5 (rootNextBlock.res.pc.eval s5 + ((pc + 96) - 4096#64))
        have ps6 : s6.pc = pc := (bv_reloc_off pc 96 4000 0 rfl).trans (BitVec.add_zero pc)
        have s6_12 : s6.getReg .x12 = BitVec.ofNat 64 (hd1 L) := by
          rw [← hchain.1]
          simp only [s6, SymState.toState_getReg, rootNextBlock.res, RegFile.get, E.eval, BinOp.eval, s5_15,
            bv_ofNat_add, m_pre, UnOp.eval, LoadKind.fromWord]
          apply BitVec.eq_of_toNat_eq
          have hup := hx.2.2
          simp only [extractWord32, fld, Sr.lw, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hup ⊢
          have hlt := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 16))).isLt
          have h48 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 16))).toNat / 2 ^ 48 = 0 := by omega
          have h32lt : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 16))).toNat / 2 ^ 32 < 2 ^ 16 := by omega
          omega
        have g6 : RegsPreserved [.x12] s5 s6 := SymState.regsPreserved rfl s5 _
        have g06 : RegsPreserved [.x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28] s s6 :=
          g_pre.trans g6 (fun _ h => h) (by decide)
        have m6 : ∀ p, s6.getMem p = s.getMem p := fun p => m_pre p
        obtain ⟨t, nt, ct, hrt, hct, grt, mrt, hres⟩ := ih s6 ps6
          ⟨hrow.align, hrow.bound, by rw [m6]; exact hrow.modulus, by rw [m6]; exact hrow.buckets, by rw [m6]; exact hrow.radix⟩
          ((g06 .x9 (by decide)).trans hbase) ((g06 .x10 (by decide)).trans hleft)
          ((g06 .x17 (by decide)).trans hside) s6_12
          (hents.congr fun _ _ _ => m6 _) (Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [m6]) hchain.2)
          (fun y hy => by have := hval y (List.mem_cons_of_mem _ hy); exact ⟨this.1, this.2.1, by unfold fld Sr.lw; rw [m6]; exact this.2.2⟩)
          (fun k hk => by obtain ⟨a1, a2, a3⟩ := hbk k hk; exact ⟨by simpa [MachineState.getHalfword, m6] using a1,
            by simpa [MachineState.getHalfword, m6] using a2, Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [m6]) a3⟩)
        exact ⟨t, 24 + 2 + nt, 36 + 2 + ct, (hrun5.trans hn').trans hrt, by simp; omega,
          g06.trans grt (fun _ h => h) (fun _ h => h), fun p => (mrt p).trans (m6 p), hres⟩
      · rw [if_neg hhit]
        have h7nz : s4.getReg .x7 ≠ 0#64 := by intro eq; rw [eq] at h7; exact hhit h7.symm
        have ps5 : s5.pc = pc + 108 := by
          simp only [s5, SymState.toState_pc, rootChooseBlock.res, E.eval, CmpOp.eval, bne_iff_ne]
          rw [if_pos h7nz]
          exact (bv_reloc_pc0 (pc + 92) 16).trans (BitVec.add_assoc ..)
        cases hys : inResidue m r.es R ((l.at' x).toNat % m) with
        | nil => simp [hys, hd1] at hhit
        | cons y ys' =>
          simp only [List.head?_cons]
          refine ⟨s5, 24, 36, hrun5, by simp; omega, g_pre, m_pre, ps5, ?_, ?_⟩
          · exact (g4 .x12 (by decide)).trans ((g3 .x12 (by decide)).trans h12)
          · change (s4.getReg .x7).toNat = _; rw [h7, hys]; rfl
  exact aux L s hp row base left side idx ents links valid buckets
theorem batch_match_run_safe (hc : CodeAt image pc batchMatchCode) {a m b left right : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8 * m ≤ VM_LO)
    (la : left % 8 = 0) (ra : right % 8 = 0) (l r : PSt) (L R : List Nat)
    (leftRoom : left + 24 * l.es.length ≤ right) (rightRoom : right + 24 * r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a + 56 ≤ right) (distinct : R.Nodup)
    (vl : ∀ j ∈ L, j < l.es.length ∧ (InMerkle (l.at' j) ∨ m = 1))
    (vr : ∀ j ∈ R, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m = 1))
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start % 2 = 0) (sz : start + 2 * R.length = stop)
    (bound : stop ≤ VM_LO) (sep : stop ≤ right ∨ b + 8 * m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < R.length, (s.getHalfword (BitVec.ofNat 64 (start + 2 * j))).toNat = R.reverse.getD j 0 + 1)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (leftBase : s.getReg .x21 = BitVec.ofNat 64 left)
    (leftHead : s.getReg .x24 = BitVec.ofNat 64 (hd1 L))
    (rightBase : s.getReg .x10 = BitVec.ofNat 64 right) (side : s.getReg .x17 = 1)
    (entsL : EntsAt s left l.es) (entsR : EntsAt s right r.es)
    (links : Chain 32 s left L) (upper : ∀ j ∈ L, fld 48 s left j = 0)
    (clear : ∀ k < m, s.getMem (BitVec.ofNat 64 (b + 8 * k)) = 0) :
    ∃ t n c, SafeSteps image s n c t ∧ c ≤ 53 * R.length + 38 * L.length + 5 ∧
      RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(right, right + 24 * r.es.length), (b, b + 8 * m)] s t ∧ Payload s t right r.es.length ∧
      match (pairsP m l r L R).head? with
      | none => t.pc = pc + 268
      | some pair => t.pc = pc + 272 ∧ t.getReg .x12 = BitVec.ofNat 64 (pair.1 + 1) ∧
          (t.getReg .x7).toNat = pair.2 + 1 := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm' : MEMORY_BYTES = 2 ^ 24 := rfl
  have cb : CodeAt image pc batchBuildCode := by
    have h := CodeAt.sub hc 0 38 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have ca : CodeAt image (pc + 152) ((batchMatchCode.drop 38).take 3) := CodeAt.sub hc 38 3 (by decide)
  have cr : CodeAt image (pc + 164) batchRootCode := CodeAt.sub hc 41 26 (by decide)
  obtain ⟨u, build, pu, gu, mu, eu, _, bucket⟩ := batch_build_run_safe cb hm hu ba be ra r rightRoom
    small rowRoom R.reverse [] (by simpa) (fun j hj => vr j (List.mem_reverse.mp hj)) (by simp)
    s hp start stop al (by simpa) bound sep scan last (by simpa only [List.length_reverse] using indices)
    row base rightBase side entsR (batch_buckets_clear ba (by omega) clear)
  let v := buildRootArgsBlock.res.st.toState u (buildRootArgsBlock.res.pc.eval u + ((pc + 152) - 4096#64))
  have setup : SafeSteps image u 3 3 v := symRun_safe_reloc buildRootArgsBlock rfl ca u pu trivial
  have pv : v.pc = pc + 164 := (bv_reloc_pc0 (pc + 152) 12).trans (BitVec.add_assoc pc 152 12)
  have gv : RegsPreserved [.x10, .x12, .x17] u v := SymState.regsPreserved rfl u _
  have g : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s v :=
    gu.trans gv (by decide) (by decide)
  have mem (p : Word) : v.getMem p = u.getMem p := rfl
  have keep (d : Nat) (hd : d < right) : v.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    rw [mem]; apply mu; intro rng hrng; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl; exact Or.inl hd; exact Or.inl (by omega)
  have rowv : RowAt v a m b :=
    ⟨row.align, row.bound, by rw [keep a (by omega)]; exact row.modulus,
     by rw [keep (a + 8) (by omega)]; exact row.buckets,
     by rw [keep (a + 48) (by omega)]; exact row.radix⟩
  have entv : EntsAt v left l.es := fun k hk => by
    have hk0 : left + 24 * k < right := by omega
    have hk8 : left + 24 * k + 8 < right := by omega
    have hk16 : left + 24 * k + 16 < right := by omega
    simpa only [EntAt, Val, Sr.lw, keep _ hk0, keep _ hk8, keep _ hk16] using entsL k hk
  have fldv (d j : Nat) (hj : j < l.es.length) : fld d v left j = fld d s left j := by
    unfold fld Sr.lw; rw [keep _ (by omega)]
  have buckets : BatchBuckets v b m right r R := fun k hk => by
    have h := bucket k hk; simp only [List.reverse_reverse, List.append_nil] at h
    obtain ⟨p, q, c⟩ := h
    exact ⟨by simpa only [MachineState.getHalfword, mem] using p,
      by simpa only [MachineState.getHalfword, mem] using q,
      Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [mem]) c⟩
  obtain ⟨t, n, c, scanRun, bill, gt, mt, result⟩ := batch_root_run_safe cr hm hu ba be (by omega)
    la l r L R v pv rowv ((g _ (by decide)).trans base) ((gu _ (by decide)).trans leftBase) rfl
    ((gu _ (by decide)).trans leftHead) (by omega) entv
    (Chain.congr (fun k hk => fldv _ k (vl k hk).1) links)
    (fun k hk => ⟨(vl k hk).1, (vl k hk).2, (fldv _ k (vl k hk).1).trans (upper k hk)⟩) buckets
  refine ⟨t, _, _, (build.trans setup).trans scanRun, by simp only [List.length_reverse]; omega,
    g.trans gt (by decide) (by decide), fun p hp => (mt p).trans ((mem p).trans (mu p hp)),
    eu.trans (payload_of_mem (fun p _ _ => (mt _).trans (mem _))), ?_⟩
  cases h : (pairsP m l r L R).head? with
  | none => simpa [h, BitVec.add_assoc] using result
  | some p => simpa [h, BitVec.add_assoc] using result
theorem packed_root_run_safe (hc : CodeAt image pc batchMatchCode)
    {d : Plan} {start : Nat} {l r : PSt} {L R : List Nat} {tl tr : Tr}
    {m : Nat} {s : MachineState}
    (a : Top.RootInputAt pc d m start l r L R s)
    (hb_vm : d.bucket 1 + 8 * m ≤ VM_LO) (harr_vm : start + 2 * R.length ≤ VM_LO)
    (wl : Wf tl l) (wr : Wf tr r)
    (vl : ∀ j ∈ L, j < l.es.length) (vr : ∀ j ∈ R, j < r.es.length) :
    ∃ t n c, SafeSteps image s n c t ∧ n ≤ c ∧ c ≤ 53 * R.length + 38 * L.length + 5 ∧
      Top.RootExit pc d m l r L R s t := by
  have wfv : ∀ {tr : Tr} {x : PSt} {j : Nat}, Wf tr x → j < x.es.length → InMerkle (x.at' j) := by
    intro tr x j wf hj; cases tr <;> cases x
    · exact wf.2 _ (getD_mem hj)
    · exact wf.elim
    · exact wf.elim
    · exact (wf.1 _ (getD_mem hj)).1
  have st_le : ∀ {s t : MachineState} {n c : Nat}, SafeSteps image s n c t → n ≤ c := by
    intro s t n c run; induction run with
    | refl => exact le_rfl
    | @step _ _ _ i _ _ _ _ _ _ ih =>
      have : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
      omega
  let asS (x : PSt) : PSt := PSt.tip (x.es.mapIdx (record false))
  have sl (x : PSt) : (asS x).es.length = x.es.length := by simp [asS, PSt.es]
  have sv (x : PSt) (j : Nat) : (asS x).at' j = x.at' j := by
    change ((x.es.mapIdx (record false)).getD j default).v = (x.es.getD j default).v
    by_cases hj : j < x.es.length
    · simp [List.getD_eq_getElem?_getD, hj, record]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  obtain ⟨t, n, c, run, price, regs, mem, data, res⟩ :=
    batch_match_run_safe hc a.positive a.bound a.bucketAlign hb_vm a.leftAlign a.rightAlign
      (asS l) (asS r) L R (by rw [sl]; exact a.leftEnd) (by rw [sl]; exact a.rightEnd)
      (by rw [sl]; exact a.small) a.rowEnd a.distinct
      (fun j hj => by rw [sl, sv]; exact ⟨vl _ hj, .inl (wfv wl (vl _ hj))⟩)
      (fun j hj => by rw [sl, sv]; exact ⟨vr _ hj, .inl (wfv wr (vr _ hj))⟩)
      s a.enter start _ a.arrayAlign rfl harr_vm a.separate a.scan a.last a.indices a.row
      a.base a.leftBase a.head a.rightBase a.side
      a.leftData a.rightData
      a.links a.upper a.clear
  rw [sl] at data mem
  have hsp : pairsP m (asS l) (asS r) L R = pairsP m l r L R := Top.stored_pairs m l r false false L R
  rw [hsp] at res
  exact ⟨t, n, c, run, st_le run, price, regs, mem, data, res⟩
theorem batchRun_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : CodeAt guestIm pc batchMatchCode)
    {d : Plan} {m start wl wr pick : Nat} {l r : Tr} {h : HalfP} {s : MachineState}
    (c : Ctx) (plain : Signer.Plain c)
    (hb_vm : d.bucket 1 + 8 * m ≤ VM_LO) (harr_vm : start + 2 * r.cap ≤ VM_LO)
    (wfL : Wf l h.l) (wfR : Wf r h.r)
    (left : MachineState → Top.Child → Prop)
    (keep : MachineState → Top.Child → Top.Child → Prop)
    (done : MachineState → Option (VT × VT) → Prop)
    (leftRun : VmAmt E s (batchP c l 8 0 h.l) wl fun t a _ calls =>
      left t a ∧ calls + tot h.l ≤ l.hardAt)
    (rightRun : ∀ t a, left t a → Wf l a.1 → (∀ j ∈ a.2.2, j < a.1.es.length) →
      a.2.2.length ≤ l.cap →
      VmAmt E t (batchP c r 8 1 h.r) wr fun u b _ calls =>
        keep u a b ∧ Top.RootInputAt pc d m start a.1 b.1 a.2.2 b.2.2 u ∧
        calls + tot h.r ≤ r.hardAt)
    (finish : ∀ u v a b, keep u a b → Wf l a.1 → Wf r b.1 →
      (∀ j ∈ a.2.2, j < a.1.es.length) → (∀ j ∈ b.2.2, j < b.1.es.length) →
      Top.RootInputAt pc d m start a.1 b.1 a.2.2 b.2.2 u →
      Top.RootExit pc d m a.1 b.1 a.2.2 b.2.2 u v →
      VmAmt E v (Pure.pure ((pairsP m a.1 b.1 a.2.2 b.2.2).head?.map fun p => (a.1.pick p.1, b.1.pick p.2))) pick
        fun t z _ calls => calls = 0 ∧ done t z) :
    VmAmt E s (Top.fallback c m l r h) (wl + wr + Top.rootCost l r + pick) fun t z _ calls =>
      done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt + r.hardAt := by
  unfold Top.fallback
  refine VmAmt.bind (VmAmt.inv (VmAmt.inv leftRun (batch_wf c plain l _ _ _ wfL))
    (Sr.Top.batch_len c plain l _ _ _ wfL)) (by omega) ?_
  rintro t ⟨a, na, L⟩ k ca hk ⟨⟨⟨post, cl⟩, wa, _, vl⟩, sl⟩
  have right := rightRun t (a, na, L) post wa vl sl
  refine VmAmt.bind (VmAmt.inv (VmAmt.inv right (batch_wf c plain r _ _ _ wfR))
    (Sr.Top.batch_len c plain r _ _ _ wfR)) (by omega) ?_
  rintro u ⟨b, nb, R⟩ k' cb hk' ⟨⟨⟨saved, args, cr⟩, wb, _, vr⟩, sr⟩
  dsimp only at wa vl sl wb vr sr args
  obtain ⟨v, n, f, run, nf, bound, out⟩ := packed_root_run_safe hc args hb_vm (by omega) wa wb vl vr
  have last := finish u v (a, na, L) (b, nb, R) saved wa wb vl vr args out
  refine (VmAmt.steps (k1 := f) (K := pick) run nf le_rfl
    (last.mono le_rfl fun t z _ _ _ ⟨_, hd⟩ => ⟨hd, by omega⟩)).mono
    (by unfold Sr.Top.rootCost; omega) (fun _ _ _ _ _ h => h)
theorem batch_lookup_run_safe (hc : CodeAt image pc batchLookupCode)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (ha_vm : a + 56 ≤ VM_LO) (be : b + 8 * m ≤ VM_LO)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (l r : PSt) (x : Nat) (L R : List Nat)
    (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x)) :
    let ys := inResidue m r.es R ((l.at' x).toNat % m)
    ∃ t, SafeSteps image s 15 27 t ∧ t.pc = pc + 60 ∧
      (t.getReg .x7).toNat = hd1 ys ∧ Chain 32 t eb ys ∧
      pairsP m l r (x :: L) R = ys.map (fun y => (x, y)) ++ pairsP m l r L R ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x28] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  let z := (l.at' x).toNat % m
  have hz : z < m := Nat.mod_lt _ hm
  have ci : CodeAt image pc indexCode := by
    have h := CodeAt.sub hc 0 14 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have ch : CodeAt image (pc + 56) headCode := CodeAt.sub hc 14 1 (by decide)
  obtain ⟨u, run, pu, addr, _, ru, mu⟩ :=
    index_run_safe ci s hp a m b 0 hm hu (by decide) ha_vm row base side (l.at' x) hv lo hi
  have align : Packed.slot b z 1 % 2 = 0 := by unfold Packed.slot; omega
  have bound : Packed.slot b z 1 + 2 ≤ VM_LO := by unfold Packed.slot; omega
  obtain ⟨t, read, pt, hd, rt, mt⟩ := head_run_safe ch u pu _ addr align bound
  have mem (p : Word) : t.getMem p = s.getMem p := (mt p).trans (mu p)
  have q := buckets z hz
  refine ⟨t, run.trans read, by rw [pt, BitVec.add_assoc]; rfl, ?_, ?_,
    pairsP_cons_mod _ _ _ _ _ _, ru.trans rt (by decide) (by decide), mem⟩
  · rw [hd, MachineState.getHalfword, mu]; exact q.1
  · exact Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [mem]) q.2.2
end TopBlkVm
section SortVm
def sortStub : List (BitVec 32) :=
  [callNativeWord 0x2ed8#64, 0x00008067#32] ++ List.replicate 70 0x00000013#32
theorem sortStub_length : sortStub.length = 72 := by decide
def sortEqCyc (m : Nat) : Nat :=
  (Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 + 90 + 29) / 30 + 1
def vmSortCost (c : Nat) : Nat := SFit.sortCost c / 30 + 14
def vmSortNode (batch : Bool) (c : Nat) : Nat :=
  vmSortCost c + if batch then 2 * vmSortCost (2 * c) else 0
def vmSortTree (batch : Bool) : Tr → Nat
  | .tip r => vmSortNode batch r
  | .join _ n l r => vmSortNode batch n + vmSortTree batch l + vmSortTree batch r
def vmSortBelow (batch : Bool) : Tr → Nat
  | .tip _ => 0
  | .join _ _ l r => vmSortTree batch l + vmSortTree batch r
theorem sortEqCyc_le_vmSortCost {m c : Nat}
    (h : Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 + 8 ≤ SFit.sortCost c) :
    sortEqCyc m + 8 ≤ vmSortCost c := by
  unfold sortEqCyc vmSortCost; omega
open Classical in
theorem sort_spec_vm {hostIm guestIm : Image} {retPC enterPC b : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hsort : CodeAt hostIm 0x2ed8#64 CODE_sort)
    (hretEven : retPC.toNat % 2 = 0)
    (hstub : CodeAt guestIm b sortStub)
    {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m)
    (ha_vm : a + 8 * m ≤ VM_LO) (hc_vm : c + 8 * m ≤ VM_LO) (heb_vm : eb + 24 * m ≤ VM_LO)
    (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    VmAmt E s (Pure.pure ()) (sortEqCyc m) fun t _ _ calls =>
      calls = 0 ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  let maxCyc := Nat.clog 2 m * (16 * m + 21) + 36 * m + 3
  have hcall : CallNativeAt guestIm s.pc 0x2ed8#64 := by
    rw [hpc]
    refine ⟨?_, by decide, by decide, by decide⟩
    have h0 := CodeAt.sub hstub 0 1 (by decide)
    rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h0
  have hretCode : CodeAt guestIm (b + 4) [0x00008067#32] := CodeAt.sub hstub 1 1 (by decide)
  have hsafe_eb : ∀ j < m, SafeWord (BitVec.ofNat 64 (eb + 24 * j)) ∧
      SafeWord (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧ SafeWord (BitVec.ofNat 64 (eb + 24 * j + 16)) := by
    intro j hj
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hnat : VmAmt E s (Pure.pure ()) ((maxCyc + 90 + 29) / 30) fun u _ _ calls =>
      calls = 0 ∧ u.pc = b + 4 ∧ u.getReg .x1 = s.getReg .x1 ∧
      u.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, u.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        u.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        u.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      RegsPreserved leafClob s u ∧
      MemEqOutside [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] s u := by
    refine VmAmt.of_native_steps_le (E := E) (maxCyc := maxCyc) hcall le_rfl ?_
    intro h hpc_h hra_h hregs_h hmem_h
    obtain ⟨h', k, hk, hst, hx17, hch, hret_h, hpres_h, hmem_out⟩ := sort_spec hsort g hpc_h
      ((hregs_h .x25 (by decide) (by decide)).trans r25)
      ((hregs_h .x10 (by decide) (by decide)).trans r10)
      ((hregs_h .x11 (by decide) (by decide)).trans r11)
      ((hregs_h .x13 (by decide) (by decide)).trans r13)
      ((hregs_h .x17 (by decide) (by decide)).trans r17)
    have hpvm : PreservesVM h h' := by
      intro p hp1 hp2
      apply hmem_out
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega
    have hkey : ∀ j < m, keyAt h eb j = keyAt s eb j := by
      intro j hj
      unfold keyAt
      rw [hmem_h _ (hsafe_eb j hj).1, hmem_h _ (hsafe_eb j hj).2.1]
    have hdup : ∀ j < m, Dup (keyAt h eb) m j ↔ Dup (keyAt s eb) m j := by
      intro j hj
      constructor <;> rintro ⟨i, hi, hne, heq⟩ <;> refine ⟨i, hi, hne, ?_⟩
      · rwa [← hkey i hi, ← hkey j hj]
      · rwa [hkey i hi, hkey j hj]
    have hex : (∃ j < m, Dup (keyAt h eb) m j) ↔ (∃ j < m, Dup (keyAt s eb) m j) :=
      ⟨fun ⟨j, hj, hd⟩ => ⟨j, hj, (hdup j hj).mp hd⟩, fun ⟨j, hj, hd⟩ => ⟨j, hj, (hdup j hj).mpr hd⟩⟩
    refine ⟨h', k, k, le_rfl, hk, hst,
      hret_h.trans (by rw [hra_h]; exact bv_and_not_one_of_even hretEven), hpvm,
      rfl, by rw [mkGuestState_pc, hpc]; rfl, mkGuestState_getReg_x1 s h', ?_, ?_,
      mkGuestState_regsPreserved hregs_h hpres_h, mkGuestState_memEqOutside hmem_h hmem_out⟩
    · rw [mkGuestState_getReg_ne s h' (by decide) (by decide), hx17]
      by_cases hexS : ∃ j < m, Dup (keyAt s eb) m j
      · rw [if_pos (hex.mpr hexS), if_pos hexS]
      · rw [if_neg (mt hex.mp hexS), if_neg hexS]
    · intro j hj
      obtain ⟨c0, c8, c16⟩ := hch j hj
      have hsj := hsafe_eb j hj
      refine ⟨(mkGuestState_getMem_safe s h' hsj.1).trans (c0.trans (hmem_h _ hsj.1)),
        (mkGuestState_getMem_safe s h' hsj.2.1).trans (c8.trans (hmem_h _ hsj.2.1)), ?_⟩
      rw [mkGuestState_getMem_safe s h' hsj.2.2, c16, hmem_h _ hsj.2.2]
      by_cases hd : Dup (keyAt s eb) m j
      · rw [if_pos ((hdup j hj).mpr hd), if_pos hd]
      · rw [if_neg (mt (hdup j hj).mp hd), if_neg hd]
  rw [← bind_pure (Pure.pure ())]
  refine VmAmt.bind hnat (by unfold sortEqCyc maxCyc; omega) ?_
  rintro u _ cu calls hcu ⟨rfl, pu, u1, ux17, uch, uregs, umem⟩
  have hf : fetch guestIm u = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at hretCode 0 0x00008067#32 rfl u (by simpa using pu)).trans rfl
  have hstep : ordinaryStep u (.base (.JALR .x0 .x1 0)) =
      some (u.setPC (u.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have hret_sf : SafeSteps guestIm u 1 1 (u.setPC (u.getReg .x1 &&& ~~~1#64)) :=
    SafeSteps.step hf hstep (by simp [SafeInstr, memAccess]) (SafeSteps.refl _)
  refine (VmAmt.steps (k1 := 1) (K := 0) hret_sf le_rfl le_rfl (VmAmt.pure ?_)).mono
    (by unfold sortEqCyc; omega) (fun _ _ _ _ _ h => h)
  exact ⟨rfl, ux17, uch, by change u.getReg .x1 &&& ~~~1#64 = _; rw [u1], uregs, umem⟩
open Classical ShrincsGolfCandidate.S2795.Machine.Specs in
theorem batch_sort_run_vm {hostIm guestIm : Image} {retPC enterPC pc : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hsort : CodeAt hostIm 0x2ed8#64 CODE_sort) (hretEven : retPC.toNat % 2 = 0)
    (hstub : CodeAt guestIm pc sortStub)
    {s : MachineState} {a c eb : Nat} {es : List PEnt} (g : Geo a c eb es.length)
    (ha_vm : a + 8 * es.length ≤ VM_LO) (hc_vm : c + 8 * es.length ≤ VM_LO)
    (heb_vm : eb + 24 * es.length ≤ VM_LO)
    (hp : s.pc = pc)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (slab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0)
    (ents : EntsAt s eb es) (marks : ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0) :
    VmAmt E s (Pure.pure ()) (sortEqCyc es.length) fun t _ _ calls =>
      calls = 0 ∧
      t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) ∧
      EntsAt t eb es ∧ (∀ j < es.length, fld 48 t eb j = 0 ↔ ¬ Twin es j) ∧
      Ret s t leafClob [(a, a + 8 * es.length), (c, c + 8 * es.length), (eb, eb + 24 * es.length)] := by
  have bdup : ∀ {j}, j < es.length → (Dup (keyAt s eb) es.length j ↔ Twin es j) := fun {j} hj => by
    have hlt_v : ∀ i < es.length, (es.getD i default).v.toNat < 2 ^ 128 := fun i hi => by
      obtain ⟨⟨_, _, top⟩, _, _, _⟩ := ents i hi
      have hv : (es.getD i default).v.toNat < 2 ^ 129 := BitVec.isLt _
      have htop : (es.getD i default).v.toNat / 2 ^ 128 % 2 = 0 := by
        unfold nodeHiBit at top
        simpa [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow] using top
      omega
    have hk : ∀ i < es.length, keyAt s eb i = (es.getD i default).v.toNat % 2 ^ 64 * 2 ^ 64 + (es.getD i default).v.toNat / 2 ^ 64 := fun i hi => by
      obtain ⟨⟨lo, hiw, _⟩, _, _, _⟩ := ents i hi
      have hlt := hlt_v i hi
      unfold keyAt; rw [lo, hiw]
      have hlo : (nodeLo0 (es.getD i default).v).toNat = (es.getD i default).v.toNat % 2 ^ 64 := by
        unfold nodeLo0; rw [BitVec.extractLsb'_toNat]; simp
      have hhi : (nodeLo1 (es.getD i default).v).toNat = (es.getD i default).v.toNat / 2 ^ 64 := by
        unfold nodeLo1; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlo, hhi]
    have hiff : Dup (keyAt s eb) es.length j ↔ ∃ i < es.length, i ≠ j ∧ (es.getD i default).v = (es.getD j default).v := by
      constructor
      · rintro ⟨i, hi, hne, hkeq⟩
        rw [hk i hi, hk j hj] at hkeq
        have h1 := hlt_v i hi; have h2 := hlt_v j hj
        exact ⟨i, hi, hne, BitVec.eq_of_toNat_eq (by omega)⟩
      · rintro ⟨i, hi, hne, hveq⟩
        exact ⟨i, hi, hne, by rw [hk i hi, hk j hj, hveq]⟩
    rw [hiff]; unfold Twin
    have hmem : ∀ i (hi : i < es.length), es[i] = es.getD i default := fun i hi => by
      simp [List.getD_eq_getElem?_getD, hi]
    constructor
    · rintro ⟨i, hi, hne, hveq⟩
      have hle : 2 ≤ (es.map PEnt.v).count (es.getD j default).v := by
        have h1 : (es.map PEnt.v)[i]'(by simp [hi]) = (es.getD j default).v := by
          simp only [List.getElem_map]; rw [hmem i hi, hveq]
        have h2 : (es.map PEnt.v)[j]'(by simp [hj]) = (es.getD j default).v := by
          simp only [List.getElem_map]; rw [hmem j hj]
        have hcnt : ∀ (l : List Node) (x : Node) (a b : Nat) (ha : a < l.length) (hb : b < l.length),
            a ≠ b → l[a] = x → l[b] = x → 2 ≤ l.count x := by
          intro l x; induction l with
          | nil => intro a _ ha; exact absurd ha (Nat.not_lt_zero _)
          | cons hd tl ih =>
            intro a b ha hb hab hxa hxb
            cases a with
            | zero =>
              cases b with
              | zero => exact absurd rfl hab
              | succ b' =>
                simp only [List.getElem_cons_zero] at hxa
                simp only [List.getElem_cons_succ] at hxb
                simp only [List.count_cons, beq_iff_eq, hxa, ite_true]
                have hpos : 0 < tl.count x := List.count_pos_iff.mpr (hxb ▸ List.getElem_mem (by simp at hb; omega))
                omega
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_succ] at hxa
                simp only [List.getElem_cons_zero] at hxb
                simp only [List.count_cons, beq_iff_eq, hxb, ite_true]
                have hpos : 0 < tl.count x := List.count_pos_iff.mpr (hxa ▸ List.getElem_mem (by simp at ha; omega))
                omega
              | succ b' =>
                simp only [List.getElem_cons_succ] at hxa hxb
                have := ih a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega) hxa hxb
                rw [List.count_cons]; omega
        exact hcnt (es.map PEnt.v) (es.getD j default).v i j (by simp [hi]) (by simp [hj]) hne h1 h2
      omega
    · intro hgt
      by_contra hno
      have hno' : ∀ i < es.length, i ≠ j → (es.getD i default).v ≠ (es.getD j default).v := by
        intro i hi hne heq; exact hno ⟨i, hi, hne, heq⟩
      have hle : (es.map PEnt.v).count (es.getD j default).v ≤ 1 := by
        have hcnt1 : ∀ (l : List Node) (x : Node) (j : Nat) (hj : j < l.length),
            (∀ i (hi : i < l.length), i ≠ j → l[i] ≠ x) → l.count x ≤ 1 := by
          intro l x; induction l with
          | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
          | cons hd tl ih =>
            intro j hj hall
            cases j with
            | zero =>
              rw [List.count_cons]
              have h0 : tl.count x = 0 := List.count_eq_zero.mpr fun hmem' => by
                obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hmem'
                exact hall (i + 1) (by simp; omega) (by omega) (by simpa using hieq)
              have hle1 : (if (hd == x) = true then 1 else 0) ≤ 1 := by split <;> omega
              omega
            | succ j' =>
              have hne0 : hd ≠ x := hall 0 (by simp) (by omega)
              simp only [List.count_cons, beq_iff_eq, hne0, ite_false, Nat.add_zero]
              exact ih j' (by simp at hj; omega) (fun i hi hne => hall (i + 1) (by simp; omega) (by omega))
        exact hcnt1 (es.map PEnt.v) (es.getD j default).v j (by simp [hj]) (fun i hi hne => by
          simp only [List.getElem_map]
          rw [hmem i (by simp at hi; omega)]
          exact hno' i (by simp at hi; omega) hne)
      omega
  refine (sort_spec_vm E hsort hretEven hstub g ha_vm hc_vm heb_vm hp n tmpA tmpC slab flag).mono le_rfl ?_
  rintro t _ _ calls _ ⟨rfl, tw, changed, ret⟩
  have et : (∃ j < es.length, Dup (keyAt s eb) es.length j) ↔ ∃ j < es.length, Twin es j :=
    ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (bdup hj).mp h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, (bdup hj).mpr h⟩⟩
  have flag' : t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) := by
    by_cases h : ∃ j < es.length, Twin es j
    · simpa only [if_pos h, if_pos (et.mpr h)] using tw
    · simpa only [if_neg h, if_neg (et.not.mpr h)] using tw
  have fields (j : Nat) (hj : j < es.length) :
      Sr.lw t eb j % 2 ^ 32 = Sr.lw s eb j % 2 ^ 32 ∧ (fld 48 t eb j = 0 ↔ ¬ Twin es j) := by
    have h := (changed j hj).2.2
    by_cases twin : Twin es j
    · have h' : Sr.lw t eb j = (Sr.lw s eb j ||| 2 ^ 48) := by
        unfold Sr.lw; rw [h, if_pos ((bdup hj).mpr twin), BitVec.toNat_or]; rfl
      refine ⟨by rw [h', Nat.or_mod_two_pow]; simp, ⟨?_, fun no => absurd twin no⟩⟩
      intro mark; unfold fld at mark
      have lo : 2 ^ 48 ≤ Sr.lw t eb j := by rw [h']; exact Nat.right_le_or
      have hi : Sr.lw t eb j < 2 ^ 64 := (t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).isLt
      omega
    · have h' : Sr.lw t eb j = Sr.lw s eb j := by
        unfold Sr.lw; rw [h, if_neg (mt (bdup hj).mp twin), BitVec.or_zero]
      exact ⟨by rw [h'], ⟨fun _ => twin, fun _ => by unfold fld; rw [h']; exact marks j hj twin⟩⟩
  refine ⟨rfl, flag', fun j hj => ?_, fun j hj => (fields j hj).2, ret⟩
  obtain ⟨lo, hi, _⟩ := changed j hj
  simpa only [EntAt, Val, lo, hi, (fields j hj).1] using ents j hj
open Classical ShrincsGolfCandidate.S2795.Machine.Specs in
theorem batch_sort_usable_vm {hostIm guestIm : Image} {retPC enterPC pc scan : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hsort : CodeAt hostIm 0x2ed8#64 CODE_sort) (hretEven : retPC.toNat % 2 = 0)
    (sortStubCode : CodeAt guestIm pc sortStub)
    (scanCode : CodeAt guestIm scan batchUsableCode) {s : MachineState}
    {a c src out eb : Nat} {es : List PEnt} (L : List Nat)
    (sortLayout : Geo a c eb es.length) (scanLayout : UsableLayout src out eb L.length es.length)
    (ha_vm : a + 8 * es.length ≤ VM_LO) (hc_vm : c + 8 * es.length ≤ VM_LO)
    (hsrc_vm : src + 8 * L.length ≤ VM_LO) (hout_vm : out + 2 * L.length + 8 ≤ VM_LO)
    (heb_vm : eb + 24 * es.length ≤ VM_LO)
    (srcA : src + 8 * L.length ≤ a ∨ a + 8 * es.length ≤ src)
    (srcC : src + 8 * L.length ≤ c ∨ c + 8 * es.length ≤ src)
    (small : es.length < 65536) (distinct : L.Nodup) (valid : ∀ j ∈ L, j < es.length)
    (hp : s.pc = pc) (returnPC : s.getReg .x1 &&& ~~~1#64 = scan)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (sortSlab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0)
    (ents : EntsAt s eb es) (marks : ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0)
    (last : s.getReg .x22 = BitVec.ofNat 64 (src + 8 * L.length))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src + 8 * k)) = BitVec.ofNat 64 L[k]) :
    let U := loneP es L
    VmAmt E s (Pure.pure ()) (sortEqCyc es.length + 1 + 10 * L.length + 5 * U.length)
      fun t _ _ calls =>
        calls = 0 ∧ t.pc = scan + 60 ∧
        t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
        t.getReg .x20 = BitVec.ofNat 64 (out + 2 * U.length) ∧
        EntsAt t eb es ∧ (∀ j ∈ U, fld 48 t eb j = 0) ∧ Chain 32 t eb U ∧
        RegsPreserved (leafClob ++ [.x20, .x22, .x24]) s t ∧
        MemEqOutside [(a, a + 8 * es.length), (c, c + 8 * es.length),
          (out, out + 2 * L.length + 8), (eb, eb + 24 * es.length)] s t ∧
        ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out + 2 * i))).toNat = U.reverse.getD i 0 + 1 := by
  dsimp only
  rw [← bind_pure (Pure.pure ())]
  have h1 := batch_sort_run_vm E hsort hretEven sortStubCode sortLayout ha_vm hc_vm heb_vm hp
    n tmpA tmpC sortSlab flag ents marks
  refine VmAmt.bind h1 (by omega) ?_
  rintro u _ cu calls hcu ⟨rfl, tw, ent, mark, pu, gu, mu⟩
  have source (i : Nat) (hi : i < L.length) :
      u.getMem (BitVec.ofNat 64 (src + 8 * i)) = BitVec.ofNat 64 L[i] := by
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have bound := scanLayout.srcBound
    rw [mu, indices i hi]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨by rcases srcA with h | h <;> omega, by rcases srcC with h | h <;> omega,
      by rcases scanLayout.srcEntry with h | h <;> omega, fun _ => trivial⟩
  obtain ⟨t, run', pt, _, th, te, gt, mt, pay, upper, chain, array⟩ :=
    batch_usable_run_safe scanCode L scanLayout hsrc_vm hout_vm heb_vm small distinct valid u
      (pu.trans returnPC) ((gu _ (by decide)).trans last) ((gu _ (by decide)).trans base)
      ((gu _ (by decide)).trans slab) ((gu _ (by decide)).trans dst)
      ((gu _ (by decide)).trans empty) source mark
  have ent' : EntsAt t eb es := fun j hj => by
    obtain ⟨lo, hi, refs, _⟩ := pay j hj
    simpa only [EntAt, Val, lo, hi, refs] using ent j hj
  refine (VmAmt.steps (k1 := 1 + 10 * L.length + 5 * (loneP es L).length) (K := 0) run' (by omega) (by omega)
    (VmAmt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨rfl, pt, (gt _ (by decide)).trans tw, th, te, ent', upper, chain,
    gu.trans gt (by decide) (by decide), ?_, array⟩
  apply MemEqOutside.trans (t := u)
  · apply mu.mono; intro p hp r hr; apply hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
  · apply mt.mono; intro p hp r hr; apply hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
end SortVm
section BatchLoopVm
variable {hostIm guestIm : Image} {retPC enterPC pc : Word}
theorem fresh_run_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : FreshBlocks guestIm pc) (s : MachineState) (hp : s.pc = pc + 220)
    {node k i x y L R P j : Nat} {l r : PSt} {ends : List (List Node)}
    (hn : node < 412) (ne : node ≠ 1) (here : Here s node) (tree : s.getMem 0x1008 = 0)
    (ht : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2 * i))
    (hdr : s.getMem (BitVec.ofNat 64 (stateAddr node + 16)) = packHdr0 0 KIND_H_HT 3 i (k - 1) 0 0)
    (base : s.getReg .x4 = BitVec.ofNat 64 L) (eb : s.getReg .x19 = BitVec.ofNat 64 R)
    (lx : s.getReg .x12 = BitVec.ofNat 64 (x + 1)) (ry : s.getReg .x7 = BitVec.ofNat 64 (y + 1))
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (P + 24 * j)) (mod : s.getReg .x23 = 135)
    (la : L % 8 = 0) (ll : 0x700000 ≤ L) (le : L + 16 ≤ VM_LO)
    (ra : R % 8 = 0) (rl : 0x700000 ≤ R) (re : R + 24 * y + 16 ≤ VM_LO)
    (pa : P % 8 = 0) (pe : P + 24 * (j + 1) ≤ VM_LO)
    (vl : Val s L (l.at' x)) (vr : Val s (R + 24 * y) (r.at' y))
    (hx : x < 65535) (hy : y < 65535) :
    VmAmt E s (askP (htCtx 3 0 ends) k i l r (x, y)) 54 fun t e _ calls =>
      calls = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved freshClob s t ∧
      MemEqOutside (freshRange P j) s t ∧ EntAt t P j (record false j e) ∧ fld 48 t P j = 0 ∧
      t.getReg .x6 = s.getReg .x20 ∧ t.getReg .x20 = s.getReg .x20 + 1 ∧
      t.getReg .x21 = s.getReg .x21 + 24 := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have a_sf := symRun_safe_reloc setupFresh rfl hc.setup s hp trivial
  obtain ⟨u, a_st, pu, gu, mu, u13, u14, u22, u24, u25, u16, u27⟩ := fresh_start hc s hp eb ry
  have a : SafeSteps guestIm s 11 11 u := Steps.det a_sf.toSteps a_st ▸ a_sf
  have hu : Here u node := ⟨(gu _ (by decide)).trans here.id, (gu _ (by decide)).trans here.row,
    (gu _ (by decide)).trans here.base⟩
  obtain ⟨v, b, pv, gv, mv, pkt⟩ := packet_core_safe hc.toJoinBlocks u pu hn hu u22 (u13.trans base)
    u14 la ll le (by omega) (by omega) re ((mu _).trans tree)
    (v := l.at' x) (w := r.at' y)
    ⟨(mu _).trans vl.1, (mu _).trans vl.2.1, vl.2.2⟩
    ⟨(mu _).trans vr.1, (mu _).trans vr.2.1, vr.2.2⟩ (k := k) (j := i) (fun _ => (mu _).trans hdr)
  rw [if_neg ne] at pv
  have z := hash_core_vm E hc.toJoinBlocks v pv ((gv _ (by decide)).trans u22)
    (by rw [gv _ (by decide), gu _ (by decide), mod]) (pkt ne)
  simp only [askP, htCtx, if_neg ht, pure_bind]
  refine VmAmt.steps (k1 := 25) (K := 29) (a.trans b) le_rfl le_rfl (VmAmt.bind z (by decide) ?_)
  rintro w ans cost calls hcost ⟨rfl, pw, lo, hi, gw, mw⟩
  have right (r : Reg) (hr : r ∉ [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29]) :
      w.getReg r = u.getReg r := (gv.trans gw (by decide) (by decide) r hr)
  let e : PEnt := ⟨merkleNodeOf ans, x, y, 0⟩
  have c_addr := symRun_safe_reloc addrFresh rfl hc.addr w pw trivial
  let f0 := addrFresh.res.st.toState w (addrFresh.res.pc.eval w + (pc + 372 - 4096#64))
  have gf0 : RegsPreserved [.x6] w f0 := SymState.regsPreserved rfl w _
  obtain ⟨f, c_save, pf, gf1, mf, ent, _, zero⟩ := save_run_safe hc.save f0
    (bv_reloc_off pc 372 4100 376 rfl) P j pa pe (record false j e)
    (by change w.getReg .x21 = _; rw [right _ (by decide), gu _ (by decide), ptr]) lo hi (merkle_hiBit_zero (inMerkle_merkleNodeOf ans))
    ((right _ (by decide)).trans (u24.trans lx)) ((right _ (by decide)).trans (u25.trans ry))
    (by simp [e, record]; omega) (by simp [e, record]; omega)
  have c : SafeSteps guestIm w 6 6 f := c_addr.trans c_save
  have gf : RegsPreserved [.x6, .x7] w f := gf0.trans gf1 (by decide) (by decide)
  have pf' : f.pc = pc + 396 := by rw [pf, BitVec.add_assoc]; rfl
  have d_exit := symRun_safe_reloc exitFresh rfl hc.finish f pf' trivial
  let f1 := exitFresh.res.st.toState f (exitFresh.res.pc.eval f + (pc + 396 - 4096#64))
  have pf1 : f1.pc = pc + 424 := bv_reloc_off pc 396 4124 424 rfl
  have hf_ret : fetch guestIm f1 = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at hc.ret 0 0x00008067#32 rfl f1 (by simpa using pf1)).trans rfl
  have hs_ret : ordinaryStep f1 (.base (.JALR .x0 .x1 0)) =
      some (f1.setPC (f1.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have d_sf : SafeSteps guestIm f 8 8 (f1.setPC (f1.getReg .x1 &&& ~~~1#64)) :=
    d_exit.trans (SafeSteps.step hf_ret hs_ret (by simp [SafeInstr, memAccess]) (SafeSteps.refl _))
  obtain ⟨t, d_st, pt, gt, mt, t6, t7, t12, t20, t21, t22, t25⟩ := fresh_return hc f pf'
  have d : SafeSteps guestIm f 8 8 t := Steps.det d_sf.toSteps d_st ▸ d_sf
  have g : RegsPreserved workClob s f :=
    (gu.trans (show RegsPreserved [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29] u w from right)
      (by decide) (by decide) : RegsPreserved workClob s w).trans gf (by decide) (by decide)
  refine (VmAmt.steps (k1 := 14) (K := 0) (c.trans d) le_rfl le_rfl (VmAmt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨rfl, by rw [pt, g _ (by decide)], ?_, ?_, ?_, ?_, t6.trans (g _ (by decide)),
    by rw [t20, g _ (by decide)], by rw [t21, g _ (by decide)]⟩
  · intro r hr
    by_cases hr7 : r = .x7
    · subst r; rw [t7, gf _ (by decide), right _ (by decide), u25]
    by_cases hr12 : r = .x12
    · subst r; rw [t12, gf _ (by decide), right _ (by decide), u24]
    by_cases hr22 : r = .x22
    · subst r; rw [t22, gf _ (by decide), right _ (by decide), u27]
    by_cases hr25 : r = .x25
    · subst r; rw [t25, gf _ (by decide), right _ (by decide), u16]
    rw [gt, g] <;> simp_all only [freshClob, workClob, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_self]
  · intro q hq
    have hf_m : f.getMem q = w.getMem q := mf q (by
      intro rng hrng; apply hq; simp only [freshRange, List.mem_cons, List.not_mem_nil, or_false] at hrng ⊢; right; right; exact hrng)
    have hw_m : w.getMem q = v.getMem q := mw q (by
      intro rng hrng; rw [List.mem_singleton.mp hrng]
      have := hq (0x1010, 0x1060) (by simp [freshRange]); omega)
    have hv_m : v.getMem q = u.getMem q := mv q (by
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl
      · exact hq (0x1000, 0x1008) (by simp [freshRange])
      · have := hq (0x1010, 0x1060) (by simp [freshRange]); omega)
    rw [mt, hf_m, hw_m, hv_m, mu]
  · have hmt : Sr.lw t P j = Sr.lw f P j := by unfold Sr.lw; rw [mt]
    simpa only [EntAt, Val, hmt, mt] using ent
  · unfold fld Sr.lw; rw [mt]; exact zero
private theorem mark_jump_safe {image : Image} {p : Word} {w : BitVec 32} {r : Reg}
    (hc : CodeAt image p [w]) (decode : decodeInstruction w = some (.base (.JALR .x0 r 0)))
    (s : MachineState) (hp : s.pc = p) :
    SafeSteps image s 1 1 (s.setPC (s.getReg r &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 r 0)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans decode
  have hs : ordinaryStep s (.base (.JALR .x0 r 0)) =
      some (s.setPC (s.getReg r &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs (by simp [SafeInstr, memAccess]) (SafeSteps.refl _)
theorem batch_use_mark_run_safe {image : Image} {entry : Word}
    (hc : CodeAt image entry batchUseMarkCode)
    (s : MachineState) (hp : s.pc = entry) {a y j : Nat} (ha : a % 8 = 0)
    (hb : a + 8 * (y + 1) ≤ VM_LO) (hj : j < 2 ^ 64)
    (base : s.getReg .x25 = BitVec.ofNat 64 a) (idx : s.getReg .x7 = BitVec.ofNat 64 (y + 1))
    (markWord : s.getMem (BitVec.ofNat 64 (a + 8 * y)) = BitVec.ofNat 64 j) :
    ∃ t n, SafeSteps image s n n t ∧ RegsPreserved [.x6, .x15] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      if j = 0 then n = 6 ∧ t.pc = s.getReg .x30 &&& ~~~1#64
      else n = 7 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (j - 1) := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have addr' : s.getReg .x25 + ((s.getReg .x7 + 18446744073709551615#64) <<<
      ((3#64).toNat % 64)) = BitVec.ofNat 64 (a + 8 * y) := by
    rw [base, idx, ← bv_ofNat_add y 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq _ 3 (by omega) (by omega), bv_ofNat_add]; congr 1; omega
  have cLoad : CodeAt image entry (batchUseMarkCode.take 4) := by
    have h := CodeAt.sub hc 0 4 (by decide)
    rwa [show entry + BitVec.ofNat 64 (4 * 0) = entry from BitVec.add_zero entry] at h
  have h1 := symRun_safe_reloc markLoadBlock rfl cLoad s hp (by
    simp only [obligsSafe, markLoadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rw [addr']
    simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega)
  let u := markLoadBlock.res.st.toState s (markLoadBlock.res.pc.eval s + (entry - 4096#64))
  have pu : u.pc = entry + 16 := bv_reloc_pc0 entry 16
  have mark : u.getReg .x6 = BitVec.ofNat 64 j := by
    change s.getMem (s.getReg .x25 + ((s.getReg .x7 + 18446744073709551615#64) <<< ((3#64).toNat % 64))) = _
    rw [addr', markWord]
  have h2 := symRun_safe_reloc markGateBlock rfl (CodeAt.sub hc 4 1 (by decide)) u pu trivial
  let v := markGateBlock.res.st.toState u (markGateBlock.res.pc.eval u + ((entry + 16) - 4096#64))
  obtain ⟨t, n, hst, hpost⟩ := batch_use_mark_run hc s hp ha (by omega) hj base idx markWord
  by_cases zero : j = 0
  · have pv : v.pc = entry + 28 := by
      rw [SymState.toState_pc]
      change (if u.getReg .x6 == 0#64 then 4108#64 else 4100#64) + ((entry + 16) - 4096#64) = _
      rw [mark, zero, show (BitVec.ofNat 64 0 == 0#64) = true from rfl]; simp only [↓reduceIte]
      exact (bv_reloc_pc0 (entry + 16) 12).trans (BitVec.add_assoc ..)
    have hsf := (h1.trans h2).trans (mark_jump_safe (CodeAt.sub hc 7 1 (by decide)) (r := .x30) rfl v pv)
    have hn : n = 6 := by rw [if_pos zero] at hpost; exact hpost.2.2.1
    subst hn
    exact ⟨t, 6, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
  · have nz : BitVec.ofNat 64 j ≠ 0#64 := fun eq => by
      have e := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt hj] at e; exact zero e
    have pv : v.pc = entry + 20 := by
      rw [SymState.toState_pc]
      change (if u.getReg .x6 == 0#64 then 4108#64 else 4100#64) + ((entry + 16) - 4096#64) = _
      rw [mark, show (BitVec.ofNat 64 j == 0#64) = false from beq_false_of_ne nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (bv_reloc_pc0 (entry + 16) 4).trans (BitVec.add_assoc ..)
    have h3 := symRun_safe_reloc markKnownBlock rfl (CodeAt.sub hc 5 1 (by decide)) v pv trivial
    let w := markKnownBlock.res.st.toState v (markKnownBlock.res.pc.eval v + ((entry + 20) - 4096#64))
    have pw : w.pc = entry + 24 := (bv_reloc_pc0 (entry + 20) 4).trans (BitVec.add_assoc ..)
    have hsf := ((h1.trans h2).trans h3).trans (mark_jump_safe (CodeAt.sub hc 6 1 (by decide)) (r := .x1) rfl w pw)
    have hn : n = 7 := by rw [if_neg zero] at hpost; exact hpost.2.2.1
    subst hn
    exact ⟨t, 7, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem batchUseMarkWith_vm (E : VmEngine hostIm guestIm retPC enterPC)
    {entry fresh ret : Word} (track : Bool) (hc : CodeAt guestIm entry batchUseMarkCode)
    {dst eb x K a : Nat}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (frame : ∀ (s t : MachineState) (es : List PEnt), RegsPreserved [.x6, .x15] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (marks : ∀ (s : MachineState) (es : List PEnt), Parent s es →
      s.getReg .x25 = BitVec.ofNat 64 a ∧ s.getReg .x30 &&& ~~~1#64 = fresh ∧
        Wds s a r.es.length (mark F x))
    (ha : a % 8 = 0) (hb : a + 8 * r.es.length ≤ VM_LO) (hf : F.length < 2 ^ 64)
    (evenRet : ret &&& ~~~1#64 = ret)
    (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt)
    (hy : y < r.es.length) (hp : s.pc = entry) (retAddr : s.getReg .x1 = ret)
    (cur : BatchUseAt entry dst eb x q out (y :: Y) s) (parent : Parent s es)
    (freshRun : ∀ t, mark F x y = 0 → t.pc = fresh → t.getReg .x1 = ret →
      BatchUseAt entry dst eb x q out (y :: Y) t → Parent t es →
      VmAmt E t (useP c k i l r F [(x, y)] es out) K fun u z _ calls =>
        Meter track calls 1 <| u.pc = ret ∧ Parent u z.1 ∧ BatchUseAt entry dst eb x q out (y :: Y) u ∧
          ∃ j, z.2 = out ++ [j] ∧ u.getReg .x6 = BitVec.ofNat 64 j) :
    VmAmt E s (useP c k i l r F [(x, y)] es out) (7 + K) fun t z _ calls =>
      Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y :: Y) t ∧
        ∃ j, z.2 = out ++ [j] ∧ t.getReg .x6 = BitVec.ofNat 64 j := by
  obtain ⟨base, freshAddr, words⟩ := marks s es parent
  have bound : mark F x y < 2 ^ 64 := by
    unfold mark; split
    · rename_i j h; have := (List.findIdx?_eq_some_iff_getElem.1 h).1; omega
    · omega
  obtain ⟨t, n, run, g, mem, result⟩ := batch_use_mark_run_safe hc s hp ha (by omega) bound base cur.right (words y hy)
  have inv : BatchUseAt entry dst eb x q out (y :: Y) t := by
    refine ⟨?_, (g _ (by decide)).trans cur.left, (g _ (by decide)).trans cur.right,
      (g _ (by decide)).trans cur.slab, (g _ (by decide)).trans cur.count,
      (g _ (by decide)).trans cur.cursor, ?_, fun i hi => (mem _).trans (cur.array i hi)⟩
    · rw [g _ (by decide), cur.target]
    · exact Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [mem]) cur.chain
  have post := frame s t es g mem parent
  by_cases zero : mark F x y = 0
  · rw [if_pos zero, freshAddr] at result
    obtain ⟨rfl, pt⟩ := result
    exact (VmAmt.steps (k1 := 6) run le_rfl le_rfl
      (freshRun t zero pt ((g _ (by decide)).trans retAddr) inv post)).mono (by omega) (fun _ _ _ _ _ r => r)
  · rw [if_neg zero, retAddr, evenRet] at result
    obtain ⟨rfl, pt, idx⟩ := result
    rw [useP_cons, if_neg zero]; simp only [useP]
    exact (VmAmt.steps (k1 := 7) (K := 0) run le_rfl le_rfl
      (VmAmt.pure (a := (es, out ++ [mark F x y - 1]))
        (Meter.pack (by simp) ⟨pt, post, inv, _, rfl, idx⟩))).mono (by omega) (fun _ _ _ _ _ r => r)
theorem batch_use_dispatch_safe {image : Image} (hc : CodeAt image pc batchUseCode)
    (s : MachineState) (hp : s.pc = pc) :
    ∃ t n, SafeSteps image s n n t ∧ RegsPreserved [.x1] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      if s.getReg .x26 = 0 then n = 1 ∧ t.pc = pc + 52
      else if s.getReg .x7 = 0 then n = 2 ∧ t.pc = pc + 52
      else n = 3 ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧ t.getReg .x1 = pc + 12 := by
  have c0 : CodeAt image pc (batchUseCode.take 1) := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have h1 := symRun_safe_reloc useCapBlock rfl c0 s hp trivial
  let u := useCapBlock.res.st.toState s (useCapBlock.res.pc.eval s + (pc - 4096#64))
  obtain ⟨t, n, hst, hpost⟩ := batch_use_dispatch hc s hp
  by_cases zero : s.getReg .x26 = 0
  · rw [if_pos zero] at hpost; obtain ⟨rfl, _⟩ := hpost.2.2
    exact ⟨t, 1, Steps.det h1.toSteps hst ▸ h1, hpost.1, hpost.2.1, by rw [if_pos zero]; exact ⟨rfl, hpost.2.2.2⟩⟩
  · have pu : u.pc = pc + 4 := by
      rw [SymState.toState_pc]
      change (if s.getReg .x26 == 0#64 then 4148#64 else 4100#64) + (pc - 4096#64) = _
      rw [show (s.getReg .x26 == 0#64) = false from beq_false_of_ne zero]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 pc 4
    have h2 := symRun_safe_reloc useEndBlock rfl (CodeAt.sub hc 1 1 (by decide)) u pu trivial
    let v := useEndBlock.res.st.toState u (useEndBlock.res.pc.eval u + ((pc + 4) - 4096#64))
    by_cases empty : s.getReg .x7 = 0
    · rw [if_neg zero, if_pos empty] at hpost; obtain ⟨rfl, _⟩ := hpost.2.2
      exact ⟨t, 2, Steps.det (h1.trans h2).toSteps hst ▸ (h1.trans h2), hpost.1, hpost.2.1,
        by rw [if_neg zero, if_pos empty]; exact ⟨rfl, hpost.2.2.2⟩⟩
    · have pv : v.pc = pc + 8 := by
        rw [SymState.toState_pc]
        change (if u.getReg .x7 == 0#64 then 4144#64 else 4100#64) + ((pc + 4) - 4096#64) = _
        have u7 : u.getReg .x7 = s.getReg .x7 := rfl
        rw [u7, show (s.getReg .x7 == 0#64) = false from beq_false_of_ne empty]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (bv_reloc_pc0 (pc + 4) 4).trans (BitVec.add_assoc ..)
      have hf : fetch image v = some (.base (.JALR .x1 .x31 0)) :=
        (CodeAt.fetch_at (CodeAt.sub hc 2 1 (by decide)) 0 0x000f80e7#32 rfl v (by simpa using pv)).trans rfl
      have hs : ordinaryStep v (.base (.JALR .x1 .x31 0)) =
          some ((v.setReg .x1 (v.pc + 4)).setPC (v.getReg .x31 &&& ~~~1#64)) := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12]
      have h3 : SafeSteps image v 1 1 ((v.setReg .x1 (v.pc + 4)).setPC (v.getReg .x31 &&& ~~~1#64)) :=
        SafeSteps.step hf hs (by simp [SafeInstr, memAccess]) (SafeSteps.refl _)
      rw [if_neg zero, if_neg empty] at hpost; obtain ⟨rfl, _, _⟩ := hpost.2.2
      exact ⟨t, 3, Steps.det ((h1.trans h2).trans h3).toSteps hst ▸ ((h1.trans h2).trans h3),
        hpost.1, hpost.2.1, by rw [if_neg zero, if_neg empty]; exact ⟨rfl, hpost.2.2.2⟩⟩
theorem batch_use_store_run_safe {image : Image} (hc : CodeAt image pc batchUseCode)
    (s : MachineState) (hp : s.pc = pc + 12) {dst eb q y j : Nat} {out Y : List Nat}
    (da : dst % 8 = 0) (db : dst + 8 * (out.length + 1) ≤ VM_LO)
    (ea : eb % 8 = 0) (ebound : eb + 24 * (y + 1) ≤ VM_LO)
    (sep : dst + 8 * out.length + 8 ≤ eb + 24 * y + 16 ∨ eb + 24 * (y + 1) ≤ dst + 8 * out.length)
    (positive : 0 < q) (count : s.getReg .x26 = BitVec.ofNat 64 q)
    (cursor : s.getReg .x22 = BitVec.ofNat 64 (dst + 8 * out.length))
    (index : s.getReg .x6 = BitVec.ofNat 64 j)
    (base : s.getReg .x19 = BitVec.ofNat 64 eb) (head : s.getReg .x7 = BitVec.ofNat 64 (y + 1))
    (links : Chain 32 s eb (y :: Y)) (arr : Arr s dst out) :
    ∃ t, SafeSteps image s 10 10 t ∧ t.pc = pc ∧
      t.getReg .x26 = BitVec.ofNat 64 (q - 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 (dst + 8 * (out.length + 1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (hd1 Y) ∧ Arr t dst (out ++ [j]) ∧
      RegsPreserved [.x7, .x15, .x22, .x26] s t ∧
      MemEqOutside [(dst + 8 * out.length, dst + 8 * (out.length + 1))] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have h1 := symRun_safe_reloc useEmitBlock rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [obligsSafe, useEmitBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      cursor, BitVec.add_zero, safeAccessValid, safeWordBool, accessValid, rangeValid,
      MEMORY_BYTES, VM_LO, VM_HI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      BitVec.toNat_ofNat]
    omega)
  let u := useEmitBlock.res.st.toState s (useEmitBlock.res.pc.eval s + ((pc + 12) - 4096#64))
  have pu : u.pc = pc + 24 := (bv_reloc_pc0 (pc + 12) 12).trans (BitVec.add_assoc ..)
  have u19 : u.getReg .x19 = BitVec.ofNat 64 eb := base
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (y + 1) := head
  have addr : u.getReg .x19 + (((u.getReg .x7 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      u.getReg .x7 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) =
      BitVec.ofNat 64 (eb + 24 * y) := by
    rw [BitVec.add_assoc ((u.getReg .x7 + 18446744073709551615#64) <<< _), u19, u7, ← bv_ofNat_add y 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h2 := symRun_safe_reloc useNextBlock rfl (CodeAt.sub hc 6 7 (by decide)) u pu (by
    simp only [obligsSafe, useNextBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
    rw [addr]
    simp only [safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := batch_use_store_run hc s hp da (by omega) ea (by omega) sep
    positive count cursor index base head links arr
  exact ⟨t, Steps.det (h1.trans h2).toSteps hst ▸ (h1.trans h2), hpost⟩
def BatchUsePairWithinVm (E : VmEngine hostIm guestIm retPC enterPC)
    (track : Bool) (entry ret : Word) (dst eb x limit initial K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
    (∀ z ∈ Y, z < r.es.length) → out.length + q ≤ limit → es.length ≤ initial + out.length →
    y < r.es.length → 0 < q → s.pc = entry → s.getReg .x1 = ret →
    BatchUseAt entry dst eb x q out (y :: Y) s → Parent s es →
    VmAmt E s (useP c k i l r F [(x, y)] es out) K fun t z _ calls =>
      Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y :: Y) t ∧
        ∃ j, z.2 = out ++ [j] ∧ t.getReg .x6 = BitVec.ofNat 64 j
private theorem useSingleton_size_vm (c : Ctx) (k i : Nat) (l r : PSt)
    (F es : List PEnt) (out : List Nat) (x y : Nat) :
    PathInv (fun z : List PEnt × List Nat => z.1.length ≤ es.length + 1)
      (useP c k i l r F [(x, y)] es out) := by
  rw [useP_cons]; split
  · exact PathInv.bind (Top.path_triv _) fun _ _ => by simp [useP, PathInv]
  · exact Nat.le_succ _
theorem batchUseWithin_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (track : Bool) (hc : CodeAt guestIm pc batchUseCode) {dst eb x K limit initial : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairWithinVm E track entry (pc + 12) dst eb x limit initial K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1, .x7, .x15, .x22, .x26] s t →
      MemEqOutside [(dst, dst + 8 * limit)] s t → Parent s es → Parent t es)
    (da : dst % 8 = 0) (ea : eb % 8 = 0) (ebound : eb + 24 * r.es.length ≤ VM_LO)
    (Y : List Nat) (valid : ∀ y ∈ Y, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst + 8 * (out.length + q) ≤ VM_LO) (within : out.length + q ≤ limit)
    (size : es.length ≤ initial + out.length)
    (sep : dst + 8 * (out.length + q) ≤ eb ∨ eb + 24 * r.es.length ≤ dst)
    (h : BatchUseAt entry dst eb x q out Y s) (parent : Parent s es) :
    VmAmt E s (useP c k i l r F ((Y.take q).map fun y => (x, y)) es out)
      ((K + 13) * min q Y.length + 2) fun t z _ calls =>
        Meter track calls (min q Y.length) <| t.pc = pc + 52 ∧ Parent t z.1 ∧
          z.2.length = out.length + min q Y.length ∧
          BatchUseAt entry dst eb x (q - min q Y.length) z.2 (Y.drop q) t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hdisp : ∀ {s t : MachineState} {q out Y}, BatchUseAt entry dst eb x q out Y s →
      RegsPreserved [.x1] s t → (∀ p, t.getMem p = s.getMem p) → BatchUseAt entry dst eb x q out Y t :=
    fun h g m => ⟨by rw [g _ (by decide), h.target], (g _ (by decide)).trans h.left,
      (g _ (by decide)).trans h.right, (g _ (by decide)).trans h.slab,
      (g _ (by decide)).trans h.count, (g _ (by decide)).trans h.cursor,
      Chain.congr (fun _ _ => by unfold fld Sr.lw; rw [m]) h.chain,
      fun i hi => (m _).trans (h.array i hi)⟩
  induction Y generalizing s es out q with
  | nil =>
    obtain ⟨t, n, run, g, mem, result⟩ := batch_use_dispatch_safe hc s hp
    have low : n ≤ 2 ∧ t.pc = pc + 52 := by
      by_cases zero : s.getReg .x26 = 0
      · simp [zero] at result; exact ⟨by omega, result.2⟩
      · have empty : s.getReg .x7 = 0 := h.right
        rw [if_neg zero, if_pos empty] at result; exact ⟨by omega, result.2⟩
    have post := frame s t es (g.mono (by decide)) (fun p _ => mem p) parent
    simp only [List.take_nil, List.map_nil, useP, List.length_nil, Nat.min_zero, Nat.mul_zero,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, List.drop_nil]
    exact (VmAmt.steps (k1 := n) (K := 0) run le_rfl le_rfl
      (VmAmt.pure (a := (es, out)) (Meter.pack (fun _ => le_rfl) ⟨low.2, post, rfl, hdisp h g mem⟩))).mono
      (by omega) (fun _ _ _ _ _ res => res)
  | cons y Y ih =>
    cases q with
    | zero =>
      obtain ⟨t, n, run, g, mem, result⟩ := batch_use_dispatch_safe hc s hp
      simp only [h.count, show BitVec.ofNat 64 0 = 0 from rfl, if_true] at result
      have post := frame s t es (g.mono (by decide)) (fun p _ => mem p) parent
      simp only [List.take_zero, List.map_nil, useP, Nat.zero_min, Nat.mul_zero,
        Nat.zero_add, Nat.add_zero, Nat.sub_zero, List.drop_zero]
      exact (VmAmt.steps (k1 := n) (K := 0) run le_rfl le_rfl
        (VmAmt.pure (a := (es, out)) (Meter.pack (fun _ => le_rfl) ⟨result.2, post, rfl, hdisp h g mem⟩))).mono
        (by omega) (fun _ _ _ _ _ res => res)
    | succ q =>
      have hy := valid y List.mem_cons_self
      have hq : q + 1 < 2 ^ 64 := by omega
      have hymax : y + 1 < 2 ^ 64 := by omega
      have nz : s.getReg .x26 ≠ 0 := fun eq => by
        have e := congrArg BitVec.toNat (h.count.symm.trans eq)
        rw [bv_ofNat_toNat_of_lt hq] at e; exact Nat.succ_ne_zero q e
      have nonempty : s.getReg .x7 ≠ 0 := fun eq => by
        have e := congrArg BitVec.toNat (h.right.symm.trans eq)
        rw [hd1, bv_ofNat_toNat_of_lt hymax] at e; exact Nat.succ_ne_zero y e
      obtain ⟨u, n, run, g, mem, result⟩ := batch_use_dispatch_safe hc s hp
      rw [if_neg nz, if_neg nonempty, h.target] at result
      obtain ⟨rfl, pu, ret⟩ := result
      have post := frame s u es (g.mono (by decide)) (fun p _ => mem p) parent
      have asked := handle u y (q + 1) Y out es
        (fun j hj => valid j (List.mem_cons_of_mem _ hj)) within size hy (by omega) pu ret
        (hdisp h g mem) post
      have bounded := VmAmt.inv asked (useSingleton_size_vm c k i l r F es out x y)
      simp only [List.take_succ_cons, List.map_cons, List.length_cons, Nat.succ_min_succ, List.drop_succ_cons]
      rw [show (x, y) :: (Y.take q).map (fun y => (x, y)) = [(x, y)] ++ (Y.take q).map (fun y => (x, y)) from rfl,
        useP_append]
      have loopBudget : (K + 13) * (min q Y.length + 1) + 2 =
          3 + (K + (10 + ((K + 13) * min q Y.length + 2))) := by rw [Nat.mul_succ]; omega
      rw [loopBudget]
      apply VmAmt.steps (k1 := 3) run le_rfl le_rfl
      refine VmAmt.bind bounded (by omega) ?_
      intro v z cost blocks hcst hv
      obtain ⟨spent, pv, ppar, cur, j, ordered, ans⟩ := hv.1.unpack
      have zsize := hv.2
      obtain ⟨t, write, pt, t26, t22, t7, arr, gt, memt⟩ :=
        batch_use_store_run_safe hc v pv da (by omega) ea (by omega)
          (by rcases sep with bound | bound <;> first | left; omega | right; omega)
          (by omega) cur.count cur.cursor ans cur.slab cur.right cur.chain cur.array
      have tail : Chain 32 t eb Y := by
        refine Chain.congr (s := v) (fun u hu => ?_) cur.chain.2
        have hut := valid u (List.mem_cons_of_mem _ hu)
        unfold fld Sr.lw; rw [memt]; intro region mr
        rw [List.mem_singleton.mp mr, bv_ofNat_toNat_of_lt (by omega)]
        rcases sep with bound | bound
        · right; omega
        · left; omega
      have nout : z.2.length = out.length + 1 := by rw [ordered, List.length_append]; rfl
      have state : BatchUseAt entry dst eb x q z.2 Y t :=
        ⟨by rw [gt _ (by decide), cur.target], (gt _ (by decide)).trans cur.left, t7,
          (gt _ (by decide)).trans cur.slab, t26, by rw [nout]; exact t22, tail, ordered.symm ▸ arr⟩
      have candidateFrame : MemEqOutside [(dst, dst + 8 * limit)] v t := by
        apply memt.mono; intro p outside region hr
        have hh := outside (dst, dst + 8 * limit) (by simp); rw [List.mem_singleton.mp hr]
        rcases hh with low | high <;> [left; right] <;> omega
      have parent_t := frame v t z.1 (gt.mono (by decide)) candidateFrame ppar
      have rest := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu)) q z.2 z.1 t pt
        (by rw [nout]; omega) (by rw [nout]; omega) (by rw [nout]; omega)
        (by rwa [nout, Nat.add_assoc, Nat.add_comm 1 q]) state parent_t
      refine (VmAmt.steps (k1 := 10) (K := (K + 13) * min q Y.length + 2)
        (Q := fun u z' _ calls => Meter track calls (min q Y.length) <|
          u.pc = pc + 52 ∧ Parent u z'.1 ∧ z'.2.length = z.2.length + min q Y.length ∧
          BatchUseAt entry dst eb x (q - min q Y.length) z'.2 (Y.drop q) u)
        write le_rfl le_rfl rest).mono (by omega) ?_
      intro u result kc mc _ hu
      obtain ⟨paid, pu, par, len, cur'⟩ := hu.unpack
      have qeq : q + 1 - (min q Y.length + 1) = q - min q Y.length := by omega
      exact Meter.pack (fun on => by have := spent on; have := paid on; omega)
        ⟨pu, par, by omega, qeq.symm ▸ cur'⟩
theorem batchLookupUseWithin_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (track : Bool) (hc : CodeAt guestIm pc batchLookupUseCode)
    {a m b dst eb x K limit initial : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairWithinVm E track entry (pc + 72) dst eb x limit initial K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1, .x7, .x15, .x22, .x26] s t →
      MemEqOutside [(dst, dst + 8 * limit)] s t → Parent s es → Parent t es)
    (lookupFrame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x6, .x7, .x13, .x14, .x28] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (ha_vm : a + 56 ≤ VM_LO) (be : b + 8 * m ≤ VM_LO)
    (da : dst % 8 = 0) (ea : eb % 8 = 0) (ebound : eb + 24 * r.es.length ≤ VM_LO)
    (R : List Nat) (valid : ∀ y ∈ R, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst + 8 * (out.length + q) ≤ VM_LO) (within : out.length + q ≤ limit)
    (size : es.length ≤ initial + out.length)
    (sep : dst + 8 * (out.length + q) ≤ eb ∨ eb + 24 * r.es.length ≤ dst)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (dst + 8 * out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 eb) (left : s.getReg .x12 = BitVec.ofNat 64 (x + 1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s dst out) (parent : Parent s es) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    VmAmt E s (useP c k i l r F ((Y.take q).map fun y => (x, y)) es out)
      (27 + ((K + 13) * min q Y.length + 2)) fun t z _ calls =>
        Meter track calls (min q Y.length) <| t.pc = pc + 112 ∧ Parent t z.1 ∧
          z.2.length = out.length + min q Y.length ∧
          BatchUseAt entry dst eb x (q - min q Y.length) z.2 (Y.drop q) t := by
  let Y := inResidue m r.es R ((l.at' x).toNat % m)
  have first : CodeAt guestIm pc batchLookupCode := by
    have h := CodeAt.sub hc 0 15 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u, run, pu, head, chain, _, g, mem⟩ :=
    batch_lookup_run_safe first s hp hm hu ba ha_vm be row base side l r x [] R buckets hv lo hi
  have state : BatchUseAt entry dst eb x q out Y u := by
    refine ⟨by rw [g _ (by decide), target], (g _ (by decide)).trans left, ?_,
      (g _ (by decide)).trans slab, (g _ (by decide)).trans quota, (g _ (by decide)).trans dstReg,
      chain, fun i hi => (mem _).trans (array i hi)⟩
    apply BitVec.eq_of_toNat_eq
    have hHead : (u.getReg .x7).toNat = hd1 Y := head
    have bound : hd1 Y < 2 ^ 64 := hHead ▸ (u.getReg .x7).isLt
    exact hHead.trans (bv_ofNat_toNat_of_lt bound).symm
  have next : CodeAt guestIm (pc + 60) batchUseCode := CodeAt.sub hc 15 13 (by decide)
  have handler : BatchUsePairWithinVm E track entry (pc + 60 + 12) dst eb x limit initial K c k i l r F Parent := by
    rwa [BitVec.add_assoc]
  have loop := batchUseWithin_vm E track next c k i l r F Parent handler frame da ea ebound Y
    (fun y hy => valid y (List.mem_of_mem_filter hy)) q out es u pu db within size sep state
    (lookupFrame s u es g mem parent)
  dsimp only
  apply VmAmt.steps (k1 := 27) run (by decide) le_rfl
  exact loop.mono le_rfl fun t z _ _ _ h => by
    obtain ⟨paid, pt, hp, sz, finish⟩ := h.unpack
    exact Meter.pack paid ⟨pt.trans (BitVec.add_assoc ..), hp, sz, finish⟩
private theorem left_gate_branch_safe {image : Image} {entry : Word} {r : Reg} {off : BitVec 13} {w : BitVec 32}
    (hc : CodeAt image entry [w]) (decode : decodeInstruction w = some (.base (.BEQ r .x0 off)))
    (s : MachineState) (hp : s.pc = entry) :
    ∃ t, SafeSteps image s 1 1 t ∧
      t.pc = (if s.getReg r = 0 then entry + off.signExtend 64 else entry + 4) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hf : fetch image s = some (.base (.BEQ r .x0 off)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans decode
  let dest := if s.getReg r = 0 then entry + off.signExtend 64 else entry + 4
  have step : ordinaryStep s (.base (.BEQ r .x0 off)) = some (s.setPC dest) := by
    have x0 : s.getReg .x0 = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, signExtend13, dest, x0]
    split <;> rfl
  exact ⟨_, SafeSteps.step hf step (by simp [SafeInstr, memAccess]) (SafeSteps.refl _), rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem batch_left_gate_run_safe {image : Image} (hc : CodeAt image pc batchLeftGateCode)
    (s : MachineState) (hp : s.pc = pc) :
    ∃ t n, SafeSteps image s n n t ∧
      n = (if s.getReg .x26 = 0#64 then 1 else 2) ∧
      t.pc = (if s.getReg .x26 = 0#64 ∨ s.getReg .x12 = 0#64 then pc + 12 else pc + 8) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have first : CodeAt image pc [0x000d0663#32] := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u, run, pu, gu, mu⟩ := left_gate_branch_safe first (r := .x26) (off := 12) rfl s hp
  by_cases zero : s.getReg .x26 = 0#64
  · exact ⟨u, 1, run, by simp [zero], by simpa [zero] using pu, gu, mu⟩
  · change u.pc = (if s.getReg .x26 = 0#64 then pc + 12 else pc + 4) at pu
    rw [if_neg zero] at pu
    obtain ⟨t, run', pt, gt, mt⟩ := left_gate_branch_safe (CodeAt.sub hc 1 1 (by decide)) (r := .x12) (off := 8) rfl u pu
    refine ⟨t, 2, run.trans run', by simp [zero], ?_, gu.trans gt (by decide) (by decide), fun p => (mt p).trans (mu p)⟩
    rw [gu _ (by decide)] at pt
    by_cases empty : s.getReg .x12 = 0#64 <;> simpa [zero, empty, BitVec.add_assoc] using pt
theorem batchLeftMeter_vm (E : VmEngine hostIm guestIm retPC enterPC) {gate : Word}
    (c : Ctx) (k i m : Nat) (l r : PSt) (F : List PEnt) (R : List Nat)
    (overhead : Nat → Nat) (perPair : Nat)
    (State : MachineState → List Nat → Nat → List PEnt → List Nat → Prop)
    (frame : ∀ s t L q es out, RegsPreserved [] s t → (∀ p, t.getMem p = s.getMem p) →
      State s L q es out → State t L q es out)
    (track : Bool)
    (scanLeft : ∀ s x L q es out, 0 < q → s.pc = gate + 8 →
      BatchLeftAt State s (x :: L) q es out →
      let Y := inResidue m r.es R ((l.at' x).toNat % m)
      VmAmt E s (useP c k i l r F ((Y.take q).map fun y => (x, y)) es out)
        (overhead x + perPair * min q Y.length) fun t z _ calls =>
          Meter track calls (min q Y.length) <| t.pc = gate ∧ z.2.length = out.length + min q Y.length ∧
            BatchLeftAt State t L (q - Y.length) z.1 z.2)
    (hc : CodeAt guestIm gate batchLeftGateCode) (L : List Nat)
    (valid : ∀ x ∈ L, x + 1 < 2 ^ 64) (q : Nat) (hq : q < 2 ^ 64)
    (es : List PEnt) (out : List Nat) (s : MachineState) (hp : s.pc = gate)
    (init : BatchLeftAt State s L q es out) :
    VmAmt E s (useP c k i l r F ((pairsP m l r L R).take q) es out)
      (2 + (L.map (fun x => 2 + overhead x)).sum + perPair * min q (pairsP m l r L R).length)
      fun t z _ calls => Meter track calls (min q (pairsP m l r L R).length) <| t.pc = gate + 12 ∧
        z.2.length = out.length + min q (pairsP m l r L R).length ∧
        ∃ tail, tail <:+ L ∧
          BatchLeftAt State t tail (q - (pairsP m l r L R).length) z.1 z.2 := by
  have pres : ∀ s t L q es out, BatchLeftAt State s L q es out → RegsPreserved [] s t →
      (∀ p, t.getMem p = s.getMem p) → BatchLeftAt State t L q es out :=
    fun s t L q es out h regs mem => ⟨(regs _ (by decide)).trans h.head,
      (regs _ (by decide)).trans h.quota, frame s t L q es out regs mem h.state⟩
  induction L generalizing q es out s with
  | nil =>
    obtain ⟨t, n, run, nn, pt, regs, mem⟩ := batch_left_gate_run_safe hc s hp
    have stopped : t.pc = gate + 12 := by simpa [init.head, hd1] using pt
    have hcost : n ≤ 2 := by split at nn <;> omega
    have atExit := pres s t [] q es out init regs mem
    simp only [pairsP, List.flatMap_nil, List.take_nil, useP, List.map_nil, List.sum_nil,
      List.length_nil, Nat.min_zero, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    exact VmAmt.steps (k1 := 2) (K := 0) run hcost hcost
      (VmAmt.pure (Meter.pack (by simp) ⟨stopped, rfl, [], List.suffix_rfl, atExit⟩))
  | cons x L ih =>
    obtain ⟨u, n, run, nn, pu, regs, mem⟩ := batch_left_gate_run_safe hc s hp
    have atBody := pres s u (x :: L) q es out init regs mem
    by_cases zero : q = 0
    · subst q
      simp only [init.quota, show BitVec.ofNat 64 0 = 0 from rfl, true_or, if_true] at nn pu
      simp only [List.take_zero, useP, Nat.zero_min, Nat.mul_zero, Nat.add_zero, Nat.zero_sub]
      exact (VmAmt.steps (k1 := n) (K := 0) run le_rfl le_rfl
        (VmAmt.pure (Meter.pack (by simp) ⟨pu, rfl, x :: L, List.suffix_rfl, atBody⟩))).mono
        (by omega) (fun _ _ _ _ _ r => r)
    · have hnx : s.getReg .x12 ≠ 0#64 := fun eq => by
        have h := congrArg BitVec.toNat (init.head.symm.trans eq)
        rw [hd1, bv_ofNat_toNat_of_lt (valid x List.mem_cons_self)] at h
        exact Nat.succ_ne_zero x h
      have hnq : s.getReg .x26 ≠ 0#64 := fun eq => by
        have h := congrArg BitVec.toNat (init.quota.symm.trans eq)
        rw [bv_ofNat_toNat_of_lt hq] at h; exact zero h
      simp only [if_neg hnq, if_neg (show ¬ (s.getReg .x26 = 0#64 ∨ s.getReg .x12 = 0#64) from
        fun h => h.elim hnq hnx)] at nn pu
      subst n
      let Y := inResidue m r.es R ((l.at' x).toNat % m)
      let remain := pairsP m l r L R
      have count : (pairsP m l r (x :: L) R).length = Y.length + remain.length := by
        rw [pairsP_cons_mod, List.length_append, List.length_map]
      have taken : min q (Y.length + remain.length) =
          min q Y.length + min (q - Y.length) remain.length := by omega
      rw [batch_use_split, List.map_cons, List.sum_cons, count, taken, Nat.mul_add]
      let rowCost := overhead x + perPair * min q Y.length
      let tailCost := 2 + (L.map (fun x => 2 + overhead x)).sum +
        perPair * min (q - Y.length) remain.length
      have budget : 2 + ((2 + overhead x) + (L.map (fun x => 2 + overhead x)).sum) +
          (perPair * min q Y.length + perPair * min (q - Y.length) remain.length) =
          2 + (rowCost + tailCost) := by dsimp [rowCost, tailCost]; omega
      rw [budget]
      apply VmAmt.steps (k1 := 2) run le_rfl le_rfl
      refine VmAmt.bind (scanLeft u x L q es out (by omega) pu atBody) (Nat.le_add_right ..) ?_
      intro v z cost blocks bound post
      obtain ⟨spent, pv, len, atNext⟩ := post.unpack
      have tail := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy)) (q - Y.length)
        (by omega) z.1 z.2 v pv atNext
      change VmAmt E v _ tailCost _ at tail
      change cost ≤ rowCost at bound
      change z.2.length = out.length + min q Y.length at len
      exact tail.mono (by omega) fun t a _ _ _ result => by
        obtain ⟨paid, pt, size, rest, suffix, state⟩ := result.unpack
        apply Meter.pack
        · intro on; exact Nat.add_le_add (spent on) (paid on)
        change a.2.length = z.2.length + min (q - Y.length) remain.length at size
        refine ⟨pt, by omega, rest, suffix.trans (List.suffix_cons _ _), ?_⟩
        simpa [Nat.sub_sub] using state
end BatchLoopVm
section ClearVm
variable {im : Image} {pc : Word}
private theorem clear_turn_safe (hc : CodeAt im pc Sr.Packed.clearCode) (s : MachineState) (hp : s.pc = pc)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ VM_LO) (hl : a + 8 ≤ z)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if a + 8 = z then pc + 12 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (a + 8) ∧ RegsPreserved [.x6] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have e : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (a + 8) := by rw [start]; exact bv_ofNat_add _ 8
  refine ⟨_, symRun_safe_reloc Sr.Packed.clearBlock (by decide) hc s hp (by
    simp only [obligsSafe, Sr.Packed.clearBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      start, BitVec.add_zero, safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES,
      VM_LO, VM_HI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega), ?_, e, SymState.regsPreserved rfl s _⟩
  simp only [SymState.toState_pc, Sr.Packed.clearBlock.res, E.eval, BinOp.eval, CmpOp.eval, e, stop]
  have iff : BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 z ↔ a + 8 = z := by
    rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  simp only [bne_iff_ne, ne_eq, iff]
  by_cases h : a + 8 = z
  · rw [if_neg (by simp [h]), if_pos h]; exact bv_reloc_pc0 pc 12
  · rw [if_pos h, if_neg h]; simp
theorem clear_run_safe (hc : CodeAt im pc Sr.Packed.clearCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ VM_LO) (len : a + 8 * n = z)
    (s : MachineState) (hp : s.pc = pc)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s (3 * n) (3 * n) t ∧ t.pc = pc + 12 ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x6] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a + 8 * i)) = 0) ∧
      MemEqOutside [(a, z)] s t := by
  have hvm : VM_LO = 0xfa4000 := rfl; have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have aux : ∀ (n a : Nat) (s : MachineState), 0 < n → a % 8 = 0 → a + 8 * n = z →
      s.pc = pc → s.getReg .x6 = BitVec.ofNat 64 a → s.getReg .x7 = BitVec.ofNat 64 z →
      ∃ t, SafeSteps im s (3 * n) (3 * n) t := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ n ih =>
      intro a s _ ha' len' hp' st' sp'
      obtain ⟨u, run, pu, ru, gu⟩ := clear_turn_safe hc s hp' a z ha' hz (by omega) st' sp'
      by_cases h0 : n = 0
      · subst n; exact ⟨u, run⟩
      · rw [if_neg (by omega)] at pu
        obtain ⟨v, rest⟩ := ih (a + 8) u (by omega) (by omega) (by omega) pu ru ((gu _ (by decide)).trans sp')
        rw [show 3 * (n + 1) = 3 + 3 * n by omega]
        exact ⟨v, run.trans rest⟩
  obtain ⟨t1, hsf⟩ := aux n a s hn ha len hp start stop
  obtain ⟨t2, hst, hpost⟩ := Sr.Packed.clear_run hc n hn a z ha (by omega) len s hp start stop
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
end ClearVm
end ShrincsGolfCandidate.S2769.Machine.SignVmKgHelpers
