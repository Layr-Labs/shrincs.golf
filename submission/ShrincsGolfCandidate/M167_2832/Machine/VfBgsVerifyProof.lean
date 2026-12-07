import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds

/-!
# `M167_2832` Complete BGS-CC FTS Verification Proof (`VfBgsVerifyProof.lean`)

Composes all 12 BGS rounds (`bgsVerifyRoundsM`), the 3-level top Merkle climb
(`bgsVerifyMerkleM`), and the merged top-pair ordering (`[0..252]`) of
`CODE_bgs_verify` (`0x2080`, 253 insns) into `bgsVerify_spec`:
- Exact lockstep `SimRun` against `Scheme.bgsVerifyFtsM gd p`
- `c.blocks = 525`, `c.calls = 525`, `c.steps ≤ 21000`, `c.cycles ≤ 90300`
- `RegsPreserved callerClob s t`
- `MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat - 144, sp.toNat)] s t`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds
open ShrincsGolfCandidate.M167_2832.Machine.W2826Search

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 12-Round Loop Composition (`bgsVerifyRoundsM`) -/

private def bgsRoundsOv : Nat → Nat
  | 0 => 0
  | r + 1 => (if r = 11 then 690 else if r = 0 then 928 else 914) + bgsRoundsOv r

private def bgsRoundsBlks : Nat → Nat
  | 0 => 0
  | r + 1 => bgsRoundBlocks r + bgsRoundsBlks r

private theorem bgsRoundsOv_12 : bgsRoundsOv 12 = 10758 := by decide
private theorem bgsRoundsBlks_12 : bgsRoundsBlks 12 = 522 := by decide

/-- Full `bv_round_loop` (`[21..181]`) for `rem` remaining rounds (`ri = rem - 1` down to `0`). -/
theorem bv_rounds_loop_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hucw : CodeAt image (base - 0xc40#64) CODE_unrank_cw)
    (hws : CodeAt image (base + 0x7ac#64) CODE_cw_wsearch_body)
    (hwj : ∀ u : MachineState, u.pc = (base + 0x7ac#64) + BitVec.ofNat 64 (4 * 23) → Steps image u 1 1 (u.setPC (base - 0xc40#64)))
    (hrc : CodeAt image (base - 0xd9c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xde4#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xe48#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xe18#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) :
    ∀ rem (hrem : rem < 12) (childRoot : Node) (s : MachineState),
      RodataAt s → SigInMem s p → DigestInMem s gd carryMsg →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x2 = sp → s.getReg .x8 = BitVec.ofNat 64 gd.posNat →
      s.getReg .x9 = BitVec.ofNat 64 rem →
      s.getReg .x18 = nodeLo0 childRoot → s.getReg .x19 = nodeLo1 childRoot →
      s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit childRoot) →
      SimRun image s (bgsVerifyRoundsM gd p (rem + 1) childRoot)
        (bgsRoundsOv (rem + 1) + 19 * bgsRoundsBlks (rem + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 168) ∧
          t.getReg .x18 = nodeLo0 res ∧ t.getReg .x19 = nodeLo1 res ∧
          t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved bvRoundClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat + 104, sp.toNat + 136)] s t ∧
          c.steps ≤ bgsRoundsOv (rem + 1) + 19 * bgsRoundsBlks (rem + 1) ∧
          c.cycles ≤ bgsRoundsOv (rem + 1) + 151 * bgsRoundsBlks (rem + 1) ∧
          c.blocks = bgsRoundsBlks (rem + 1) ∧ c.calls = bgsRoundsBlks (rem + 1)) := by
  intro rem; induction rem with
  | zero =>
    intro _ childRoot s hro hsig hd hpc hx2 hx8 hx9 hx18 hx19 hx20
    have hstep := bv_round_iter_spec hcode hucw hws hwj hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd carryMsg p 0 childRoot (by decide) s hro hsig hd hpc hx2 hx8 hx9 hx18 hx19 hx20
    have hcomp : bgsVerifyRoundsM gd p 1 childRoot = bgsVerifyRoundM gd p 0 childRoot := by
      simp [bgsVerifyRoundsM]
    rw [hcomp]
    refine hstep.conseq (by decide) ?_
    rintro t res c ⟨htpc, _, h18, h19, h20, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    simp only [show ¬(0 < 0) by decide, ↓reduceIte] at htpc
    refine ⟨htpc, h18, h19, h20, hreg, hmem, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [bgsRoundsOv, bgsRoundsBlks, bgsRoundBlocks] at *; omega)
  | succ rem ih =>
    intro hrem childRoot s hro hsig hd hpc hx2 hx8 hx9 hx18 hx19 hx20
    have hstep := bv_round_iter_spec hcode hucw hws hwj hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd carryMsg p (rem + 1) childRoot hrem s hro hsig hd hpc hx2 hx8 hx9 hx18 hx19 hx20
    rw [bgsVerifyRoundsM]
    refine SimRun.bind_to hstep
      (k2 := bgsRoundsOv (rem + 1) + 19 * bgsRoundsBlks (rem + 1))
      (fun u nxt c1 hP1 _ => by
        obtain ⟨hupc, hu9, hu18, hu19, hu20, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
        rw [if_pos (by omega : 0 < rem + 1)] at hupc hu9
        simp only [Nat.add_sub_cancel] at hu9
        have hroU : RodataAt u := hro.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
        have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        have hdU : DigestInMem u gd carryMsg := hd.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        have htail := ih (by omega) nxt u hroU hsigU hdU hupc
          (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x8 (by decide), hx8])
          hu9 hu18 hu19 hu20
        refine htail.conseq le_rfl ?_
        rintro t res c2 ⟨htpc, h18, h19, h20, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
        have hov : bgsRoundsOv (rem + 1 + 1) =
            (if rem + 1 = 11 then 690 else if rem + 1 = 0 then 928 else 914) + bgsRoundsOv (rem + 1) := rfl
        have hbl : bgsRoundsBlks (rem + 1 + 1) = bgsRoundBlocks (rem + 1) + bgsRoundsBlks (rem + 1) := rfl
        refine ⟨htpc, h18, h19, h20, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
          hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
        all_goals (simp only [ExecCost.add]; clear * - hov hbl hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2; omega))
      (by have hov : bgsRoundsOv (rem + 1 + 1) =
            (if rem + 1 = 11 then 690 else if rem + 1 = 0 then 928 else 914) + bgsRoundsOv (rem + 1) := rfl
          have hbl : bgsRoundsBlks (rem + 1 + 1) = bgsRoundBlocks (rem + 1) + bgsRoundsBlks (rem + 1) := rfl
          omega)

/-! ### 3-Level Top Merkle Climb (`[189..219]`) -/

private def bvMkChk : List (BitVec 32) := sliceCode CODE_bgs_verify 174 4
shrincs_block bvSymMkChk := symRun {} bvMkChk 0x1000#64 8
private theorem bvIndepMkChk : allPcIndep bvMkChk = true := rfl
private theorem bvMemMkChk : bvSymMkChk.res.st.mem = [] := rfl
private theorem bvPresMkChk : regFilePreserved [.x5, .x6] bvSymMkChk.res.st.regs = true := rfl

private def bvMkEven : List (BitVec 32) := sliceCode CODE_bgs_verify 178 7
shrincs_block bvSymMkEven := symRun {} bvMkEven 0x1000#64 12
private theorem bvIndepMkEven : allPcIndep bvMkEven = true := rfl
private theorem bvMemMkEven : bvSymMkEven.res.st.mem = [] := rfl
private theorem bvPresMkEven : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymMkEven.res.st.regs = true := rfl

private def bvMkOdd : List (BitVec 32) := sliceCode CODE_bgs_verify 185 6
shrincs_block bvSymMkOdd := symRun {} bvMkOdd 0x1000#64 12
private theorem bvIndepMkOdd : allPcIndep bvMkOdd = true := rfl
private theorem bvMemMkOdd : bvSymMkOdd.res.st.mem = [] := rfl
private theorem bvPresMkOdd : regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymMkOdd.res.st.regs = true := rfl

private def bvMkMerge : List (BitVec 32) := sliceCode CODE_bgs_verify 191 6
shrincs_block bvSymMkMerge := symRun {} bvMkMerge 0x1000#64 12
private theorem bvIndepMkMerge : allPcIndep bvMkMerge = true := rfl
private theorem bvMemMkMerge : bvSymMkMerge.res.st.mem = [] := rfl
private theorem bvPresMkMerge : regFilePreserved [.x5, .x10, .x11, .x23] bvSymMkMerge.res.st.regs = true := rfl

private def bvMkEnd : List (BitVec 32) := sliceCode CODE_bgs_verify 199 5
shrincs_block bvSymMkEnd := symRun {} bvMkEnd 0x1000#64 10
private theorem bvIndepMkEnd : allPcIndep bvMkEnd = true := rfl
private theorem bvMemMkEnd : bvSymMkEnd.res.st.mem = [] := rfl
private theorem bvPresMkEnd : regFilePreserved [.x18, .x19, .x20, .x25] bvSymMkEnd.res.st.regs = true := rfl

def bvMkClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x23, .x25]

private theorem bv_mk_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hhmm : CodeAt image (base - 0xde4#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xe18#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (pos : Nat) (hpos : pos < 2 ^ 40) (p : ParsedSig) (k idx : Nat) (cur : Node)
    (hk : k < 3) (hidx : idx < 16)
    (s : MachineState) (hsig : SigInMem s p)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 174))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 pos)
    (hx18 : s.getReg .x18 = nodeLo0 cur)
    (hx19 : s.getReg .x19 = nodeLo1 cur)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx21 : s.getReg .x21 = 3#64)
    (hx22 : s.getReg .x22 = 0x30c0#64)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 k) :
    let sib := p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    SimRun image s
      (do let ans ← hQuery (wireBgsMerkle pos k (idx / 2) left right); pure (merkleNodeOf ans)) 58
      (fun t nxt c =>
        t.pc = (if k + 1 < 3 then base + BitVec.ofNat 64 (4 * 174) else base + BitVec.ofNat 64 (4 * 204)) ∧
        t.getReg .x18 = nodeLo0 nxt ∧ t.getReg .x19 = nodeLo1 nxt ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧ t.getReg .x25 = BitVec.ofNat 64 (k + 1) ∧
        RegsPreserved bvMkClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 58 ∧ c.cycles ≤ 192 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro sib left right
  have hsibAddr : (0x30c0#64 : Word) + (BitVec.ofNat 64 k <<< 5) = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
    rw [bv_shl_ofNat_eq k 5 (by decide) (by omega), show (0x30c0#64 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * 134) from rfl,
      BitVec.add_assoc, bv_ofNat_add]
    exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
  have hsib_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k))).toNat = 0x2000 + 32 * (134 + k) := by
    rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsibNode : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k))) sib :=
    hsig.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩
  have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 174)) bvMkChk := by
    simpa [bvMkChk, sliceCode] using CodeAt.sub hcode 174 4 (by decide)
  have hstChk := symRun_reloc bvSymMkChk bvIndepMkChk hsubChk s hpc
    (by simp [Result.obligs, bvSymMkChk.res, Oblig.all])
  set u1 := bvSymMkChk.res.st.toState s _ with hu1
  have hreg1 : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved bvPresMkChk s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil bvMemMkChk s _
  have hu1_5 : u1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
    simp only [hu1, SymState.toState_getReg, bvSymMkChk.res, RegFile.get, E.eval, BinOp.eval,
      hx22, hx25, show (5#64 : Word).toNat % 64 = 5 from rfl, hsibAddr]
  have hv0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k))) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsib_toNat]; unfold MEMORY_BYTES; omega) (by rw [hsib_toNat]; omega)
  have hv8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) + 8#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hsib_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hsib_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
  have hv16 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) + 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hsib_toNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hsib_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)
  have hord : ∃ u2 : MachineState, ∃ stO : Nat, stO ≤ 11 ∧
      Steps image s stO stO u2 ∧ u2.pc = base + BitVec.ofNat 64 (4 * 191) ∧
      u2.getReg .x12 = nodeLo0 left ∧ u2.getReg .x13 = nodeLo1 left ∧ u2.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u2.getReg .x15 = nodeLo0 right ∧ u2.getReg .x16 = nodeLo1 right ∧ u2.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x15, .x16, .x17] s u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    by_cases hev : idx % 2 = 0
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 178) := by
        simp only [hu1, SymState.toState_pc, bvSymMkChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx23, bv_ofNat_and1_eq0 idx (by omega), hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubEv : CodeAt image (base + BitVec.ofNat 64 (4 * 178)) bvMkEven := by
        simpa [bvMkEven, sliceCode] using CodeAt.sub hcode 178 7 (by decide)
      have hstEv := symRun_reloc bvSymMkEven bvIndepMkEven hsubEv u1 hu1pc
        (by simp only [Result.obligs, bvSymMkEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu1_5, BitVec.add_zero, hv0, hv8, hv16, and_self])
      set u2 := bvSymMkEven.res.st.toState u1 _ with hu2
      refine ⟨u2, 11, le_rfl, Steps.of_eq (hstChk.trans hstEv)
          (by simp [bvSymMkChk.res, bvSymMkEven.res]) (by simp [bvSymMkChk.res, bvSymMkEven.res]),
        by simp only [hu2, SymState.toState_pc, bvSymMkEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, hreg1 .x18 (by decide), hx18, left, hev],
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, hreg1 .x19 (by decide), hx19, left, hev],
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, hreg1 .x20 (by decide), hx20, left, hev],
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.1, right, hev],
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.1, right, hev],
        by simp [hu2, bvSymMkEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.2, right, hev],
        (hreg1.mono (by decide)).trans ((SymState.regsPreserved bvPresMkEven u1 _).mono (by decide))
          (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil bvMemMkEven, hmem1]⟩
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 185) := by
        simp only [hu1, SymState.toState_pc, bvSymMkChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx23, bv_ofNat_and1_eq0 idx (by omega), hev, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubOd : CodeAt image (base + BitVec.ofNat 64 (4 * 185)) bvMkOdd := by
        simpa [bvMkOdd, sliceCode] using CodeAt.sub hcode 185 6 (by decide)
      have hstOd := symRun_reloc bvSymMkOdd bvIndepMkOdd hsubOd u1 hu1pc
        (by simp only [Result.obligs, bvSymMkOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu1_5, BitVec.add_zero, hv0, hv8, hv16, and_self])
      set u2 := bvSymMkOdd.res.st.toState u1 _ with hu2
      refine ⟨u2, 10, by decide, Steps.of_eq (hstChk.trans hstOd)
          (by simp [bvSymMkChk.res, bvSymMkOdd.res]) (by simp [bvSymMkChk.res, bvSymMkOdd.res]),
        by simp only [hu2, SymState.toState_pc, bvSymMkOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.1, left, hev],
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.1, left, hev],
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmem1, hu1_5, hsibNode.2.2, left, hev],
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, hreg1 .x18 (by decide), hx18, right, hev],
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, hreg1 .x19 (by decide), hx19, right, hev],
        by simp [hu2, bvSymMkOdd.res, RegFile.get, E.eval, hreg1 .x20 (by decide), hx20, right, hev],
        (hreg1.mono (by decide)).trans ((SymState.regsPreserved bvPresMkOdd u1 _).mono (by decide))
          (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil bvMemMkOdd, hmem1]⟩
  obtain ⟨u2, stO, hstO_le, hstO, hu2pc, hu2_12, hu2_13, hu2_14, hu2_15, hu2_16, hu2_17, hreg2, hmem2⟩ := hord
  have hsubMg : CodeAt image (base + BitVec.ofNat 64 (4 * 191)) bvMkMerge := by
    simpa [bvMkMerge, sliceCode] using CodeAt.sub hcode 191 6 (by decide)
  have hstMg := symRun_reloc bvSymMkMerge bvIndepMkMerge hsubMg u2 hu2pc
    (by simp [Result.obligs, bvSymMkMerge.res, Oblig.all])
  set u3 := bvSymMkMerge.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 197) := by
    simp only [hu3, SymState.toState_pc, bvSymMkMerge.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMg : RegsPreserved [.x5, .x10, .x11, .x23] u2 u3 := SymState.regsPreserved bvPresMkMerge u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemMkMerge, hmem2]
  have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu3, SymState.toState_getReg, bvSymMkMerge.res, RegFile.get, E.eval, BinOp.eval,
      hreg2 .x23 (by decide), hx23, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have hf213 : fetch image u3 = some (.base (.JAL .x1 (-4344#21))) := by
    rw [CodeAt.fetch_at hcode 197 0xf09fe0ef#32 bv_insn_213 u3 hu3pc]; rfl
  have hj213 := Steps.of_jal_ra hf213
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-4344#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0xde4#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-4344#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 197) + signExtend21 (-4344#21) = -0xde4#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 198) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 197) + 4#64 = BitVec.ofNat 64 (4 * 198) from rfl]
    exact bv_ret_align hcode 198
  have hbw0 : bgsWord1 pos 0 0 = pos := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt hpos]; simp
  have hhmm_sim := hashMergeM_spec hhmm u3j hu3jpc KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) (idx / 2) k left right
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu3, SymState.toState_getReg, bvSymMkMerge.res, RegFile.get, E.eval, BinOp.eval,
          hreg2 .x23 (by decide), hreg2 .x25 (by decide), hx23, hx25,
          show (1#64 : Word).toNat % 64 = 1 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (28#64 : Word).toNat % 64 = 28 from rfl, bv_shr_ofNat_eq idx 1 (by omega)]
        exact packHdr0_bgsMerkle_rv64 (idx / 2) k (by omega) (by omega))
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hbw0]
        simp [hu3, bvSymMkMerge.res, RegFile.get, E.eval, hreg2 .x8 (by decide), hx8])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x12 (by decide), hu2_12])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x13 (by decide), hu2_13])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x14 (by decide), hu2_14])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x15 (by decide), hu2_15])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x16 (by decide), hu2_16])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregMg .x17 (by decide), hu2_17])
  have hstPre : Steps image s (stO + 7) (stO + 7) u3j :=
    Steps.of_eq (hstO.trans (hstMg.trans hj213)) (by simp [bvSymMkMerge.res]) (by simp [bvSymMkMerge.res])
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 199)) bvMkEnd := by
    simpa [bvMkEnd, sliceCode] using CodeAt.sub hcode 199 5 (by decide)
  refine SimRun.bind_to (SimRun.steps_then hstPre hhmm_sim) (k2 := 19) (fun u4 ans c1 hP1 _ => by
    obtain ⟨c1', ⟨hu4pc, hm0, hm8, hm16, _, hregHM, hmemHM, hc1'_eq⟩, _, hc1_eq⟩ := hP1
    rw [hu3j_ra] at hu4pc
    have hf214 : fetch image u4 = some (.base (.JAL .x1 (-4400#21))) := by
      rw [CodeAt.fetch_at hcode 198 0xed1fe0ef#32 bv_insn_214 u4 hu4pc]; rfl
    have hj214 := Steps.of_jal_ra hf214
    set u4j := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (-4400#21)) with hu4j
    have hu4jpc : u4j.pc = base - 0xe18#64 := by
      rw [hu4j]; change u4.pc + signExtend21 (-4400#21) = _
      rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 198) + signExtend21 (-4400#21) = -0xe18#64 by decide,
        BitVec.sub_eq_add_neg]
    have hu4j_ra : u4j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 199) := by
      rw [hu4j, jal_getReg_x1, hu4pc, BitVec.add_assoc,
        show BitVec.ofNat 64 (4 * 198) + 4#64 = BitVec.ofNat 64 (4 * 199) from rfl]
      exact bv_ret_align hcode 199
    obtain ⟨u5, hstM, hu5pc, hu5_10, hu5_11, hu5_12, hregM, hmemM⟩ :=
      houtNodeM_spec hhnm u4j hu4jpc ans
        (by rw [hu4j, jal_getMem, hm0]) (by rw [hu4j, jal_getMem, hm8]) (by rw [hu4j, jal_getMem, hm16])
    rw [hu4j_ra] at hu5pc
    have hstEnd := symRun_reloc bvSymMkEnd bvIndepMkEnd hsubEnd u5 hu5pc
      (by simp [Result.obligs, bvSymMkEnd.res, Oblig.all])
    set t := bvSymMkEnd.res.st.toState u5 _ with ht
    have hregEnd : RegsPreserved [.x18, .x19, .x20, .x25] u5 t := SymState.regsPreserved bvPresMkEnd u5 _
    have hreg_s5 : ∀ r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23] : List Reg),
        u5.getReg r = s.getReg r := fun r hr => by
      rw [hregM r (by intro h; apply hr; simp [houtNodeC1Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hu4j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
          hregHM r (by intro h; apply hr; simp [hashMergeMClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hu3j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
          hregMg r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide),
          hreg2 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
    have hult : (BitVec.ofNat 64 (k + 1)).ult 3#64 = decide (k + 1 < 3) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl]
    have hstPost : Steps image u4 19 22 t :=
      Steps.of_eq (hj214.trans (hstM.trans hstEnd)) (by simp [bvSymMkEnd.res]) (by simp [bvSymMkEnd.res])
    refine (SimRun.of_steps_val (merkleNodeOf ans) hstPost).conseq le_rfl ?_
    rintro t' nd' c2 ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, by simp [ht, bvSymMkEnd.res, RegFile.get, E.eval, hu5_10],
      by simp [ht, bvSymMkEnd.res, RegFile.get, E.eval, hu5_11],
      by simp [ht, bvSymMkEnd.res, RegFile.get, E.eval, hu5_12],
      by rw [hregEnd .x23 (by decide), hregM .x23 (by decide), hu4j, jal_getReg_ne _ _ _ (by decide),
             hregHM .x23 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hu3_23],
      by simp only [ht, SymState.toState_getReg, bvSymMkEnd.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s5 .x25 (by decide), hx25, hadd1],
      fun r hr => by
        rw [hregEnd r (by intro h; apply hr; simp [bvMkClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide),
            hreg_s5 r (by intro h; apply hr; simp [bvMkClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
      fun a ha => by
        rw [SymState.memEq_of_nil bvMemMkEnd, hmemM, hu4j, jal_getMem,
            hmemHM a (by simpa [hashBufRange] using ha), hu3j, jal_getMem, hmem3],
      by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero]; omega,
      by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES]; omega,
      by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero],
      by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero]⟩
    · simp only [ht, SymState.toState_pc, bvSymMkEnd.res, E.eval, BinOp.eval, CmpOp.eval,
        hreg_s5 .x25 (by decide), hreg_s5 .x21 (by decide), hx25, hx21, hadd1, hult]
      by_cases hn : k + 1 < 3
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by omega)

private theorem bv_mk_loop3_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hhmm : CodeAt image (base - 0xde4#64) CODE_hash_merge_m)
    (hhnm : CodeAt image (base - 0xe18#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (pos : Nat) (hpos : pos < 2 ^ 40) (p : ParsedSig) (uInit : Nat) (hu : uInit < 16) (cur0 : Node)
    (s : MachineState) (hsig : SigInMem s p)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 174))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 pos)
    (hx18 : s.getReg .x18 = nodeLo0 cur0)
    (hx19 : s.getReg .x19 = nodeLo1 cur0)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur0))
    (hx21 : s.getReg .x21 = 3#64)
    (hx22 : s.getReg .x22 = 0x30c0#64)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 uInit)
    (hx25 : s.getReg .x25 = 0#64) :
    SimRun image s (bgsVerifyMerkleM pos 0 uInit (sliceMerkle p 0 3) cur0) 174
      (fun t res c =>
        t.pc = base + BitVec.ofNat 64 (4 * 204) ∧
        t.getReg .x18 = nodeLo0 res ∧ t.getReg .x19 = nodeLo1 res ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit res) ∧
        t.getReg .x23 = BitVec.ofNat 64 (uInit / 8) ∧
        RegsPreserved bvMkClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 174 ∧ c.cycles ≤ 576 ∧ c.blocks = 3 ∧ c.calls = 3) := by
  have hslice : sliceMerkle p 0 3 =
      [p.merkle ⟨0, by decide⟩, p.merkle ⟨1, by decide⟩, p.merkle ⟨2, by decide⟩] := by
    simp [sliceMerkle, List.range_succ, N_MERKLE_UNCARRY]
  rw [hslice]
  have hstep0 := bv_mk_iter_spec hcode hhmm hhnm hbase4 pos hpos p 0 uInit cur0 (by decide) hu s hsig hpc
    hx8 hx18 hx19 hx20 hx21 hx22 hx23 hx25
  have hcomp0 : bgsVerifyMerkleM pos 0 uInit [p.merkle ⟨0, by decide⟩, p.merkle ⟨1, by decide⟩, p.merkle ⟨2, by decide⟩] cur0 =
      (do let ans ← hQuery (wireBgsMerkle pos 0 (uInit / 2)
            (if uInit % 2 = 0 then cur0 else p.merkle ⟨0, by decide⟩)
            (if uInit % 2 = 0 then p.merkle ⟨0, by decide⟩ else cur0))
          pure (merkleNodeOf ans)) >>= fun cur1 =>
        (do let ans ← hQuery (wireBgsMerkle pos 1 (uInit / 2 / 2)
              (if uInit / 2 % 2 = 0 then cur1 else p.merkle ⟨1, by decide⟩)
              (if uInit / 2 % 2 = 0 then p.merkle ⟨1, by decide⟩ else cur1))
            pure (merkleNodeOf ans)) >>= fun cur2 =>
          (do let ans ← hQuery (wireBgsMerkle pos 2 (uInit / 2 / 2 / 2)
                (if uInit / 2 / 2 % 2 = 0 then cur2 else p.merkle ⟨2, by decide⟩)
                (if uInit / 2 / 2 % 2 = 0 then p.merkle ⟨2, by decide⟩ else cur2))
              pure (merkleNodeOf ans)) := by
    simp [bgsVerifyMerkleM, bind_assoc]
  rw [hcomp0]
  refine SimRun.bind_to hstep0 (k2 := 116) (fun u1 cur1 c0 hP0 _ => by
    obtain ⟨hu1pc, hu1_18, hu1_19, hu1_20, hu1_23, hu1_25, hreg0, hmem0, hst0, hcyc0, hblk0, hcal0⟩ := hP0
    simp only [show (0 + 1 : Nat) < 3 by decide, ↓reduceIte] at hu1pc
    have hsig1 : SigInMem u1 p := hsig.of_memEqOutside hmem0
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    have hstep1 := bv_mk_iter_spec hcode hhmm hhnm hbase4 pos hpos p 1 (uInit / 2) cur1 (by decide) (by omega)
      u1 hsig1 hu1pc (by rw [hreg0 .x8 (by decide), hx8]) hu1_18 hu1_19 hu1_20
      (by rw [hreg0 .x21 (by decide), hx21]) (by rw [hreg0 .x22 (by decide), hx22]) hu1_23 hu1_25
    refine SimRun.bind_to hstep1 (k2 := 58) (fun u2 cur2 c1 hP1 _ => by
      obtain ⟨hu2pc, hu2_18, hu2_19, hu2_20, hu2_23, hu2_25, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      simp only [show (1 + 1 : Nat) < 3 by decide, ↓reduceIte] at hu2pc
      have hsig2 : SigInMem u2 p := hsig1.of_memEqOutside hmem1
        (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
      have hstep2 := bv_mk_iter_spec hcode hhmm hhnm hbase4 pos hpos p 2 (uInit / 2 / 2) cur2 (by decide) (by omega)
        u2 hsig2 hu2pc (by rw [hreg1 .x8 (by decide), hreg0 .x8 (by decide), hx8]) hu2_18 hu2_19 hu2_20
        (by rw [hreg1 .x21 (by decide), hreg0 .x21 (by decide), hx21])
        (by rw [hreg1 .x22 (by decide), hreg0 .x22 (by decide), hx22]) hu2_23 hu2_25
      refine hstep2.conseq le_rfl ?_
      rintro t cur3 c2 ⟨htpc, h18, h19, h20, h23, _, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      simp only [show ¬((2 + 1 : Nat) < 3) by decide, ↓reduceIte] at htpc
      rw [show uInit / 2 / 2 / 2 = uInit / 8 by omega] at h23
      refine ⟨htpc, h18, h19, h20, h23,
        hreg0.trans (hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
        hmem0.trans (hmem1.trans hmem2), ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add]; omega))
      (by decide))
    (by decide)

/-! ### Prologue (`[0..20]`), Top-Pair (`[182..188], [220..237]`), Epilogue (`[238..252]`) -/

private def bvSave : List (BitVec 32) := sliceCode CODE_bgs_verify 0 14
shrincs_block bvSymSave := symRun {} bvSave 0x1000#64 20
private theorem bvIndepSave : allPcIndep bvSave = true := rfl
private theorem bvPresSave : regFilePreserved [.x2] bvSymSave.res.st.regs = true := rfl

private def bvInit : List (BitVec 32) := sliceCode CODE_bgs_verify 14 6
shrincs_block bvSymInit := symRun {} bvInit 0x1000#64 12
private theorem bvIndepInit : allPcIndep bvInit = true := rfl
private theorem bvMemInit : bvSymInit.res.st.mem = [] := rfl
private theorem bvPresInit : regFilePreserved [.x5, .x8, .x9, .x18, .x19, .x20] bvSymInit.res.st.regs = true := rfl

private def bvMkInit : List (BitVec 32) := sliceCode CODE_bgs_verify 168 6
shrincs_block bvSymMkInit := symRun {} bvMkInit 0x1000#64 12
private theorem bvIndepMkInit : allPcIndep bvMkInit = true := rfl
private theorem bvMemMkInit : bvSymMkInit.res.st.mem = [] := rfl
private theorem bvPresMkInit : regFilePreserved [.x5, .x21, .x22, .x23, .x25] bvSymMkInit.res.st.regs = true := rfl

private def bvTopChk : List (BitVec 32) := sliceCode CODE_bgs_verify 204 5
shrincs_block bvSymTopChk := symRun {} bvTopChk 0x1000#64 10
private theorem bvIndepTopChk : allPcIndep bvTopChk = true := rfl
private theorem bvMemTopChk : bvSymTopChk.res.st.mem = [] := rfl
private theorem bvPresTopChk : regFilePreserved [.x5, .x6, .x7, .x28] bvSymTopChk.res.st.regs = true := rfl

private def bvTopEven : List (BitVec 32) := sliceCode CODE_bgs_verify 209 7
shrincs_block bvSymTopEven := symRun {} bvTopEven 0x1000#64 12
private theorem bvIndepTopEven : allPcIndep bvTopEven = true := rfl
private theorem bvMemTopEven : bvSymTopEven.res.st.mem = [] := rfl
private theorem bvPresTopEven : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] bvSymTopEven.res.st.regs = true := rfl

private def bvTopOdd : List (BitVec 32) := sliceCode CODE_bgs_verify 216 6
shrincs_block bvSymTopOdd := symRun {} bvTopOdd 0x1000#64 12
private theorem bvIndepTopOdd : allPcIndep bvTopOdd = true := rfl
private theorem bvMemTopOdd : bvSymTopOdd.res.st.mem = [] := rfl
private theorem bvPresTopOdd : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] bvSymTopOdd.res.st.regs = true := rfl

private def bvRestore : List (BitVec 32) := sliceCode CODE_bgs_verify 222 14
shrincs_block bvSymRestore := symRun {} bvRestore 0x1000#64 20
private theorem bvIndepRestore : allPcIndep bvRestore = true := rfl
private theorem bvMemRestore : bvSymRestore.res.st.mem = [] := rfl
private theorem bvPresRestore :
    regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
      bvSymRestore.res.st.regs = true := rfl

private theorem bv_ret_insn : CODE_bgs_verify[236]? = some 0x00008067#32 := bv_insn_252

private theorem bv_save_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = base) (hx2 : s.getReg .x2 = sp) :
    let sp' := BitVec.ofNat 64 (sp.toNat - 144)
    ∃ u1 : MachineState,
      Steps image s 14 14 u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 14) ∧
      u1.getReg .x2 = sp' ∧
      (∀ r ≠ .x2, u1.getReg r = s.getReg r) ∧
      u1.getMem sp' = s.getReg .x1 ∧ u1.getMem (sp' + 8#64) = s.getReg .x8 ∧
      u1.getMem (sp' + 16#64) = s.getReg .x9 ∧ u1.getMem (sp' + 24#64) = s.getReg .x18 ∧
      u1.getMem (sp' + 32#64) = s.getReg .x19 ∧ u1.getMem (sp' + 40#64) = s.getReg .x20 ∧
      u1.getMem (sp' + 48#64) = s.getReg .x21 ∧ u1.getMem (sp' + 56#64) = s.getReg .x22 ∧
      u1.getMem (sp' + 64#64) = s.getReg .x23 ∧ u1.getMem (sp' + 72#64) = s.getReg .x24 ∧
      u1.getMem (sp' + 80#64) = s.getReg .x25 ∧ u1.getMem (sp' + 88#64) = s.getReg .x26 ∧
      u1.getMem (sp' + 96#64) = s.getReg .x27 ∧
      MemEqOutside [(sp.toNat - 144, sp.toNat - 40)] s u1 := by
  intro sp'
  have hsp'_toNat : sp'.toNat = sp.toNat - 144 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hoff : ∀ k < 104, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 144 + k := fun k hk => by
    rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_neg : ∀ k < 13, sp + BitVec.ofNat 64 (2 ^ 64 - (144 - 8 * k)) = sp' + BitVec.ofNat 64 (8 * k) := fun k hk =>
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hoff (8 * k) (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hneg0  : sp + 18446744073709551472#64 = sp' := by simpa using hsp_neg 0 (by decide)
  have hneg1  : sp + 18446744073709551480#64 = sp' + 8#64  := hsp_neg 1 (by decide)
  have hneg2  : sp + 18446744073709551488#64 = sp' + 16#64 := hsp_neg 2 (by decide)
  have hneg3  : sp + 18446744073709551496#64 = sp' + 24#64 := hsp_neg 3 (by decide)
  have hneg4  : sp + 18446744073709551504#64 = sp' + 32#64 := hsp_neg 4 (by decide)
  have hneg5  : sp + 18446744073709551512#64 = sp' + 40#64 := hsp_neg 5 (by decide)
  have hneg6  : sp + 18446744073709551520#64 = sp' + 48#64 := hsp_neg 6 (by decide)
  have hneg7  : sp + 18446744073709551528#64 = sp' + 56#64 := hsp_neg 7 (by decide)
  have hneg8  : sp + 18446744073709551536#64 = sp' + 64#64 := hsp_neg 8 (by decide)
  have hneg9  : sp + 18446744073709551544#64 = sp' + 72#64 := hsp_neg 9 (by decide)
  have hneg10 : sp + 18446744073709551552#64 = sp' + 80#64 := hsp_neg 10 (by decide)
  have hneg11 : sp + 18446744073709551560#64 = sp' + 88#64 := hsp_neg 11 (by decide)
  have hneg12 : sp + 18446744073709551568#64 = sp' + 96#64 := hsp_neg 12 (by decide)
  have hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hoff (8 * k) (by omega)]; omega)
  have hsub : CodeAt image base bvSave := by simpa [bvSave, sliceCode] using CodeAt.sub hcode 0 14 (by decide)
  have hst := symRun_reloc bvSymSave bvIndepSave hsub s hpc
    (by simp only [Result.obligs, bvSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
          show accessValid sp' 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u1 := bvSymSave.res.st.toState s _ with hu1
  have hne : ∀ a b : Nat, a < 104 → b < 104 → a ≠ b → sp' + BitVec.ofNat 64 a ≠ sp' + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq; have := congrArg BitVec.toNat heq; rw [hoff a ha, hoff b hb] at this; omega
  have hne0 : ∀ b : Nat, 0 < b → b < 104 → sp' ≠ sp' + BitVec.ofNat 64 b := fun b hb1 hb2 => by
    simpa using hne 0 b (by decide) hb2 (by omega)
  refine ⟨u1, Steps.of_eq hst (by simp [bvSymSave.res]) (by simp [bvSymSave.res]),
    by simp only [hu1, SymState.toState_pc, bvSymSave.res, E.eval]; exact bv_reloc_eq base _ _ rfl,
    by simp [hu1, bvSymSave.res, RegFile.get, E.eval, BinOp.eval, hx2, hneg0],
    fun r hr => SymState.regsPreserved bvPresSave s _ r (by simp [hr]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne0 96 (by decide) (by decide), hne0 88 (by decide) (by decide), hne0 80 (by decide) (by decide),
      hne0 72 (by decide) (by decide), hne0 64 (by decide) (by decide), hne0 56 (by decide) (by decide),
      hne0 48 (by decide) (by decide), hne0 40 (by decide) (by decide), hne0 32 (by decide) (by decide),
      hne0 24 (by decide) (by decide), hne0 16 (by decide) (by decide), hne0 8 (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 8 96 (by decide) (by decide) (by decide), hne 8 88 (by decide) (by decide) (by decide),
      hne 8 80 (by decide) (by decide) (by decide), hne 8 72 (by decide) (by decide) (by decide),
      hne 8 64 (by decide) (by decide) (by decide), hne 8 56 (by decide) (by decide) (by decide),
      hne 8 48 (by decide) (by decide) (by decide), hne 8 40 (by decide) (by decide) (by decide),
      hne 8 32 (by decide) (by decide) (by decide), hne 8 24 (by decide) (by decide) (by decide),
      hne 8 16 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 16 96 (by decide) (by decide) (by decide), hne 16 88 (by decide) (by decide) (by decide),
      hne 16 80 (by decide) (by decide) (by decide), hne 16 72 (by decide) (by decide) (by decide),
      hne 16 64 (by decide) (by decide) (by decide), hne 16 56 (by decide) (by decide) (by decide),
      hne 16 48 (by decide) (by decide) (by decide), hne 16 40 (by decide) (by decide) (by decide),
      hne 16 32 (by decide) (by decide) (by decide), hne 16 24 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 24 96 (by decide) (by decide) (by decide), hne 24 88 (by decide) (by decide) (by decide),
      hne 24 80 (by decide) (by decide) (by decide), hne 24 72 (by decide) (by decide) (by decide),
      hne 24 64 (by decide) (by decide) (by decide), hne 24 56 (by decide) (by decide) (by decide),
      hne 24 48 (by decide) (by decide) (by decide), hne 24 40 (by decide) (by decide) (by decide),
      hne 24 32 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 32 96 (by decide) (by decide) (by decide), hne 32 88 (by decide) (by decide) (by decide),
      hne 32 80 (by decide) (by decide) (by decide), hne 32 72 (by decide) (by decide) (by decide),
      hne 32 64 (by decide) (by decide) (by decide), hne 32 56 (by decide) (by decide) (by decide),
      hne 32 48 (by decide) (by decide) (by decide), hne 32 40 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 40 96 (by decide) (by decide) (by decide), hne 40 88 (by decide) (by decide) (by decide),
      hne 40 80 (by decide) (by decide) (by decide), hne 40 72 (by decide) (by decide) (by decide),
      hne 40 64 (by decide) (by decide) (by decide), hne 40 56 (by decide) (by decide) (by decide),
      hne 40 48 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 48 96 (by decide) (by decide) (by decide), hne 48 88 (by decide) (by decide) (by decide),
      hne 48 80 (by decide) (by decide) (by decide), hne 48 72 (by decide) (by decide) (by decide),
      hne 48 64 (by decide) (by decide) (by decide), hne 48 56 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 56 96 (by decide) (by decide) (by decide), hne 56 88 (by decide) (by decide) (by decide),
      hne 56 80 (by decide) (by decide) (by decide), hne 56 72 (by decide) (by decide) (by decide),
      hne 56 64 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 64 96 (by decide) (by decide) (by decide), hne 64 88 (by decide) (by decide) (by decide),
      hne 64 80 (by decide) (by decide) (by decide), hne 64 72 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 72 96 (by decide) (by decide) (by decide), hne 72 88 (by decide) (by decide) (by decide),
      hne 72 80 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 80 96 (by decide) (by decide) (by decide), hne 80 88 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12,
      hne 88 96 (by decide) (by decide) (by decide), ↓reduceIte]
  · simp only [hu1, SymState.toState_getMem, bvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
      hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12, ↓reduceIte]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [bvSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2,
         hneg0, hneg1, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, hneg8, hneg9, hneg10, hneg11, hneg12] at this
       try rw [hsp'_toNat] at this
       try rw [hoff _ (by decide)] at this
       omega)

/-! ### Top-level `bgsVerify_spec` (`CODE_bgs_verify` @ `0x2080`, 253 insns) -/

theorem bgsVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hucw : CodeAt image (base - 0xc40#64) CODE_unrank_cw)
    (hws : CodeAt image (base + 0x7ac#64) CODE_cw_wsearch_body)
    (hwj : ∀ u : MachineState, u.pc = (base + 0x7ac#64) + BitVec.ofNat 64 (4 * 23) → Steps image u 1 1 (u.setPC (base - 0xc40#64)))
    (hrc : CodeAt image (base - 0xd9c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xde4#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xe48#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xe18#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hpc : s.pc = base)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    SimRun image s (bgsVerifyFtsM gd p) 21000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x13 = nodeLo0 res.2 ∧ t.getReg .x14 = nodeLo1 res.2 ∧
        t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.2) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat - 144, sp.toNat)] s t ∧
        c.steps ≤ 21000 ∧ c.cycles ≤ 90300 ∧ c.blocks = 525 ∧ c.calls = 525) := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 ≤ sp.toNat at hspLo
  change sp.toNat ≤ RODATA_LO at hspHi
  set sp' := BitVec.ofNat 64 (sp.toNat - 144)
  have hsp'_toNat : sp'.toNat = sp.toNat - 144 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_toNat]; omega
  have hsp'Lo : 0x50000 - 144 ≤ sp'.toNat := by rw [hsp'_toNat]; omega
  have hsp'Hi : sp'.toNat + 144 ≤ RODATA_LO := by rw [hsp'_toNat]; unfold RODATA_LO at hspHi ⊢; omega
  -- `[0..13]` save
  obtain ⟨u1, hstSave, hu1pc, hu1_2, hu1_regs, hs1, hs8, hs9, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hmem1⟩ :=
    bv_save_spec hcode hsp8 hspLo hspHi s hpc rfl
  -- `[14..20]` init
  have hsubInit : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bvInit := by
    simpa [bvInit, sliceCode] using CodeAt.sub hcode 14 6 (by decide)
  have hstInit := symRun_reloc bvSymInit bvIndepInit hsubInit u1 hu1pc
    (by simp only [Result.obligs, bvSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, and_true])
  set u2 := bvSymInit.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [hu2, SymState.toState_pc, bvSymInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregInit : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20] u1 u2 := SymState.regsPreserved bvPresInit u1 _
  have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil bvMemInit u1 _
  have hmem2_s : MemEqOutside [(sp.toNat - 144, sp.toNat - 40)] s u2 := fun a ha => by rw [hmem2, hmem1 a ha]
  have hro2 : RodataAt u2 := hro.of_memEqOutside hmem2_s (by intro r hr; simp at hr; subst hr; omega)
  have hsig2 : SigInMem u2 p := hsig.of_memEqOutside hmem2_s
    (by intro r hr; simp at hr; subst hr; omega) (by intro r hr; simp at hr; subst hr; omega)
  have hd2 : DigestInMem u2 gd carryMsg := hd.of_memEqOutside hmem2_s (by intro r hr; simp at hr; subst hr; omega)
  have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 gd.posNat := by
    simp only [hu2, SymState.toState_getReg, bvSymInit.res, RegFile.get, E.eval, Addr.eval]
    rw [hmem1 _ (by intro r hr; simp at hr; subst hr; change (4320 : Nat) < _ ∨ _ ≤ 4320; omega)]; exact hd.pos
  -- 12 rounds (`bgsVerifyRoundsM gd p 12 0`)
  have hrounds := bv_rounds_loop_spec hcode hucw hws hwj hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi gd carryMsg p
    11 (by decide) 0#129 u2 hro2 hsig2 hd2 hu2pc (by rw [hregInit .x2 (by decide), hu1_2]) hu2_8
    (by simp [hu2, bvSymInit.res, RegFile.get, E.eval])
    (by simp [hu2, bvSymInit.res, RegFile.get, E.eval, nodeLo0])
    (by simp [hu2, bvSymInit.res, RegFile.get, E.eval, nodeLo1])
    (by simp [hu2, bvSymInit.res, RegFile.get, E.eval, nodeHiBit])
  have hstPre : Steps image s 20 20 u2 :=
    Steps.of_eq (hstSave.trans hstInit) (by simp [bvSymInit.res]) (by simp [bvSymInit.res])
  have hsimR := SimRun.steps_then hstPre hrounds
  -- Compose with `[182..188]` + `bv_mk_loop3_spec` + `[220..252]`
  have hsubMkI : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) bvMkInit := by
    simpa [bvMkInit, sliceCode] using CodeAt.sub hcode 168 6 (by decide)
  have hsubTopC : CodeAt image (base + BitVec.ofNat 64 (4 * 204)) bvTopChk := by
    simpa [bvTopChk, sliceCode] using CodeAt.sub hcode 204 5 (by decide)
  have hsubTopE : CodeAt image (base + BitVec.ofNat 64 (4 * 209)) bvTopEven := by
    simpa [bvTopEven, sliceCode] using CodeAt.sub hcode 209 7 (by decide)
  have hsubTopO : CodeAt image (base + BitVec.ofNat 64 (4 * 216)) bvTopOdd := by
    simpa [bvTopOdd, sliceCode] using CodeAt.sub hcode 216 6 (by decide)
  have hsubRes : CodeAt image (base + BitVec.ofNat 64 (4 * 222)) bvRestore := by
    simpa [bvRestore, sliceCode] using CodeAt.sub hcode 222 14 (by decide)
  have hcompFts : bgsVerifyFtsM gd p =
      bgsVerifyRoundsM gd p 12 0 >>= fun owner0Root =>
        bgsVerifyMerkleM gd.posNat 0 gd.uInit.val (sliceMerkle p 0 3) owner0Root >>= fun curM =>
          let topSib := p.merkle ⟨3, by decide⟩
          pure (if (gd.uInit.val / 8) % 2 = 0 then (curM, topSib) else (topSib, curM)) := by
    unfold bgsVerifyFtsM; rfl
  rw [hcompFts]
  refine SimRun.bind_to hsimR (k2 := 210) (fun u3 owner0Root c1 hP1 _ => by
    obtain ⟨c1', ⟨hu3pc, hu3_18, hu3_19, hu3_20, hregR, hmemR, hstR, hcycR, hblkR, hcalR⟩, _, hc1_eq⟩ := hP1
    have hmem3_s : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat - 144, sp.toNat)] s u3 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hmemR a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                      · exact h0
                      · exact h1
                      · rw [hsp'_toNat]; rcases h2 with h | h <;> omega),
          hmem2_s a (by intro r hr; simp at hr; subst hr; rcases h2 with h | h <;> omega)]
    have hstMkI := symRun_reloc bvSymMkInit bvIndepMkInit hsubMkI u3 hu3pc
      (by simp only [Result.obligs, bvSymMkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, and_true])
    set u4 := bvSymMkInit.res.st.toState u3 _ with hu4
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 174) := by
      simp only [hu4, SymState.toState_pc, bvSymMkInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregMkI : RegsPreserved [.x5, .x21, .x22, .x23, .x25] u3 u4 := SymState.regsPreserved bvPresMkInit u3 _
    have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil bvMemMkInit u3 _
    have hsig4 : SigInMem u4 p := hsig.of_memEqOutside (fun a ha => by rw [hmem4, hmem3_s a ha])
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
    have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 gd.uInit.val := by
      simp only [hu4, SymState.toState_getReg, bvSymMkInit.res, RegFile.get, E.eval, Addr.eval]
      rw [hmem3_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (change (4368 : Nat) < _ ∨ _ ≤ 4368; omega))]
      exact hd.uInit
    have hmk := bv_mk_loop3_spec hcode hhmm hhnm hbase4 gd.posNat (gd_pos_lt gd) p gd.uInit.val gd.uInit.isLt
      owner0Root u4 hsig4 hu4pc
      (by rw [hregMkI .x8 (by decide), hregR .x8 (by decide), hu2_8])
      (by rw [hregMkI .x18 (by decide), hu3_18]) (by rw [hregMkI .x19 (by decide), hu3_19])
      (by rw [hregMkI .x20 (by decide), hu3_20])
      (by simp [hu4, bvSymMkInit.res, RegFile.get, E.eval])
      (by simp [hu4, bvSymMkInit.res, RegFile.get, E.eval])
      hu4_23 (by simp [hu4, bvSymMkInit.res, RegFile.get, E.eval])
    have hstMkI7 : Steps image u3 6 6 u4 := Steps.of_eq hstMkI rfl rfl
    have hsimM := SimRun.steps_then hstMkI7 hmk
    refine SimRun.bind_to hsimM (k2 := 27) (fun u5 curM c2 hP2 _ => by
      obtain ⟨c2', ⟨hu5pc, hu5_18, hu5_19, hu5_20, hu5_23, hregM, hmemM, hstM, hcycM, hblkM, hcalM⟩, _, hc2_eq⟩ := hP2
      have hmem5_s : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat - 144, sp.toNat)] s u5 := fun a ha => by
        rw [hmemM a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hmem4, hmem3_s a ha]
      have hmem5_saved : ∀ a : Word, sp.toNat - 144 ≤ a.toNat → a.toNat < sp.toNat - 40 → u5.getMem a = u1.getMem a := fun a h1 h2 => by
        rw [hmemM a (by intro r hr; simp at hr; subst hr; omega), hmem4,
            hmemR a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                        · omega
                        · omega
                        · rw [hsp'_toNat]; omega), hmem2]
      have hu5_2 : u5.getReg .x2 = sp' := by
        rw [hregM .x2 (by decide), hregMkI .x2 (by decide), hregR .x2 (by decide), hregInit .x2 (by decide), hu1_2]
      have hu5_22 : u5.getReg .x22 = 0x30c0#64 := by
        rw [hregM .x22 (by decide)]; simp [hu4, bvSymMkInit.res, RegFile.get, E.eval]
      -- `[220..237]` top pair ordering
      set topSib := p.merkle ⟨3, by decide⟩
      set resPair : Node × Node := if (gd.uInit.val / 8) % 2 = 0 then (curM, topSib) else (topSib, curM)
      have htsNode : NodeAt u5 (0x30c0#64 + 96#64) topSib := by
        have hs := hsig.merkle ⟨3, by decide⟩
        have ha : (0x30c0#64 : Word) + 96#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + 3)) := by decide
        rw [ha]
        exact ⟨(hmem5_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (change (12576 : Nat) < _ ∨ _ ≤ 12576; omega))).trans hs.1,
               (hmem5_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (change (12584 : Nat) < _ ∨ _ ≤ 12584; omega))).trans hs.2.1,
               (hmem5_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (change (12592 : Nat) < _ ∨ _ ≤ 12592; omega))).trans hs.2.2⟩
      have hstTopC := symRun_reloc bvSymTopChk bvIndepTopChk hsubTopC u5 hu5pc
        (by simp only [Result.obligs, bvSymTopChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu5_22, and_true]; decide)
      set u5c := bvSymTopChk.res.st.toState u5 _ with hu5c
      have hregTC : RegsPreserved [.x5, .x6, .x7, .x28] u5 u5c := SymState.regsPreserved bvPresTopChk u5 _
      have hmemTC : ∀ a, u5c.getMem a = u5.getMem a := SymState.memEq_of_nil bvMemTopChk u5 _
      have hu5c_5 : u5c.getReg .x5 = nodeLo0 topSib := by
        simp only [hu5c, SymState.toState_getReg, bvSymTopChk.res, RegFile.get, E.eval, Addr.eval, hu5_22]
        exact htsNode.1
      have hu5c_6 : u5c.getReg .x6 = nodeLo1 topSib := by
        simp only [hu5c, SymState.toState_getReg, bvSymTopChk.res, RegFile.get, E.eval, Addr.eval, hu5_22]
        exact htsNode.2.1
      have hu5c_7 : u5c.getReg .x7 = BitVec.ofNat 64 (nodeHiBit topSib) := by
        simp only [hu5c, SymState.toState_getReg, bvSymTopChk.res, RegFile.get, E.eval, Addr.eval, hu5_22]
        exact htsNode.2.2
      have htop : ∃ u6 : MachineState, ∃ stT : Nat, stT ≤ 12 ∧ Steps image u5 stT stT u6 ∧
          u6.pc = base + BitVec.ofNat 64 (4 * 222) ∧
          u6.getReg .x10 = nodeLo0 resPair.1 ∧ u6.getReg .x11 = nodeLo1 resPair.1 ∧
          u6.getReg .x12 = BitVec.ofNat 64 (nodeHiBit resPair.1) ∧
          u6.getReg .x13 = nodeLo0 resPair.2 ∧ u6.getReg .x14 = nodeLo1 resPair.2 ∧
          u6.getReg .x15 = BitVec.ofNat 64 (nodeHiBit resPair.2) ∧
          RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28] u5 u6 ∧
          (∀ a, u6.getMem a = u5.getMem a) := by
        have hu8 : gd.uInit.val / 8 < 2 ^ 64 := by have := gd.uInit.isLt; unfold BGS_U at this; omega
        by_cases hev : (gd.uInit.val / 8) % 2 = 0
        · have hu5cpc : u5c.pc = base + BitVec.ofNat 64 (4 * 209) := by
            simp only [hu5c, SymState.toState_pc, bvSymTopChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              hu5_23, bv_ofNat_and1_eq0 _ hu8, hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstEv := symRun_reloc bvSymTopEven bvIndepTopEven hsubTopE u5c hu5cpc
            (by simp [Result.obligs, bvSymTopEven.res, Oblig.all])
          set u6 := bvSymTopEven.res.st.toState u5c _ with hu6
          refine ⟨u6, 12, le_rfl, Steps.of_eq (hstTopC.trans hstEv)
              (by simp [bvSymTopChk.res, bvSymTopEven.res]) (by simp [bvSymTopChk.res, bvSymTopEven.res]),
            by simp only [hu6, SymState.toState_pc, bvSymTopEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hregTC .x18 (by decide), hu5_18, resPair, hev],
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hregTC .x19 (by decide), hu5_19, resPair, hev],
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hregTC .x20 (by decide), hu5_20, resPair, hev],
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hu5c_5, resPair, hev],
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hu5c_6, resPair, hev],
            by simp [hu6, bvSymTopEven.res, RegFile.get, E.eval, hu5c_7, resPair, hev],
            (hregTC.mono (by decide)).trans ((SymState.regsPreserved bvPresTopEven u5c _).mono (by decide))
              (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil bvMemTopEven, hmemTC]⟩
        · have hu5cpc : u5c.pc = base + BitVec.ofNat 64 (4 * 216) := by
            simp only [hu5c, SymState.toState_pc, bvSymTopChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
              hu5_23, bv_ofNat_and1_eq0 _ hu8, hev, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hstOd := symRun_reloc bvSymTopOdd bvIndepTopOdd hsubTopO u5c hu5cpc
            (by simp [Result.obligs, bvSymTopOdd.res, Oblig.all])
          set u6 := bvSymTopOdd.res.st.toState u5c _ with hu6
          refine ⟨u6, 11, by decide, Steps.of_eq (hstTopC.trans hstOd)
              (by simp [bvSymTopChk.res, bvSymTopOdd.res]) (by simp [bvSymTopChk.res, bvSymTopOdd.res]),
            by simp only [hu6, SymState.toState_pc, bvSymTopOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hu5c_5, resPair, hev],
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hu5c_6, resPair, hev],
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hu5c_7, resPair, hev],
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hregTC .x18 (by decide), hu5_18, resPair, hev],
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hregTC .x19 (by decide), hu5_19, resPair, hev],
            by simp [hu6, bvSymTopOdd.res, RegFile.get, E.eval, hregTC .x20 (by decide), hu5_20, resPair, hev],
            (hregTC.mono (by decide)).trans ((SymState.regsPreserved bvPresTopOdd u5c _).mono (by decide))
              (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil bvMemTopOdd, hmemTC]⟩
      obtain ⟨u6, stT, hstT_le, hstT, hu6pc, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_15, hregT, hmemT⟩ := htop
      -- `[238..252]` restore + ret
      have hoff : ∀ k < 104, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 144 + k := fun k hk => by
        rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
      have hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
        accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
          (by rw [hoff (8 * k) (by omega)]; omega)
      have hstRes := symRun_reloc bvSymRestore bvIndepRestore hsubRes u6 hu6pc
        (by simp only [Result.obligs, bvSymRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregT .x2 (by decide), hu5_2, BitVec.add_zero,
              show accessValid sp' 8 = true by simpa using hval 0 (by decide),
              hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
              hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
              hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
      set u7 := bvSymRestore.res.st.toState u6 _ with hu7
      have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 236) := by
        simp only [hu7, SymState.toState_pc, bvSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hret := Steps.of_ret hcode 236 bv_ret_insn u7 hu7pc
      set t := u7.setPC (u7.getReg .x1 &&& ~~~1#64) with ht
      have hld : ∀ k < 13, u6.getMem (sp' + BitVec.ofNat 64 (8 * k)) = u1.getMem (sp' + BitVec.ofNat 64 (8 * k)) := fun k hk => by
        rw [hmemT, hmem5_saved _ (by rw [hoff (8 * k) (by omega)]; omega) (by rw [hoff (8 * k) (by omega)]; omega)]
      have hu7_ra : u7.getReg .x1 = s.getReg .x1 := by
        simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval,
          hregT .x2 (by decide), hu5_2, BitVec.add_zero]
        exact (show u6.getMem sp' = u1.getMem sp' by simpa using hld 0 (by decide)).trans hs1
      have hstFin : Steps image u5 (stT + 15) (stT + 15) t :=
        Steps.of_eq (hstT.trans (hstRes.trans hret)) (by simp [bvSymRestore.res]) (by simp [bvSymRestore.res])
      refine (SimRun.of_steps_val resPair hstFin).conseq (by omega) ?_
      rintro t' rp' c3 ⟨rfl, rfl, rfl⟩ _
      have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u6 u7 :=
        SymState.regsPreserved bvPresRestore u6 _
      refine ⟨by rw [ht, hu7_ra]; rfl,
        by rw [ht, MachineState.getReg_setPC, hregRes .x10 (by decide), hu6_10],
        by rw [ht, MachineState.getReg_setPC, hregRes .x11 (by decide), hu6_11],
        by rw [ht, MachineState.getReg_setPC, hregRes .x12 (by decide), hu6_12],
        by rw [ht, MachineState.getReg_setPC, hregRes .x13 (by decide), hu6_13],
        by rw [ht, MachineState.getReg_setPC, hregRes .x14 (by decide), hu6_14],
        by rw [ht, MachineState.getReg_setPC, hregRes .x15 (by decide), hu6_15],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr; rw [ht, MachineState.getReg_setPC]
        by_cases hr2 : r = .x2
        · subst hr2; simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, BinOp.eval,
            hregT .x2 (by decide), hu5_2]
          exact bv_sub_add_cancel_nat (by omega)
        · by_cases hrs : r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
            rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 1 (by decide)).trans hs8
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 2 (by decide)).trans hs9
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 3 (by decide)).trans hs18
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 4 (by decide)).trans hs19
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 5 (by decide)).trans hs20
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 6 (by decide)).trans hs21
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 7 (by decide)).trans hs22
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 8 (by decide)).trans hs23
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 9 (by decide)).trans hs24
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 10 (by decide)).trans hs25
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 11 (by decide)).trans hs26
            · simp only [hu7, SymState.toState_getReg, bvSymRestore.res, RegFile.get, E.eval, Addr.eval, hregT .x2 (by decide), hu5_2]; exact (hld 12 (by decide)).trans hs27
          · have hnotR : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) := by
              intro h; simp at h; rcases h with rfl | rfl | h
              · exact hr (by decide)
              · exact hr2 rfl
              · exact hrs (by simp [h])
            rw [hregRes r hnotR,
                hregT r (by intro h; apply hr; simp [callerClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hregM r (by intro h; simp [bvMkClob] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hr (by decide) | exact hrs (by decide)),
                hregMkI r (by intro h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact hr (by decide) | exact hrs (by decide)),
                hregR r (by intro h; simp [bvRoundClob] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hr (by decide) | exact hrs (by decide)),
                hregInit r (by intro h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hr (by decide) | exact hrs (by decide)),
                hu1_regs r hr2]
      · intro a ha; rw [ht, MachineState.getMem_setPC, SymState.memEq_of_nil bvMemRestore, hmemT, hmem5_s a ha]
      · have hov12 : bgsRoundsOv (11 + 1) = 10758 := bgsRoundsOv_12
        have hbl12 : bgsRoundsBlks (11 + 1) = 522 := bgsRoundsBlks_12
        simp only [hc1_eq, hc2_eq, ExecCost.add, ExecCost.zero, hov12, hbl12] at hstR ⊢
        clear * - hstR hstM hstT_le; omega
      · have hov12 : bgsRoundsOv (11 + 1) = 10758 := bgsRoundsOv_12
        have hbl12 : bgsRoundsBlks (11 + 1) = 522 := bgsRoundsBlks_12
        simp only [hc1_eq, hc2_eq, ExecCost.add, ExecCost.zero, hov12, hbl12] at hcycR ⊢
        clear * - hcycR hcycM hstT_le; omega
      · have hbl12 : bgsRoundsBlks (11 + 1) = 522 := bgsRoundsBlks_12
        simp only [hc1_eq, hc2_eq, ExecCost.add, ExecCost.zero, hblkR, hblkM, hbl12]
      · have hbl12 : bgsRoundsBlks (11 + 1) = 522 := bgsRoundsBlks_12
        simp only [hc1_eq, hc2_eq, ExecCost.add, ExecCost.zero, hcalR, hcalM, hbl12])
      (by omega))
    (by show 20 + (bgsRoundsOv 12 + 19 * bgsRoundsBlks 12) + 210 ≤ 21000
        simp only [bgsRoundsOv_12, bgsRoundsBlks_12]; decide)

end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
