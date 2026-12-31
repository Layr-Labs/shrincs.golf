import ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.RepSpecs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
private theorem shl_shr_24 (x : Word) : ((x <<< 24) >>> 24).toNat = x.toNat % 2 ^ 40 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 64 = 2 ^ 40 * 2 ^ 24 by rw [← pow_add], Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by positivity)]
private theorem rep_hdr_arith (B k M : Nat) (hB : B < 2 ^ 33) (hB2 : k < 8) (hM : M < 2 ^ 24) :
    (((k * 256 + B + M * 2 ^ 40) % 2 ^ 64 + 1024) % 2 ^ 64 + 1024) % 2 ^ 64 % 2 ^ 40 = (k + 8) * 256 + B := by
  omega
theorem packHdr0_rep (kind layer idx1 idx2 m : Nat) (hk : kind < 8) :
    ((packHdr0 0 kind layer idx1 idx2 0 m + 1024#64 + 1024#64) <<< 24) >>> 24 =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 := ⟨_, rfl⟩
  have hB : B < 2 ^ 33 := by
    have h1 : layer % 16 < 16 := Nat.mod_lt _ (by decide)
    have h2 : idx1 % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have h3 : idx2 % 32 < 32 := Nat.mod_lt _ (by decide)
    omega
  have hM : m % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have hl : packHdr0 0 kind layer idx1 idx2 0 m = BitVec.ofNat 64 (kind * 256 + B + (m % 2 ^ 24) * 2 ^ 40) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (show kind < 16 by omega), hBdef]
    simp only [Nat.zero_mod]; ring
  have hr : packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 = BitVec.ofNat 64 ((kind + 8) * 256 + B) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (show kind + KIND_REP < 16 by unfold KIND_REP; omega), hBdef]
    simp only [TAG_CIRCUIT, KIND_REP, Nat.zero_mod]; ring
  apply BitVec.eq_of_toNat_eq
  rw [shl_shr_24, hl, hr, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  generalize m % 2 ^ 24 = M at *
  rw [show 1024 % 2 ^ 64 = 1024 from rfl, rep_hdr_arith B kind M hB hk hM]
  exact (Nat.mod_eq_of_lt (by omega)).symm
private def rhBlk : List (BitVec 32) := CODE_rep_nodem.take 18
private def rrBlk : List (BitVec 32) := (CODE_rep_nodem.drop 19).take 1
shrincs_block rhSym := symRun { noAlias := true } rhBlk 0x1000#64 30
shrincs_block rrSym := symRun {} rrBlk 0x1000#64 20
private theorem rhIndep : allPcIndep rhBlk = true := rfl
private theorem rrIndep : allPcIndep rrBlk = true := rfl
private theorem rhPres : regFilePreserved houtNodeC1Clob rhSym.res.st.regs = true := rfl
private theorem rrPres : regFilePreserved houtNodeC1Clob rrSym.res.st.regs = true := rfl
private theorem rrMemNil : rrSym.res.st.mem = [] := rfl
def repRange (buf : Word) : List (Nat × Nat) := [(buf.toNat, buf.toNat + 64), (0x1040, 0x1060)]
theorem repNodeM_spec {image : Image} {base : Word} (hc : RepAt image base)
    (s : MachineState) (hpc : s.pc = base) (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 33
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved houtNodeC1Clob s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨33, 35 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image base rhBlk := by simpa [rhBlk] using CodeAt.sub hc.body 0 18 (by decide)
  have hobl1 : rhSym.res.obligs s := by
    rcases hbuf with rfl | rfl <;>
      simp [Result.obligs, rhSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha0, ha2, ADDR_HBUF, ADDR_WBUF,
        ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
  have hst1 := symRun_reloc rhSym rhIndep hsub s hpc hobl1
  set w := rhSym.res.st.toState s (rhSym.res.pc.eval s + (base - 0x1000#64)) with hw
  have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hw, SymState.toState_pc, rhSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hrw : RegsPreserved houtNodeC1Clob s w := SymState.regsPreserved rhPres s _
  have hw5 : w.getReg .x5 = 0#64 := by simp [hw, rhSym.res, RegFile.get, E.eval]
  have hw10 : w.getReg .x10 = buf := by simp [hw, rhSym.res, RegFile.get, E.eval, ha0]
  have hw11 : w.getReg .x11 = 64#64 := by simp [hw, rhSym.res, RegFile.get, E.eval]
  have hw12 : w.getReg .x12 = ADDR_HOUT := by simp [hw, rhSym.res, RegFile.get, E.eval, ha2]
  have hhdr : ((packHdr0 0 kind layer idx1 idx2 0 m) <<< 24 + 34359738368#64) >>> 24 =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 := by
    rw [← packHdr0_rep kind layer idx1 idx2 m hk, BitVec.add_assoc, BitVec.shiftLeft_add_distrib]; rfl
  have hf_ec : fetch image w = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.body 18 0x00000073#32 rfl w hwpc, decode_ecall]
  have hbal : buf.toNat % 8 = 0 ∧ buf.toNat + 64 ≤ MEMORY_BYTES ∧ buf.toNat + 64 < 2 ^ 64 := by
    rcases hbuf with rfl | rfl <;> decide
  have hva : hashArgumentsValid w = true :=
    hashArgumentsValid_of w buf ADDR_HOUT 1 hw10 hw11 hw12 le_rfl hbal.1 hbal.2.1 (by decide) (by decide)
  have hq : hashInput w = wireRep kind layer word1 idx1 idx2 0 x := by
    unfold wireRep
    apply hashInput_eq_mkQuery w buf 1 le_rfl _ hw10 hw11 hbal.1 hbal.2.2
    have hwM : w.getMem buf = packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 ∧
        w.getMem (buf + 8#64) = BitVec.ofNat 64 word1 ∧
        w.getMem (buf + 16#64) = x.extractLsb' 0 64 ∧ w.getMem (buf + 24#64) = x.extractLsb' 64 64 ∧
        w.getMem (buf + 32#64) = x.extractLsb' 128 64 ∧ w.getMem (buf + 40#64) = x.extractLsb' 192 64 ∧
        w.getMem (buf + 48#64) = 0#64 ∧ w.getMem (buf + 56#64) = 0#64 := by
      rw [← hhdr, ← hb0, ← hb8, ← hm0, ← hm8, ← hm16, ← hm24]
      rcases hbuf with rfl | rfl <;>
        simp [hw, rhSym.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha2,
          ADDR_HBUF, ADDR_WBUF, ADDR_HOUT]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hwM
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
  have hhash := SimRun.of_hash hf_ec hw5 hva hq
  obtain ⟨hb, hred, hjmp⟩ := hc.red
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps_var (M := 14)
    (Q := fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved houtNodeC1Clob s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨33, 35 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) (by
      rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      have hwo := writeHash_getMem_words w ans
      rw [hw12] at hwo
      set z := writeHash w ans with hz
      have hzpc : z.pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [hz, writeHash_pc, hwpc, BitVec.add_assoc]; rfl
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) rrBlk := CodeAt.sub hc.body 19 1 (by decide)
      have hobl2 : rrSym.res.obligs z := by simp [Result.obligs, rrSym.res, Oblig.all]
      have hst2 := symRun_reloc rrSym rrIndep hsub2 z hzpc hobl2
      set u := rrSym.res.st.toState z (rrSym.res.pc.eval z + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hu
      have hupc : u.pc = base + 80#64 := by
        simp only [hu, SymState.toState_pc, rrSym.res, E.eval]
        rw [bv_reloc_eq (base + BitVec.ofNat 64 (4 * 19)) 4100#64 4#64 rfl, BitVec.add_assoc]; rfl
      have hu7 : u.getReg .x7 = BitVec.ofNat 64 (mHi 1) := by
        simp only [hu, SymState.toState_getReg, rrSym.res, RegFile.get, E.eval]; rfl
      have hum : ∀ a, u.getMem a = z.getMem a := fun a => SymState.memEq_of_nil rrMemNil z _ a
      obtain ⟨off, hfj, htgt⟩ := hjmp u hupc
      have hst3 := MemPreds.Steps.of_j hfj
      set v := u.setPC (u.pc + signExtend21 off) with hv
      have hvm : ∀ a, v.getMem a = z.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, hum]
      have hvr : ∀ r, v.getReg r = u.getReg r := fun r => by rw [hv, MachineState.getReg_setPC]
      have hrsz : RegsPreserved houtNodeC1Clob s z := fun r hr => by
        rw [hz, writeHash_getReg]; exact hrw r hr
      have hrzu : RegsPreserved houtNodeC1Clob z u := SymState.regsPreserved rrPres z _
      have hrsu : RegsPreserved houtNodeC1Clob s u := hrsz.trans hrzu (fun _ h => h) (fun _ h => h)
      obtain ⟨y, hst4, hypc, h10, h11, h12, hyr, hym⟩ := houtMod_spec hred v htgt 1 ((hvr _).trans hu7) ans
        ((hvm _).trans hwo.1) ((hvm _).trans hwo.2.1) ((hvm _).trans hwo.2.2.1)
      refine ⟨14, 17, y, le_rfl, Steps.of_eq ((hst2.trans hst3).trans hst4) rfl rfl, ?_, h10, h11, h12, ?_, ?_, ?_⟩
      · rw [hypc, hvr, hrsu .x1 (by decide)]
      · intro r hr; rw [hyr r hr, hvr]; exact hrsu r hr
      · intro a ha
        have hA := ha (buf.toNat, buf.toNat + 64) (by simp [repRange])
        have hB := ha (0x1040, 0x1060) (by simp [repRange])
        rw [hym, hvm, hz,
          writeHash_getMem_ne w ans a (by rw [hw12]; rintro rfl; revert hB; decide)
          (by rw [hw12]; rintro rfl; revert hB; decide) (by rw [hw12]; rintro rfl; revert hB; decide)
          (by rw [hw12]; rintro rfl; revert hB; decide)]
        have hne : ∀ k : Nat, k < 64 → a ≠ buf + BitVec.ofNat 64 k := by
          intro k hk heq
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
        rw [hw, SymState.toState_getMem]
        apply memEval_eq_of_ne
        intro kv hkv
        simp only [rhSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Addr.eval, E.eval, ha0] <;> exact hne _ (by decide)
      · simp [ExecCost.add, rhSym.res]; decide)
  exact hcomb.conseq (by decide) (fun _ _ _ h _ => h)
def secondM (e : Nat) (q : BitVec 256 → Query) (x : BitVec 256) : OracleComp HashSpec (BitVec 256) :=
  if e = 1 then hQuery (q x) else pure x
end ShrincsGolfCandidate.S2795.Machine.RepSpecs
