import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
import ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
import ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
import ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# RV64IM verification proof for `submission.run .verify` (`S = 2,889 B`, `C = 577,800`)

Top-level lockstep simulation (`verify_execSim`) of
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` against
`Scheme.verifyIdeal input`, and the `Certificate` verification requirements derived from it:
`verify_output`, `verify_compressions`, `verify_calls`, `verify_cycles` (`≤ 577,800 = 2,889 · 200`),
`verify_compressionLimit` and `verify_termination` (`< CYCLE_LIMIT`).
The sharper `verify_execSim_tight` / `verify_cycles_tight` give `≤ VERIFY_CYCLES_MAX = 513,864` cycles.

`_start` (`VerTree.verifyTopCode`, 339 words) is covered as follows:

| words | code | proof |
|---|---|---|
| `0..2` | `call init_tables`, `call bgs_build_dp`, `call unpack_sig` | `initTables_spec`, `bgsBuildDp_spec`, `SigUnpack.unpackSig_spec_bytes` |
| `3` | `bnez a0, ver_fail` | `decodeSig sig = none` ↔ `a0 = 1` |
| `4..26` | `li a0, 12; call read_sig_node`, the `H_msg` block in `HBUF`, `ecall` | `readSigNode_narr` (`NARR[12] = R`), `SimRun.of_hash` on `wireHMsg p.r msg` |
| `27..28` | `call bgs_check_hmsg; beqz a0, ver_fail` | `bgsCheckHMsgVerify_spec`, `decodeHMsgCarry_isSome_iff_gateOk` |
| `29..34` | `a2 = pay; a0 = 173; a1 = Q_MSG; call muladd_128_check; beqz a0, ver_fail` | `CarryVerify.mulAdd128Check_spec` (`spliceNode`, `p'`) |
| `35` | `call bgs_extract_ranks` | `bgsExtractRanks_spec` |
| `36..255` | BGS FTS | `BgsVerify.verBgsFts_spec` |
| `256..325` | HT loop | `VerHtLoop.verHt_spec` |
| `326..335` | PK check, `ecall` (accept) | `verify_phase_pk` |
| `336..338` | `ver_fail` | `verFail_simRun` |
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
open ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
open ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 1: Addresses, invariants and small helpers
    ============================================================================ -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = TP idx) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

/-- Initial `sp` (`= dataBase verifyImage = WOTS_DP_BASE = DATA_LO`). -/
private def SP_INIT : Word := WOTS_DP_BASE

private theorem spOK_init : SpOK SP_INIT := by unfold SpOK SP_INIT; decide

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

/-- Halting post-condition: at an `ecall` with `t0 = 1` whose `a0` encodes the ideal output. -/
private def HaltOut (t : MachineState) (o : Option Unit) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  (if t.getReg .x10 = 0#64 then some () else none) = o

/-- All memory words below `0x1000` (`pk`, `msg`, `sig`) are unchanged from `s₀`. -/
private def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.of_memEq {s₀ s t : MachineState} (h : InputsIntact s₀ s)
    (hm : ∀ a, t.getMem a = s.getMem a) : InputsIntact s₀ t :=
  fun a ha => (hm a).trans (h a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem jal_ra (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).getReg .x1 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem jal_pc (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).pc = p := rfl

private theorem jal_getReg (s : MachineState) (v p : Word) (r : Reg) (hr : r ∉ [Reg.x1]) :
    ((s.setReg .x1 v).setPC p).getReg r = s.getReg r := regs_jal s v p r hr

/-- The `H_msg` answer at `DIG[0..32)`. -/
private def DigValid (ans : BitVec 256) (s : MachineState) : Prop :=
  s.getMem ADDR_DIG = hMsgW0 ans ∧ s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans ∧
  s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans ∧ s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans

private theorem DigValid.of_memEq {ans : BitVec 256} {s t : MachineState} (h : DigValid ans s)
    (hm : ∀ a, t.getMem a = s.getMem a) : DigValid ans t := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨(hm _).trans h0, (hm _).trans h1, (hm _).trans h2, (hm _).trans h3⟩

private theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {ans : BitVec 256}
    {s t : MachineState} (h : DigValid ans s) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid ans t := by
  have hw : ∀ k : Nat, k < 32 → t.getMem (BitVec.ofNat 64 (0x1240 + k)) = s.getMem (BitVec.ofNat 64 (0x1240 + k)) :=
    fun k hk => hm _ (fun rng hrng => by
      rw [bv_ofNat_toNat_small (by omega)]
      rcases hdisj rng hrng with h | h <;> omega)
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ADDR_DIG = BitVec.ofNat 64 (0x1240 + 0) from rfl, hw 0 (by decide)]; exact h0
  · rw [show ADDR_DIG + 8#64 = BitVec.ofNat 64 (0x1240 + 8) from rfl, hw 8 (by decide)]; exact h1
  · rw [show ADDR_DIG + 16#64 = BitVec.ofNat 64 (0x1240 + 16) from rfl, hw 16 (by decide)]; exact h2
  · rw [show ADDR_DIG + 24#64 = BitVec.ofNat 64 (0x1240 + 24) from rfl, hw 24 (by decide)]; exact h3

private theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

private theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400 ∨ 0x1600 ≤ rng.1) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (64 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

private theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

private theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

private theorem htParams_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t :=
  VerHtLoop.htParams_of_memEqOutside (ranges := []) h (fun a _ => hm a) (fun _ h => by simp at h)

private theorem ranks_of_memEq {ans : BitVec 256} {s t : MachineState} (h : RanksAt ans s)
    (hm : ∀ a, t.getMem a = s.getMem a) : RanksAt ans t := fun idx => by
  unfold MachineState.getHalfword; rw [hm]; exact h idx

/-- `pkRootOf r = pk` iff both 64-bit halves agree. -/
private theorem pkRootOf_eq_iff (r : BitVec 256) (pk : PublicKey) :
    pkRootOf r = pk ↔ r.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ r.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
  unfold pkRootOf
  constructor
  · intro h; subst h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega, show 64 + i < 128 by omega])
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [BitVec.getLsbD_extractLsb', h64, hi] using hb
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      simpa [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi] using hb

/-- The wire `R` node `R.setWidth 129` in registers is the `H_msg` pair `(R[0..64), R[64..97))`. -/
private theorem rVal_hmsg_regs (r : RVal) :
    nodeLo0 (r.setWidth 129) = r.extractLsb' 0 64 ∧
    nodeLo1 (r.setWidth 129) = (r.extractLsb' 64 33).setWidth 64 ∧
    BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) = 0#64 := by
  have hr : r.toNat = rPair (r.toNat % 2 ^ 64) (r.toNat / 2 ^ 64) := by
    unfold rPair; exact (Nat.mod_add_div _ _).symm
  have hlo : r.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : r.toNat / 2 ^ 64 < 2 ^ 33 := by
    have h := r.isLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_of_lt_of_le h (by decide))
  obtain ⟨a0, a1, a2⟩ := rPair_regs r _ _ hr hlo hhi
  obtain ⟨b0, b1⟩ := rPair_hmsg r _ _ hr hlo hhi
  exact ⟨a0.trans b0.symm, a1.trans b1.symm, a2⟩

/-- `htMaxCtr l < 2^24`: the four HT counter ranges (`1,114,882` / `1,101,883`). -/
private theorem htMaxCtr_lt_nat (l : Nat) (hl : l < 4) : 0 < htMaxCtr l ∧ htMaxCtr l ≤ 2 ^ 24 := by
  interval_cases l <;> decide

private theorem htMaxCtr_lt (l : Fin D_LAYERS) : 0 < htMaxCtr l.val ∧ htMaxCtr l.val ≤ 2 ^ 24 :=
  htMaxCtr_lt_nat l.val l.isLt

private theorem ctrsHt_lt {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p)
    (l : Fin D_LAYERS) : p.ctrsHt l < 2 ^ 24 := by
  rw [(decodeSig_wire h).2.2 l]
  exact lt_of_lt_of_le (Nat.mod_lt _ (htMaxCtr_lt l).1) (htMaxCtr_lt l).2

private theorem ctrW_eq (l : Nat) : ctrW l = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
  unfold ctrW; congr 1; omega

/-! ============================================================================
    SECTION 2: Initial State Memory Layout (`initialState submission .verify`)
    ============================================================================ -/

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    initialState submission .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords WOTS_DP_BASE WotsDpData.data2889).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  rw [dataBase_verify, verifyImage_data]
  rfl

/-- The D180 select table is loaded at `SEL_BASE = dataBase verifyImage`; the inputs sit below it. -/
private theorem initialState_verify_sel (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SelTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine SelTableAt.setReg ?_ _ _
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, S_BYTES, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, SEL_LO])
  exact SelTableAt.of_writeBytesAsWords_data2889 _

/-- The `decode_wots` DP table is loaded at `WOTS_DP_BASE = DATA_LO`; the inputs sit below it. -/
private theorem initialState_verify_wdp (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    WotsDpTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine WotsDpTableAt.setReg ?_ _ _
  refine WotsDpTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, S_BYTES, DATA_LO])
  refine WotsDpTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, DATA_LO])
  refine WotsDpTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, DATA_LO])
  exact WotsDpTableAt.of_writeBytesAsWords_data2889 _

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SigBytesAt (initialState submission .verify (msg, pk, sig)) sig := by
  intro i hi
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `_start` (words `3..28`, `316..328`)
    ============================================================================ -/

private def vrBlkPadChk : List (BitVec 32) := (verifyTopCode.drop 3).take 1
private def vrBlkRIdx   : List (BitVec 32) := (verifyTopCode.drop 4).take 1
private def vrBlkHMsg   : List (BitVec 32) := (verifyTopCode.drop 6).take 20
private def vrBlkHMsgChk : List (BitVec 32) := (verifyTopCode.drop 28).take 1
private def vrBlkHMsgMa  : List (BitVec 32) := (verifyTopCode.drop 29).take 4
private def vrBlkHMsgMaChk : List (BitVec 32) := (verifyTopCode.drop 34).take 1
private def vrBlkPk0    : List (BitVec 32) := (verifyTopCode.drop 326).take 4
private def vrBlkPk1    : List (BitVec 32) := (verifyTopCode.drop 330).take 3
private def vrBlkOk     : List (BitVec 32) := (verifyTopCode.drop 333).take 2
private def vrBlkFail   : List (BitVec 32) := (verifyTopCode.drop 336).take 2

shrincs_block vrSymPadChk  := symRun {} vrBlkPadChk  0x1000#64 8
shrincs_block vrSymRIdx    := symRun {} vrBlkRIdx    0x1000#64 8
shrincs_block vrSymHMsg    := symRun {} vrBlkHMsg    0x1000#64 28
shrincs_block vrSymHMsgChk := symRun {} vrBlkHMsgChk 0x1000#64 8
shrincs_block vrSymHMsgMa  := symRun {} vrBlkHMsgMa  0x1000#64 8
shrincs_block vrSymHMsgMaChk := symRun {} vrBlkHMsgMaChk 0x1000#64 8
shrincs_block vrSymPk0     := symRun {} vrBlkPk0     0x1000#64 10
shrincs_block vrSymPk1     := symRun {} vrBlkPk1     0x1000#64 8
shrincs_block vrSymOk      := symRun {} vrBlkOk      0x1000#64 8
shrincs_block vrSymFail    := symRun {} vrBlkFail    0x1000#64 8

private theorem vrIndepPadChk  : allPcIndep vrBlkPadChk  = true := rfl
private theorem vrIndepRIdx    : allPcIndep vrBlkRIdx    = true := rfl
private theorem vrIndepHMsg    : allPcIndep vrBlkHMsg    = true := rfl
private theorem vrIndepHMsgChk : allPcIndep vrBlkHMsgChk = true := rfl
private theorem vrIndepHMsgMa  : allPcIndep vrBlkHMsgMa  = true := rfl
private theorem vrIndepHMsgMaChk : allPcIndep vrBlkHMsgMaChk = true := rfl
private theorem vrIndepPk0     : allPcIndep vrBlkPk0     = true := rfl
private theorem vrIndepPk1     : allPcIndep vrBlkPk1     = true := rfl
private theorem vrIndepOk      : allPcIndep vrBlkOk      = true := rfl
private theorem vrIndepFail    : allPcIndep vrBlkFail    = true := rfl

private theorem vrPresPadChk  : regFilePreserved [] vrSymPadChk.res.st.regs = true := rfl
private theorem vrPresRIdx    : regFilePreserved [.x10] vrSymRIdx.res.st.regs = true := rfl
private theorem vrPresHMsg    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] vrSymHMsg.res.st.regs = true := rfl
private theorem vrPresHMsgChk : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresHMsgMa  : regFilePreserved [.x10, .x11, .x12] vrSymHMsgMa.res.st.regs = true := rfl
private theorem vrPresHMsgMaChk : regFilePreserved [] vrSymHMsgMaChk.res.st.regs = true := rfl
private theorem vrPresPk0     : regFilePreserved [.x5, .x6, .x7] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1     : regFilePreserved [.x5, .x7] vrSymPk1.res.st.regs = true := rfl

private theorem vrMemNilPadChk  : vrSymPadChk.res.st.mem = [] := rfl
private theorem vrMemNilRIdx    : vrSymRIdx.res.st.mem = [] := rfl
private theorem vrMemNilHMsgChk : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilHMsgMa  : vrSymHMsgMa.res.st.mem = [] := rfl
private theorem vrMemNilHMsgMaChk : vrSymHMsgMaChk.res.st.mem = [] := rfl
private theorem vrMemNilPk0     : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1     : vrSymPk1.res.st.mem = [] := rfl

private theorem vrCallIT : ∀ s : MachineState, s.pc = TP 0 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables) :=
  Steps.of_jal_ra_code codeAt_verifyTop 0 0x54c000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallDp : ∀ s : MachineState, s.pc = TP 1 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_bgs_build_dp) :=
  Steps.of_jal_ra_code codeAt_verifyTop 1 0x10d000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallUs : ∀ s : MachineState, s.pc = TP 2 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig) :=
  Steps.of_jal_ra_code codeAt_verifyTop 2 0x2fc010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 5 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 5 0x00c010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallChk : ∀ s : MachineState, s.pc = TP 27 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 28)).setPC AutoLayout.VR_PC_bgs_check_hmsg) :=
  Steps.of_jal_ra_code codeAt_verifyTop 27 0x1c5000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallEr : ∀ s : MachineState, s.pc = TP 35 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 36)).setPC AutoLayout.VR_PC_bgs_extract_ranks) :=
  Steps.of_jal_ra_code codeAt_verifyTop 35 0x261000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallMa : ∀ s : MachineState, s.pc = TP 33 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 34)).setPC AutoLayout.VR_PC_muladd_128_check) :=
  Steps.of_jal_ra_code codeAt_verifyTop 33 0x5a8010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem ver_fail_eq : AutoLayout.VR_PC_ver_fail = TP 336 := by decide

/-! ============================================================================
    SECTION 4: Halt / Reject Helper (`ver_fail`, words `336..338`)
    ============================================================================ -/

private theorem verFail_steps (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage (TP 336) vrBlkFail :=
    CodeAt.sub codeAt_verifyTop 336 2 (by rw [verifyTopCode_len]; decide)
  have hpc' : s.pc = TP 336 := hpc.trans ver_fail_eq
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc' trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (TP 336 - 0x1000#64)) with ht
  have htpc : t.pc = TP 338 := by
    simp only [ht, SymState.toState_pc, vrSymFail.res, E.eval] <;> decide
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 338 _ rfl t htpc, decode_ecall]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]
  · simp [ht, vrSymFail.res, RegFile.get, E.eval]

private theorem verFail_simRun (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    SimRun verifyImage s (pure (none : Option Unit)) 2
      (fun t res c => HaltOut t res ∧ res = none ∧ c = ⟨2, 2, 0, 0⟩) := by
  obtain ⟨t, hst, hf, hx5, hx10⟩ := verFail_steps s hpc
  refine (SimRun.of_steps_val (none : Option Unit) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨hf, hx5, by simp [hx10]⟩, rfl, rfl⟩

/-! ============================================================================
    SECTION 5: Final PK Check (words `326..335`)
    ============================================================================ -/

private theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option (BitVec 256)) (s : MachineState)
    (hinp : InputsIntact s₀ s)
    (hmatch : match htRes with
      | none => s.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => s.pc = TP 326 ∧ HoutAt s topRoot) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) 9
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 9) := by
  have hsubPk0 : CodeAt verifyImage (TP 326) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 326 4 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (TP 330) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 330 3 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (TP 333) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 333 2 (by rw [verifyTopCode_len]; decide)
  have hpk0 : s.getMem 32#64 = pk.extractLsb' 0 64 := by
    rw [hinp 32#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
  have hpk1 : s.getMem 40#64 = pk.extractLsb' 64 64 := by
    rw [hinp 40#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
  cases htRes with
  | none =>
    refine (verFail_simRun s hmatch).conseq (by omega) ?_
    rintro t res c ⟨hh, rfl, rfl⟩ _
    exact ⟨hh, by simp⟩
  | some topRoot =>
    obtain ⟨hpc, hH0, hH8, _, _⟩ := hmatch
    have hh0 : s.getMem 4608#64 = topRoot.extractLsb' 0 64 := by
      rw [show (4608#64 : Word) = ADDR_HOUT by decide]; exact hH0
    have hh8 : s.getMem 4616#64 = topRoot.extractLsb' 64 64 := by
      rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide]; exact hH8
    have hstPk0 : Steps verifyImage s 4 4 _ := symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s hpc trivial
    set s1 := vrSymPk0.res.st.toState s (vrSymPk0.res.pc.eval s + (TP 326 - 0x1000#64)) with hs1_def
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_6 : s1.getReg .x6 = 0x1000#64 := by simp [hs1_def, vrSymPk0.res, RegFile.get, E.eval]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    have hh8' : s1.getMem 4616#64 = topRoot.extractLsb' 64 64 := by rw [hmem1, hh8]
    have ha520 : (4096#64 : Word) + 520#64 = 4616#64 := by decide
    have ha40 : (0#64 : Word) + 40#64 = 40#64 := by decide
    by_cases hlo0 : topRoot.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = TP 330 := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          <;> decide
      have hoblPk1 : vrSymPk1.res.obligs s1 := by
        simp only [Result.obligs, vrSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_6]
        decide
      have hstPk1 : Steps verifyImage s1 3 3 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 hoblPk1
      set s2 := vrSymPk1.res.st.toState s1 (vrSymPk1.res.pc.eval s1 + (TP 330 - 0x1000#64)) with hs2_def
      by_cases hlo1 : topRoot.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hpk_eq : pkRootOf topRoot = pk := (pkRootOf_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = TP 333 := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha520, hh8', hpk1', hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            <;> decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2 (vrSymOk.res.pc.eval s2 + (TP 333 - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = TP 335 := by
          simp only [hs3_def, SymState.toState_pc, vrSymOk.res, E.eval] <;> decide
        have hOkSteps : Steps verifyImage s 9 9 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨by rw [top_fetch_eq 335 _ rfl s3 hpc3, decode_ecall],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval],
          by simp [hs3_def, vrSymOk.res, RegFile.get, E.eval]⟩, by simp⟩
      · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo1 ((pkRootOf_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc2 : s2.pc = AutoLayout.VR_PC_ver_fail := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha520, hh8', hpk1', bne_iff_ne.mpr hlo1, ↓reduceIte]
            <;> decide
        have hP01 : Steps verifyImage s 7 7 s2 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s2 hpc2)).conseq (by omega) ?_
        rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
        exact ⟨hh, by simp [ExecCost.add]⟩
    · have hpk_ne : pkRootOf topRoot ≠ pk := fun h => hlo0 ((pkRootOf_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc1 : s1.pc = AutoLayout.VR_PC_ver_fail := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0,
          bne_iff_ne.mpr hlo0, ↓reduceIte]
          <;> decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s1 hpc1)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨hh, by simp [ExecCost.add]⟩

/-! ============================================================================
    SECTION 6: BGS FTS (words `30..249`) + HT loop (words `250..315`) + PK check
    ============================================================================ -/

/-- Payload of an accepted carried `H_msg` answer: `gate40 / T_GATE`, `< Q_MSG`. -/
private theorem decodeHMsgCarry_pay {ans : BitVec 256} {gd : GoodDigest} {pay : Nat}
    (h : CarryCodebook.decodeHMsgCarry ans = some (gd, pay)) : pay = gate40 ans / T_GATE ∧ pay < Q_MSG := by
  unfold CarryCodebook.decodeHMsgCarry at h
  dsimp only at h
  split_ifs at h with hc
  injection h with hg
  have h2 := (Prod.mk.inj hg).2
  subst h2
  exact ⟨rfl, hc.1⟩

/-- `NARR` view of the `H_msg`-spliced signature: only `NARR[173]` (Merkle slot `32`) changes. -/
private theorem narrNodeOf_upd32 (p : ParsedSig) (x : Node) (i : Nat) :
    narrNodeOf { p with merkle := Function.update p.merkle ⟨32, by decide⟩ x } i =
      if i = 173 then x else narrNodeOf p i := by
  unfold narrNodeOf
  split_ifs <;> simp_all [Function.update, Fin.ext_iff] <;> omega

private theorem upd32_auth (p : ParsedSig) (x : Node) (l : Nat) (hl : l < D_LAYERS) :
    Function.update p.merkle ⟨32, by decide⟩ x ⟨htAuthBase l, htAuthBase_lt l hl⟩ =
      p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩ := by
  apply Function.update_of_ne
  intro h
  have h' := congrArg Fin.val h
  simp only at h'
  have : l < 4 := hl
  interval_cases l <;> simp [htAuthBase] at h'

/-- Wire ranges of the carried Merkle remainders (`decodeSig_encodable`): slot `32` (`Q_MSG`, `carryRHi = 62`)
    `< 2^111`, the HT slots `htAuthBase l` (`carryRHi ≤ 83`) `< 2^112`. -/
private theorem merkle_carry_bounds {p : ParsedSig} (he : Encodable p) :
    (p.merkle ⟨32, by decide⟩).toNat < 2 ^ 111 ∧
    ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112 := by
  have hw := he.2.2.2
  have key : ∀ k (hk : k < MERKLE_SLOTS), N_WIRE_MERKLE_PLAIN ≤ carrySwapIdx k →
      (p.merkle ⟨k, hk⟩).toNat < carryRHi (carrySwapIdx k - N_WIRE_MERKLE_PLAIN) * 2 ^ CARRY_WIRE_LO := by
    intro k hk hk'
    have h := hw ⟨k, hk⟩
    unfold InMerkleWire at h
    dsimp only at h
    rw [if_neg (by omega)] at h
    exact h
  refine ⟨lt_of_lt_of_le (key 32 (by decide) (by decide)) (by decide), fun l hl => ?_⟩
  have hl4 : l < 4 := hl
  interval_cases l
  all_goals exact lt_of_lt_of_le (key _ _ (by decide)) (by decide)

private theorem htSafe_bgs : HtSafe verBgsFtsMem := by unfold HtSafe verBgsFtsMem; decide

private theorem verify_tail (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (hauth : ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112)
    (ans : BitVec 256) (gd : GoodDigest) {pay : Nat} (hdec : CarryCodebook.decodeHMsgCarry ans = some (gd, pay))
    (s : MachineState) (hpc : s.pc = TP 36) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid ans s) (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hwdp : WotsDpTableAt s) (hranks : RanksAt ans s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let children ← bgsVerifyFtsM gd (bgsNodesOf p)
        let topRes ← verifyHtLoop p D_LAYERS gd.pos.toNat children
        match topRes with
        | none => pure none
        | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      115097
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 452849) := by
  have hfts := verBgsFts_spec ans gd hdec p s hpc hdig.1 hdig.2.1 hinv.1 hccap hdp hranks
  have hsp_al : SP_INIT.toNat % 8 = 0 := spOK_init.1
  have hsp_lo : 0x6000 ≤ SP_INIT.toNat := spOK_init.2.1
  have hsp_hi : SP_INIT.toNat ≤ DATA_LO := by unfold SP_INIT DATA_LO; decide
  have hframe_ht : ∀ rng ∈ verHtMem SP_INIT, 0x1000 ≤ rng.1 := by
    unfold verHtMem SP_INIT; decide
  have hframe_bgs : ∀ rng ∈ verBgsFtsMem, 0x1000 ≤ rng.1 := by
    unfold verBgsFtsMem; decide
  obtain ⟨hmS, hmC⟩ := bgsFtsMax_eq
  obtain ⟨hhS, hhC⟩ := htLoopMax_four
  refine (SimRun.bind hfts (m₂ := 1 + htLoopMaxSteps 4 0 + 9)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 1 + htLoopMaxCycles 4 0 + 9)
    (fun s1 ch c1 ⟨hpc1, hC1, hx4, hrg1, hm1, _, _⟩ _ => by
      have hinv1 : HtInv p s1 := hinv.of_memEqOutside hm1 htSafe_bgs
      have hinp1 : InputsIntact s₀ s1 := hinp.of_memEqOutside hm1 hframe_bgs
      have hsp1 : s1.getReg .x2 = SP_INIT := by
        rw [hrg1 .x2 (by unfold verBgsLayerClob; decide), hsp]
      have hwdp1 : WotsDpTableAt s1 := hwdp.of_memEqOutside hm1 (by unfold verBgsFtsMem DATA_LO; decide)
      have hht := verHt_spec p SP_INIT hsp_al hsp_lo hsp_hi hctrs hauth gd.pos.toNat ch s1 gd.pos.isLt
        hpc1 hsp1 hx4 hC1 hinv1 hwdp1
      exact (SimRun.bind hht (m₂ := 9) (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 9)
        (fun s2 res c2 ⟨hm2, _, _, _, hmatch⟩ _ =>
          verify_phase_pk s₀ pk hpk₀ res s2 (hinp1.of_memEqOutside hm2 hframe_ht) hmatch)).conseq
        le_rfl (by
          rintro t o c ⟨s2, res, c2, c3, ⟨_, _, _, hcy2, _⟩, _, ⟨hh, hcy3⟩, _, rfl⟩ _
          exact ⟨hh, by simp only [ExecCost.add]; omega⟩))).conseq
    (by omega) ?_
  rintro t o c ⟨s1, ch, c1, c2, ⟨_, _, _, _, _, _, hcy1⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 7: `check_hmsg`, `H_msg` splice, `extract_ranks` (words `27..35`), then the tail
    ============================================================================ -/

private theorem htSafe_er : HtSafe bgsExtractRanksMem := by unfold HtSafe bgsExtractRanksMem; decide

private theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (hm32 : (p.merkle ⟨32, by decide⟩).toNat < 2 ^ 111)
    (hauth : ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112)
    (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = TP 27) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hwdp : WotsDpTableAt s) (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match CarryCodebook.decodeHMsgCarry mAns with
       | none => pure none
       | some (gd, payMsg) =>
           match spliceNode (p.merkle ⟨32, by decide⟩) Q_MSG payMsg with
           | none => pure none
           | some auth31 => do
               let p' : ParsedSig := { p with merkle := Function.update p.merkle ⟨32, by decide⟩ auth31 }
               let children ← bgsVerifyFtsM gd (bgsNodesOf p')
               let topRes ← verifyHtLoop p' D_LAYERS gd.pos.toNat children
               match topRes with
               | none => pure none
               | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      115355
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 453420) := by
  have hsubChk : CodeAt verifyImage (TP 28) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 28 1 (by rw [verifyTopCode_len]; decide)
  have hsubMa : CodeAt verifyImage (TP 29) vrBlkHMsgMa :=
    CodeAt.sub codeAt_verifyTop 29 4 (by rw [verifyTopCode_len]; decide)
  have hsubMaChk : CodeAt verifyImage (TP 34) vrBlkHMsgMaChk :=
    CodeAt.sub codeAt_verifyTop 34 1 (by rw [verifyTopCode_len]; decide)
  have hsp_al : SP_INIT.toNat % 8 = 0 := spOK_init.1
  have hsp_lo : 0x6000 ≤ SP_INIT.toNat := spOK_init.2.1
  have hsp_mb : SP_INIT.toNat ≤ MEMORY_BYTES := spOK_init.2.2
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  -- jal bgs_check_hmsg (word 27) + `bgs_check_hmsg` (≤ 45 steps, ≤ 48 cycles)
  have hstJ := vrCallChk s hpc
  set sC0 := (s.setReg .x1 (TP 28)).setPC AutoLayout.VR_PC_bgs_check_hmsg with hsC0
  have hmemC0 : ∀ a, sC0.getMem a = s.getMem a := memEq_jal s _ _
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hsC1_a1, hregsCh, hmemCh⟩ :=
    bgsCheckHMsgVerify_spec codeAt_bgsCheckHMsg_verify mAns sC0 (jal_pc s _ _)
      (by rw [hmemC0]; exact hd0) (by rw [hmemC0]; exact hd1) (by rw [hmemC0]; exact hd2)
      (by rw [hmemC0]; exact hd3)
  have hraC0 : sC0.getReg .x1 = TP 28 := jal_ra s _ _
  have hpcC1' : sC1.pc = TP 28 := by rw [hpcC1, hraC0] <;> decide
  have hmemC1 : ∀ a, sC1.getMem a = s.getMem a := fun a => (hmemCh a).trans (hmemC0 a)
  have hspC1 : sC1.getReg .x2 = SP_INIT :=
    (hregsCh .x2 (by unfold bgsCheckHMsgVerifyClob; decide)).trans ((jal_getReg s _ _ .x2 (by decide)).trans hsp)
  -- beqz a0, ver_fail (word 28)
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (TP 28 - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans (hmemC1 a)
  have hChkAll : Steps verifyImage s (1 + kCh + 1) (1 + cCh + 1) s7 :=
    Steps.of_eq ((hstJ.trans hstCh).trans hstChk) (by omega) (by omega)
  have hiff := decodeHMsgCarry_isSome_iff_gateOk mAns
  cases hdm : CarryCodebook.decodeHMsgCarry mAns with
  | none =>
    have hg : ¬ hmsgCarryGateOk mAns := fun hg => by
      have h1 := hiff.mpr hg
      rw [hdm] at h1; simp at h1
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by rw [hsC1_a0, if_neg hg]
    have hpc7 : s7.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs7_def, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
        <;> decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (by omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hh, by simp [ExecCost.add]; omega⟩
  | some gp =>
    obtain ⟨gd, payMsg⟩ := gp
    obtain ⟨hpayEq, hpayQ⟩ := decodeHMsgCarry_pay hdm
    have hg : hmsgCarryGateOk mAns := hiff.mp (by rw [hdm]; rfl)
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by rw [hsC1_a0, if_pos hg]
    have hpc7 : s7.pc = TP 29 := by
      simp only [hs7_def, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        <;> decide
    have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 payMsg := by
      rw [hregs7 .x11 (by decide), hsC1_a1, hpayEq]
    have hs7_2 : s7.getReg .x2 = SP_INIT := by rw [hregs7 .x2 (by decide), hspC1]
    -- words 29..32: a2 = pay, a0 = 173 (`NARR` of Merkle slot 32), a1 = Q_MSG
    have hstM : Steps verifyImage s7 4 4 _ := symRun_reloc vrSymHMsgMa vrIndepHMsgMa hsubMa s7 hpc7 trivial
    set s7m := vrSymHMsgMa.res.st.toState s7 (vrSymHMsgMa.res.pc.eval s7 + (TP 29 - 0x1000#64)) with hs7m
    have hpc7m : s7m.pc = TP 33 := by simp only [hs7m, SymState.toState_pc, vrSymHMsgMa.res, E.eval] <;> decide
    have hregs7m : RegsPreserved [.x10, .x11, .x12] s7 s7m := SymState.regsPreserved vrPresHMsgMa s7 _
    have hmem7m : ∀ a, s7m.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHMsgMa s7 _
    have hs7m_10 : s7m.getReg .x10 = BitVec.ofNat 64 173 := by
      simp [hs7m, vrSymHMsgMa.res, RegFile.get, E.eval]
    have hs7m_11 : s7m.getReg .x11 = BitVec.ofNat 64 Q_MSG := by
      simp [hs7m, vrSymHMsgMa.res, RegFile.get, E.eval, Q_MSG]
    have hs7m_12 : s7m.getReg .x12 = BitVec.ofNat 64 payMsg := by
      simp [hs7m, vrSymHMsgMa.res, RegFile.get, E.eval, hs7_11]
    -- word 33: call muladd_128_check
    have hstJM := vrCallMa s7m hpc7m
    set s7c := (s7m.setReg .x1 (TP 34)).setPC AutoLayout.VR_PC_muladd_128_check with hs7c
    have hm7c : ∀ a, s7c.getMem a = s.getMem a := fun a =>
      (memEq_jal s7m _ _ a).trans ((hmem7m a).trans (hmem7 a))
    have hs7c_r : ∀ r, r ≠ .x1 → s7c.getReg r = s7m.getReg r := fun r hr =>
      jal_getReg s7m _ _ r (by simp [hr])
    have hs7c_2 : s7c.getReg .x2 = SP_INIT := by
      rw [hs7c_r .x2 (by decide), hregs7m .x2 (by decide), hs7_2]
    set nd := p.merkle ⟨32, by decide⟩ with hndd
    have hnd : NarrAt s7c 173 nd := by
      have h := hinv.1 173 (by decide)
      rw [show narrNodeOf p 173 = nd by simp [narrNodeOf, hndd]] at h
      exact ⟨(hm7c _).trans h.1, (hm7c _).trans h.2.1, (hm7c _).trans h.2.2⟩
    have hv : nd.toNat * Q_MSG + payMsg < 2 ^ 128 := by
      have h1 : nd.toNat * Q_MSG ≤ (2 ^ 111 - 1) * Q_MSG := Nat.mul_le_mul_right _ (by omega)
      unfold Q_MSG at h1 hpayQ ⊢
      omega
    obtain ⟨s7d, kM, cM, hstMR, hkM, hcM, hpcM', hx10M, hnarrM, hothM, hmemM, hregsM⟩ :=
      mulAdd128Check_spec s7c rfl 173 (by decide) (by rw [hs7c_r .x10 (by decide), hs7m_10])
        Q_MSG payMsg (by decide) (lt_trans hpayQ (by decide))
        (by rw [hs7c_r .x11 (by decide), hs7m_11]) (by rw [hs7c_r .x12 (by decide), hs7m_12])
        nd hnd (lt_trans hm32 (by decide)) hv
        (by rw [hs7c_2]; exact hsp_al) (by rw [hs7c_2]; exact hsp_lo) (by rw [hs7c_2]; exact hsp_mb)
    rw [hs7c_2] at hmemM
    have hpc7d : s7d.pc = TP 34 := by
      rw [hpcM', hs7c, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
    -- word 34: beqz a0, ver_fail
    have hstMC : Steps verifyImage s7d 1 1 _ :=
      symRun_reloc vrSymHMsgMaChk vrIndepHMsgMaChk hsubMaChk s7d hpc7d trivial
    set s7e := vrSymHMsgMaChk.res.st.toState s7d (vrSymHMsgMaChk.res.pc.eval s7d + (TP 34 - 0x1000#64))
      with hs7e
    have hregs7e : RegsPreserved [] s7d s7e := SymState.regsPreserved vrPresHMsgMaChk s7d _
    have hmem7e : ∀ a, s7e.getMem a = s7d.getMem a := SymState.memEq_of_nil vrMemNilHMsgMaChk s7d _
    have hMaAll : Steps verifyImage s (1 + kCh + 1 + 4 + 1 + kM + 1) (1 + cCh + 1 + 4 + 1 + cM + 1) s7e :=
      Steps.of_eq ((((hChkAll.trans hstM).trans hstJM).trans hstMR).trans hstMC) (by omega) (by omega)
    by_cases hfit : nd.toNat * Q_MSG + payMsg < MERKLE_RADIX
    swap
    · have hsplN : spliceNode nd Q_MSG payMsg = none := by
        unfold spliceNode; dsimp only; rw [if_neg hfit]
      have h7d_10 : s7d.getReg .x10 = 0#64 := by rw [hx10M, if_neg hfit]
      have hpc7e : s7e.pc = AutoLayout.VR_PC_ver_fail := by
        simp only [hs7e, SymState.toState_pc, vrSymHMsgMaChk.res, E.eval, CmpOp.eval, h7d_10,
          beq_self_eq_true, ↓reduceIte]
          <;> decide
      simp only [hsplN]
      refine (SimRun.steps_then hMaAll (verFail_simRun s7e hpc7e)).conseq (by omega) ?_
      rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨hh, by simp [ExecCost.add]; omega⟩
    have hspl : spliceNode nd Q_MSG payMsg = some (BitVec.ofNat 129 (nd.toNat * Q_MSG + payMsg)) := by
      unfold spliceNode; dsimp only; rw [if_pos hfit]
    simp only [hspl]
    set auth31 : Node := BitVec.ofNat 129 (nd.toNat * Q_MSG + payMsg) with hauth31
    set p' : ParsedSig := { p with merkle := Function.update p.merkle ⟨32, by decide⟩ auth31 } with hp'
    have h7d_10 : s7d.getReg .x10 = 1#64 := by rw [hx10M, if_pos hfit]
    have hpc7e : s7e.pc = TP 35 := by
      simp only [hs7e, SymState.toState_pc, vrSymHMsgMaChk.res, E.eval, CmpOp.eval, h7d_10,
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        <;> decide
    have hmc : MemEqOutside [(0x3000 + 32 * 173, 0x3000 + 32 * 173 + 24), (SP_INIT.toNat - 32, SP_INIT.toNat)]
        s s7e := fun a ha => (hmem7e a).trans ((hmemM a ha).trans (hm7c a))
    have hmc_al : ∀ rng ∈ [(0x3000 + 32 * 173, 0x3000 + 32 * 173 + 24), (SP_INIT.toNat - 32, SP_INIT.toNat)],
        rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold SP_INIT; decide
    have hinv7e : HtInv p' s7e := by
      refine ⟨fun i hi => ?_, VerHtLoop.htParams_of_memEqOutside hinv.2.1 hmc (by unfold SP_INIT; decide),
        VerHtLoop.ctrsHt_of_memEqOutside hinv.2.2 hmc (by unfold SP_INIT; decide)⟩
      rw [hp', narrNodeOf_upd32]
      by_cases hi173 : i = 173
      · subst hi173
        rw [if_pos rfl]
        have h := hnarrM hfit
        exact ⟨(hmem7e _).trans h.1, (hmem7e _).trans h.2.1, (hmem7e _).trans h.2.2⟩
      · rw [if_neg hi173]
        have h0 := hinv.1 i hi
        have h1 : NarrAt s7c i (narrNodeOf p i) :=
          ⟨(hm7c _).trans h0.1, (hm7c _).trans h0.2.1, (hm7c _).trans h0.2.2⟩
        have h := hothM i _ hi hi173 h1
        exact ⟨(hmem7e _).trans h.1, (hmem7e _).trans h.2.1, (hmem7e _).trans h.2.2⟩
    have hdig7e : DigValid mAns s7e :=
      DigValid.of_memEqOutside ⟨hd0, hd1, hd2, hd3⟩ hmc (by unfold SP_INIT; decide)
    have hccap7e : CCapTableAt s7e := ccap_of_memEqOutside hccap hmc hmc_al (by unfold SP_INIT; decide)
    have hdp7e : BgsDpTableAt s7e := dp_of_memEqOutside hdp hmc hmc_al (by unfold SP_INIT; decide)
    have hwdp7e : WotsDpTableAt s7e := hwdp.of_memEqOutside hmc (by unfold SP_INIT; decide)
    have hsel7e : SelTableAt s7e := hsel.of_memEqOutside hmc (by unfold SP_INIT SEL_LO; decide)
    have hinp7e : InputsIntact s₀ s7e := hinp.of_memEqOutside hmc (by unfold SP_INIT; decide)
    have hsp7e : s7e.getReg .x2 = SP_INIT := by
      rw [hregs7e .x2 (by decide), hregsM .x2 (by unfold mulAddClob; decide), hs7c_2]
    -- jal bgs_extract_ranks (word 35) + `bgs_extract_ranks` (160 steps, 214 cycles)
    have hstJE := vrCallEr s7e hpc7e
    set s8 := (s7e.setReg .x1 (TP 36)).setPC AutoLayout.VR_PC_bgs_extract_ranks with hs8
    have hmem8 : ∀ a, s8.getMem a = s7e.getMem a := fun a => memEq_jal s7e _ _ a
    have hsel8 : SelTableAt s8 := hsel7e.of_getMem_eq (fun a _ => hmem8 a)
    obtain ⟨hd0', hd1', hd2', hd3'⟩ := hdig7e
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec codeAt_bgsExtractRanks_verify mAns s8 (jal_pc s7e _ _)
        (by rw [hmem8]; exact hd2') (by rw [hmem8]; exact hd3') hsel8
    have hra8 : s8.getReg .x1 = TP 36 := jal_ra s7e _ _
    have hpc9' : s9.pc = TP 36 := by rw [hpc9, hra8] <;> decide
    have hm9 : MemEqOutside bgsExtractRanksMem s7e s9 := fun a ha => (hmem9 a ha).trans (hmem8 a)
    have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      unfold bgsExtractRanksMem; decide
    have hsp9 : s9.getReg .x2 = SP_INIT :=
      (hregs9 .x2 (by unfold bgsExtractRanksClob; decide)).trans
        ((jal_getReg s7e _ _ .x2 (by decide)).trans hsp7e)
    have hdig9 : DigValid mAns s9 :=
      DigValid.of_memEqOutside ⟨hd0', hd1', hd2', hd3'⟩ hm9 (by unfold bgsExtractRanksMem; decide)
    have hPre : Steps verifyImage s (1 + kCh + 1 + 4 + 1 + kM + 1 + 1 + 160)
        (1 + cCh + 1 + 4 + 1 + cM + 1 + 1 + 214) s9 :=
      Steps.of_eq ((hMaAll.trans hstJE).trans hst9) (by omega) (by omega)
    refine (SimRun.steps_then hPre
      (verify_tail s₀ pk hpk₀ p' hctrs (fun l hl =>
          show (Function.update p.merkle ⟨32, by decide⟩ auth31 ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112 by
            rw [upd32_auth p auth31 l hl]; exact hauth l hl)
        mAns gd hdm s9 hpc9' hsp9 hdig9
        (hinv7e.of_memEqOutside hm9 htSafe_er)
        (ccap_of_memEqOutside hccap7e hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        (dp_of_memEqOutside hdp7e hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        (hwdp7e.of_memEqOutside hm9 (by unfold bgsExtractRanksMem DATA_LO; decide))
        hranks9
        (hinp7e.of_memEqOutside hm9 (by unfold bgsExtractRanksMem; decide)))).conseq (by omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    exact ⟨hh, by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 8: `R` and `H_msg` (words `4..26`), then phase 2
    ============================================================================ -/

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_dig : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem verify_phase1 (s₀ : MachineState) (msg : Message) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (hm32 : (p.merkle ⟨32, by decide⟩).toNat < 2 ^ 111)
    (hauth : ∀ l (hl : l < D_LAYERS), (p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩).toNat < 2 ^ 112)
    (s : MachineState) (hpc : s.pc = TP 4) (hsp : s.getReg .x2 = SP_INIT)
    (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hwdp : WotsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let hAns ← hQuery (wireHMsg p.r msg)
        match CarryCodebook.decodeHMsgCarry hAns with
        | none => pure none
        | some (gd, payMsg) =>
            match spliceNode (p.merkle ⟨32, by decide⟩) Q_MSG payMsg with
            | none => pure none
            | some auth31 => do
                let p' : ParsedSig := { p with merkle := Function.update p.merkle ⟨32, by decide⟩ auth31 }
                let children ← bgsVerifyFtsM gd (bgsNodesOf p')
                let topRes ← verifyHtLoop p' D_LAYERS gd.pos.toNat children
                match topRes with
                | none => pure none
                | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      115385
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 453579) := by
  have hsubRI : CodeAt verifyImage (TP 4) vrBlkRIdx :=
    CodeAt.sub codeAt_verifyTop 4 1 (by rw [verifyTopCode_len]; decide)
  have hsubHM : CodeAt verifyImage (TP 6) vrBlkHMsg :=
    CodeAt.sub codeAt_verifyTop 6 20 (by rw [verifyTopCode_len]; decide)
  -- li a0, 12 (word 4)
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymRIdx vrIndepRIdx hsubRI s hpc trivial
  set s1 := vrSymRIdx.res.st.toState s (vrSymRIdx.res.pc.eval s + (TP 4 - 0x1000#64)) with hs1_def
  have hpc1 : s1.pc = TP 5 := by simp only [hs1_def, SymState.toState_pc, vrSymRIdx.res, E.eval] <;> decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresRIdx s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilRIdx s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 12 := by simp [hs1_def, vrSymRIdx.res, RegFile.get, E.eval]
  -- call read_sig_node (word 5): `R` node = `NARR[12]`
  have hstJ := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node with hs2_def
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (memEq_jal s1 _ _ a).trans (hmem1 a)
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 12 := (jal_getReg s1 _ _ .x10 (by decide)).trans hs1_10
  have hnarr2 : NarrAt s2 12 (narrNodeOf p 12) := by
    have h := hinv.1 12 (by decide)
    exact ⟨(hmem2 _).trans h.1, (hmem2 _).trans h.2.1, (hmem2 _).trans h.2.2⟩
  obtain ⟨s3, hst3, hpc3, h14, h15, h16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 (jal_pc s1 _ _) 12 (by decide) hs2_10 _ hnarr2
  have hR : narrNodeOf p 12 = p.r.setWidth 129 := narrNodeOf_R p
  rw [hR] at h14 h15 h16
  obtain ⟨hr0, hr1, hr2⟩ := rVal_hmsg_regs p.r
  rw [hr0] at h14; rw [hr1] at h15; rw [hr2] at h16
  have hra2 : s2.getReg .x1 = TP 6 := jal_ra s1 _ _
  have hpc3' : s3.pc = TP 6 := by rw [hpc3, hra2] <;> decide
  have hmem3' : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hmem2 a)
  have hsp3 : s3.getReg .x2 = SP_INIT :=
    (hregs3 .x2 (by unfold readSigNodeClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by decide)).trans hsp))
  -- H_msg block (words 6..25)
  have hst4 : Steps verifyImage s3 20 20 _ := symRun_reloc vrSymHMsg vrIndepHMsg hsubHM s3 hpc3' trivial
  set s4 := vrSymHMsg.res.st.toState s3 (vrSymHMsg.res.pc.eval s3 + (TP 6 - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved vrPresHMsg s3 _
  have hpc4 : s4.pc = TP 26 := by simp only [hs4_def, SymState.toState_pc, vrSymHMsg.res, E.eval] <;> decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 26 _ rfl s4 hpc4, decode_ecall]
  have hvalid : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hinp3 : InputsIntact s₀ s3 := hinp.of_memEq hmem3'
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hquery : hashInput s4 = wireHMsg p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, h16, hsh8, ↓reduceIte]
      decide
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h14
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h15
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  -- invariants at s4
  have hinv3 : HtInv p s3 := hinv.of_memEq hmem3'
  have hinv4 : HtInv p s4 := hinv3.of_memEqOutside hm4 htSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 :=
    ccap_of_memEqOutside (ccap_of_memEq hccap hmem3') hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside (dp_of_memEq hdp hmem3') hm4 hal_hbuf (by decide)
  have hwdp4 : WotsDpTableAt s4 :=
    (hwdp.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold DATA_LO; decide)
  have hsel4 : SelTableAt s4 :=
    (hsel.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold SEL_LO; decide)
  have hinp4 : InputsIntact s₀ s4 := hinp3.of_memEqOutside hm4 (by decide)
  have hsp4 : s4.getReg .x2 = SP_INIT := by rw [hregs4 .x2 (by decide), hsp3]
  have hPre : Steps verifyImage s (1 + 1 + 7 + 20) (1 + 1 + 7 + 20) s4 :=
    Steps.of_eq (((hst1.trans hstJ).trans hst3).trans hst4) (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs4_5 hvalid hquery)
  refine (SimRun.bind hHMsgRun (m₂ := 115355)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 453420)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = TP 27 := by rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by rw [writeHash_getReg, hsp4]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) :=
        ⟨hwDig.1, hwDig.2.1, hwDig.2.2.1, hwDig.2.2.2⟩
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk hpk₀ p hctrs hm32 hauth mAns (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide))
        (hwdp4.of_memEqOutside hmH (by unfold DATA_LO; decide))
        (hsel4.of_memEqOutside hmH (by unfold SEL_LO; decide))
        (hinp4.of_memEqOutside hmH (by decide)))).conseq (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 9: Tables, `unpack_sig` (words `0..3`) and the master `SimRun`
    ============================================================================ -/

/-- Proved worst-case `verify` cycle count (accept path; every reject path is cheaper):
    `(1 + 241) + (1 + 15,429) + (1 + 43,610) + 1` (tables, `unpack_sig`, `bnez`)
    `+ 1 + (1 + 7) + 20 + 130` (`R`, `H_msg` block and compression)
    `+ (1 + 48) + 1 + 4 + (1 + 300) + 1 + (1 + 214)` (`check_hmsg`, `beqz`, `H_msg` splice, `extract_ranks`)
    `+ 112,254 + (1 + 340,585) + 9` (BGS FTS, HT loop, PK check) `+ 1` (halting `ecall`). -/
def VERIFY_CYCLES_MAX : Nat := 513864

theorem verify_cycles_max_le : VERIFY_CYCLES_MAX ≤ C_LIMIT := by decide

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel). -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsel₀ : SelTableAt s₀) (hwdp₀ : WotsDpTableAt s₀)
    (hsig₀ : SigBytesAt s₀ sig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) :
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig))
      170000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  -- (a) jal init_tables + init_tables (241 steps, 241 cycles)
  have hstJ1 := vrCallIT s₀ (by rw [hpc₀]; decide)
  set sA := (s₀.setReg .x1 (TP 1)).setPC AutoLayout.VR_PC_init_tables with hsA
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec codeAt_initTables_verify sA (jal_pc s₀ _ _)
  have hraA : sA.getReg .x1 = TP 1 := jal_ra s₀ _ _
  have hpc1' : s1.pc = TP 1 := by rw [hpc1, hraA] <;> decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 15429)
  have hstJ2 := vrCallDp s1 hpc1'
  set sB := (s1.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_bgs_build_dp with hsB
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_verify sB (jal_pc s1 _ _) hccapB
  have hraB : sB.getReg .x1 = TP 2 := jal_ra s1 _ _
  have hpc2' : s2.pc = TP 2 := by rw [hpc2, hraB] <;> decide
  -- (c) jal unpack_sig + unpack_sig (≤ 30555 steps, ≤ 42807 cycles)
  have hstJ3 := vrCallUs s2 hpc2'
  set sC := (s2.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig with hsC
  -- frames up to `sC`
  have hm0A : ∀ a, sA.getMem a = s₀.getMem a := memEq_jal s₀ _ _
  have hinpC : InputsIntact s₀ sC := by
    have h1 : InputsIntact s₀ s1 :=
      ((InputsIntact.refl s₀).of_memEq hm0A).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
    have h2 : InputsIntact s₀ s2 :=
      (h1.of_memEq (memEq_jal s1 _ _)).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)
    exact h2.of_memEq (memEq_jal s2 _ _)
  have hspC : sC.getReg .x2 = SP_INIT :=
    (jal_getReg s2 _ _ .x2 (by decide)).trans ((hregs2 .x2 (by unfold bgsBuildDpClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by unfold initTablesClob; decide)).trans
        ((jal_getReg s₀ _ _ .x2 (by decide)).trans hsp₀))))
  have hparC : HtParamsTableAt sC := by
    have hB : HtParamsTableAt sB := htParams_of_memEq hpar1 (memEq_jal s1 _ _)
    have h2 := VerHtLoop.htParams_of_memEqOutside hB hmem2 (by unfold bgsBuildDpMem; decide)
    exact htParams_of_memEq h2 (memEq_jal s2 _ _)
  have hal_dp : ∀ rng ∈ bgsBuildDpMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsBuildDpMem; decide
  have hccapC : CCapTableAt sC :=
    ccap_of_memEq (ccap_of_memEqOutside hccapB hmem2 hal_dp (by unfold bgsBuildDpMem; decide))
      (memEq_jal s2 _ _)
  have hdpC : BgsDpTableAt sC := dp_of_memEq hdp2 (memEq_jal s2 _ _)
  have hselC : SelTableAt sC := by
    have h1 := (hsel₀.of_getMem_eq (fun a _ => hm0A a)).of_memEqOutside hmem1
      (by unfold initTablesMem SEL_LO; decide)
    have h2 := (h1.of_getMem_eq (fun a _ => memEq_jal s1 _ _ a)).of_memEqOutside hmem2
      (by unfold bgsBuildDpMem SEL_LO; decide)
    exact h2.of_getMem_eq (fun a _ => memEq_jal s2 _ _ a)
  have hwdpC : WotsDpTableAt sC := by
    have h1 := (hwdp₀.of_getMem_eq (fun a _ => hm0A a)).of_memEqOutside hmem1
      (by unfold initTablesMem DATA_LO; decide)
    have h2 := (h1.of_getMem_eq (fun a _ => memEq_jal s1 _ _ a)).of_memEqOutside hmem2
      (by unfold bgsBuildDpMem DATA_LO; decide)
    exact h2.of_getMem_eq (fun a _ => memEq_jal s2 _ _ a)
  have hsigC : SigBytesAt sC sig := fun j hj => by
    rw [hinpC.getByte (BitVec.ofNat 64 (80 + j))
      (by rw [bv_ofNat_toNat_small (by unfold S_BYTES at hj; omega)]; unfold S_BYTES at hj; omega)]
    exact hsig₀ j hj
  obtain ⟨s3, k3, c3, hst3, hk3, hc3, hpc3, hregs3, hmem3, hnone3, hsome3⟩ :=
    unpackSig_spec_bytes sC (jal_pc s2 _ _) sig hsigC hparC (by rw [hspC]; exact spOK_init)
  rw [hspC] at hmem3
  have hraC : sC.getReg .x1 = TP 3 := jal_ra s2 _ _
  have hpc3' : s3.pc = TP 3 := by rw [hpc3, hraC] <;> decide
  have hsp3 : s3.getReg .x2 = SP_INIT := by rw [hregs3 .x2 (by unfold unpackSigClob; decide), hspC]
  have hus_lo : ∀ rng ∈ usMem SP_INIT, 0x1000 ≤ rng.1 := by unfold usMem usRegions SP_INIT; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 hus_lo
  have hal_us : ∀ rng ∈ usMem SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    unfold usMem usRegions SP_INIT; decide
  have hccap3 : CCapTableAt s3 :=
    ccap_of_memEqOutside hccapC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hdp3 : BgsDpTableAt s3 :=
    dp_of_memEqOutside hdpC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hpar3 : HtParamsTableAt s3 :=
    VerHtLoop.htParams_of_memEqOutside hparC hmem3 (by unfold usMem usRegions SP_INIT; decide)
  have hsel3 : SelTableAt s3 := hselC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT SEL_LO; decide)
  have hwdp3 : WotsDpTableAt s3 := hwdpC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT DATA_LO; decide)
  -- (c') bnez a0, ver_fail (word 3)
  have hsubPad : CodeAt verifyImage (TP 3) vrBlkPadChk :=
    CodeAt.sub codeAt_verifyTop 3 1 (by rw [verifyTopCode_len]; decide)
  have hstPad : Steps verifyImage s3 1 1 _ := symRun_reloc vrSymPadChk vrIndepPadChk hsubPad s3 hpc3' trivial
  set s3b := vrSymPadChk.res.st.toState s3 (vrSymPadChk.res.pc.eval s3 + (TP 3 - 0x1000#64)) with hs3b
  have hregs3b : RegsPreserved [] s3 s3b := SymState.regsPreserved vrPresPadChk s3 _
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilPadChk s3 _
  have hPre3 : Steps verifyImage s₀ (1 + 241 + 1 + kDp + 1 + k3 + 1) (1 + 241 + 1 + cDp + 1 + c3 + 1) s3b :=
    Steps.of_eq ((((((hstJ1.trans hst1).trans hstJ2).trans hst2).trans hstJ3).trans hst3).trans hstPad)
      (by omega) (by omega)
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none =>
    have ha0 : s3.getReg .x10 = 1#64 := hnone3 hdec
    have hpc3b : s3b.pc = AutoLayout.VR_PC_ver_fail := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    refine (SimRun.steps_then hPre3 (verFail_simRun s3b hpc3b)).conseq (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega
  | some p =>
    obtain ⟨ha0, hnarr3, hctr3⟩ := hsome3 p hdec
    have hbnd := merkle_carry_bounds (decodeSig_encodable hdec)
    have hpc3b : s3b.pc = TP 4 := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    have hinv3b : HtInv p s3b := by
      refine HtInv.of_memEq ⟨hnarr3, hpar3, fun l => ?_⟩ hmem3b
      rw [← ctrW_eq]; exact hctr3 l
    refine (SimRun.steps_then hPre3
      (verify_phase1 s₀ msg pk hpk₀ hmsg₀ p (ctrsHt_lt hdec) hbnd.1 hbnd.2 s3b hpc3b
        (by rw [hregs3b .x2 (by decide), hsp3]) hinv3b
        (ccap_of_memEq hccap3 hmem3b) (dp_of_memEq hdp3 hmem3b) (hwdp3.of_getMem_eq (fun a _ => hmem3b a))
        (hsel3.of_getMem_eq (fun a _ => hmem3b a)) (hinp3.of_memEq hmem3b))).conseq
      (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega

/-! ============================================================================
    SECTION 10: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

/-- Entry adapter from `initialState submission .verify` to the abstract-state master simulation. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (verifyIdeal (msg, pk, sig)) 170000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) :=
  verify_simRun_aux msg pk sig _
    (initialState_verify_pc msg pk sig) (initialState_verify_sp msg pk sig)
    (initialState_verify_sel msg pk sig) (initialState_verify_wdp msg pk sig)
    (initialState_verify_sigBytes msg pk sig)
    (fun k hk => initialState_verify_pk msg pk sig k hk)
    (fun k hk => initialState_verify_msg msg pk sig k hk)

/-- Lockstep simulation with the proved worst-case cycle count `VERIFY_CYCLES_MAX = 513,864`. -/
theorem verify_execSim_tight (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY_CYCLES_MAX)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyIdeal input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun msg pk sig).halt (by decide : 170000 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨⟨hf, hx5, hout⟩, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyIdeal input) :=
  (verify_execSim_tight input).conseq fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, le_trans h3 verify_cycles_max_le⟩

/-! ### Exported `Certificate` Verification Requirements

Field lemmas for `Submission.run` are stated for an abstract `sub`, so no defeq check ever
unfolds the concrete RISC-V execution of `submission`. -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      hashCalls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

private theorem idealProgram_verify (input : Input submission.sizes .verify) :
    idealProgram .verify input = verifyIdeal input := rfl

private theorem image_verify : submission.image .verify = verifyImage := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (idealProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).1, image_verify, idealProgram_verify]
  exact ((verify_execSim input).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (idealProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).2.1, image_verify, idealProgram_verify]
  exact ((verify_execSim input).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (idealProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, image_verify, idealProgram_verify]
  exact le_of_eq ((verify_execSim input).hashCalls_eq h).symm

/-- Sharper than the certificate needs: `≤ 513,864` cycles (`88.9 %` of `C_LIMIT`). -/
theorem verify_cycles_tight : submission.VerificationCycles VERIFY_CYCLES_MAX := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2, image_verify]
  exact ((verify_execSim_tight input).eval h).2.2

theorem verify_cycles : submission.VerificationCycles 577800 :=
  fun h input => le_trans (verify_cycles_tight h input) verify_cycles_max_le

theorem verify_compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions h input, idealProgram_verify]
  have hle : compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h input
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
