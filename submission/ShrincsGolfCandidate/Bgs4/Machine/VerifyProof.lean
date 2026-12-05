import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicScheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.VerHtLoop
import ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
import ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
import ShrincsGolfCandidate.Bgs4.Machine.GcUnpack
import ShrincsGolfCandidate.Bgs4.Machine.GcBits
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# RV64IM verification proof for `submission.run .verify` (`S = 2,899 B`, `C = 579,800`)

Top-level lockstep simulation (`verify_execSim`) of
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` against
`Scheme.verifyIdeal input`, and the `Certificate` verification requirements derived from it:
`verify_output`, `verify_compressions`, `verify_calls`, `verify_cycles` (`≤ 579,800 = 2,899 · 200`),
`verify_compressionLimit` (`≤ 2,356 ≤ 2,377` blocks) and `verify_termination` (`< CYCLE_LIMIT`).
The sharper `verify_execSim_tight` / `verify_cycles_tight` give `≤ VERIFY_CYCLES_MAX = 482,953` cycles.

`_start` (`VerTree.verifyTopCode`, 329 words) is covered as follows:

| words | code | proof |
|---|---|---|
| `0..2` | `call init_tables`, `call bgs_build_dp`, `call unpack_sig` | `initTables_spec`, `bgsBuildDp_spec`, `SigUnpack.unpackSig_spec_bytes` |
| `3` | `bnez a0, ver_fail` | `decodeSig sig = none` ↔ `a0 = 1` |
| `4..26` | `li a0, 12; call read_sig_node`, the `H_msg` block in `HBUF`, `ecall` | `readSigNode_narr` (`NARR[12] = R`), `SimRun.of_hash` on `wireHMsg p.r msg` |
| `27..29` | `call bgs_check_hmsg; beqz a0, ver_fail; call bgs_extract_ranks` | `bgsCheckHMsg_spec`, `decodeHMsg_isSome_iff_gateOk`, `bgsExtractRanks_spec` |
| `30..249` | BGS FTS | `BgsVerify.verBgsFts_spec` |
| `250..315` | HT loop | `VerHtLoop.verHt_spec` |
| `316..325` | PK check, `ecall` (accept) | `verify_phase_pk` |
| `326..328` | `ver_fail` | `verFail_simRun` |

Cycle budget (accept path, worst case): `1 + 221 + 1 + 15,429 + 1 + 42,807 + 1` (tables, unpack) `+ 1 + 1 + 7 + 20 + 130`
(`R`, `H_msg`) `+ 1 + 42 + 1 + 1 + 214` (gate, ranks) `+ 112,254 + 311,810 + 9` (BGS, HT, PK) `+ 1` (halt)
`= 482,953 ≤ 579,800`.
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
open ShrincsGolfCandidate.Bgs4.Machine.GcBits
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

/-- Initial `sp` (`= dataBase verifyImage = SEL_BASE`). -/
private def SP_INIT : Word := SEL_BASE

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
    nodeLo1 (r.setWidth 129) = (r.extractLsb' 64 30).setWidth 64 ∧
    BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) = 0#64 := by
  have hr : r.toNat = rPair (r.toNat % 2 ^ 64) (r.toNat / 2 ^ 64) := by
    unfold rPair; exact (Nat.mod_add_div _ _).symm
  have hlo : r.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : r.toNat / 2 ^ 64 < 2 ^ 30 := by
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

set_option maxRecDepth 1000000 in
private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    initialState submission .verify (msg, pk, sig) =
      ((((Riscv.initialMachine.writeBytesAsWords SEL_BASE (d180SelData ++ DrData.drData)).writeBytesAsWords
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

set_option maxRecDepth 1000000 in
/-- The D180 select table is loaded at `SEL_BASE = dataBase verifyImage`; the inputs sit below it. -/
private theorem initialState_verify_sel (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    SelTableAt (initialState submission .verify (msg, pk, sig)) := by
  rw [initialState_verify_eq]
  refine SelTableAt.setReg ?_ _ _
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_SIG, PUB_BYTES, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_PK, SEL_LO])
  refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by simp [bytes, LAYOUT_MSG, SEL_LO])
  exact SelTableAt.of_writeBytesAsWords _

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

set_option maxRecDepth 1000000 in
private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

set_option maxRecDepth 1000000 in
private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

set_option maxRecDepth 1000000 in
private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES) :
    ∀ i < PUB_BYTES, (initialState submission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (80 + i)) =
      sig.extractLsb' (8 * i) 8 := by
  intro i hi
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

set_option maxRecDepth 1000000 in
private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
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
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, PUB_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

set_option maxRecDepth 1000000 in
private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes PUB_BYTES)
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
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, PUB_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `_start` (words `3..28`, `316..328`)
    ============================================================================ -/

private def vrBlkPadChk : List (BitVec 32) := (verifyTopCode.drop 3).take 1
private def vrBlkRIdx   : List (BitVec 32) := (verifyTopCode.drop 4).take 1
private def vrBlkHMsg   : List (BitVec 32) := (verifyTopCode.drop 6).take 20
private def vrBlkHMsgChk : List (BitVec 32) := (verifyTopCode.drop 28).take 1
private def vrBlkPk0    : List (BitVec 32) := (verifyTopCode.drop 333).take 4
private def vrBlkPk1    : List (BitVec 32) := (verifyTopCode.drop 337).take 3
private def vrBlkOk     : List (BitVec 32) := (verifyTopCode.drop 340).take 2
private def vrBlkFail   : List (BitVec 32) := (verifyTopCode.drop 343).take 2

shrincs_block vrSymPadChk  := symRun {} vrBlkPadChk  0x1000#64 8
shrincs_block vrSymRIdx    := symRun {} vrBlkRIdx    0x1000#64 8
shrincs_block vrSymHMsg    := symRun {} vrBlkHMsg    0x1000#64 28
shrincs_block vrSymHMsgChk := symRun {} vrBlkHMsgChk 0x1000#64 8
shrincs_block vrSymPk0     := symRun {} vrBlkPk0     0x1000#64 10
shrincs_block vrSymPk1     := symRun {} vrBlkPk1     0x1000#64 8
shrincs_block vrSymOk      := symRun {} vrBlkOk      0x1000#64 8
shrincs_block vrSymFail    := symRun {} vrBlkFail    0x1000#64 8

private theorem vrIndepPadChk  : allPcIndep vrBlkPadChk  = true := rfl
private theorem vrIndepRIdx    : allPcIndep vrBlkRIdx    = true := rfl
private theorem vrIndepHMsg    : allPcIndep vrBlkHMsg    = true := rfl
private theorem vrIndepHMsgChk : allPcIndep vrBlkHMsgChk = true := rfl
private theorem vrIndepPk0     : allPcIndep vrBlkPk0     = true := rfl
private theorem vrIndepPk1     : allPcIndep vrBlkPk1     = true := rfl
private theorem vrIndepOk      : allPcIndep vrBlkOk      = true := rfl
private theorem vrIndepFail    : allPcIndep vrBlkFail    = true := rfl

private theorem vrPresPadChk  : regFilePreserved [] vrSymPadChk.res.st.regs = true := rfl
private theorem vrPresRIdx    : regFilePreserved [.x10] vrSymRIdx.res.st.regs = true := rfl
private theorem vrPresHMsg    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] vrSymHMsg.res.st.regs = true := rfl
private theorem vrPresHMsgChk : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresPk0     : regFilePreserved [.x5, .x6, .x7] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1     : regFilePreserved [.x5, .x7] vrSymPk1.res.st.regs = true := rfl

private theorem vrMemNilPadChk  : vrSymPadChk.res.st.mem = [] := rfl
private theorem vrMemNilRIdx    : vrSymRIdx.res.st.mem = [] := rfl
private theorem vrMemNilHMsgChk : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilPk0     : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1     : vrSymPk1.res.st.mem = [] := rfl

/-- Word `0` is `j loader` (`jal zero`, the loader at `0x23bc`). -/
private def vrBlkEntry : List (BitVec 32) := (verifyTopCode.drop 0).take 1
shrincs_block vrSymEntry := symRun {} vrBlkEntry 0x1000#64 4
private theorem vrIndepEntry : allPcIndep vrBlkEntry = true := rfl
private theorem vrPresEntry : regFilePreserved [] vrSymEntry.res.st.regs = true := rfl
private theorem vrMemNilEntry : vrSymEntry.res.st.mem = [] := rfl

/-- The loader appended to `verify` (`verifyCode` words `1263..1270`, `0x23bc`):
    `li t1, 2047; li t2, 0; lbu t0, -1820(t1); sb t0, 922(t1); sb t2, -1820(t1); li ra, 0x1004; j init_tables`
    (`t1 - 1820 = 227` is signature byte `147`, `t1 + 922 = 2969` is signature byte `2889`). -/
private def vrBlkLoader : List (BitVec 32) := (verifyCode.drop 1263).take 8
private theorem codeAt_loader : CodeAt verifyImage 0x23bc#64 vrBlkLoader :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private def vrBlkLdA : List (BitVec 32) := (verifyCode.drop 1263).take 2
private def vrBlkLdB : List (BitVec 32) := (verifyCode.drop 1268).take 3
private theorem codeAt_ldA : CodeAt verifyImage 0x23bc#64 vrBlkLdA :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem codeAt_ldB : CodeAt verifyImage 0x23d0#64 vrBlkLdB :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
shrincs_block vrSymLdA := symRun {} vrBlkLdA 0x1000#64 6
shrincs_block vrSymLdB := symRun {} vrBlkLdB 0x1000#64 8
private theorem vrIndepLdA : allPcIndep vrBlkLdA = true := rfl
private theorem vrIndepLdB : allPcIndep vrBlkLdB = true := rfl
private theorem vrPresLdA : regFilePreserved [.x6, .x7] vrSymLdA.res.st.regs = true := rfl
private theorem vrPresLdB : regFilePreserved [.x1] vrSymLdB.res.st.regs = true := rfl
private theorem vrMemNilLdA : vrSymLdA.res.st.mem = [] := rfl
private theorem vrMemNilLdB : vrSymLdB.res.st.mem = [] := rfl

private theorem vrCallDp : ∀ s : MachineState, s.pc = TP 1 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 2)).setPC AutoLayout.VR_PC_bgs_build_dp) :=
  Steps.of_jal_ra_code codeAt_verifyTop 1 0x139000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallUs : ∀ s : MachineState, s.pc = TP 2 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 3)).setPC AutoLayout.VR_PC_unpack_sig) :=
  Steps.of_jal_ra_code codeAt_verifyTop 2 0x138010ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallRsn : ∀ s : MachineState, s.pc = TP 5 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 6)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 5 0x649000ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem vrCallEr : ∀ s : MachineState, s.pc = TP 29 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 30)).setPC AutoLayout.VR_PC_bgs_extract_ranks) :=
  Steps.of_jal_ra_code codeAt_verifyTop 29 0x299000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### Gate carry: `vgate` (verify word `27` → appended words `1367..1386`)

`c16 = gateC16 mAns` is read from `DIG`, cleared there (so `bgs_check_hmsg` sees `gateXor c16 mAns` and tests
`decodeHMsgLo mAns`), ORed into `NARR[180].w0` (`gcSpliceSig`), and `bgs_check_hmsg` is tail-called. -/

private def vgLit : List (BitVec 32) := (verifyCode.drop 1367).take 20
private theorem codeAt_vg : CodeAt verifyImage 0x255c#64 vgLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl
shrincs_block vgSym := symRun {} vgLit 0x1000#64 28
private theorem vgIndep : allPcIndep vgLit = true := rfl
private theorem vgPres : regFilePreserved [.x5, .x6, .x7, .x11] vgSym.res.st.regs = true := rfl

private theorem vrCallVg : ∀ s : MachineState, s.pc = TP 27 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 28)).setPC 0x255c#64) :=
  Steps.of_jal_ra_code codeAt_verifyTop 27 0x4f0010ef#32 _ rfl rfl _ _ rfl (by decide)

set_option maxHeartbeats 800000 in
private theorem vgate_spec (mAns : BitVec 256) (w : Node) (hw : InGC w)
    (s : MachineState) (hpc : s.pc = TP 27) (hdig : DigValid mAns s) (hn : NarrAt s 180 (gcSplice w 0)) :
    ∃ t, Steps verifyImage s 21 21 t ∧ t.pc = AutoLayout.VR_PC_bgs_check_hmsg ∧ t.getReg .x1 = TP 28 ∧
      DigValid (gateXor (gateC16 mAns) mAns) t ∧ NarrAt t 180 (gcSplice w (gateC16 mAns)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x11] s t ∧
      MemEqOutside [(0x1240, 0x1250), (0x4680, 0x4688)] s t := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  obtain ⟨hn0, hn8, hn16⟩ := hn
  have hstJ := vrCallVg s hpc
  set sJ := (s.setReg .x1 (TP 28)).setPC 0x255c#64 with hsJ
  have hmJ : ∀ a, sJ.getMem a = s.getMem a := memEq_jal s _ _
  have hobl : vgSym.res.obligs sJ := by
    (simp only [Result.obligs, vgSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]) <;> decide
  have hst := symRun_reloc vgSym vgIndep codeAt_vg sJ rfl hobl
  set t := vgSym.res.st.toState sJ (vgSym.res.pc.eval sJ + (0x255c#64 - 0x1000#64)) with ht
  have hregs : RegsPreserved [.x5, .x6, .x7, .x11] sJ t := SymState.regsPreserved vgPres sJ _
  have hm : MemEqOutside [(0x1240, 0x1250), (0x4680, 0x4688)] sJ t := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha1 := ha (0x1240, 0x1250) (by simp)
    have ha2 := ha (0x4680, 0x4688) (by simp)
    simp only [vgSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at ha1 ha2; revert ha1 ha2; decide)
  have hd0J : sJ.getMem 0x1240#64 = hMsgW0 mAns := (hmJ _).trans hd0
  have hd1J : sJ.getMem 0x1248#64 = hMsgW1 mAns := (hmJ _).trans hd1
  have hn0J : sJ.getMem 0x4680#64 = nodeLo0 (gcSplice w 0) := (hmJ _).trans hn0
  have hc := gateC16_lt mAns
  refine ⟨t, Steps.of_eq (hstJ.trans hst) rfl rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [ht, SymState.toState_pc, vgSym.res, E.eval]; decide
  · rw [hregs .x1 (by decide)]; exact jal_ra s _ _
  · show t.getMem 0x1240#64 = _
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hd0J]
    rw [hMsgW0_gateClear]; rfl
  · show t.getMem 0x1248#64 = _
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hd1J]
    rw [hMsgW1_gateClear]; rfl
  · rw [show ADDR_DIG + 16#64 = 0x1250#64 by decide, hm 0x1250#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x1250#64 : Word) = ADDR_DIG + 16#64 by decide, hd2, hMsgW2_gateXor]
  · rw [show ADDR_DIG + 24#64 = 0x1258#64 by decide, hm 0x1258#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x1258#64 : Word) = ADDR_DIG + 24#64 by decide, hd3, hMsgW3_gateXor]
  · rw [show narrW 180 0 = 0x4680#64 by decide]
    simp only [ht, SymState.toState_getMem, vgSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceEq, ↓reduceIte, hn0J, hd0J, hd1J]
    rw [← nodeLo0_gcSplice_or hw hc, ← gateC16_word mAns]; rfl
  · rw [show narrW 180 8 = 0x4688#64 by decide, hm 0x4688#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x4688#64 : Word) = narrW 180 8 by decide, hn8, nodeLo1_gcSplice hw hc]
  · rw [show narrW 180 16 = 0x4690#64 by decide, hm 0x4690#64 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
      hmJ, show (0x4690#64 : Word) = narrW 180 16 by decide, hn16, nodeHiBit_gcSplice hw hc]
  · intro r hr
    rw [hregs r (fun h => hr (by simp at h ⊢; tauto)), jal_getReg s _ _ r (fun h => hr (by simp at h ⊢; tauto))]
  · intro a ha; rw [hm a ha, hmJ]

private theorem ver_fail_eq : AutoLayout.VR_PC_ver_fail = TP 343 := by decide

/-! ============================================================================
    SECTION 4: Halt / Reject Helper (`ver_fail`, words `326..328`)
    ============================================================================ -/

private theorem verFail_steps (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage (TP 343) vrBlkFail :=
    CodeAt.sub codeAt_verifyTop 343 2 (by rw [verifyTopCode_len]; decide)
  have hpc' : s.pc = TP 343 := hpc.trans ver_fail_eq
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc' trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (TP 343 - 0x1000#64)) with ht
  have htpc : t.pc = TP 345 := by
    simp only [ht, SymState.toState_pc, vrSymFail.res, E.eval] <;> decide
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 345 _ rfl t htpc, decode_ecall]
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
    SECTION 5: Final PK Check (words `316..325`)
    ============================================================================ -/

private theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option (BitVec 256)) (s : MachineState)
    (hinp : InputsIntact s₀ s)
    (hmatch : match htRes with
      | none => s.pc = AutoLayout.VR_PC_ver_fail
      | some topRoot => s.pc = TP 333 ∧ HoutAt s topRoot) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) 9
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 9) := by
  have hsubPk0 : CodeAt verifyImage (TP 333) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 333 4 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (TP 337) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 337 3 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (TP 340) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 340 2 (by rw [verifyTopCode_len]; decide)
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
    set s1 := vrSymPk0.res.st.toState s (vrSymPk0.res.pc.eval s + (TP 333 - 0x1000#64)) with hs1_def
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_6 : s1.getReg .x6 = 0x1000#64 := by simp [hs1_def, vrSymPk0.res, RegFile.get, E.eval]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    have hh8' : s1.getMem 4616#64 = topRoot.extractLsb' 64 64 := by rw [hmem1, hh8]
    have ha520 : (4096#64 : Word) + 520#64 = 4616#64 := by decide
    have ha40 : (0#64 : Word) + 40#64 = 40#64 := by decide
    by_cases hlo0 : topRoot.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = TP 337 := by
        simp only [hs1_def, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, BinOp.eval, hh0, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          <;> decide
      have hoblPk1 : vrSymPk1.res.obligs s1 := by
        simp only [Result.obligs, vrSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_6]
        decide
      have hstPk1 : Steps verifyImage s1 3 3 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 hoblPk1
      set s2 := vrSymPk1.res.st.toState s1 (vrSymPk1.res.pc.eval s1 + (TP 337 - 0x1000#64)) with hs2_def
      by_cases hlo1 : topRoot.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hpk_eq : pkRootOf topRoot = pk := (pkRootOf_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = TP 340 := by
          simp only [hs2_def, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_6,
            ha520, hh8', hpk1', hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            <;> decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2 (vrSymOk.res.pc.eval s2 + (TP 340 - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = TP 342 := by
          simp only [hs3_def, SymState.toState_pc, vrSymOk.res, E.eval] <;> decide
        have hOkSteps : Steps verifyImage s 9 9 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨⟨by rw [top_fetch_eq 342 _ rfl s3 hpc3, decode_ecall],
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

private theorem htSafe_bgs : HtSafe verBgsFtsMem := by unfold HtSafe verBgsFtsMem; decide

private theorem verify_tail (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hp : EncodableFull p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (s : MachineState) (hpc : s.pc = TP 30) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid ans s) (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hranks : RanksAt ans s) (hinp : InputsIntact s₀ s) (hsel : SelTableAt s) :
    SimRun verifyImage s
      (do
        let children ← bgsVerifyFtsM gd (bgsNodesOf p)
        let topRes ← verifyHtLoop p D_LAYERS gd.pos.toNat children
        match topRes with
        | none => pure none
        | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      126520
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 462900) := by
  have hnbgs : NarrBgsAt s p := fun i hi => by
    have hnc : narrCarryLayer i = none := by
      unfold narrCarryLayer
      by_cases h141 : i < 141
      · rw [if_pos h141]
      · rw [if_neg h141]; have : i = 141 ∨ i = 142 ∨ i = 143 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    exact hinv.1.narrAt_of_nonCarried (by unfold N_NARR; omega) hnc
  have hfts := verBgsFts_spec ans gd hdec p s hpc hdig.1 hdig.2.1 hnbgs hccap hdp hranks
  have hsp_al : SP_INIT.toNat % 8 = 0 := spOK_init.1
  have hsp_lo : 0x6000 ≤ SP_INIT.toNat := spOK_init.2.1
  have hsp_hi : SP_INIT.toNat ≤ MEMORY_BYTES := spOK_init.2.2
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
      have hht := verHt_spec p hp SP_INIT hsp_al hsp_lo hsp_hi hctrs
        (by rw [show SP_INIT = SEL_BASE from rfl, SEL_BASE_toNat]) gd.pos.toNat ch s1 gd.pos.isLt
        hpc1 hsp1 hx4 hC1 hinv1 (hsel.of_memEqOutside hm1 (by unfold verBgsFtsMem SEL_LO; decide))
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
    SECTION 7: `check_hmsg` / `extract_ranks` (words `27..29`), then the tail
    ============================================================================ -/

private theorem htSafe_er : HtSafe bgsExtractRanksMem := by unfold HtSafe bgsExtractRanksMem; decide

private theorem verify_phase2_chk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hp : EncodableFull p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24) (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_bgs_check_hmsg) (hra : s.getReg .x1 = TP 28)
    (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match decodeHMsg mAns with
       | none => pure none
       | some gd => do
           let children ← bgsVerifyFtsM gd (bgsNodesOf p)
           let topRes ← verifyHtLoop p D_LAYERS gd.pos.toNat children
           match topRes with
           | none => pure none
           | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      126920
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 463500) := by
  have hsubChk : CodeAt verifyImage (TP 28) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 28 1 (by rw [verifyTopCode_len]; decide)
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig
  -- `bgs_check_hmsg` (≤ 42 steps), entered from `vgate` with `ra = TP 28`
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_verify mAns s hpc hd0 hd1 hd2 hd3
  have hpcC1' : sC1.pc = TP 28 := by rw [hpcC1, hra] <;> decide
  have hmemC1 : ∀ a, sC1.getMem a = s.getMem a := fun a => hmemCh a
  have hspC1 : sC1.getReg .x2 = SP_INIT :=
    (hregsCh .x2 (by unfold bgsCheckHMsgClob; decide)).trans hsp
  -- beqz a0, ver_fail (word 28)
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (TP 28 - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans (hmemC1 a)
  have hChkAll : Steps verifyImage s (kCh + 1) (cCh + 1) s7 :=
    Steps.of_eq (hstCh.trans hstChk) (by omega) (by omega)
  have hiff := decodeHMsg_isSome_iff_gateOk mAns
  cases hdm : decodeHMsg mAns with
  | none =>
    have hg : ¬ hmsgGateOk mAns := fun hg => by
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
  | some gd =>
    have hg : hmsgGateOk mAns := hiff.mp (by rw [hdm]; rfl)
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by rw [hsC1_a0, if_pos hg]
    have hpc7 : s7.pc = TP 29 := by
      simp only [hs7_def, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        <;> decide
    -- jal bgs_extract_ranks (word 29) + `bgs_extract_ranks` (160 steps, 214 cycles)
    have hstJE := vrCallEr s7 hpc7
    set s8 := (s7.setReg .x1 (TP 30)).setPC AutoLayout.VR_PC_bgs_extract_ranks with hs8
    have hmem8 : ∀ a, s8.getMem a = s.getMem a := fun a => (memEq_jal s7 _ _ a).trans (hmem7 a)
    have hsel8 : SelTableAt s8 := hsel.of_getMem_eq (fun a _ => hmem8 a)
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec codeAt_bgsExtractRanks_verify mAns s8 (jal_pc s7 _ _)
        (by rw [hmem8]; exact hd2) (by rw [hmem8]; exact hd3) hsel8
    have hra8 : s8.getReg .x1 = TP 30 := jal_ra s7 _ _
    have hpc9' : s9.pc = TP 30 := by rw [hpc9, hra8] <;> decide
    have hm9 : MemEqOutside bgsExtractRanksMem s s9 := fun a ha => (hmem9 a ha).trans (hmem8 a)
    have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      unfold bgsExtractRanksMem; decide
    have hsp9 : s9.getReg .x2 = SP_INIT :=
      (hregs9 .x2 (by unfold bgsExtractRanksClob; decide)).trans
        ((jal_getReg s7 _ _ .x2 (by decide)).trans ((hregs7 .x2 (by decide)).trans hspC1))
    have hdig9 : DigValid mAns s9 :=
      DigValid.of_memEqOutside ⟨hd0, hd1, hd2, hd3⟩ hm9 (by unfold bgsExtractRanksMem; decide)
    have hPre : Steps verifyImage s (kCh + 1 + 1 + 160) (cCh + 1 + 1 + 214) s9 :=
      Steps.of_eq ((hChkAll.trans hstJE).trans hst9) (by omega) (by omega)
    refine (SimRun.steps_then hPre
      (verify_tail s₀ pk hpk₀ p hp hctrs mAns gd hdm s9 hpc9' hsp9 hdig9
        (hinv.of_memEqOutside hm9 htSafe_er)
        (ccap_of_memEqOutside hccap hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        (dp_of_memEqOutside hdp hm9 hal_er (by unfold bgsExtractRanksMem; decide))
        hranks9
        (hinp.of_memEqOutside hm9 (by unfold bgsExtractRanksMem; decide))
        (hsel.of_memEqOutside hm9 (by unfold bgsExtractRanksMem SEL_LO; decide)))).conseq (by omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    exact ⟨hh, by simp only [ExecCost.add]; omega⟩

private theorem ctrsHtAt_gcSplice {p : ParsedSig} {c c' : Nat} {s : MachineState}
    (h : CtrsHtAt (gcSpliceSig p c) s) : CtrsHtAt (gcSpliceSig p c') s := h

private theorem ctrsHt_lt_gcSplice {p : ParsedSig} {c : Nat} (h : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24) :
    ∀ l : Fin D_LAYERS, (gcSpliceSig p c).ctrsHt l < 2 ^ 24 := h

set_option maxRecDepth 100000 in
/-- Phase 2 from word `27` (gate carry): `vgate` splices `c16 = gateC16 mAns` into `NARR[180]` and clears it in
    `DIG`, then `verify_phase2_chk` on `gcSpliceSig p0 c16` and `gateXor c16 mAns` (`decodeHMsgLo mAns`). -/
private theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p0 : ParsedSig) (hp0 : Encodable p0) (hctrs : ∀ l : Fin D_LAYERS, p0.ctrsHt l < 2 ^ 24) (mAns : BitVec 256)
    (s : MachineState) (hpc : s.pc = TP 27) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid mAns s) (hinv : HtInv (gcSpliceSig p0 0) s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (match decodeHMsgLo mAns with
       | none => pure none
       | some gd => do
           let children ← bgsVerifyFtsM gd (bgsNodesOf (gcSpliceSig p0 (gateC16 mAns)))
           let topRes ← verifyHtLoop (gcSpliceSig p0 (gateC16 mAns)) D_LAYERS gd.pos.toNat children
           match topRes with
           | none => pure none
           | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      126945
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 463525) := by
  have hw : InGC (narrNodeOf p0 180) := inGC_of_encodable hp0
  have hc := gateC16_lt mAns
  have hn180 : NarrAt s 180 (gcSplice (narrNodeOf p0 180) 0) := by
    have h := hinv.1 180 (by decide)
    unfold NarrAtVer at h
    rw [show narrCarryLayer 180 = none by decide, narrNodeOf_gcSpliceSig, if_pos rfl] at h
    exact h
  obtain ⟨t, hst, hpcT, hraT, hdigT, hnT, hregsT, hm⟩ := vgate_spec mAns _ hw s hpc hdig hn180
  have hal : ∀ rng ∈ [((0x1240 : Nat), (0x1250 : Nat)), (0x4680, 0x4688)], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    decide
  have hinvT : HtInv (gcSpliceSig p0 (gateC16 mAns)) t := by
    refine ⟨fun i hi => ?_, VerHtLoop.htParams_of_memEqOutside hinv.2.1 hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
      ctrsHt_of_memEqOutside (ctrsHtAt_gcSplice hinv.2.2) hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)⟩
    by_cases h180 : i = 180
    · subst h180
      unfold NarrAtVer
      rw [show narrCarryLayer 180 = none by decide, narrNodeOf_gcSpliceSig, if_pos rfl]
      exact hnT
    · have hprev := hinv.1 i hi
      rw [narrNodeOf_gcSpliceSig, if_neg h180] at hprev ⊢
      have hiN : i < 181 := hi
      have hsame : ∀ off < 24, t.getMem (narrW i off) = s.getMem (narrW i off) := fun off hoff => by
        have hN : (narrW i off).toNat = 0x3000 + 32 * i + off := narrW_toNat (by unfold N_NARR; omega) (by omega)
        exact hm (narrW i off) (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega))
      unfold NarrAtVer at hprev ⊢
      cases hcl : narrCarryLayer i with
      | some l => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                         (hsame 16 (by norm_num)).trans hprev.2.2⟩
      | none => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                       (hsame 16 (by norm_num)).trans hprev.2.2⟩
  refine (SimRun.steps_then hst (verify_phase2_chk s₀ pk hpk₀ (gcSpliceSig p0 (gateC16 mAns))
      (encodableFull_gcSpliceSig hp0 hc) (ctrsHt_lt_gcSplice hctrs) (gateXor (gateC16 mAns) mAns) t hpcT hraT
      (by rw [hregsT .x2 (by decide), hsp]) hdigT hinvT
      (ccap_of_memEqOutside hccap hm hal (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
      (dp_of_memEqOutside hdp hm hal (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
      (hsel.of_memEqOutside hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                   rcases hr with rfl | rfl <;> (unfold SEL_LO; decide)))
      (hinp.of_memEqOutside hm (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)))).conseq (by omega) ?_
  rintro t' res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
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
    (p0 : ParsedSig) (hp0 : Encodable p0) (hctrs : ∀ l : Fin D_LAYERS, p0.ctrsHt l < 2 ^ 24)
    (s : MachineState) (hpc : s.pc = TP 4) (hsp : s.getReg .x2 = SP_INIT)
    (hinv : HtInv (gcSpliceSig p0 0) s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let hAns ← hQuery (wireHMsg p0.r msg)
        match decodeHMsgLo hAns with
        | none => pure none
        | some gd => do
            let children ← bgsVerifyFtsM gd (bgsNodesOf (gcSpliceSig p0 (gateC16 hAns)))
            let topRes ← verifyHtLoop (gcSpliceSig p0 (gateC16 hAns)) D_LAYERS gd.pos.toNat children
            match topRes with
            | none => pure none
            | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none)
      127345
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 464525) := by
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
  have hnarr2 : NarrAt s2 12 (narrNodeOf (gcSpliceSig p0 0) 12) := by
    have h := hinv.1.narrAt_lt141 (i := 12) (by decide)
    exact ⟨(hmem2 _).trans h.1, (hmem2 _).trans h.2.1, (hmem2 _).trans h.2.2⟩
  obtain ⟨s3, hst3, hpc3, h14, h15, h16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 (jal_pc s1 _ _) 12 (by decide) hs2_10 _ hnarr2
  have hR : narrNodeOf (gcSpliceSig p0 0) 12 = p0.r.setWidth 129 := by
    rw [narrNodeOf_gcSpliceSig, if_neg (by decide)]; exact narrNodeOf_R p0
  rw [hR] at h14 h15 h16
  obtain ⟨hr0, hr1, hr2⟩ := rVal_hmsg_regs p0.r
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
  have hquery : hashInput s4 = wireHMsg p0.r msg := by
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
  have hinv3 : HtInv (gcSpliceSig p0 0) s3 := hinv.of_memEq hmem3'
  have hinv4 : HtInv (gcSpliceSig p0 0) s4 := hinv3.of_memEqOutside hm4 htSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 :=
    ccap_of_memEqOutside (ccap_of_memEq hccap hmem3') hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside (dp_of_memEq hdp hmem3') hm4 hal_hbuf (by decide)
  have hsel4 : SelTableAt s4 :=
    (hsel.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold SEL_LO; decide)
  have hinp4 : InputsIntact s₀ s4 := hinp3.of_memEqOutside hm4 (by decide)
  have hsp4 : s4.getReg .x2 = SP_INIT := by rw [hregs4 .x2 (by decide), hsp3]
  have hPre : Steps verifyImage s (1 + 1 + 7 + 20) (1 + 1 + 7 + 20) s4 :=
    Steps.of_eq (((hst1.trans hstJ).trans hst3).trans hst4) (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs4_5 hvalid hquery)
  refine (SimRun.bind hHMsgRun (m₂ := 126945)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 463525)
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
      exact verify_phase2 s₀ pk hpk₀ p0 hp0 hctrs mAns (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide))
        (hsel4.of_memEqOutside hmH (by unfold SEL_LO; decide))
        (hinp4.of_memEqOutside hmH (by decide)))).conseq (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 9: Tables, `unpack_sig` (words `0..3`) and the master `SimRun`
    ============================================================================ -/

/-! ### Loader: transmitted `2,891 B` signature -> internal `2,892 B` wire `PublicWire.widen w` -/

set_option maxRecDepth 100000 in
/-- Byte `j` of the widened wire: byte `147` is zero, byte `2889` is the transmitted byte `147`. -/
private theorem widen_byte (w : Bytes PUB_BYTES) (j : Nat) (hj : j < S_BYTES) :
    (PublicWire.widen w).extractLsb' (8 * j) 8 =
      if j = 147 then 0#8 else if j = 2889 then w.extractLsb' (8 * 147) 8 else w.extractLsb' (8 * j) 8 := by
  unfold S_BYTES at hj
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_extractLsb', PublicWire.widen_getLsbD]
  simp only [hb, decide_true, Bool.true_and]
  by_cases h147 : j = 147
  · subst h147
    rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
    simp
  · rw [if_neg h147]
    by_cases h2889 : j = 2889
    · subst h2889
      rw [if_pos rfl, BitVec.getLsbD_extractLsb', if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      simp only [hb, decide_true, Bool.true_and]
      congr 1; omega
    · rw [if_neg h2889, BitVec.getLsbD_extractLsb']
      simp only [hb, decide_true, Bool.true_and]
      by_cases hlo : 8 * j + b < 1176
      · rw [if_pos hlo]
      · rw [if_neg hlo, if_neg (by omega), if_pos (by omega)]

private theorem trunc8_zext8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

/-- **The loader**: from the contract's initial state on a transmitted signature `w`, `9` steps reach
    `init_tables` with `ra = _start + 4`, the internal wire `PublicWire.widen w` at `SIG = 80` and everything else
    (the select table, `pk`, `msg`, `sp`) as loaded. -/
private theorem loader_spec (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    ∃ sA : MachineState,
      Steps verifyImage (initialState submission .verify (msg, pk, w)) 9 9 sA ∧
      sA.pc = AutoLayout.VR_PC_init_tables ∧ sA.getReg .x1 = TP 1 ∧ sA.getReg .x2 = SP_INIT ∧
      SelTableAt sA ∧ SigBytesAt sA (PublicWire.widen w) ∧
      (∀ k < 2, sA.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64) ∧
      (∀ k < 4, sA.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) := by
  set s0 := initialState submission .verify (msg, pk, w) with hs0
  have hpc0 : s0.pc = 0x1000#64 := initialState_verify_pc msg pk w
  -- word 0: `j loader`
  have hsubE : CodeAt verifyImage (TP 0) vrBlkEntry :=
    CodeAt.sub codeAt_verifyTop 0 1 (by rw [verifyTopCode_len]; decide)
  have hstE := symRun_reloc vrSymEntry vrIndepEntry hsubE s0 (by rw [hpc0]; decide) trivial
  set s1 := vrSymEntry.res.st.toState s0 (vrSymEntry.res.pc.eval s0 + (TP 0 - 0x1000#64)) with hs1
  have hpc1 : s1.pc = 0x23bc#64 := by simp only [hs1, SymState.toState_pc, vrSymEntry.res, E.eval]; decide
  have hr1 : RegsPreserved [] s0 s1 := SymState.regsPreserved vrPresEntry s0 _
  have hm1 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil vrMemNilEntry s0 _
  -- `li t1, 2047; li t2, 0`
  have hstA := symRun_reloc vrSymLdA vrIndepLdA codeAt_ldA s1 hpc1 trivial
  set s2 := vrSymLdA.res.st.toState s1 (vrSymLdA.res.pc.eval s1 + (0x23bc#64 - 0x1000#64)) with hs2
  have hpc2 : s2.pc = 0x23c4#64 := by simp only [hs2, SymState.toState_pc, vrSymLdA.res, E.eval]; decide
  have hr2 : RegsPreserved [.x6, .x7] s1 s2 := SymState.regsPreserved vrPresLdA s1 _
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vrMemNilLdA s1 _
  have h2x6 : s2.getReg .x6 = 2047#64 := by
    simp only [hs2, SymState.toState_getReg, vrSymLdA.res, RegFile.get, E.eval] <;> decide
  have h2x7 : s2.getReg .x7 = 0#64 := by
    simp only [hs2, SymState.toState_getReg, vrSymLdA.res, RegFile.get, E.eval] <;> decide
  -- `lbu t0, -1820(t1)`: signature byte `147`
  have ha227 : s2.getReg .x6 + signExtend12 0x8e4#12 = 227#64 := by rw [h2x6]; decide
  have hf3 : fetch verifyImage s2 = some (.base (.LBU .x5 .x6 0x8e4#12)) := by
    rw [CodeAt.fetch_at codeAt_loader 2 0x8e434283#32 rfl s2 (by rw [hpc2]; decide)]; rfl
  have hv3 : accessValid (s2.getReg .x6 + signExtend12 0x8e4#12) 1 = true := by
    rw [ha227]; exact accessValid_of_nat _ 1 (by unfold MEMORY_BYTES; decide) (by decide)
  have hst3 := Steps.of_lbu hf3 hv3
  set s3 := (s2.setReg .x5 ((s2.getByte (s2.getReg .x6 + signExtend12 0x8e4#12)).zeroExtend 64)).setPC
    (s2.pc + 4#64) with hs3
  have hpc3 : s3.pc = 0x23bc#64 + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3]; change s2.pc + 4#64 = _; rw [hpc2]; decide
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    simp only [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have h3x5 : s3.getReg .x5 = (s0.getByte 227#64).zeroExtend 64 := by
    simp only [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ .x0), ha227]
    rw [getByte_congr hm2, getByte_congr hm1]
  have h3x6 : s3.getReg .x6 = 2047#64 := by
    simp only [hs3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide), h2x6]
  have h3x7 : s3.getReg .x7 = 0#64 := by
    simp only [hs3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x5 .x7 _ (by decide), h2x7]
  -- `sb t0, 922(t1)`: signature byte `2889`
  have ha2969 : s3.getReg .x6 + signExtend12 922#12 = 2969#64 := by rw [h3x6]; decide
  obtain ⟨s4, hst4, hpc4, hm4, hr4⟩ := step_sb codeAt_loader 3 0x38530d23#32 (rs1 := .x6) (rs2 := .x5)
    (off := 922#12) rfl rfl s3 hpc3
    (by rw [ha2969]; exact accessValid_of_nat _ 1 (by unfold MEMORY_BYTES; decide) (by decide))
  -- `sb t2, -1820(t1)`: signature byte `147` := 0
  have h4x6 : s4.getReg .x6 = 2047#64 := (hr4 .x6 (by simp)).trans h3x6
  have h4x7 : s4.getReg .x7 = 0#64 := (hr4 .x7 (by simp)).trans h3x7
  have ha227' : s4.getReg .x6 + signExtend12 0x8e4#12 = 227#64 := by rw [h4x6]; decide
  obtain ⟨s5, hst5, hpc5, hm5, hr5⟩ := step_sb codeAt_loader 4 0x8e730223#32 (rs1 := .x6) (rs2 := .x7)
    (off := 0x8e4#12) rfl rfl s4 hpc4
    (by rw [ha227']; exact accessValid_of_nat _ 1 (by unfold MEMORY_BYTES; decide) (by decide))
  -- `li ra, 0x1004; j init_tables`
  have hpc5' : s5.pc = 0x23d0#64 := by rw [hpc5]; decide
  have hstB := symRun_reloc vrSymLdB vrIndepLdB codeAt_ldB s5 hpc5' trivial
  set sA := vrSymLdB.res.st.toState s5 (vrSymLdB.res.pc.eval s5 + (0x23d0#64 - 0x1000#64)) with hsA
  have hrB : RegsPreserved [.x1] s5 sA := SymState.regsPreserved vrPresLdB s5 _
  have hmB : ∀ a, sA.getMem a = s5.getMem a := SymState.memEq_of_nil vrMemNilLdB s5 _
  -- the bytes of `sA`
  have hbyte : ∀ a : Word, sA.getByte a =
      if a = 227#64 then 0#8 else if a = 2969#64 then s0.getByte 227#64 else s0.getByte a := by
    intro a
    rw [getByte_congr hmB, getByte_congr hm5, ha227', h4x7]
    by_cases h1 : a = 227#64
    · subst h1; rw [getByte_setByte_eq, if_pos rfl]; decide
    · rw [getByte_setByte_ne _ _ _ _ h1, if_neg h1, getByte_congr hm4, ha2969, h3x5]
      by_cases h2 : a = 2969#64
      · subst h2; rw [getByte_setByte_eq, if_pos rfl, trunc8_zext8]
      · rw [getByte_setByte_ne _ _ _ _ h2, if_neg h2, getByte_congr hm3, getByte_congr hm2, getByte_congr hm1]
  -- dwords other than `224` and `2968` are unchanged
  have h224 : (alignToDword 227#64).toNat = 224 := by rw [alignToDword_toNat]; rfl
  have h2968 : (alignToDword 2969#64).toNat = 2968 := by rw [alignToDword_toNat]; rfl
  have hfr : ∀ wa : Word, wa.toNat ≠ 224 → wa.toNat ≠ 2968 → sA.getMem wa = s0.getMem wa := by
    intro wa h1 h2
    have n1 : wa ≠ alignToDword 227#64 := fun h => h1 (by rw [h, h224])
    have n2 : wa ≠ alignToDword 2969#64 := fun h => h2 (by rw [h, h2968])
    rw [hmB, hm5, ha227', getMem_setByte_ne _ _ _ _ n1, hm4, ha2969, getMem_setByte_ne _ _ _ _ n2, hm3, hm2, hm1]
  refine ⟨sA, Steps.of_eq ((((hstE.trans hstA).trans hst3).trans hst4).trans (hst5.trans hstB)) rfl rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hsA, SymState.toState_pc, vrSymLdB.res, E.eval]; decide
  · simp only [hsA, SymState.toState_getReg, vrSymLdB.res, RegFile.get, E.eval] <;> decide
  · rw [hrB .x2 (by decide), hr5 .x2 (by simp), hr4 .x2 (by simp)]
    simp only [hs3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x5 .x2 _ (by decide), hr2 .x2 (by decide), hr1 .x2 (by simp)]
    exact initialState_verify_sp msg pk w
  · refine (initialState_verify_sel msg pk w).of_getMem_eq (fun a ha => ?_)
    exact hfr a (by unfold SEL_LO at ha; omega) (by unfold SEL_LO at ha; omega)
  · intro j hj
    rw [hbyte, widen_byte w j hj]
    unfold S_BYTES at hj
    by_cases h147 : j = 147
    · subst h147; rw [if_pos (by decide), if_pos rfl]
    · have hne1 : BitVec.ofNat 64 (80 + j) ≠ 227#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_small (by omega)] at this
        exact h147 (by have : (227#64 : Word).toNat = 227 := rfl; omega)
      rw [if_neg hne1, if_neg h147]
      by_cases h2889 : j = 2889
      · subst h2889
        rw [if_pos (by decide), if_pos rfl]
        exact initialState_verify_sigBytes msg pk w 147 (by decide)
      · have hne2 : BitVec.ofNat 64 (80 + j) ≠ 2969#64 := by
          intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_small (by omega)] at this
          exact h2889 (by have : (2969#64 : Word).toNat = 2969 := rfl; omega)
        rw [if_neg hne2, if_neg h2889]
        exact initialState_verify_sigBytes msg pk w j (by unfold PUB_BYTES; omega)
  · intro k hk
    rw [hfr _ (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_PK; omega)]; unfold LAYOUT_PK; omega)
      (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_PK; omega)]; unfold LAYOUT_PK; omega)]
    exact initialState_verify_pk msg pk w k hk
  · intro k hk
    rw [hfr _ (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_MSG; omega)]; unfold LAYOUT_MSG; omega)
      (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_MSG; omega)]; unfold LAYOUT_MSG; omega)]
    exact initialState_verify_msg msg pk w k hk

/-- Proved worst-case `verify` cycle count (accept path; every reject path is cheaper):
    `(1 + 221) + (1 + 15,429) + (1 + 42,807) + 1` (tables, `unpack_sig`, `bnez`)
    `+ 1 + (1 + 7) + 20 + 130` (`R`, `H_msg` block and compression)
    `+ (1 + 42) + 1 + (1 + 214)` (`check_hmsg`, `beqz`, `extract_ranks`)
    `+ 112,254 + (1 + 311,809) + 9` (BGS FTS, HT loop, PK check) `+ 1` (halting `ecall`). -/
def VERIFY_CYCLES_MAX : Nat := 528000

theorem verify_cycles_max_le : VERIFY_CYCLES_MAX ≤ C_LIMIT := by decide

/-- With the loader (`9` extra steps from `_start`), the proved bound is `VERIFY_CYCLES_MAX + 9`. -/
theorem verify_cycles_top_le : VERIFY_CYCLES_MAX + 9 ≤ C_LIMIT := by decide

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel). -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = AutoLayout.VR_PC_init_tables) (hra₀ : s₀.getReg .x1 = TP 1)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsel₀ : SelTableAt s₀)
    (hsig₀ : SigBytesAt s₀ sig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) :
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig))
      200000
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  -- (a) init_tables (entered from the loader with `ra = _start + 4`)
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec codeAt_initTables_verify s₀ hpc₀
  have hraA : s₀.getReg .x1 = TP 1 := hra₀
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
  have hm0A : ∀ a, s₀.getMem a = s₀.getMem a := fun _ => rfl
  have hinpC : InputsIntact s₀ sC := by
    have h1 : InputsIntact s₀ s1 :=
      ((InputsIntact.refl s₀).of_memEq hm0A).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
    have h2 : InputsIntact s₀ s2 :=
      (h1.of_memEq (memEq_jal s1 _ _)).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)
    exact h2.of_memEq (memEq_jal s2 _ _)
  have hspC : sC.getReg .x2 = SP_INIT :=
    (jal_getReg s2 _ _ .x2 (by decide)).trans ((hregs2 .x2 (by unfold bgsBuildDpClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by unfold initTablesClob; decide)).trans hsp₀)))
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
  -- (c') bnez a0, ver_fail (word 3)
  have hsubPad : CodeAt verifyImage (TP 3) vrBlkPadChk :=
    CodeAt.sub codeAt_verifyTop 3 1 (by rw [verifyTopCode_len]; decide)
  have hstPad : Steps verifyImage s3 1 1 _ := symRun_reloc vrSymPadChk vrIndepPadChk hsubPad s3 hpc3' trivial
  set s3b := vrSymPadChk.res.st.toState s3 (vrSymPadChk.res.pc.eval s3 + (TP 3 - 0x1000#64)) with hs3b
  have hregs3b : RegsPreserved [] s3 s3b := SymState.regsPreserved vrPresPadChk s3 _
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilPadChk s3 _
  have hPre3 : Steps verifyImage s₀ (245 + 1 + kDp + 1 + k3 + 1) (269 + 1 + cDp + 1 + c3 + 1) s3b :=
    Steps.of_eq (((((hst1.trans hstJ2).trans hst2).trans hstJ3).trans hst3).trans hstPad)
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
    obtain ⟨hk3e, hc3e, ha0, hnarr3, hctr3⟩ := hsome3 p hdec
    have hpc3b : s3b.pc = TP 4 := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    have hinv3b : HtInv (gcSpliceSig p 0) s3b := by
      refine HtInv.of_memEq ⟨hnarr3, hpar3, fun l => ?_⟩ hmem3b
      rw [← ctrW_eq]; exact hctr3 l
    refine (SimRun.steps_then hPre3
      (verify_phase1 s₀ msg pk hpk₀ hmsg₀ p (decodeSig_encodable hdec) (ctrsHt_lt hdec) s3b hpc3b
        (by rw [hregs3b .x2 (by decide), hsp3]) hinv3b
        (ccap_of_memEq hccap3 hmem3b) (dp_of_memEq hdp3 hmem3b)
        (hsel3.of_getMem_eq (fun a _ => hmem3b a)) (hinp3.of_memEq hmem3b))).conseq
      (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega

/-! ============================================================================
    SECTION 10: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

/-- Entry adapter from `initialState submission .verify` on a transmitted signature `w`: the loader
    (`loader_spec`), then the abstract-state master simulation on the internal wire `PublicWire.widen w`. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, w)) (verifyIdeal (msg, pk, PublicWire.widen w))
      (9 + 200000)
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX + 9) := by
  obtain ⟨sA, hst, hpcA, hraA, hspA, hselA, hsigA, hpkA, hmsgA⟩ := loader_spec msg pk w
  refine (SimRun.steps_then hst (verify_simRun_aux msg pk (PublicWire.widen w) sA hpcA hraA hspA hselA hsigA
    hpkA hmsgA)).conseq le_rfl ?_
  rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add]; omega

/-- Lockstep simulation (loader included) with the proved worst-case cycle count `VERIFY_CYCLES_MAX + 9`. -/
theorem verify_execSim_tight (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY_CYCLES_MAX + 9)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (PublicScheme.publicProgram .verify input) := by
  rcases input with ⟨msg, pk, w⟩
  show ExecSim _ _ (verifyIdeal (msg, pk, PublicWire.widen w))
  refine (verify_simRun msg pk w).halt (by decide : 9 + 200000 + 1 ≤ CYCLE_LIMIT) ?_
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
      (PublicScheme.publicProgram .verify input) :=
  (verify_execSim_tight input).conseq fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, le_trans h3 verify_cycles_top_le⟩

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


private theorem image_verify : submission.image .verify = verifyImage := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).1, image_verify]
  exact ((verify_execSim input).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (PublicScheme.publicProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).2.1, image_verify]
  exact ((verify_execSim input).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (PublicScheme.publicProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, image_verify]
  exact le_of_eq ((verify_execSim input).hashCalls_eq h).symm

/-- Sharper than the certificate needs: `≤ 482,953` cycles (`83.3 %` of `C_LIMIT`). -/
theorem verify_cycles_tight : submission.VerificationCycles (VERIFY_CYCLES_MAX + 9) := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2, image_verify]
  exact ((verify_execSim_tight input).eval h).2.2

theorem verify_cycles : submission.VerificationCycles 577800 :=
  fun h input => le_trans (verify_cycles_tight h input) verify_cycles_top_le

theorem verify_compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions h input]
  rcases input with ⟨msg, pk, w⟩
  have hle : compBlocks h (PublicScheme.publicProgram .verify (msg, pk, w)) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h (msg, pk, PublicWire.widen w)
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
