import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# Second Call of a Doubled Node (`RepSpecs.lean`)

`rep_nodem` (18 instructions, ECALL, the radix, a jump into `hout_nodem`) runs the second hash call of a doubled node and
reduces the answer with `merkleNodeOf 1`. Single nodes use `hout_nodem` (`merkleNodeOf 0`).

- `repNodeM_spec`: from a finished first call (buffer `a0`, answer `x` at `ADDR_HOUT`) to the second answer.
- `*_eq`, `*_single` write the `Scheme` helpers as two `hQuery`s or one.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs

set_option maxRecDepth 8000

/-! ### `Scheme` side -/

theorem repHashM_zero (q : Query) (rep : Nat → BitVec 256 → Query) : repHashM 0 q rep = hQuery q := by
  simp [repHashM, repStepsM]

theorem repHashM_one (q : Query) (rep : Nat → BitVec 256 → Query) :
    repHashM 1 q rep = (hQuery q >>= fun x => hQuery (rep 0 x)) := by
  simp [repHashM, repStepsM]

theorem htLeafExtra_cases (ly : Nat) : htLeafExtra ly = 0 ∨ htLeafExtra ly = 1 := by
  unfold htLeafExtra; split_ifs <;> simp

theorem htLeafHashM_L3 (tree lf : Nat) (ends : List Node) :
    htLeafHashM 3 tree lf ends = hQuery (wireWotsLeaf 3 tree lf ends) := repHashM_zero _ _

theorem htNodeExtra_cases (ly k : Nat) : htNodeExtra ly k = 0 ∨ htNodeExtra ly k = 1 := by
  unfold htNodeExtra; split_ifs <;> simp

theorem htNodeHashM_double {ly k : Nat} (h : htNodeExtra ly k = 1) (tree idx : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r =
      (hQuery (wireH ly tree idx k l r) >>= fun x => hQuery (wireHRep ly tree idx k 0 x)) := by
  rw [htNodeHashM, h]; exact repHashM_one _ _

theorem htNodeHashM_single {ly k : Nat} (h : htNodeExtra ly k = 0) (tree idx : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r = hQuery (wireH ly tree idx k l r) := by
  rw [htNodeHashM, h]; exact repHashM_zero _ _

/-- Every layer-3 node of the heap, below the public root, is hashed twice. -/
theorem htNodeHashM_L3 {k : Nat} (hk : k < 8) (tree idx : Nat) (l r : Node) :
    htNodeHashM 3 tree idx k l r =
      (hQuery (wireH 3 tree idx k l r) >>= fun x => hQuery (wireHRep 3 tree idx k 0 x)) :=
  htNodeHashM_double (by unfold htNodeExtra; rw [if_neg (by decide), if_pos hk]) tree idx l r

/-- The public root is hashed once. -/
theorem htNodeHashM_root (tree idx : Nat) (l r : Node) :
    htNodeHashM 3 tree idx 8 l r = hQuery (wireH 3 tree idx 8 l r) := htNodeHashM_single rfl tree idx l r

theorem bgsMerkleHashM_eq (pos k idx : Nat) (l r : Node) :
    bgsMerkleHashM pos k idx l r =
      (hQuery (wireBgsMerkle pos k idx l r) >>= fun x => hQuery (wireBgsMerkleRep pos k idx 0 x)) :=
  repHashM_one _ _

theorem bgsNodeHashM_eq (pos ow idx : Nat) (l r : Node) :
    bgsNodeHashM pos 0 ow 0 idx l r =
      (hQuery (wireBgsNode pos 0 ow 0 idx l r) >>= fun x => hQuery (wireBgsNodeRep pos 0 ow 0 idx 0 x)) :=
  repHashM_one _ _

theorem bgsNodeHashM_single (pos ri ow d idx : Nat) (l r : Node) (h : ¬ (ri = 0 ∧ d = 0)) :
    bgsNodeHashM pos ri ow d idx l r = hQuery (wireBgsNode pos ri ow d idx l r) := by
  rw [bgsNodeHashM, bgsNodeExtra, if_neg h]; exact repHashM_zero _ _

/-! ### Header of the second call -/

private theorem shl_shr_24 (x : Word) : ((x <<< 24) >>> 24).toNat = x.toNat % 2 ^ 40 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 64 = 2 ^ 40 * 2 ^ 24 by rw [← pow_add], Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by positivity)]

private theorem rep_hdr_arith (B k M : Nat) (hB : B < 2 ^ 33) (hB2 : k < 8) (hM : M < 2 ^ 24) :
    (((k * 256 + B + M * 2 ^ 40) % 2 ^ 64 + 1024) % 2 ^ 64 + 1024) % 2 ^ 64 % 2 ^ 40 = (k + 8) * 256 + B := by
  omega

/-- `kind + 8`, and the high-bit mask cleared. -/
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

/-! ### The second call -/

private def rhBlk : List (BitVec 32) := CODE_rep_nodem.take 18
private def rrBlk : List (BitVec 32) := (CODE_rep_nodem.drop 19).take 1
shrincs_block rhSym := symRun { noAlias := true } rhBlk 0x1000#64 30
shrincs_block rrSym := symRun {} rrBlk 0x1000#64 20
private theorem rhIndep : allPcIndep rhBlk = true := rfl
private theorem rrIndep : allPcIndep rrBlk = true := rfl
private theorem rhPres : regFilePreserved houtNodeC1Clob rhSym.res.st.regs = true := rfl
private theorem rrPres : regFilePreserved houtNodeC1Clob rrSym.res.st.regs = true := rfl
private theorem rrMemNil : rrSym.res.st.mem = [] := rfl

/-- Memory touched by `repNodeM_spec`: the first block of the buffer and the answer. -/
def repRange (buf : Word) : List (Nat × Nat) := [(buf.toNat, buf.toNat + 64), (0x1040, 0x1060)]

/-- `rep_nodem` after a first call at address `(kind, layer, word1, idx1, idx2)` with answer `x`:
    hash `x` again (`wireRep`, call number 0) and reduce the new answer. `buf` is `ADDR_HBUF` or `ADDR_WBUF`. -/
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
  -- radix, jump, reduction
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

/-- `jal ra, rep_nodem` after a finished first call with answer `x`. -/
theorem repJal_spec {image : Image} {base : Word} (hc : RepAt image base) {off : BitVec 21}
    (s : MachineState) (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = base)
    (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 34
      (fun t ans c =>
        t.pc = (s.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨34, 36 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hst := Steps.of_jal_ra hf
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hum : ∀ a, u.getMem a = s.getMem a := fun a => by
    rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ r, Reg.x1 ≠ r → u.getReg r = s.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hu1 : u.getReg .x1 = s.pc + 4#64 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hrep := repNodeM_spec hc u htgt buf hbuf kind layer word1 idx1 idx2 m hk x
    ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
    ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
  refine (SimRun.steps_then hst hrep).conseq le_rfl ?_
  rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hu1], h2, h3, h4, fun r hr' => ?_, fun a ha => (hm a ha).trans (hum a), ?_⟩
  · rw [hr r (fun h => hr' (List.mem_cons_of_mem _ h)), hur r (fun h => hr' (h ▸ List.mem_cons_self))]
  · rfl

theorem repRange_hbuf {a : Word} (ha : ∀ r ∈ hashBufRange, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    ∀ r ∈ repRange ADDR_HBUF, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
  intro rg hrg
  simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl
  · change a.toNat < 0x1000 ∨ 0x1000 + 64 ≤ a.toNat; omega
  · change a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat; omega

/-- `hash_merge_m` (first call), return to a `jal ra, rep_nodem`, second call. -/
theorem mergeRep_spec {image : Image} {base baseM ret : Word} (hc : RepAt image base)
    (hcode : CodeAt image baseM CODE_hash_merge_m) {off : BitVec 21}
    (s : MachineState) (hpc : s.pc = baseM) (hra : s.getReg .x1 &&& ~~~1#64 = ret)
    (hf : ∀ u : MachineState, u.pc = ret → fetch image u = some (.base (.JAL .x1 off)))
    (htgt : ret + signExtend21 off = base)
    (kind layer word1 idx1 idx2 : Nat) (hk : kind < 8) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    SimRun image s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]) >>= fun x =>
        hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 54
      (fun t ans c =>
        t.pc = (ret + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨54, 55 + 2 * ORACLE_QUERY_RISCV_CYCLES, 2, 2⟩) := by
  have hb := (hashMergeM_spec_buf hcode s hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).bind
    (ideal₂ := fun x => hQuery (wireRep kind layer word1 idx1 idx2 0 x)) (m₂ := 34)
    (P₂ := fun u x _ t ans c =>
        t.pc = (u.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) u t ∧
        MemEqOutside (repRange ADDR_HBUF) u t ∧
        c = ⟨34, 36 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
    (fun u x c hu _ => by
      obtain ⟨hupc, hm0, hm8, hm16, hm24, _, _, h10, h12, hb0, hb8, _⟩ := hu
      rw [hra] at hupc
      exact repJal_spec hc u (hf u hupc) (by rw [hupc]; exact htgt) ADDR_HBUF (Or.inl rfl)
        kind layer word1 idx1 idx2 _ hk x h10 h12 hb0 hb8 hm0 hm8 hm16 hm24)
  refine hb.conseq le_rfl ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨hupc, _, _, _, _, hr1, hm1, _, _, _, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hupc, hra], h2, h3, h4, fun r hr' => ?_, fun a ha => ?_, ?_⟩
  · rw [hr r hr', hr1 r (fun h => hr' (List.mem_cons_of_mem _ h))]
  · rw [hm a (repRange_hbuf ha), hm1 a ha]
  · rfl

/-! ### Nodes hashed once or twice -/

/-- What follows the first call: nothing (`e = 0`) or the second call. -/
def secondM (e : Nat) (q : BitVec 256 → Query) (x : BitVec 256) : OracleComp HashSpec (BitVec 256) :=
  if e = 1 then hQuery (q x) else pure x

theorem htNodeHashM_second (ly tree idx k : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r =
      (hQuery (wireH ly tree idx k l r) >>= secondM (htNodeExtra ly k) (wireHRep ly tree idx k 0)) := by
  rcases htNodeExtra_cases ly k with h | h
  · rw [htNodeHashM_single h, h]
    have : secondM 0 (wireHRep ly tree idx k 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [htNodeHashM_double h, h]; rfl

theorem htLeafHashM_second (ly tree lf : Nat) (ends : List Node) :
    htLeafHashM ly tree lf ends =
      (hQuery (wireWotsLeaf ly tree lf ends) >>= secondM (htLeafExtra ly) (wireWotsLeafRep ly tree lf 0)) := by
  rw [htLeafHashM]
  rcases htLeafExtra_cases ly with h | h
  · have : secondM 0 (wireWotsLeafRep ly tree lf 0) = pure := by funext x; rfl
    rw [h, repHashM_zero, this, bind_pure]
  · rw [h, repHashM_one]; rfl

/-- After a first call with the packet at `buf`: `k` steps that lead to `rep_nodem` (`e = 1`) or `hout_nodem` (`e = 0`), then
    that routine. -/
theorem bufTail_spec {image : Image} {rb hb : Word} (hrep : RepAt image rb)
    (hred : CodeAt image hb CODE_hout_nodem) (e : Nat) (he : e = 0 ∨ e = 1) (s u : MachineState) (k : Nat)
    (hst : Steps image s k k u) (hupc : u.pc = if e = 1 then rb else hb)
    (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (hur : RegsPreserved [.x1, .x5, .x6, .x13] s u) (hum : ∀ a, u.getMem a = s.getMem a)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (secondM e (wireRep kind layer word1 idx1 idx2 0) x) (k + 13 + 20 * e)
      (fun t ans c =>
        t.pc = u.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e ans)) ∧
        (e = 0 → t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨k + 13 + 20 * e, k + 16 + (19 + ORACLE_QUERY_RISCV_CYCLES) * e, e, e⟩) := by
  have hsub : ∀ r ∈ [Reg.x1, .x5, .x6, .x13], r ∈ Reg.x1 :: .x13 :: houtNodeC1Clob := by decide
  rcases he with rfl | rfl
  · obtain ⟨t, hst2, htpc, h10, h11, h12, hr, hm⟩ := houtNodeM_spec hred u hupc x
      ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16)
    refine (SimRun.of_steps_val x (hst.trans hst2)).conseq (by omega) ?_
    rintro t' ans c ⟨rfl, rfl, rfl⟩ _
    exact ⟨htpc, h10, h11, h12, fun _ => ⟨((hm _).trans (hum _)).trans hm0, ((hm _).trans (hum _)).trans hm8,
      ((hm _).trans (hum _)).trans hm16, ((hm _).trans (hum _)).trans hm24⟩,
      fun r hr' => (hr r (fun h => hr' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).trans (hur r (fun h => hr' (hsub r h))),
      fun a _ => (hm a).trans (hum a), rfl⟩
  · have h := repNodeM_spec hrep u hupc buf hbuf kind layer word1 idx1 idx2 m hk x
      ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
      ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
    refine (SimRun.steps_then hst h).conseq (by omega) ?_
    rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
    refine ⟨h1, h2, h3, h4, fun h => absurd h (by decide),
      fun r hr' => (hr r (fun h => hr' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).trans (hur r (fun h => hr' (hsub r h))),
      fun a ha => (hm a ha).trans (hum a), ?_⟩
    change ExecCost.mk (k + 33) (k + (35 + ORACLE_QUERY_RISCV_CYCLES)) 1 1 = _
    rw [show k + 13 + 20 * 1 = k + 33 by omega,
      show k + 16 + (19 + ORACLE_QUERY_RISCV_CYCLES) * 1 = k + (35 + ORACLE_QUERY_RISCV_CYCLES) by omega]

/-! ### Leaf nodes in sign (`rep_leaf`) -/

private def rlA : List (BitVec 32) := CODE_rep_leaf.take 1
private def rlB : List (BitVec 32) := (CODE_rep_leaf.drop 1).take 2
private def rlC : List (BitVec 32) := (CODE_rep_leaf.drop 3).take 1
shrincs_block rlSymA := symRun {} rlA 0x1000#64 3
shrincs_block rlSymB := symRun {} rlB 0x1000#64 4
shrincs_block rlSymC := symRun {} rlC 0x1000#64 3
private theorem rlIndepA : allPcIndep rlA = true := rfl
private theorem rlIndepB : allPcIndep rlB = true := rfl
private theorem rlIndepC : allPcIndep rlC = true := rfl

/-- `rep_leaf[1..3]`: to `rep_nodem` in layers 0 to 2, to `hout_nodem` in layer 3. -/
private theorem rl_sel {image : Image} {b : Word} (hc : MemPreds.HtLeafCode image b) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = b + 0x1b40#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 ly) :
    ∃ t, Steps image s (3 - htLeafExtra ly) (3 - htLeafExtra ly) t ∧
      t.pc = (if htLeafExtra ly = 1 then b + 0x1b4c#64 else b) ∧
      RegsPreserved [.x1, .x5, .x6, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x1 = s.getReg .x1 := by
  have hB : CodeAt image (b + 0x1b40#64) rlB := by
    have h := CodeAt.sub hc.rl 1 2 (by decide); rwa [BitVec.add_assoc] at h
  have hC : CodeAt image (b + 0x1b48#64) rlC := by
    have h := CodeAt.sub hc.rl 3 1 (by decide); rwa [BitVec.add_assoc] at h
  have hstB := symRun_reloc rlSymB rlIndepB hB s hpc (by simp [Result.obligs, rlSymB.res, Oblig.all])
  set u := rlSymB.res.st.toState s _ with hu
  have hrB : RegsPreserved [.x1, .x5, .x6, .x13] s u := SymState.regsPreserved (by decide) s _
  have hmB : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h1B : u.getReg .x1 = s.getReg .x1 := SymState.regsPreserved (clob := [.x5]) (by decide) s _ .x1 (by decide)
  rcases (show ly < 3 ∨ ly = 3 by omega) with h | rfl
  · have he : htLeafExtra ly = 1 := if_pos h
    refine ⟨u, by rw [he]; exact hstB, ?_, hrB, hmB, h1B⟩
    rw [if_pos he]
    have hne : (BitVec.ofNat 64 ly + 18446744073709551613#64 != 0#64) = true := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> rfl
    simp only [hu, SymState.toState_pc, rlSymB.res, E.eval, BinOp.eval, CmpOp.eval, h13, hne, ↓reduceIte]
    exact bv_reloc_off b _ _ _ rfl
  · have hupc : u.pc = b + 0x1b48#64 := by
      have hne : (BitVec.ofNat 64 3 + 18446744073709551613#64 != 0#64) = false := rfl
      simp only [hu, SymState.toState_pc, rlSymB.res, E.eval, BinOp.eval, CmpOp.eval, h13, hne, Bool.false_eq_true,
        ↓reduceIte]
      exact bv_reloc_off b _ _ _ rfl
    have hstC := symRun_reloc rlSymC rlIndepC hC u hupc (by simp [Result.obligs, rlSymC.res, Oblig.all])
    refine ⟨_, hstB.trans hstC, ?_, hrB.trans (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) (by decide) u _)
      (fun _ h => h) (fun _ h => h), fun a => (SymState.memEq_of_nil rfl u _ a).trans (hmB a),
      (SymState.regsPreserved (clob := [.x5]) (by decide) u _ .x1 (by decide)).trans h1B⟩
    change _ = b
    simp only [SymState.toState_pc, rlSymC.res, E.eval]
    have h := bv_reloc_off b 0x1b48#64 (0x1000#64 - 0x1b48#64) 0#64 rfl
    rwa [BitVec.add_zero] at h

/-- After the leaf hash of layer `ly` with the packet at `ADDR_WBUF`: from `rep_leaf` (`ht_leaf`, layer in `s0`) or from
    its second word (`ht_pad_leaf`, layer in `a3`) to the return, with the leaf node in `a0..a2`. -/
theorem leafTail_spec {image : Image} {b : Word} (hc : MemPreds.HtLeafCode image b) (ly : Nat) (hly : ly < 4)
    (s : MachineState)
    (hpc : (s.pc = b + 0x1b3c#64 ∧ s.getReg .x8 = BitVec.ofNat 64 ly) ∨
      (s.pc = b + 0x1b40#64 ∧ s.getReg .x13 = BitVec.ofNat 64 ly))
    (tree lf m : Nat) (x : BitVec 256)
    (ha0 : s.getReg .x10 = ADDR_WBUF) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 m)
    (hb8 : s.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (secondM (htLeafExtra ly) (wireWotsLeafRep ly tree lf 0) x) (17 + 19 * htLeafExtra ly)
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra ly) ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra ly) ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra ly) ans)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange ADDR_WBUF) s t ∧
        c.steps ≤ 17 + 19 * htLeafExtra ly ∧ c.cycles ≤ 20 + (18 + ORACLE_QUERY_RISCV_CYCLES) * htLeafExtra ly ∧
        c.blocks = htLeafExtra ly ∧ c.calls = htLeafExtra ly) := by
  obtain ⟨n, hn, u, hst, hupc, hur, hum⟩ : ∃ n, n ≤ 4 - htLeafExtra ly ∧ ∃ u, Steps image s n n u ∧
      u.pc = (if htLeafExtra ly = 1 then b + 0x1b4c#64 else b) ∧
      RegsPreserved [.x1, .x5, .x6, .x13] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧ u.getReg .x1 = s.getReg .x1 := by
    rcases hpc with ⟨hpc, h8⟩ | ⟨hpc, h13⟩
    · have hA : CodeAt image (b + 0x1b3c#64) rlA := by simpa [rlA] using CodeAt.sub hc.rl 0 1 (by decide)
      have hstA := symRun_reloc rlSymA rlIndepA hA s hpc (by simp [Result.obligs, rlSymA.res, Oblig.all])
      set w := rlSymA.res.st.toState s _ with hw
      have hwpc : w.pc = b + 0x1b40#64 := by
        simp only [hw, SymState.toState_pc, rlSymA.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      have hw13 : w.getReg .x13 = BitVec.ofNat 64 ly := by
        rw [← h8]; simp [hw, rlSymA.res, RegFile.get, E.eval]
      obtain ⟨u, hst, hupc, hur, hum, hu1⟩ := rl_sel hc ly hly w hwpc hw13
      refine ⟨_, ?_, u, hstA.trans hst, hupc,
        (SymState.regsPreserved (clob := [.x1, .x5, .x6, .x13]) (by decide) s _).trans hur (fun _ h => h) (fun _ h => h),
        fun a => (hum a).trans (SymState.memEq_of_nil rfl s _ a), hu1.trans ?_⟩
      · change 1 + (3 - htLeafExtra ly) ≤ _
        rcases htLeafExtra_cases ly with h | h <;> rw [h] <;> decide
      · exact SymState.regsPreserved (clob := [.x13]) (by decide) s _ .x1 (by decide)
    · obtain ⟨u, hst, hupc, hur, hum, hu1⟩ := rl_sel hc ly hly s hpc h13
      exact ⟨_, by omega, u, hst, hupc, hur, hum, hu1⟩
  obtain ⟨hum, hu1⟩ := hum
  have h := bufTail_spec hc.rep hc.hnm (htLeafExtra ly) (htLeafExtra_cases ly) s u n hst hupc ADDR_WBUF (Or.inr rfl) hur hum
    KIND_WOTS_LEAF ly tree lf 0 m (by decide) x ha0 ha2 hb0 hb8 hm0 hm8 hm16 hm24
  refine h.conseq ?_ ?_
  · rcases htLeafExtra_cases ly with h | h <;> rw [h] at hn ⊢ <;> omega
  · rintro t ans c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
    refine ⟨by rw [h1, hu1], h2, h3, h4, h6, h7, ?_, ?_, rfl, rfl⟩ <;> dsimp only <;>
      rcases htLeafExtra_cases ly with h | h <;> rw [h] at hn ⊢ <;> omega

end ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
