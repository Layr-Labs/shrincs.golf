import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# Repeated Merkle Node Calls (`RepSpecs.lean`, `CHAMP_A`: `e ∈ {1, 2}`)

- `rep1NodeM_spec` / `rep1Jal_spec` / `mergeRep1_spec`: `e = 1` (`mHi 1 = 17280`, 1 extra call `j = 0`).
- `rep2NodeM_spec` / `rep2Jal_spec` / `mergeRep2_spec`: `e = 2` (`mHi 2 = 11520`, 2 extra calls `j = 0, 1`).
- `repExtraM` / `bufRepSel_spec`: unified `e ∈ {1, 2}` dispatch (`htNodeExtra ly k` for `k < htHeight ly - 1`).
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
set_option linter.unusedSimpArgs false

/-! ### `Scheme` side (`e ∈ {0, 1, 2}`) -/

theorem repHashM_zero (q : Query) (rep : Nat → BitVec 256 → Query) : repHashM 0 q rep = hQuery q := by
  simp [repHashM, repStepsM]

theorem repHashM_one (q : Query) (rep : Nat → BitVec 256 → Query) :
    repHashM 1 q rep = (hQuery q >>= fun x => hQuery (rep 0 x)) := by
  simp [repHashM, repStepsM]

theorem repHashM_two (q : Query) (rep : Nat → BitVec 256 → Query) :
    repHashM 2 q rep = (hQuery q >>= fun x => hQuery (rep 0 x) >>= fun y => hQuery (rep 1 y)) := by
  simp [repHashM, repStepsM, bind_assoc]

theorem htLeafExtra_eq_one (ly : Nat) : htLeafExtra ly = 1 := rfl

theorem htLeafHashM_eq (ly tree lf : Nat) (ends : List Node) :
    htLeafHashM ly tree lf ends =
      (hQuery (wireWotsLeaf ly tree lf ends) >>= fun x => hQuery (wireWotsLeafRep ly tree lf 0 x)) :=
  repHashM_one _ _

theorem htNodeExtra_cases_lt {ly k : Nat} (hk : k < htHeight ly - 1) :
    htNodeExtra ly k = 1 ∨ htNodeExtra ly k = 2 := by
  unfold htNodeExtra; rw [if_pos hk]; split_ifs <;> simp

theorem htNodeExtra_eq_ite {ly k : Nat} (hk : k < htHeight ly - 1) :
    htNodeExtra ly k = if k < 5 + ly % 2 then 1 else 2 := by
  unfold htNodeExtra; rw [if_pos hk]

theorem htNodeHashM_e1 {ly k : Nat} (h : htNodeExtra ly k = 1) (tree idx : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r =
      (hQuery (wireH ly tree idx k l r) >>= fun x => hQuery (wireHRep ly tree idx k 0 x)) := by
  rw [htNodeHashM, h]; exact repHashM_one _ _

theorem htNodeHashM_e2 {ly k : Nat} (h : htNodeExtra ly k = 2) (tree idx : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r =
      (hQuery (wireH ly tree idx k l r) >>= fun x =>
        hQuery (wireHRep ly tree idx k 0 x) >>= fun y => hQuery (wireHRep ly tree idx k 1 y)) := by
  rw [htNodeHashM, h]; exact repHashM_two _ _

theorem htNodeHashM_root (tree idx : Nat) (l r : Node) :
    htNodeHashM 3 tree idx 8 l r = hQuery (wireH 3 tree idx 8 l r) := by
  rw [htNodeHashM, show htNodeExtra 3 8 = 0 from rfl]; exact repHashM_zero _ _

theorem bgsMerkleHashM_eq (pos k idx : Nat) (l r : Node) :
    bgsMerkleHashM pos k idx l r =
      (hQuery (wireBgsMerkle pos k idx l r) >>= fun x =>
        hQuery (wireBgsMerkleRep pos k idx 0 x) >>= fun y =>
        hQuery (wireBgsMerkleRep pos k idx 1 y)) :=
  repHashM_two _ _

theorem bgsNodeHashM_eq (pos ow idx : Nat) (l r : Node) :
    bgsNodeHashM pos 0 ow 0 idx l r =
      (hQuery (wireBgsNode pos 0 ow 0 idx l r) >>= fun x => hQuery (wireBgsNodeRep pos 0 ow 0 idx 0 x)) :=
  repHashM_one _ _

theorem bgsNodeHashM_single (pos ri ow d idx : Nat) (l r : Node) (h : ¬ (ri = 0 ∧ d = 0)) :
    bgsNodeHashM pos ri ow d idx l r = hQuery (wireBgsNode pos ri ow d idx l r) := by
  rw [bgsNodeHashM, bgsNodeExtra, if_neg h]; exact repHashM_zero _ _

/-- Extra calls following the first hash of a Merkle node (`e = 1` or `e = 2`). -/
def repExtraM (e : Nat) (rep : Nat → BitVec 256 → Query) (x : BitVec 256) : OracleComp HashSpec (BitVec 256) :=
  if e = 1 then hQuery (rep 0 x) else (hQuery (rep 0 x) >>= fun y => hQuery (rep 1 y))

theorem htNodeHashM_repExtra {ly k : Nat} (hk : k < htHeight ly - 1) (tree idx : Nat) (l r : Node) :
    htNodeHashM ly tree idx k l r =
      (hQuery (wireH ly tree idx k l r) >>= repExtraM (htNodeExtra ly k) (wireHRep ly tree idx k)) := by
  rcases htNodeExtra_cases_lt hk with h | h
  · rw [htNodeHashM_e1 h, h]; rfl
  · rw [htNodeHashM_e2 h, h]; rfl

/-! ### Header arithmetic for repeat calls `j = 0` and `j = 1` -/

private theorem shl_shr_24 (x : Word) : ((x <<< 24) >>> 24).toNat = x.toNat % 2 ^ 40 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 64 = 2 ^ 40 * 2 ^ 24 by rw [← pow_add], Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by positivity)]

private theorem rep_hdr_arith (B k M : Nat) (hB : B < 2 ^ 33) (hB2 : k < 8) (_hM : M < 2 ^ 24) :
    (((k * 256 + B + M * 2 ^ 40) % 2 ^ 64 + 1024) % 2 ^ 64 + 1024) % 2 ^ 64 % 2 ^ 40 = (k + 8) * 256 + B := by
  omega

/-- First repeat call (`j = 0`): `kind + 8`, and the high-bit mask cleared. -/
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

/-- Second repeat call (`j = 1`): adding `1 <<< 33` increments step from `0` to `1`. -/
theorem packHdr0_rep_step1 (kind layer idx1 idx2 : Nat) :
    packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 + (1#64 <<< 33) =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 1 0 :=
  packHdr0_add_step (kind + KIND_REP) layer idx1 idx2 0 (by decide)

/-! ### Shared memory range & Call 1 (`e = 1`) -/

private def rh1Blk : List (BitVec 32) := CODE_rep_nodem_e1_body.take 18
shrincs_block rh1Sym := symRun { noAlias := true } rh1Blk 0x1000#64 30
private theorem rh1Indep : allPcIndep rh1Blk = true := rfl
private theorem rh1Pres : regFilePreserved houtNodeC1Clob rh1Sym.res.st.regs = true := rfl

def repRange (buf : Word) : List (Nat × Nat) := [(buf.toNat, buf.toNat + 64), (0x1040, 0x1060)]

theorem repRange_hbuf {a : Word} (ha : ∀ r ∈ hashBufRange, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    ∀ r ∈ repRange ADDR_HBUF, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
  intro rg hrg
  simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl
  · change a.toNat < 0x1000 ∨ 0x1000 + 64 ≤ a.toNat; omega
  · change a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat; omega

/-- Shared first repeat-call helper (`19` steps: `18` setup + `1 ecall`) used by BOTH `e = 1` and `e = 2`. -/
private theorem repStep0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_rep_nodem_e1_body)
    (s : MachineState) (hpc : s.pc = base) (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 19
      (fun z ans c =>
        z.pc = base + 76#64 ∧
        z.getReg .x5 = 0#64 ∧ z.getReg .x10 = buf ∧ z.getReg .x11 = 64#64 ∧ z.getReg .x12 = ADDR_HOUT ∧
        z.getMem buf = packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 ∧
        z.getMem (buf + 8#64) = BitVec.ofNat 64 word1 ∧
        z.getMem (buf + 48#64) = 0#64 ∧ z.getMem (buf + 56#64) = 0#64 ∧
        z.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        z.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        z.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        z.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved houtNodeC1Clob s z ∧
        MemEqOutside (repRange buf) s z ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image base rh1Blk := by simpa [rh1Blk] using CodeAt.sub hcode 0 18 (by decide)
  have hobl1 : rh1Sym.res.obligs s := by
    rcases hbuf with rfl | rfl <;>
      simp [Result.obligs, rh1Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha0, ha2, ADDR_HBUF, ADDR_WBUF,
        ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
  have hst1 := symRun_reloc rh1Sym rh1Indep hsub s hpc hobl1
  set w := rh1Sym.res.st.toState s (rh1Sym.res.pc.eval s + (base - 0x1000#64)) with hw
  have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hw, SymState.toState_pc, rh1Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hrw : RegsPreserved houtNodeC1Clob s w := SymState.regsPreserved rh1Pres s _
  have hw5 : w.getReg .x5 = 0#64 := by simp [hw, rh1Sym.res, RegFile.get, E.eval]
  have hw10 : w.getReg .x10 = buf := by simp [hw, rh1Sym.res, RegFile.get, E.eval, ha0]
  have hw11 : w.getReg .x11 = 64#64 := by simp [hw, rh1Sym.res, RegFile.get, E.eval]
  have hw12 : w.getReg .x12 = ADDR_HOUT := by simp [hw, rh1Sym.res, RegFile.get, E.eval, ha2]
  have hhdr : ((packHdr0 0 kind layer idx1 idx2 0 m) <<< 24 + 34359738368#64) >>> 24 =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 := by
    rw [← packHdr0_rep kind layer idx1 idx2 m hk, BitVec.add_assoc, BitVec.shiftLeft_add_distrib]; rfl
  have hf_ec : fetch image w = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl w hwpc, decode_ecall]
  have hbal : buf.toNat % 8 = 0 ∧ buf.toNat + 64 ≤ MEMORY_BYTES ∧ buf.toNat + 64 < 2 ^ 64 := by
    rcases hbuf with rfl | rfl <;> decide
  have hva : hashArgumentsValid w = true :=
    hashArgumentsValid_of w buf ADDR_HOUT 1 hw10 hw11 hw12 le_rfl hbal.1 hbal.2.1 (by decide) (by decide)
  have hwM : w.getMem buf = packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 ∧
      w.getMem (buf + 8#64) = BitVec.ofNat 64 word1 ∧
      w.getMem (buf + 16#64) = x.extractLsb' 0 64 ∧ w.getMem (buf + 24#64) = x.extractLsb' 64 64 ∧
      w.getMem (buf + 32#64) = x.extractLsb' 128 64 ∧ w.getMem (buf + 40#64) = x.extractLsb' 192 64 ∧
      w.getMem (buf + 48#64) = 0#64 ∧ w.getMem (buf + 56#64) = 0#64 := by
    rw [← hhdr, ← hb0, ← hb8, ← hm0, ← hm8, ← hm16, ← hm24]
    rcases hbuf with rfl | rfl <;>
      simp [hw, rh1Sym.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha2,
        ADDR_HBUF, ADDR_WBUF, ADDR_HOUT]
  have hq : hashInput w = wireRep kind layer word1 idx1 idx2 0 x := by
    unfold wireRep
    apply hashInput_eq_mkQuery w buf 1 le_rfl _ hw10 hw11 hbal.1 hbal.2.2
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
  refine (SimRun.steps_then hst1 hhash).conseq (by decide) ?_
  rintro z ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hwo := writeHash_getMem_words w ans; rw [hw12] at hwo
  have hne_hout : ∀ off : Word, off = 0#64 ∨ off = 8#64 ∨ off = 48#64 ∨ off = 56#64 →
      buf + off ≠ ADDR_HOUT ∧ buf + off ≠ ADDR_HOUT + 8#64 ∧
      buf + off ≠ ADDR_HOUT + 16#64 ∧ buf + off ≠ ADDR_HOUT + 24#64 := by
    intro off hoff
    rcases hbuf with rfl | rfl <;> rcases hoff with rfl | rfl | rfl | rfl <;> decide
  have hmem_z : MemEqOutside (repRange buf) s (writeHash w ans) := by
    intro a ha
    have hA := ha (buf.toNat, buf.toNat + 64) (by simp [repRange])
    have hB := ha (0x1040, 0x1060) (by simp [repRange])
    rw [writeHash_getMem_ne w ans a (by rw [hw12]; rintro rfl; revert hB; decide)
      (by rw [hw12]; rintro rfl; revert hB; decide) (by rw [hw12]; rintro rfl; revert hB; decide)
      (by rw [hw12]; rintro rfl; revert hB; decide)]
    have hne : ∀ k : Nat, k < 64 → a ≠ buf + BitVec.ofNat 64 k := by
      intro k hk heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [hw, SymState.toState_getMem]
    apply memEval_eq_of_ne
    intro kv hkv
    simp only [rh1Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, ha0] <;> exact hne _ (by decide)
  refine ⟨by rw [writeHash_pc, hwpc, BitVec.add_assoc]; rfl,
    by rw [writeHash_getReg, hw5], by rw [writeHash_getReg, hw10],
    by rw [writeHash_getReg, hw11], by rw [writeHash_getReg, hw12],
    ?_, ?_, ?_, ?_, hwo.1, hwo.2.1, hwo.2.2.1, hwo.2.2.2,
    fun r hr => by rw [writeHash_getReg]; exact hrw r hr, hmem_z, by simp [ExecCost.add, rh1Sym.res]⟩
  · have h := hne_hout 0#64 (Or.inl rfl); simp only [BitVec.add_zero] at h
    rw [writeHash_getMem_ne w ans buf (by rw [hw12]; exact h.1) (by rw [hw12]; exact h.2.1)
      (by rw [hw12]; exact h.2.2.1) (by rw [hw12]; exact h.2.2.2)]; exact hwM.1
  · have h := hne_hout 8#64 (Or.inr (Or.inl rfl))
    rw [writeHash_getMem_ne w ans _ (by rw [hw12]; exact h.1) (by rw [hw12]; exact h.2.1)
      (by rw [hw12]; exact h.2.2.1) (by rw [hw12]; exact h.2.2.2)]; exact hwM.2.1
  · have h := hne_hout 48#64 (Or.inr (Or.inr (Or.inl rfl)))
    rw [writeHash_getMem_ne w ans _ (by rw [hw12]; exact h.1) (by rw [hw12]; exact h.2.1)
      (by rw [hw12]; exact h.2.2.1) (by rw [hw12]; exact h.2.2.2)]; exact hwM.2.2.2.2.2.2.1
  · have h := hne_hout 56#64 (Or.inr (Or.inr (Or.inr rfl)))
    rw [writeHash_getMem_ne w ans _ (by rw [hw12]; exact h.1) (by rw [hw12]; exact h.2.1)
      (by rw [hw12]; exact h.2.2.1) (by rw [hw12]; exact h.2.2.2)]; exact hwM.2.2.2.2.2.2.2

/-- `rep_nodem_e1` (`e = 1`, `mHi 1 = 17280`): `≤ 35` steps, `≤ 37 + ORACLE_QUERY_RISCV_CYCLES` cycles, 1 block. -/
theorem rep1NodeM_spec {image : Image} {base : Word} (hc : Rep1At image base)
    (s : MachineState) (hpc : s.pc = base) (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 35
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved houtNodeC1Clob s t ∧
        MemEqOutside (repRange buf) s t ∧
        c.steps ≤ 35 ∧ c.cycles ≤ 37 + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨hb, hred, hfin⟩ := hc.red
  have h1 := repStep0_spec hc.body s hpc buf hbuf kind layer word1 idx1 idx2 m hk x ha0 ha2 hb0 hb8 hm0 hm8 hm16 hm24
  refine (h1.then_steps_var (M := 16) (fun z ans c hz _ => by
    obtain ⟨hzpc, _, _, _, _, _, _, _, _, hwo0, hwo8, hwo16, _, hrz, hmz, rfl⟩ := hz
    obtain ⟨stF, cycF, u, hstFle, hcycFle, hstF, hupc, hu7, hur, hum⟩ := hfin z hzpc
    obtain ⟨y, hstR, hypc, h10, h11, h12, hyr, hym⟩ := houtMod_spec hred u hupc 1 hu7 ans
      ((hum _).trans hwo0) ((hum _).trans hwo8) ((hum _).trans hwo16)
    refine ⟨stF + 12, cycF + 15, y, by omega, hstF.trans hstR, ?_, h10, h11, h12, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hypc, hur .x1 (by decide), hrz .x1 (by decide)]
    · intro r hr; rw [hyr r hr, hur r (fun h => hr (by subst h; decide)), hrz r hr]
    · intro a ha; rw [hym a, hum a, hmz a ha]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega)).conseq (by decide) (fun _ _ _ h _ => h)

/-- `jal ra, rep_nodem_e1` after a finished first call with answer `x`. -/
theorem rep1Jal_spec {image : Image} {base : Word} (hc : Rep1At image base) {off : BitVec 21}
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
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 36
      (fun t ans c =>
        t.pc = (s.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange buf) s t ∧
        c.steps ≤ 36 ∧ c.cycles ≤ 38 + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  have hst := Steps.of_jal_ra hf
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hum : ∀ a, u.getMem a = s.getMem a := fun a => by rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ r, Reg.x1 ≠ r → u.getReg r = s.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hu1 : u.getReg .x1 = s.pc + 4#64 := by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hrep := rep1NodeM_spec hc u htgt buf hbuf kind layer word1 idx1 idx2 m hk x
    ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
    ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
  refine (SimRun.steps_then hst hrep).conseq le_rfl ?_
  rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hu1], h2, h3, h4, fun r hr' => ?_, fun a ha => (hm a ha).trans (hum a),
    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add, hblk'], by simp [ExecCost.add, hcal']⟩
  rw [hr r (fun h => hr' (List.mem_cons_of_mem _ h)), hur r (fun h => hr' (h ▸ List.mem_cons_self))]

/-- `hash_merge_m` + `jal ra, rep_nodem_e1` (`e = 1`). -/
theorem mergeRep1_spec {image : Image} {base baseM ret : Word} (hc : Rep1At image base)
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
        hQuery (wireRep kind layer word1 idx1 idx2 0 x)) 56
      (fun t ans c =>
        t.pc = (ret + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 56 ∧ c.cycles ≤ 57 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 ∧ c.calls = 2) := by
  have hb := (hashMergeM_spec_buf hcode s hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).bind
    (ideal₂ := fun x => hQuery (wireRep kind layer word1 idx1 idx2 0 x)) (m₂ := 36)
    (P₂ := fun u x _ t ans c =>
        t.pc = (u.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 1 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 1 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) u t ∧
        MemEqOutside (repRange ADDR_HBUF) u t ∧
        c.steps ≤ 36 ∧ c.cycles ≤ 38 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1)
    (fun u x _ hu _ => by
      obtain ⟨hupc, hm0, hm8, hm16, hm24, _, _, h10, h12, hb0, hb8, _⟩ := hu
      rw [hra] at hupc
      exact rep1Jal_spec hc u (hf u hupc) (by rw [hupc]; exact htgt) ADDR_HBUF (Or.inl rfl)
        kind layer word1 idx1 idx2 _ hk x h10 h12 hb0 hb8 hm0 hm8 hm16 hm24)
  refine hb.conseq le_rfl ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨hupc, _, _, _, _, hr1, hm1, _, _, _, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, hr, hm, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hupc, hra], h2, h3, h4, fun r hr' => ?_, fun a ha => ?_,
    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add, hblk2], by simp [ExecCost.add, hcal2]⟩
  · rw [hr r hr', hr1 r (fun h => hr' (List.mem_cons_of_mem _ h))]
  · rw [hm a (repRange_hbuf ha), hm1 a ha]

/-! ### Call 2 (`e = 2`, `mHi 2 = 11520`) -/

private def rh2Blk : List (BitVec 32) := (CODE_rep_nodem_e2_body.drop 19).take 13
private def rr2Blk : List (BitVec 32) := (CODE_rep_nodem_e2_body.drop 33).take 2
shrincs_block rh2Sym := symRun { noAlias := true } rh2Blk 0x1000#64 25
shrincs_block rr2Sym := symRun {} rr2Blk 0x1000#64 5
private theorem rh2Indep : allPcIndep rh2Blk = true := rfl
private theorem rr2Indep : allPcIndep rr2Blk = true := rfl
private theorem rh2Pres : regFilePreserved houtNodeC1Clob rh2Sym.res.st.regs = true := rfl
private theorem rr2Pres : regFilePreserved houtNodeC1Clob rr2Sym.res.st.regs = true := rfl
private theorem rr2MemNil : rr2Sym.res.st.mem = [] := rfl

private theorem rep2Body_prefix : CODE_rep_nodem_e2_body.take 19 = CODE_rep_nodem_e1_body := by decide +kernel

/-- `rep_nodem_e2` (`e = 2`, `mHi 2 = 11520`): 2 extra calls (`j = 0, 1`), `48` steps, `50 + 2 * ORACLE_QUERY_RISCV_CYCLES` cycles. -/
theorem rep2NodeM_spec {image : Image} {base : Word} (hc : Rep2At image base)
    (s : MachineState) (hpc : s.pc = base) (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x) >>= fun y =>
        hQuery (wireRep kind layer word1 idx1 idx2 1 y)) 48
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 2 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 2 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 2 ans)) ∧
        RegsPreserved houtNodeC1Clob s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨48, 49 + 2 * ORACLE_QUERY_RISCV_CYCLES, 2, 2⟩) := by
  obtain ⟨hb, hred, hjmp⟩ := hc.red
  have hcode1 : CodeAt image base CODE_rep_nodem_e1_body := by
    have h := CodeAt.sub hc.body 0 19 (by decide)
    rw [List.drop_zero, rep2Body_prefix, show base + BitVec.ofNat 64 (4 * 0) = base from BitVec.add_zero base] at h; exact h
  have hstep0 := repStep0_spec hcode1 s hpc buf hbuf kind layer word1 idx1 idx2 m hk x ha0 ha2 hb0 hb8 hm0 hm8 hm16 hm24
  have hbal : buf.toNat % 8 = 0 ∧ buf.toNat + 64 ≤ MEMORY_BYTES ∧ buf.toNat + 64 < 2 ^ 64 := by
    rcases hbuf with rfl | rfl <;> decide
  have hbind := hstep0.bind (ideal₂ := fun y => hQuery (wireRep kind layer word1 idx1 idx2 1 y)) (m₂ := 29)
    (P₂ := fun z y _ t ans c =>
        t.pc = z.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 2 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 2 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 2 ans)) ∧
        RegsPreserved houtNodeC1Clob z t ∧
        MemEqOutside (repRange buf) z t ∧
        c = ⟨29, 31 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩)
    (fun z y _ hz _ => by
      obtain ⟨hzpc, hz5, hz10, hz11, hz12, hzb0, hzb8, hzb48, hzb56, hzo0, hzo8, hzo16, hzo24, _, _, _⟩ := hz
      have hsub2 : CodeAt image (base + 76#64) rh2Blk := by
        simpa [rh2Blk] using CodeAt.sub hc.body 19 13 (by decide)
      have hobl2 : rh2Sym.res.obligs z := by
        rcases hbuf with rfl | rfl <;>
          simp [Result.obligs, rh2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz10, hz12, ADDR_HBUF, ADDR_WBUF,
            ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
      have hst2 := symRun_reloc rh2Sym rh2Indep hsub2 z hzpc hobl2
      set w := rh2Sym.res.st.toState z (rh2Sym.res.pc.eval z + ((base + 76#64) - 0x1000#64)) with hw
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 32) := by
        simp only [hw, SymState.toState_pc, rh2Sym.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      have hrw : RegsPreserved houtNodeC1Clob z w := SymState.regsPreserved rh2Pres z _
      have hw5 : w.getReg .x5 = 0#64 := by simp [hw, rh2Sym.res, RegFile.get, E.eval, hz5]
      have hw10 : w.getReg .x10 = buf := by simp [hw, rh2Sym.res, RegFile.get, E.eval, hz10]
      have hw11 : w.getReg .x11 = 64#64 := by simp [hw, rh2Sym.res, RegFile.get, E.eval, hz11]
      have hw12 : w.getReg .x12 = ADDR_HOUT := by simp [hw, rh2Sym.res, RegFile.get, E.eval, hz12]
      have hf_ec : fetch image w = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hc.body 32 0x00000073#32 rfl w hwpc, decode_ecall]
      have hva : hashArgumentsValid w = true :=
        hashArgumentsValid_of w buf ADDR_HOUT 1 hw10 hw11 hw12 le_rfl hbal.1 hbal.2.1 (by decide) (by decide)
      have hq2 : hashInput w = wireRep kind layer word1 idx1 idx2 1 y := by
        unfold wireRep
        apply hashInput_eq_mkQuery w buf 1 le_rfl _ hw10 hw11 hbal.1 hbal.2.2
        have hwM : w.getMem buf = packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 1 0 ∧
            w.getMem (buf + 8#64) = BitVec.ofNat 64 word1 ∧
            w.getMem (buf + 16#64) = y.extractLsb' 0 64 ∧ w.getMem (buf + 24#64) = y.extractLsb' 64 64 ∧
            w.getMem (buf + 32#64) = y.extractLsb' 128 64 ∧ w.getMem (buf + 40#64) = y.extractLsb' 192 64 ∧
            w.getMem (buf + 48#64) = 0#64 ∧ w.getMem (buf + 56#64) = 0#64 := by
          rw [← packHdr0_rep_step1, ← hzb0, ← hzb8, ← hzo0, ← hzo8, ← hzo16, ← hzo24]
          rcases hbuf with rfl | rfl <;>
            (simp only [ADDR_HBUF, ADDR_WBUF, show (0x1000#64 : Word) + 48#64 = 4144#64 from rfl,
              show (0x1000#64 : Word) + 56#64 = 4152#64 from rfl,
              show (0x1600#64 : Word) + 48#64 = 5680#64 from rfl,
              show (0x1600#64 : Word) + 56#64 = 5688#64 from rfl] at hzb48 hzb56
             simp [hw, rh2Sym.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval, hz10, hz12,
              hzb48, hzb56, ADDR_HBUF, ADDR_WBUF, ADDR_HOUT])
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
      have hhash2 := SimRun.of_hash hf_ec hw5 hva hq2
      refine ((SimRun.steps_then hst2 hhash2).then_steps_var (M := 15) (fun _ ans _ hP _ => by
        obtain ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ := hP
        have hwo := writeHash_getMem_words w ans; rw [hw12] at hwo
        set z2 := writeHash w ans with hz2
        have hz2pc : z2.pc = base + BitVec.ofNat 64 (4 * 33) := by
          rw [hz2, writeHash_pc, hwpc, BitVec.add_assoc]; rfl
        have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) rr2Blk := CodeAt.sub hc.body 33 2 (by decide)
        have hstR := symRun_reloc rr2Sym rr2Indep hsubR z2 hz2pc (by simp [Result.obligs, rr2Sym.res, Oblig.all])
        set u := rr2Sym.res.st.toState z2 (rr2Sym.res.pc.eval z2 + ((base + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hu
        have hupc : u.pc = base + 140#64 := by
          simp only [hu, SymState.toState_pc, rr2Sym.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        have hu7 : u.getReg .x7 = BitVec.ofNat 64 (mHi 2) := by
          simp only [hu, SymState.toState_getReg, rr2Sym.res, RegFile.get, E.eval, BinOp.eval]; decide
        have hum : ∀ a, u.getMem a = z2.getMem a := fun a => SymState.memEq_of_nil rr2MemNil z2 _ a
        obtain ⟨off, hfj, htgt⟩ := hjmp u hupc
        have hstJ := MemPreds.Steps.of_j hfj
        set v := u.setPC (u.pc + signExtend21 off) with hv
        have hvm : ∀ a, v.getMem a = z2.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, hum]
        have hvr : ∀ r, v.getReg r = u.getReg r := fun r => by rw [hv, MachineState.getReg_setPC]
        have hrsz : RegsPreserved houtNodeC1Clob z z2 := fun r hr => by rw [hz2, writeHash_getReg]; exact hrw r hr
        have hrzu : RegsPreserved houtNodeC1Clob z2 u := SymState.regsPreserved rr2Pres z2 _
        have hrsu : RegsPreserved houtNodeC1Clob z u := hrsz.trans hrzu (fun _ h => h) (fun _ h => h)
        obtain ⟨tFin, hstM, htpc, h10, h11, h12, htr, htm⟩ := houtMod_spec hred v htgt 2 ((hvr _).trans hu7) ans
          ((hvm _).trans hwo.1) ((hvm _).trans hwo.2.1) ((hvm _).trans hwo.2.2.1)
        refine ⟨15, 18, tFin, le_rfl, Steps.of_eq ((hstR.trans hstJ).trans hstM) rfl rfl, ?_, h10, h11, h12, ?_, ?_, ?_⟩
        · rw [htpc, hvr, hrsu .x1 (by decide)]
        · intro r hr; rw [htr r hr, hvr, hrsu r hr]
        · intro a ha
          have hA := ha (buf.toNat, buf.toNat + 64) (by simp [repRange])
          have hB := ha (0x1040, 0x1060) (by simp [repRange])
          rw [htm, hvm, hz2,
            writeHash_getMem_ne w ans a (by rw [hw12]; rintro rfl; revert hB; decide)
            (by rw [hw12]; rintro rfl; revert hB; decide) (by rw [hw12]; rintro rfl; revert hB; decide)
            (by rw [hw12]; rintro rfl; revert hB; decide)]
          have hne : ∀ k : Nat, k < 64 → a ≠ buf + BitVec.ofNat 64 k := by
            intro k hk heq
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          rw [hw, SymState.toState_getMem]
          apply memEval_eq_of_ne
          intro kv hkv
          simp only [rh2Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
            simp only [Addr.eval, E.eval, hz10] <;> exact hne _ (by decide)
        · simp [ExecCost.add, rh2Sym.res]; omega)).conseq (by decide) (fun _ _ _ h _ => h))
  refine hbind.conseq (by decide) ?_
  rintro t ans c ⟨z, y, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrz, hmz, rfl⟩, _,
    ⟨htpc, h10, h11, h12, hrt, hmt, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [htpc, hrz .x1 (by decide)], h10, h11, h12,
    fun r hr => (hrt r hr).trans (hrz r hr),
    fun a ha => (hmt a ha).trans (hmz a ha),
    by simp [ExecCost.add]; omega⟩

/-- `jal ra, rep_nodem_e2` after a finished first call with answer `x`. -/
theorem rep2Jal_spec {image : Image} {base : Word} (hc : Rep2At image base) {off : BitVec 21}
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
    SimRun image s (hQuery (wireRep kind layer word1 idx1 idx2 0 x) >>= fun y =>
        hQuery (wireRep kind layer word1 idx1 idx2 1 y)) 49
      (fun t ans c =>
        t.pc = (s.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 2 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 2 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 2 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange buf) s t ∧
        c = ⟨49, 50 + 2 * ORACLE_QUERY_RISCV_CYCLES, 2, 2⟩) := by
  have hst := Steps.of_jal_ra hf
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hum : ∀ a, u.getMem a = s.getMem a := fun a => by rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ r, Reg.x1 ≠ r → u.getReg r = s.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hu1 : u.getReg .x1 = s.pc + 4#64 := by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hrep := rep2NodeM_spec hc u htgt buf hbuf kind layer word1 idx1 idx2 m hk x
    ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
    ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
  refine (SimRun.steps_then hst hrep).conseq le_rfl ?_
  rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hu1], h2, h3, h4, fun r hr' => ?_, fun a ha => (hm a ha).trans (hum a), rfl⟩
  rw [hr r (fun h => hr' (List.mem_cons_of_mem _ h)), hur r (fun h => hr' (h ▸ List.mem_cons_self))]

/-- `hash_merge_m` + `jal ra, rep_nodem_e2` (`e = 2`). -/
theorem mergeRep2_spec {image : Image} {base baseM ret : Word} (hc : Rep2At image base)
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
        hQuery (wireRep kind layer word1 idx1 idx2 0 x) >>= fun y =>
        hQuery (wireRep kind layer word1 idx1 idx2 1 y)) 69
      (fun t ans c =>
        t.pc = (ret + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 2 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 2 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 2 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨69, 69 + 3 * ORACLE_QUERY_RISCV_CYCLES, 3, 3⟩) := by
  have hb := (hashMergeM_spec_buf hcode s hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).bind
    (ideal₂ := fun x => hQuery (wireRep kind layer word1 idx1 idx2 0 x) >>= fun y =>
        hQuery (wireRep kind layer word1 idx1 idx2 1 y)) (m₂ := 49)
    (P₂ := fun u x _ t ans c =>
        t.pc = (u.pc + 4#64) &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf 2 ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf 2 ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 2 ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) u t ∧
        MemEqOutside (repRange ADDR_HBUF) u t ∧
        c = ⟨49, 50 + 2 * ORACLE_QUERY_RISCV_CYCLES, 2, 2⟩)
    (fun u x _ hu _ => by
      obtain ⟨hupc, hm0, hm8, hm16, hm24, _, _, h10, h12, hb0, hb8, _⟩ := hu
      rw [hra] at hupc
      exact rep2Jal_spec hc u (hf u hupc) (by rw [hupc]; exact htgt) ADDR_HBUF (Or.inl rfl)
        kind layer word1 idx1 idx2 _ hk x h10 h12 hb0 hb8 hm0 hm8 hm16 hm24)
  refine hb.conseq le_rfl ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨hupc, _, _, _, _, hr1, hm1, _, _, _, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [h1, hupc, hra], h2, h3, h4, fun r hr' => ?_, fun a ha => ?_, by simp [ExecCost.add]; omega⟩
  · rw [hr r hr', hr1 r (fun h => hr' (List.mem_cons_of_mem _ h))]
  · rw [hm a (repRange_hbuf ha), hm1 a ha]

/-- Unified `e ∈ {1, 2}` dispatch after a finished first call: `k` steps leading to `rb1` (`e = 1`) or `rb2` (`e = 2`). -/
theorem bufRepSel_spec {image : Image} {rb1 rb2 : Word} (hr1 : Rep1At image rb1) (hr2 : Rep2At image rb2)
    (e : Nat) (he : e = 1 ∨ e = 2) (s u : MachineState) (k : Nat)
    (hst : Steps image s k k u) (hupc : u.pc = if e = 1 then rb1 else rb2)
    (buf : Word) (hbuf : buf = ADDR_HBUF ∨ buf = ADDR_WBUF)
    (hur : RegsPreserved [.x1, .x5, .x6] s u) (hum : ∀ a, u.getMem a = s.getMem a)
    (kind layer word1 idx1 idx2 m : Nat) (hk : kind < 8) (x : BitVec 256)
    (ha0 : s.getReg .x10 = buf) (ha2 : s.getReg .x12 = ADDR_HOUT)
    (hb0 : s.getMem buf = packHdr0 0 kind layer idx1 idx2 0 m)
    (hb8 : s.getMem (buf + 8#64) = BitVec.ofNat 64 word1)
    (hm0 : s.getMem ADDR_HOUT = x.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = x.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = x.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = x.extractLsb' 192 64) :
    SimRun image s (repExtraM e (wireRep kind layer word1 idx1 idx2) x) (k + 22 + 13 * e)
      (fun t ans c =>
        t.pc = u.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e ans) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e ans) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e ans)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s t ∧
        MemEqOutside (repRange buf) s t ∧
        c.steps ≤ k + 22 + 13 * e ∧
        c.cycles ≤ k + 24 + (13 + ORACLE_QUERY_RISCV_CYCLES) * e ∧
        c.blocks = e ∧ c.calls = e) := by
  have hsub : ∀ r ∈ [Reg.x1, .x5, .x6], r ∈ Reg.x1 :: houtNodeC1Clob := by decide
  rcases he with rfl | rfl
  · have h := rep1NodeM_spec hr1 u hupc buf hbuf kind layer word1 idx1 idx2 m hk x
      ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
      ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
    refine (SimRun.steps_then hst h).conseq (by omega) ?_
    rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4,
      fun r hr' => (hr r (fun h => hr' (List.mem_cons_of_mem _ h))).trans (hur r (fun h => hr' (hsub r h))),
      fun a ha => (hm a ha).trans (hum a),
      by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
      by simp [ExecCost.add, hblk'], by simp [ExecCost.add, hcal']⟩
  · have h := rep2NodeM_spec hr2 u hupc buf hbuf kind layer word1 idx1 idx2 m hk x
      ((hur _ (by decide)).trans ha0) ((hur _ (by decide)).trans ha2) ((hum _).trans hb0) ((hum _).trans hb8)
      ((hum _).trans hm0) ((hum _).trans hm8) ((hum _).trans hm16) ((hum _).trans hm24)
    refine (SimRun.steps_then hst h).conseq (by omega) ?_
    rintro t ans c ⟨c', ⟨h1, h2, h3, h4, hr, hm, rfl⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4,
      fun r hr' => (hr r (fun h => hr' (List.mem_cons_of_mem _ h))).trans (hur r (fun h => hr' (hsub r h))),
      fun a ha => (hm a ha).trans (hum a),
      by simp [ExecCost.add], by simp [ExecCost.add]; omega,
      by simp [ExecCost.add], by simp [ExecCost.add]⟩

end ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
