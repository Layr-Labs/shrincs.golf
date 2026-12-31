-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
  | [] => by simp [joinAns]
  | a :: as => by
    have h := joinAns_lt as
    have ha := a.isLt
    rw [joinAns, List.length_cons, show 64 * (4 * (as.length + 1)) = 256 + 64 * (4 * as.length) by ring, pow_add]
    generalize 2 ^ (64 * (4 * as.length)) = B at *
    omega
theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
  | a :: as, 0, i, _, hi => by
    apply BitVec.eq_of_toNat_eq
    rw [joinAns, List.getD_cons_zero, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases i <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] <;> omega
  | a :: as, j + 1, i, hj, hi => by
    have ha := a.isLt
    rw [List.getD_cons_succ, ← joinAns_limb as j i (by simpa using hj) hi, joinAns, show 64 * (4 * (j + 1) + i) = 256 + 64 * (4 * j + i) by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
private def cfP1 : List (BitVec 32) := (CODE_coefs.drop 39).take 1
private def cfP2 : List (BitVec 32) := (CODE_coefs.drop 41).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
def PrfBuf (s : MachineState) (seed : BitVec 128) (tree : Nat) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = seed.extractLsb' 0 64 ∧ s.getMem 0x1018#64 = seed.extractLsb' 64 64 ∧
    s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64
def PrfRegs (s : MachineState) : Prop := s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64 ∧ s.getReg .x16 = 0x1000#64
def prfClob : List Reg := [.x6, .x9, .x12, .x13]
end ShrincsGolfCandidate.S2769.Machine.FieldRun
namespace ShrincsGolfCandidate.S2769.Machine.TreeField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme (htCoefQuery htCoefM htCoefM_eq)
open ShrincsGolfCandidate.S2769 (wireHtCall htCalls coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FieldRun (read_reg wof)
set_option maxRecDepth 8000
def prfLoopCode : List (BitVec 32) :=
  [0x00e53023#32, 0x00000073#32, 0x02060613#32, 0x00f70733#32, 0xfff68693#32, 0xfe0696e3#32]
def prfHeader (l : Fin 4) (i : Nat) : Word :=
  BitVec.ofNat 64 (1 + 4096 * l.val + 65536 * i)
theorem prfHeader_eq (l : Fin 4) {i : Nat} (hi : i < 315) :
    prfHeader l i = packHdr0 TAG_PRF 0 l i 0 0 0 := by
  simp only [prfHeader, packHdr0, TAG_PRF]
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt (by omega : i < 4096)]
  exact congrArg (BitVec.ofNat 64) (by omega)
theorem prfHeader_succ (l : Fin 4) (i : Nat) :
    prfHeader l i + 0x10000#64 = prfHeader l (i + 1) := by
  unfold prfHeader
  rw [show (0x10000#64 : Word) = BitVec.ofNat 64 65536 from rfl, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)
def prfLoopClob : List Reg := [.x12, .x13, .x14]
structure PrfLoopRegs (s : MachineState) (l : Fin 4) (i count : Nat) : Prop where
  service : s.getReg .x5 = 0#64
  source : s.getReg .x10 = 0x1000#64
  bytes : s.getReg .x11 = 64#64
  dest : s.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * i)
  header : s.getReg .x14 = prfHeader l i
  stride : s.getReg .x15 = 0x10000#64
  left : s.getReg .x13 = BitVec.ofNat 64 count
def prfLoopFrame (start count : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1008), (rawBase + 32 * start, rawBase + 32 * (start + count))]
def PrfAnswers (s : MachineState) (start : Nat) (as : List (BitVec 256)) : Prop :=
  ∀ j < as.length, ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (rawBase + 32 * (start + j) + 8 * k)) =
      (as.getD j 0).extractLsb' (64 * k) 64
theorem PrfAnswers.joinAns_word {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) {k : Nat} (hk : k < 4 * as.length) :
    s.getMem (BitVec.ofNat 64 (rawBase + 8 * k)) =
      BitVec.ofNat 64 (ShrincsGolfCandidate.S2795.joinAns as / 2 ^ (64 * k)) := by
  have hl : k / 4 < as.length := by omega
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have eq := h (k / 4) hl (k % 4) hm
  have pos : 4 * (k / 4) + k % 4 = k := by omega
  rw [← FieldRun.joinAns_limb as _ _ hl hm, pos] at eq
  convert eq using 2
  exact congrArg (BitVec.ofNat 64) (by omega)
theorem PrfAnswers.joinAns_half {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) (hlen : as.length ≤ 315) {i : Nat} (hi : i < 8 * as.length) :
    s.getWord32 (BitVec.ofNat 64 (rawBase + 4 * i)) =
      BitVec.ofNat 32 (ShrincsGolfCandidate.S2795.joinAns as / 2 ^ (32 * i)) := by
  have hib : i / 2 < 4 * as.length := by omega
  have haddr : rawBase + 4 * i < 2 ^ 64 := by simp only [rawBase]; omega
  have align : alignToDword (BitVec.ofNat 64 (rawBase + 4 * i)) =
      BitVec.ofNat 64 (rawBase + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt haddr, bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)]
    simp only [rawBase]
    omega
  have offset : byteOffset (BitVec.ofNat 64 (rawBase + 4 * i)) / 4 = i % 2 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt haddr]
    simp only [rawBase]
    omega
  have half (x k : Nat) (hk : k < 2) :
      (x % 2 ^ 64 / 2 ^ (k * 32)) % 2 ^ 32 = (x / 2 ^ (k * 32)) % 2 ^ 32 := by
    interval_cases k
    · simpa only [Nat.zero_mul, pow_zero, Nat.div_one] using Nat.mod_mod_of_dvd x (by decide : 2 ^ 32 ∣ 2 ^ 64)
    · rw [Nat.one_mul, ← show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by decide,
        Nat.mod_mul_right_div_self, Nat.mod_mod]
  unfold MachineState.getWord32
  rw [align, offset, h.joinAns_word hib, extractWord32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    half _ _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat, Nat.div_div_eq_div_mul, ← pow_add]
  have eq : 64 * (i / 2) + i % 2 * 32 = 32 * i := by omega
  rw [eq]
private theorem wordValue_ofFn (n X : Nat) :
    wordValue (List.ofFn fun i : Fin n => X / 2 ^ (32 * i.val) % 2 ^ 32) = X % 2 ^ (32 * n) := by
  induction n generalizing X with
  | zero => simp only [List.ofFn_zero, wordValue, Nat.mul_zero, pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ, wordValue]
    simp only [Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    have eq (i : Fin n) : X / 2 ^ (32 * i.succ.val) = X / 2 ^ 32 / 2 ^ (32 * i.val) := by
      rw [Fin.val_succ, show 32 * (i.val + 1) = 32 + 32 * i.val by omega, pow_add, Nat.div_div_eq_div_mul]
    simp only [eq]
    rw [ih, show 32 * (n + 1) = 32 + 32 * n by omega, pow_add]
    exact Nat.mod_mul.symm
theorem PrfAnswers.conversion_input {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) (hlen : as.length ≤ 315) :
    wordValue (List.ofFn fun i : Fin (8 * as.length) =>
      (s.getWord32 (BitVec.ofNat 64 (rawBase + 4 * i.val))).toNat) =
        ShrincsGolfCandidate.S2795.joinAns as := by
  simp only [fun i : Fin (8 * as.length) => h.joinAns_half hlen i.isLt, BitVec.toNat_ofNat]
  rw [wordValue_ofFn, Nat.mod_eq_of_lt]
  simpa only [show ∀ n : Nat, 32 * (8 * n) = 64 * (4 * n) by intro n; ring]
    using FieldRun.joinAns_lt as
def prfSetupCode : List (BitVec 32) :=
  [0x00040713#32, 0x00090813#32, 0x00098693#32, 0x00001537#32, 0x00040637#32, 0x000107b7#32,
    0x04000593#32, 0x01053423#32, 0x01003303#32, 0x01803383#32, 0x00653823#32, 0x00753c23#32,
    0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32]
def prfSetupClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
shrincs_block prfSetupBlock := symRun {} prfSetupCode 0x1000#64 17
theorem prf_setup {image : Image} {entry : Word} (hc : CodeAt image entry prfSetupCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    ∃ t, Steps image s 17 17 t ∧ t.pc = entry + 68#64 ∧ RegsPreserved prfSetupClob s t ∧
      PrfLoopRegs t l 0 (prfCalls l) ∧ FieldRun.PrfBuf t seed tree ∧
      MemEqOutside [(0x1008, 0x1040)] s t := by
  have h := symRun_reloc prfSetupBlock rfl hc s hpc (by
    simp only [Result.obligs, prfSetupBlock.res, Oblig.all])
  let pc := prfSetupBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := prfSetupBlock.res.st.toState s pc
  have read (off : Word) (v : E) (hv : readMem {} ⟨none, off⟩ prfSetupBlock.res.st.mem = some (v, [])) :
      t.getMem off = v.eval s := by
    rw [SymState.toState_getMem]
    exact readMem_sound hv s (by simp)
  refine ⟨t, h, bv_reloc_eq _ _ _ rfl, SymState.regsPreserved rfl s pc,
    ⟨rfl, rfl, rfl, rfl, hh, rfl, hn⟩, ?_, ?_⟩
  · exact ⟨(read _ (.reg .x18) rfl).trans ht, (read _ (.ld (.c 16#64)) rfl).trans hlo,
      (read _ (.ld (.c 24#64)) rfl).trans hhi, read _ (.c 0#64) rfl, read _ (.c 0#64) rfl,
      read _ (.c 0#64) rfl, read _ (.c 0#64) rfl⟩
  · apply SymState.memEqOutside s pc
    intro kv hk a ha
    have bound := ha _ (List.mem_cons_self ..)
    simp only [prfSetupBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval] at bound <;> exact absurd bound (by decide)
private theorem prfFrame_sub {a : Word} {i n j m : Nat}
    (hi : i ≤ j) (hn : j + m ≤ i + n)
    (ha : ∀ r ∈ prfLoopFrame i n, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    ∀ r ∈ prfLoopFrame j m, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  have hh := ha _ (List.mem_cons_self ..)
  have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact hh
  · simp only at hd ⊢
    omega
private theorem prfFrame_buf {s t : MachineState} {i n : Nat}
    (h : MemEqOutside (prfLoopFrame i n) s t) {tree : Nat} {seed : BitVec 128}
    (hb : FieldRun.PrfBuf s seed tree) : FieldRun.PrfBuf t seed tree := by
  have hm (a : Word) (ha : 0x1008 ≤ a.toNat) (hb : a.toNat < rawBase) :
      t.getMem a = s.getMem a := h a (by
        simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact Or.inr ha
        · exact Or.inl (by simp only; omega))
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hb
  exact ⟨(hm _ (by decide) (by decide)).trans b₁, (hm _ (by decide) (by decide)).trans b₂,
    (hm _ (by decide) (by decide)).trans b₃, (hm _ (by decide) (by decide)).trans b₄,
    (hm _ (by decide) (by decide)).trans b₅, (hm _ (by decide) (by decide)).trans b₆,
    (hm _ (by decide) (by decide)).trans b₇⟩
private def prfStoreCode := prfLoopCode.take 1
private def prfNextCode := prfLoopCode.drop 2
shrincs_block prfStoreBlock := symRun {} prfStoreCode 0x1000#64 1
shrincs_block prfNextBlock := symRun {} prfNextCode 0x1000#64 4
theorem prf_turn {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} {i remaining : Nat}
    (hi : i + (remaining + 1) ≤ 315) (s : MachineState) (hpc : s.pc = entry)
    (hr : PrfLoopRegs s l i (remaining + 1)) (hb : FieldRun.PrfBuf s seed tree) :
    SimRun image s (hQuery (htCoefQuery l tree i seed)) 6 fun t a cost =>
      t.pc = (if remaining = 0 then entry + 24#64 else entry) ∧
      RegsPreserved prfLoopClob s t ∧ PrfLoopRegs t l (i + 1) remaining ∧
      PrfAnswers t i [a] ∧ MemEqOutside (prfLoopFrame i 1) s t ∧
      cost = ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ := by
  have hc₁ : CodeAt image entry prfStoreCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    change CodeAt image (entry + 0#64) prfStoreCode at h
    simpa only [BitVec.add_zero] using h
  have hstore := symRun_reloc prfStoreBlock rfl hc₁ s hpc (by
    simp only [Result.obligs, prfStoreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr.source]
    decide)
  let written := prfStoreBlock.res.st.toState s (prfStoreBlock.res.pc.eval s + (entry - 0x1000#64))
  change Steps image s 1 1 written at hstore
  have wp : written.pc = entry + 4#64 := bv_reloc_eq _ _ _ rfl
  have wr (r : Reg) : written.getReg r = s.getReg r :=
    SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have wm (a : Word) (ha : a ≠ 0x1000#64) : written.getMem a = s.getMem a := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hk
    have e : kv = _ := List.mem_singleton.mp hk
    subst kv
    simpa only [Addr.eval, E.eval, hr.source, BitVec.add_zero] using ha
  have wh : written.getMem 0x1000#64 = prfHeader l i := by
    have h := read_reg prfStoreBlock.res.st s
      (prfStoreBlock.res.pc.eval s + (entry - 0x1000#64)) .x10 0#64 (v := .reg .x14) rfl
    simpa only [hr.source, BitVec.add_zero, E.eval, hr.header] using h
  have hfetch : fetch image written = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 1 0x00000073#32 rfl written wp).trans decode_ecall
  have hva : hashArgumentsValid written = true :=
    hashArgumentsValid_of written 0x1000#64 (BitVec.ofNat 64 (rawBase + 32 * i)) 1
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) ((wr _).trans hr.dest)
      le_rfl (by decide) (by decide) (by rw [wof]; simp only [rawBase]; omega)
      (by rw [wof]; simp only [rawBase, MEMORY_BYTES]; omega)
  have hq : hashInput written = htCoefQuery l tree i seed := by
    unfold htCoefQuery wireHtCall wirePrfHt wirePrf
    apply hashInput_eq_mkQuery written 0x1000#64 1 le_rfl _
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) (by decide) (by decide)
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hb
    intro j hj
    interval_cases j
    · exact wh.trans (prfHeader_eq l (i := i) (by omega))
    · exact (wm _ (by decide)).trans b₁
    · exact (wm _ (by decide)).trans b₂
    · exact (wm _ (by decide)).trans b₃
    · exact (wm _ (by decide)).trans b₄
    · exact (wm _ (by decide)).trans b₅
    · exact (wm _ (by decide)).trans b₆
    · exact (wm _ (by decide)).trans b₇
  have hhash := SimRun.steps_then hstore
    (SimRun.of_hash hfetch (by rw [wr, hr.service]) hva hq)
  refine (hhash.then_steps_var (M := 4) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ a _ ⟨_, ⟨rfl, rfl⟩, -, rfl⟩ -
  let hashed := writeHash written a
  have hp : hashed.pc = entry + 8#64 := by rw [writeHash_pc, wp, BitVec.add_assoc]; rfl
  have zr (r : Reg) : hashed.getReg r = s.getReg r := (writeHash_getReg written a r).trans (wr r)
  have zwords := writeHash_getMem_words written a
  have zout := writeHash_getMem_ne written a
  rw [wr, hr.dest] at zwords zout
  have hc₂ : CodeAt image (entry + 8#64) prfNextCode := CodeAt.sub hc 2 4 (by decide)
  have hnext := symRun_reloc prfNextBlock rfl hc₂ hashed hp trivial
  let nextPC := prfNextBlock.res.pc.eval hashed + (entry + 8#64 - 0x1000#64)
  let next := prfNextBlock.res.st.toState hashed nextPC
  have nr : RegsPreserved prfLoopClob hashed next := SymState.regsPreserved rfl hashed nextPC
  have nm := SymState.memEq_of_nil (st := prfNextBlock.res.st) rfl hashed nextPC
  have decrement : BitVec.ofNat 64 (remaining + 1) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 remaining := by
    rw [← bv_ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have hzero : (BitVec.ofNat 64 remaining = 0#64) ↔ remaining = 0 := by
    constructor
    · intro h
      have e := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at e
      exact e
    · rintro rfl
      rfl
  refine ⟨4, 4, next, by decide, hnext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [next, nextPC, SymState.toState_pc, prfNextBlock.res, E.eval, BinOp.eval,
      CmpOp.eval, bne_iff_ne, zr, hr.left, decrement]
    by_cases hz : remaining = 0
    · have h : BitVec.ofNat 64 remaining = 0#64 := hzero.mpr hz
      rw [if_neg (fun hn => hn h), if_pos hz]
      exact bv_reloc_off entry 8#64 4112#64 24#64 rfl
    · have h : BitVec.ofNat 64 remaining ≠ 0#64 := fun e => hz (hzero.mp e)
      rw [if_pos h, if_neg hz]
      simpa only [BitVec.add_zero] using bv_reloc_off entry 8#64 4088#64 0#64 rfl
  · intro r hr
    exact (nr r hr).trans (zr r)
  · refine ⟨(nr _ (by decide)).trans ((zr _).trans hr.service), (nr _ (by decide)).trans ((zr _).trans hr.source),
      (nr _ (by decide)).trans ((zr _).trans hr.bytes), ?_, ?_,
      (nr _ (by decide)).trans ((zr _).trans hr.stride), ?_⟩
    · simp only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.dest]
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
      congr 1
    · simpa only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.header,
        hr.stride] using prfHeader_succ l i
    · simpa only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.left]
        using decrement
  · intro j hj k hk
    obtain rfl : j = 0 := by simpa using hj
    rw [nm, Nat.add_zero, ← bv_ofNat_add]
    interval_cases k
    · exact (congrArg hashed.getMem (BitVec.add_zero _)).trans zwords.1
    · exact zwords.2.1
    · exact zwords.2.2.1
    · exact zwords.2.2.2
  · intro x hx
    have hh := hx _ (List.mem_cons_self ..)
    have hd := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne (k : Nat) (hk : k < 32) : x ≠ BitVec.ofNat 64 (rawBase + 32 * i) + BitVec.ofNat 64 k := by
      rintro rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)] at hd
      simp only at hd
      omega
    rw [nm, zout x (by simpa only [BitVec.add_zero] using hne 0 (by decide))
      (hne 8 (by decide)) (hne 16 (by decide)) (hne 24 (by decide)), wm]
    rintro rfl
    exact absurd hh (by decide)
  · rfl
def prfCost (n : Nat) : ExecCost :=
  ⟨6 * n, (5 + ORACLE_QUERY_RISCV_CYCLES) * n, n, n⟩
structure PrfLoopPost (entry : Word) (l : Fin 4) (start count : Nat)
    (s t : MachineState) (as : List (BitVec 256)) (cost : ExecCost) : Prop where
  pc : t.pc = entry + 24#64
  regs : RegsPreserved prfLoopClob s t
  cursors : PrfLoopRegs t l (start + count) 0
  count_eq : as.length = count
  answers : PrfAnswers t start as
  frame : MemEqOutside (prfLoopFrame start count) s t
  cost_eq : cost = prfCost count
theorem prf_loop {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128) :
    ∀ remaining i, i + (remaining + 1) ≤ 315 → ∀ s : MachineState, s.pc = entry →
      PrfLoopRegs s l i (remaining + 1) → FieldRun.PrfBuf s seed tree →
      SimRun image s (seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) i)
        (6 * (remaining + 1)) (PrfLoopPost entry l i (remaining + 1) s) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hi s hpc hr hb
    rw [show seqM (fun j => hQuery (htCoefQuery l tree j seed)) (0 + 1) i =
        (fun a => [a]) <$> hQuery (htCoefQuery l tree i seed) by simp [seqM]]
    refine ((prf_turn hc hi s hpc hr hb).map (fun a => [a])).conseq (by decide) ?_
    rintro t as cost ⟨a, ⟨hp, hreg, hcur, ha, hf, rfl⟩, rfl⟩ -
    exact ⟨hp, hreg, hcur, rfl, ha, hf, rfl⟩
  | succ remaining ih =>
    intro i hi s hpc hr hb
    have hturn := prf_turn hc hi s hpc hr hb
    have hloop := SimRun.bind_flat (m₂ := 6 * (remaining + 1))
      (ideal₂ := fun a => (fun as => a :: as) <$>
        seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) (i + 1))
      (Q := PrfLoopPost entry l i (remaining + 1 + 1) s) hturn (by
        rintro t a cost ⟨hp, hreg, hcur, ha, hf, rfl⟩ -
        have htail := ih (i + 1) (by omega) t (by simpa using hp) hcur (prfFrame_buf hf hb)
        refine (htail.map (fun as => a :: as)).conseq le_rfl ?_
        rintro u bs total ⟨as, hu, rfl⟩ -
        refine ⟨hu.pc, hreg.trans hu.regs (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, ?_, ?_⟩
        · rw [show i + (remaining + 1 + 1) = i + 1 + (remaining + 1) by omega]
          exact hu.cursors
        · rw [List.length_cons, hu.count_eq]
        · intro j hj k hk
          cases j with
          | zero =>
            rw [hu.frame]
            · exact ha 0 Nat.zero_lt_one k hk
            · intro r hr
              simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)]
              rcases hr with rfl | rfl
              · exact Or.inr (by simp only [rawBase]; omega)
              · exact Or.inl (by simp only; omega)
          | succ j =>
            have hj' : j < as.length := by simpa using hj
            simpa only [List.getD_cons_succ, Nat.add_right_comm i 1 j, Nat.add_assoc]
              using hu.answers j hj' k hk
        · intro a ha'
          exact (hu.frame a (prfFrame_sub (by omega) (by omega) ha')).trans
            (hf a (prfFrame_sub (by omega) (by omega) ha'))
        · rw [hu.cost_eq]
          simp only [prfCost, ExecCost.add, ExecCost.mk.injEq]
          exact ⟨by omega, by ring, by omega, by omega⟩)
    have eq : seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1 + 1) i =
        (hQuery (htCoefQuery l tree i seed) >>= fun a => (fun as => a :: as) <$>
          seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) (i + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [eq]
    exact hloop.conseq (by omega) (fun _ _ _ h _ => h)
theorem prfCalls_eq (l : Fin 4) : prfCalls l = PairedVerify.NewRow.calls l := by
  fin_cases l <;> decide
theorem prf_ideal {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry) (hr : PrfLoopRegs s l 0 (prfCalls l))
    (hb : FieldRun.PrfBuf s seed tree) :
    SimRun image s (PairedVerify.NewRow.htCoefM seed l tree) (6 * prfCalls l) fun t cs cost =>
      ∃ as, PrfLoopPost entry l 0 (prfCalls l) s t as cost ∧
        cs = coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as) := by
  obtain ⟨remaining, hn⟩ : ∃ n, prfCalls l = n + 1 := by
    have h : 0 < prfCalls l := by fin_cases l <;> decide
    exact ⟨prfCalls l - 1, by omega⟩
  have hl := prf_loop hc l tree seed remaining 0 (by
    rw [← hn]
    fin_cases l <;> decide) s hpc (hn ▸ hr) hb
  rw [PairedVerify.NewRow.htCoefM_eq, ← prfCalls_eq, hn]
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    hl.map (fun as => coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as))
def prfCode : List (BitVec 32) := prfSetupCode ++ prfLoopCode
theorem prf_run {image : Image} {entry : Word} (hc : CodeAt image entry prfCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    SimRun image s (PairedVerify.NewRow.htCoefM seed l tree) (17 + 6 * prfCalls l) fun t cs cost =>
      t.pc = entry + 92#64 ∧ RegsPreserved (prfSetupClob ++ prfLoopClob) s t ∧
      (∃ as, as.length = prfCalls l ∧ PrfAnswers t 0 as ∧
        cs = coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(0x1000, 0x1040), (rawBase, rawBase + 32 * prfCalls l)] s t ∧
      cost = (ExecCost.mk 17 17 0 0).add (prfCost (prfCalls l)) := by
  have hs : CodeAt image entry prfSetupCode := by
    have h := CodeAt.sub hc 0 17 (by decide)
    change CodeAt image (entry + 0#64) prfSetupCode at h
    simpa only [BitVec.add_zero] using h
  have hl : CodeAt image (entry + 68#64) prfLoopCode := CodeAt.sub hc 17 6 (by decide)
  obtain ⟨mid, step, pc, reg, r, buf, mem⟩ := prf_setup hs s hpc hh ht hn hlo hhi
  refine (SimRun.steps_then step (prf_ideal hl l tree seed mid pc r buf)).conseq le_rfl ?_
  rintro t cs cost ⟨c, ⟨as, post, hcs⟩, -, rfl⟩ -
  refine ⟨?_, reg.trans post.regs (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h), ⟨as, post.count_eq, post.answers, hcs⟩, ?_, ?_⟩
  · rw [post.pc, BitVec.add_assoc]; rfl
  · intro a ha
    have hb := ha _ (List.mem_cons_self ..)
    have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [post.frame, mem]
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      simp only at hb ⊢
      omega
    · simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      rintro r (rfl | rfl)
      · simp only at hb ⊢
        omega
      · exact hd
  · rw [post.cost_eq]
def conversionSteps (l : Fin 4) : Nat :=
  10 + 14 * coefficients l + 37 * conversionVisits (coefficients l) (8 * prfCalls l)
def conversionCycles (l : Fin 4) : Nat :=
  10 + 14 * coefficients l + 46 * conversionVisits (coefficients l) (8 * prfCalls l)
theorem conversion_cycles (l : Fin 4) :
    conversionCycles l = (![8759566, 36580444, 7345530, 10174664] : Fin 4 → Nat) l := by
  fin_cases l <;> decide
theorem PrfAnswers.convert_run {image : Image} {entry : Word} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4) (hc : CodeAt image entry (conversionCode l))
    (hpc : s.pc = entry) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionSteps l) (conversionCycles l) t ∧
      t.pc = entry + 244#64 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := conversion_run l hc s hpc ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = PairedVerify.NewRow.count l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionSteps, hwlen]) (by simp only [conversionCycles, hwlen]),
    tp, tr, tc, tf⟩
end ShrincsGolfCandidate.S2769.Machine.TreeField
