import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.PairedDpGen
import ShrincsGolfCandidate.Match.Machine.FoldGen
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Survive

open NttBoot (joinData)
open PairedDpGen (W dpCode dpDesc dpFrame copyLoop_run copySteps dpGen_run)

/-! ### 1. Code slices and basic helpers -/

private theorem vfDpCode_eq : vfDpCode = dpCode := rfl
private theorem vfSgCode_eq : vfSgCode = RankBoot.sgCode := rfl
private theorem vfDpDesc_eq : vfDpDesc = dpDesc := rfl
private theorem vfSgCompact_eq : vfSgCompact = RankBoot.sgCompact := by decide +kernel

private theorem codeAt_vfDp : CodeAt verifyImage 0x34d4#64 dpCode := by
  rw [← vfDpCode_eq]
  have h := CodeAt.sub codeAt_vfBoot 0 195 (by rw [vfBootCode_length]; decide)
  rw [show (0x34d4#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x34d4#64 from BitVec.add_zero _] at h
  have eq : (vfBootCode.drop 0).take 195 = vfDpCode := rfl
  rwa [eq] at h

private theorem codeAt_vfRank : CodeAt verifyImage 0x37e0#64 RankBoot.sgCode := by
  rw [← vfSgCode_eq]
  have h := CodeAt.sub codeAt_vfBoot 195 117 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 195).take 117 = vfSgCode := rfl
  rwa [eq] at h

private theorem codeAt_vfJumpExit : CodeAt verifyImage 0x39b4#64 vfJumpExit := by
  have h := CodeAt.sub codeAt_vfBoot 312 1 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 312).take 1 = vfJumpExit := rfl
  rwa [eq] at h

private theorem codeAt_vfFoldEven : CodeAt verifyImage 0x39b8#64 vfFoldEven := by
  have h := CodeAt.sub codeAt_vfBoot 313 30 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 313).take 30 = vfFoldEven := rfl
  rwa [eq] at h

private theorem codeAt_vfFoldMid : CodeAt verifyImage 0x3a30#64 vfFoldMid := by
  have h := CodeAt.sub codeAt_vfBoot 343 2 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 343).take 2 = vfFoldMid := rfl
  rwa [eq] at h

private theorem codeAt_vfFoldOdd : CodeAt verifyImage 0x3a38#64 vfFoldOdd := by
  have h := CodeAt.sub codeAt_vfBoot 345 35 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 345).take 35 = vfFoldOdd := rfl
  rwa [eq] at h

private theorem codeAt_vfFoldEnd : CodeAt verifyImage 0x3ac4#64 vfFoldEnd := by
  have h := CodeAt.sub codeAt_vfBoot 380 4 (by rw [vfBootCode_length])
  have eq : (vfBootCode.drop 380).take 4 = vfFoldEnd := rfl
  rwa [eq] at h

private theorem codeAt_vfInit : CodeAt verifyImage 0x28d8#64 vfInit := by
  have h := CodeAt.sub codeAt_startup 0 3 (by rw [handoff_length]; decide)
  rw [show (0x28d8#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x28d8#64 from BitVec.add_zero _] at h
  have eq : (handoff.drop 0).take 3 = vfInit := rfl
  rwa [eq] at h

private theorem codeAt_vfCwGen : CodeAt verifyImage 0x28e4#64 vfCwGen := by
  have h := CodeAt.sub codeAt_startup 3 32 (by rw [handoff_length]; decide)
  have eq : (handoff.drop 3).take 32 = vfCwGen := rfl
  rwa [eq] at h

private theorem codeAt_vfMeta : CodeAt verifyImage 0x2964#64 vfMeta := by
  have h := CodeAt.sub codeAt_startup 35 3 (by rw [handoff_length]; decide)
  have eq : (handoff.drop 35).take 3 = vfMeta := rfl
  rwa [eq] at h

private theorem codeAt_vfLit : CodeAt verifyImage 0x2970#64 vfLit := by
  have h := CodeAt.sub codeAt_startup 38 4 (by rw [handoff_length]; decide)
  have eq : (handoff.drop 38).take 4 = vfLit := rfl
  rwa [eq] at h

private theorem codeAt_vfToFold : CodeAt verifyImage 0x2980#64 vfToFold := by
  have h := CodeAt.sub codeAt_startup 42 3 (by rw [handoff_length]; decide)
  have eq : (handoff.drop 42).take 3 = vfToFold := rfl
  rwa [eq] at h

private theorem codeAt_vfExit : CodeAt verifyImage 0x298c#64 vfExit := by
  have h := CodeAt.sub codeAt_startup 45 4 (by rw [handoff_length]; decide)
  have eq : (handoff.drop 45).take 4 = vfExit := rfl
  rwa [eq] at h

private theorem keep_dataAt {bs : List Byte} {base : Nat} {s t : MachineState} {ws : List (Nat × Nat)}
    (hd : DataAt bs base s) (hfr : MemEqOutside ws s t) (hb : base + bs.length ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ ws, r.2 ≤ base ∨ base + bs.length ≤ r.1) :
    DataAt bs base t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro i hi
  refine (hfr _ ?_).trans (hd i hi)
  intro r hr; have := hdisj r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem copied_dataAt {bs : List Byte} {src dst n : Nat} {s t : MachineState}
    (hlen : bs.length = 8 * n) (hs : DataAt bs src s)
    (hcp : ∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) :
    DataAt bs dst t := by
  intro i hi
  rw [hlen] at hi
  exact (hcp i (by omega)).trans (hs i (by rw [hlen]; exact hi))

private theorem zero_dataAt {base n : Nat} {s : MachineState}
    (hb : base + 8 * n ≤ MEMORY_BYTES)
    (hz : ∀ a : Word, base ≤ a.toNat → a.toNat < base + 8 * n → s.getMem a = 0#64) :
    DataAt (List.replicate (8 * n) (0#8)) base s := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro i hi
  rw [List.length_replicate] at hi
  rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
  exact hz (W (base + 8 * i))
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem step_jal_at {code : List (BitVec 32)} {base : Word} (hc : CodeAt verifyImage base code)
    {idx : Nat} {w : BitVec 32} (hw : code[idx]? = some w)
    {off : BitVec 21} (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    {s : MachineState} {tgt : Word}
    (hpc : s.pc = base + W (4 * idx)) (htgt : base + W (4 * idx) + signExtend21 off = tgt) :
    Steps verifyImage s 1 1 ((s.setReg .x1 (base + W (4 * idx + 4))).setPC tgt) := by
  have hf : fetch verifyImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have h := Steps.of_jal_ra hf
  rw [hpc, BitVec.add_assoc, bv_ofNat_add, htgt] at h
  exact h

private theorem step_lbu {code : List (BitVec 32)} {base : Word} (hc : CodeAt verifyImage base code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w)
    (rd rs1 : Reg) (off : BitVec 12) (hdec : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    {s : MachineState} {addr : Nat}
    (hpc : s.pc = base + W (4 * idx)) (haddr : s.getReg rs1 + signExtend12 off = W addr)
    (hb : addr + 1 ≤ MEMORY_BYTES) :
    Steps verifyImage s 1 1 ((s.setReg rd ((s.getByte (W addr)).zeroExtend 64)).setPC (base + W (4 * idx + 4))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hf : fetch verifyImage s = some (.base (.LBU rd rs1 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [haddr]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact hb
    · omega
  have h := Steps.of_lbu hf hv
  rw [haddr, hpc, BitVec.add_assoc, bv_ofNat_add] at h
  exact h

private theorem step_lw {code : List (BitVec 32)} {base : Word} (hc : CodeAt verifyImage base code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w)
    (rd rs1 : Reg) (off : BitVec 12) (hdec : decodeInstruction w = some (.base (.LW rd rs1 off)))
    {s : MachineState} {addr : Nat}
    (hpc : s.pc = base + W (4 * idx)) (haddr : s.getReg rs1 + signExtend12 off = W addr)
    (ha : addr % 4 = 0) (hb : addr + 4 ≤ MEMORY_BYTES)
    (hpos : FoldGen.w32 s addr < 2 ^ 31) :
    Steps verifyImage s 1 1 ((s.setReg rd (W (FoldGen.w32 s addr))).setPC (base + W (4 * idx + 4))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hf : fetch verifyImage s = some (.base (.LW rd rs1 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have acc : accessValid (W addr) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hse : (s.getWord32 (W addr)).signExtend 64 = W (FoldGen.w32 s addr) := by
    apply BitVec.eq_of_toNat_eq
    unfold FoldGen.w32 at hpos ⊢
    change (s.getWord32 (W addr)).toNat < 2 ^ 31 at hpos
    rw [BitVec.toNat_signExtend, bv_ofNat_toNat_of_lt (by omega)]
    have hmsb : (s.getWord32 (W addr)).msb = false := by
      rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
    rw [hmsb, if_neg (by decide), Nat.add_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hstep : ordinaryStep s (.base (.LW rd rs1 off)) =
      some ((s.setReg rd (W (FoldGen.w32 s addr))).setPC (base + W (4 * idx + 4))) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, haddr, acc, hse,
      hpc, BitVec.add_assoc, bv_ofNat_add]
  exact Steps.step hf hstep (Steps.refl _)

private theorem step_sw_at {code : List (BitVec 32)} {base : Word} (hc : CodeAt verifyImage base code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w)
    (rs1 rs2 : Reg) (off : BitVec 12) (hdec : decodeInstruction w = some (.base (.SW rs1 rs2 off)))
    {s : MachineState} {p v : Nat}
    (hpc : s.pc = base + W (4 * idx)) (haddr : s.getReg rs1 + signExtend12 off = W p)
    (hval : s.getReg rs2 = W v) (ha : p % 4 = 0) (hb : p + 4 ≤ MEMORY_BYTES) :
    Steps verifyImage s 1 1 ((s.setWord32 (W p) (BitVec.ofNat 32 v)).setPC (base + W (4 * idx + 4))) := by
  have hf : fetch verifyImage s = some (.base (.SW rs1 rs2 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have h := FoldGen.step_sw hf haddr hval ha hb
  rw [hpc, BitVec.add_assoc, show W (4 * idx) + 4 = W (4 * idx + 4) from bv_ofNat_add _ _] at h
  exact h

private theorem getByte_of_dataAt {s : MachineState} {data : List Byte} {D : Nat} (hD : D % 8 = 0)
    (h : DataAt data D s) (i : Nat) (hi : 8 * (i / 8) < data.length) (hb : D + i < 2 ^ 64) :
    s.getByte (W (D + i)) = data[i]?.getD 0 := by
  have e : (W D).toNat = D := bv_ofNat_toNat_of_lt (by omega)
  have h1 := getByte_aligned_eq s (W D) (by rw [e]; exact hD) (i / 8) (i % 8) (by omega) (by rw [e]; omega)
  rw [e, show 8 * (i / 8) + i % 8 = i by omega] at h1
  rw [h1, bv_ofNat_add, h (i / 8) hi, extractByte_bytesToWordLE _ _ (by omega),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 8 * (i / 8) + i % 8 = i by omega]

private theorem w32_of_dataAt {s : MachineState} {data : List Byte} {D : Nat} (hD : D % 8 = 0)
    (h : DataAt data D s) (k : Nat) (hk : 4 * k + 4 ≤ data.length) (hb : D + 4 * k + 4 ≤ MEMORY_BYTES) :
    FoldGen.w32 s (D + 4 * k) =
      (bytesToWordLE ((data.drop (8 * (k / 2))).take 8)).toNat / 2 ^ (32 * (k % 2)) % 2 ^ 32 := by
  rw [FoldGen.w32_def s (by omega) hb]
  have h1 : D + 4 * k - (D + 4 * k) % 8 = D + 8 * (k / 2) := by omega
  have h2 : (D + 4 * k) % 8 / 4 = k % 2 := by omega
  rw [h1, h2, h (k / 2) (by omega)]

private theorem mem_sub {α : Type} {xs ys : List α} {x : α}
    (h : ∀ a ∈ xs, a ∈ ys) (hn : x ∉ ys) : x ∉ xs :=
  fun hx => hn (h x hx)

private theorem bv_add_neg {n : Nat} (k : Nat) (hk : k ≤ n) (hb : n < 2 ^ 64) (c : Word)
    (hc : c.toNat = 2 ^ 64 - k) : W n + c = W (n - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hb, hc, bv_ofNat_toNat_of_lt (by omega)]
  have : n + (2 ^ 64 - k) = (n - k) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wrote_sw_pc {s u : MachineState} (hmem : ∀ q, u.getMem q = s.getMem q)
    {p v : Nat} (pc : Word) (hp : p % 4 = 0) (hb : p + 4 ≤ MEMORY_BYTES) (hv : v < 2 ^ 32) :
    FoldGen.Wrote s ((u.setWord32 (W p) (BitVec.ofNat 32 v)).setPC pc) p [v] := by
  have h := (FoldGen.Wrote.one u hp hb hv).congr (u := (u.setWord32 (W p) (BitVec.ofNat 32 v)).setPC pc) (fun _ => rfl)
  exact ⟨h.cells, fun q hq1 hq2 hq3 => (h.out q hq1 hq2 hq3).trans (FoldGen.w32_congr hmem q),
    fun k hk => (h.keys k hk).trans (hmem k)⟩

/-! ### 2. Inline `vfCwGen` (`0x28e4..0x2964`, 32 words, 2,511 steps) -/

private def cwWts : List Nat := PairedDisk.wt8 ++ PairedDisk.wt9

private def cwBStep (e a b idx : Nat) : List Nat × Nat × Nat :=
  if a + b ≤ e ∧ e - a - b < 7 then
    let w := cwWts.getD idx 0
    let v := a + 256 * b + 65536 * (e - a - b)
    (List.replicate w v, idx + 1, 17 + 4 * (w - 4))
  else ([], idx, 4)

private def cwBRun (e a : Nat) : Nat → Nat → List Nat × Nat × Nat
  | 0, idx => ([], idx, 0)
  | rem + 1, idx =>
    let s1 := cwBStep e a (9 - (rem + 1)) idx
    let s2 := cwBRun e a rem s1.2.1
    (s1.1 ++ s2.1, s2.2.1, s1.2.2 + s2.2.2)

private theorem cwBRun_idx_le (e a : Nat) : ∀ (k idx : Nat), idx ≤ (cwBRun e a k idx).2.1
  | 0, _ => le_rfl
  | k + 1, idx => by
    rw [cwBRun]
    have h1 : idx ≤ (cwBStep e a (9 - (k + 1)) idx).2.1 := by unfold cwBStep; split <;> (dsimp only; omega)
    exact le_trans h1 (cwBRun_idx_le e a k _)

private def cwARun (e : Nat) : Nat → Nat → List Nat × Nat × Nat
  | 0, idx => ([], idx, 0)
  | rem + 1, idx =>
    let a := 9 - (rem + 1)
    let (cs1, idx1, st1) := cwBRun e a 9 idx
    let (cs2, idx2, st2) := cwARun e rem idx1
    (cs1 ++ cs2, idx2, 2 + st1 + 2 + st2)

private theorem cwARun_idx_le (e : Nat) : ∀ (k idx : Nat), idx ≤ (cwARun e k idx).2.1
  | 0, _ => le_rfl
  | k + 1, idx => by
    rw [cwARun]
    exact le_trans (cwBRun_idx_le e (9 - (k + 1)) 9 idx) (cwARun_idx_le e k _)

private def cw8 : List Nat × Nat × Nat := cwARun 8 9 0
private def cw9 : List Nat × Nat × Nat := cwARun 9 9 42

private theorem cw8_stats : cw8.1.length = 256 ∧ cw8.2.1 = 42 ∧ cw8.2.2 = 1258 := by
  decide +kernel

private theorem cw9_stats : cw9.1.length = 256 ∧ cw9.2.1 = 89 ∧ cw9.2.2 = 1243 := by
  decide +kernel

private theorem cwAll_bytes : wordsLE (FoldGen.pairWords (cw8.1 ++ cw9.1)) = PairedDisk.dataBytes := by
  decide +kernel

private theorem cwWts_bounds : ∀ i < 89, 4 ≤ cwWts.getD i 0 ∧ cwWts.getD i 0 ≤ 10 := by
  decide +kernel

private def cwSetupC : List (BitVec 32) := (vfCwGen.drop 0).take 4
private def cwEHeadC : List (BitVec 32) := (vfCwGen.drop 4).take 1
private def cwAHeadC : List (BitVec 32) := (vfCwGen.drop 5).take 2
private def cwBChkC  : List (BitVec 32) := (vfCwGen.drop 7).take 2
private def cwBValC  : List (BitVec 32) := (vfCwGen.drop 10).take 5
private def cwBPostC : List (BitVec 32) := (vfCwGen.drop 19).take 3
private def cwBTailC : List (BitVec 32) := (vfCwGen.drop 23).take 3
private def cwBNextC : List (BitVec 32) := (vfCwGen.drop 26).take 2
private def cwANextC : List (BitVec 32) := (vfCwGen.drop 28).take 2
private def cwENextC : List (BitVec 32) := (vfCwGen.drop 30).take 2

shrincs_block cwSetupB := symRun {} cwSetupC 0x28e4#64 4
shrincs_block cwEHeadB := symRun {} cwEHeadC 0x28f4#64 1
shrincs_block cwAHeadB := symRun {} cwAHeadC 0x28f8#64 2
shrincs_block cwBChkB  := symRun {} cwBChkC  0x2900#64 2
shrincs_block cwBValB  := symRun {} cwBValC  0x290c#64 5
shrincs_block cwBPostB := symRun {} cwBPostC 0x2930#64 3
shrincs_block cwBTailB := symRun {} cwBTailC 0x2940#64 3
shrincs_block cwBNextB := symRun {} cwBNextC 0x294c#64 2
shrincs_block cwANextB := symRun {} cwANextC 0x2954#64 2
shrincs_block cwENextB := symRun {} cwENextC 0x295c#64 2

private theorem cw_tail_loop {v : Nat} (hv : v < 2 ^ 32) :
    ∀ (k ptr : Nat) (s : MachineState), 1 ≤ k → ptr % 4 = 0 → ptr + 4 * k ≤ MEMORY_BYTES →
      s.pc = 0x293c#64 → s.getReg .x11 = W ptr → s.getReg .x13 = W k → s.getReg .x14 = W v →
      ∃ t, Steps verifyImage s (4 * k) (4 * k) t ∧ t.pc = 0x294c#64 ∧
        t.getReg .x11 = W (ptr + 4 * k) ∧ FoldGen.Wrote s t ptr (List.replicate k v) ∧
        RegsPreserved [.x11, .x13] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro ptr s _ hp hlim hpc h11 h13 h14
    have hsw := step_sw_at codeAt_vfCwGen 22 0x00e5a023#32 rfl .x11 .x14 0#12 rfl hpc
      (by rw [h11]; exact BitVec.add_zero _) h14 hp (by omega)
    set u1 := (s.setWord32 (W ptr) (BitVec.ofNat 32 v)).setPC 0x2940#64
    have hw1 : FoldGen.Wrote s u1 ptr [v] := wrote_sw_pc (fun _ => rfl) 0x2940#64 hp (by omega) hv
    have hcT : CodeAt verifyImage 0x2940#64 cwBTailC := CodeAt.sub codeAt_vfCwGen 23 3 (by decide)
    let u2 := cwBTailB.res.toState u1
    have hrT : Steps verifyImage u1 3 3 u2 := symRun_sound cwBTailB hcT u1 rfl trivial
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl u1 _
    have hu2_pres : RegsPreserved [.x11, .x13] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_11 : u2.getReg .x11 = W (ptr + 4) := by
      change u1.getReg .x11 + 4#64 = _; rw [show u1.getReg .x11 = W ptr from h11, bv_ofNat_add]
    have hu2_13 : u2.getReg .x13 = W k := by
      change u1.getReg .x13 + 0xffffffffffffffff#64 = _
      rw [show u1.getReg .x13 = W (k + 1) from h13]
      exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hu1_reg (r : Reg) : u1.getReg r = s.getReg r := rfl
    have hu2_pc : u2.pc = if (W k != 0#64) then 0x293c#64 else 0x294c#64 := by
      simp only [u2, Result.toState, SymState.toState_pc, cwBTailB.res, E.eval, CmpOp.eval, BinOp.eval, hu1_reg, h13]
      rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    cases k with
    | zero =>
      have hu2_pc' : u2.pc = 0x294c#64 := hu2_pc
      refine ⟨u2, (hsw.trans hrT), hu2_pc', hu2_11, hw1.congr hu2_mem, fun r hr => (hu2_pres r hr)⟩
    | succ k' =>
      have hne : (W (k' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu2_pc
      obtain ⟨t, st, tpc, t11, tw, tpres⟩ := ih (ptr + 4) u2 (by omega) (by omega) (by omega)
        hu2_pc hu2_11 hu2_13 ((hu2_pres .x14 (by decide)).trans h14)
      have hw : FoldGen.Wrote s t ptr ([v] ++ List.replicate (k' + 1) v) :=
        (hw1.congr hu2_mem).append tw hp (by simp; omega)
      refine ⟨t, Steps.of_eq ((hsw.trans hrT).trans st) (by omega) (by omega), tpc,
        t11.trans (congrArg W (by omega)), hw, fun r hr => (tpres r hr).trans (hu2_pres r hr)⟩

private theorem cw_val_pack {a b c : Nat} (ha : a < 9) (hb : b < 9) (hc : c < 7) :
    ((W b <<< 8) ||| W a) ||| (W c <<< 16) = W (a + 256 * b + 65536 * c) := by
  have h : ∀ (x : Fin 9) (y : Fin 9) (z : Fin 7),
      ((W y.1 <<< 8) ||| W x.1) ||| (W z.1 <<< 16) = W (x.1 + 256 * y.1 + 65536 * z.1) := by
    decide +kernel
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

private theorem cw_b_loop {s0 : MachineState} (hwt : DataAt vfCwWt 0xfff470 s0)
    {e a : Nat} (he : e = 8 ∨ e = 9) (ha : a < 9) :
    ∀ (rem idx ptr : Nat) (s : MachineState), rem ≤ 9 → 1 ≤ rem →
      (cwBRun e a rem idx).2.1 ≤ 89 → idx ≤ 89 →
      ptr % 4 = 0 → 0xfe9cc0 ≤ ptr → ptr + 4 * (cwBRun e a rem idx).1.length ≤ 0xfea4c0 →
      (∀ i < 89, (s.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0) →
      s.pc = 0x2900#64 → s.getReg .x5 = W e → s.getReg .x6 = W a → s.getReg .x7 = W (9 - rem) →
      s.getReg .x10 = W (0xfff470 + idx) → s.getReg .x11 = W ptr →
      s.getReg .x15 = W 9 → s.getReg .x16 = W 7 → s.getReg .x17 = W 10 →
      s.getReg .x28 = W (e - a) →
      let r := cwBRun e a rem idx
      ∃ t, Steps verifyImage s r.2.2 r.2.2 t ∧ t.pc = 0x2954#64 ∧
        t.getReg .x10 = W (0xfff470 + r.2.1) ∧ t.getReg .x11 = W (ptr + 4 * r.1.length) ∧
        FoldGen.Wrote s t ptr r.1 ∧
        RegsPreserved [.x7, .x10, .x11, .x12, .x13, .x14] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem ih =>
    intro idx ptr s hrem _ hlim hidx hp hplo hphi hbytes hpc h5 h6 h7 h10 h11 h15 h16 h17 h28
    set b := 9 - (rem + 1)
    have hb9 : b < 9 := by omega
    set s1 := cwBStep e a b idx
    have hrun_eq : cwBRun e a (rem + 1) idx =
        (s1.1 ++ (cwBRun e a rem s1.2.1).1, (cwBRun e a rem s1.2.1).2.1, s1.2.2 + (cwBRun e a rem s1.2.1).2.2) := by
      rw [cwBRun]
    have hlim' : (cwBRun e a rem s1.2.1).2.1 ≤ 89 := by rw [hrun_eq] at hlim; exact hlim
    have hphi' : ptr + 4 * (s1.1.length + (cwBRun e a rem s1.2.1).1.length) ≤ 0xfea4c0 := by
      rw [hrun_eq, List.length_append] at hphi; exact hphi
    have hcChk : CodeAt verifyImage 0x2900#64 cwBChkC := CodeAt.sub codeAt_vfCwGen 7 2 (by decide)
    let u1 := cwBChkB.res.toState s
    have hrChk : Steps verifyImage s 2 2 u1 := symRun_sound cwBChkB hcChk s hpc trivial
    have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_pres : RegsPreserved [.x12] s u1 := SymState.regsPreserved rfl s _
    have hae : a ≤ e := by omega
    have hu1_c : u1.getReg .x12 = W (e - a) - W b := by
      change s.getReg .x28 - s.getReg .x7 = _; rw [h28, h7]
    have hu1_pc_raw : u1.pc = if !(BitVec.ult (s.getReg .x28 - s.getReg .x7) (s.getReg .x16)) then 0x294c#64 else 0x2908#64 := rfl
    rw [h28, h7, h16] at hu1_pc_raw
    have hstep1 : ∃ u2,
        Steps verifyImage s (s1.2.2 - 2) (s1.2.2 - 2) u2 ∧ u2.pc = 0x294c#64 ∧
        u2.getReg .x10 = W (0xfff470 + s1.2.1) ∧ u2.getReg .x11 = W (ptr + 4 * s1.1.length) ∧
        FoldGen.Wrote s u2 ptr s1.1 ∧ RegsPreserved [.x10, .x11, .x12, .x13, .x14] s u2 := by
      by_cases hval : a + b ≤ e ∧ e - a - b < 7
      · have hs1_val : s1 = (List.replicate (cwWts.getD idx 0) (a + 256 * b + 65536 * (e - a - b)),
            idx + 1, 17 + 4 * (cwWts.getD idx 0 - 4)) := by simp only [s1, cwBStep, if_pos hval]
        have hult : BitVec.ult (W (e - a) - W b) (W 7) = true := by
          have hsub : W (e - a) - W b = W (e - a - b) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
              bv_ofNat_toNat_of_lt (by omega)]
            have : 2 ^ 64 - b + (e - a) = (e - a - b) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          exact decide_eq_true (by omega)
        rw [hult, Bool.not_true, if_neg (by decide)] at hu1_pc_raw
        have hsub : u1.getReg .x12 = W (e - a - b) := by
          rw [hu1_c]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
          have : 2 ^ 64 - b + (e - a) = (e - a - b) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hidx89 : idx < 89 := by
          have := cwBRun_idx_le e a rem s1.2.1
          rw [hs1_val] at this hlim'; dsimp only at this hlim'; omega
        have hwb := cwWts_bounds idx hidx89
        set w := cwWts.getD idx 0
        set v := a + 256 * b + 65536 * (e - a - b)
        have hv32 : v < 2 ^ 32 := by omega
        have hlbu := step_lbu codeAt_vfCwGen 9 0x00054683#32 rfl .x13 .x10 0#12 rfl hu1_pc_raw
          (by rw [hu1_pres .x10 (by decide), h10]; exact BitVec.add_zero _) (by omega)
        set u2 := (u1.setReg .x13 ((u1.getByte (W (0xfff470 + idx))).zeroExtend 64)).setPC 0x290c#64
        have hu2_13 : u2.getReg .x13 = W w := by
          have hb_eq : (u1.getByte (W (0xfff470 + idx))).toNat = w := by
            rw [show u1.getByte (W (0xfff470 + idx)) = s.getByte (W (0xfff470 + idx)) by
              unfold MachineState.getByte; rw [hu1_mem]]
            exact hbytes idx hidx89
          simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x13 ≠ Reg.x0)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb_eq, bv_ofNat_toNat_of_lt (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have hu2_reg (r : Reg) (hr : r ≠ .x13) : u2.getReg r = u1.getReg r := by
          simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
        have hcV : CodeAt verifyImage 0x290c#64 cwBValC := CodeAt.sub codeAt_vfCwGen 10 5 (by decide)
        let u3 := cwBValB.res.toState u2
        have hrV : Steps verifyImage u2 5 5 u3 := symRun_sound cwBValB hcV u2 rfl trivial
        have hu3_mem : ∀ q, u3.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl u2 _ q).trans (hu1_mem q)
        have hu3_pres : RegsPreserved [.x10, .x12, .x14] u2 u3 := SymState.regsPreserved rfl u2 _
        have hu3_10 : u3.getReg .x10 = W (0xfff470 + (idx + 1)) := by
          change u2.getReg .x10 + 1#64 = _
          rw [hu2_reg .x10 (by decide), hu1_pres .x10 (by decide), h10, bv_ofNat_add, Nat.add_assoc]
        have hu3_14 : u3.getReg .x14 = W v := by
          change ((u2.getReg .x7 <<< 8) ||| u2.getReg .x6) ||| (u2.getReg .x12 <<< 16) = _
          rw [hu2_reg .x7 (by decide), hu1_pres .x7 (by decide), h7,
            hu2_reg .x6 (by decide), hu1_pres .x6 (by decide), h6,
            hu2_reg .x12 (by decide), hsub]
          exact cw_val_pack ha hb9 hval.2
        have hu3_11 : u3.getReg .x11 = W ptr := by
          rw [hu3_pres .x11 (by decide), hu2_reg .x11 (by decide), hu1_pres .x11 (by decide), h11]
        have hu3_13 : u3.getReg .x13 = W w := (hu3_pres .x13 (by decide)).trans hu2_13
        have hsw0 := step_sw_at codeAt_vfCwGen 15 0x00e5a023#32 rfl .x11 .x14 0#12 rfl (s := u3) rfl
          (by rw [hu3_11]; exact BitVec.add_zero _) hu3_14 hp (by omega)
        set u4 := (u3.setWord32 (W ptr) (BitVec.ofNat 32 v)).setPC 0x2924#64
        have hsw1 := step_sw_at codeAt_vfCwGen 16 0x00e5a223#32 rfl .x11 .x14 4#12 rfl (s := u4) rfl
          (by change u3.getReg .x11 + 4#64 = _; rw [hu3_11, bv_ofNat_add]) hu3_14 (by omega) (by omega)
        set u5 := (u4.setWord32 (W (ptr + 4)) (BitVec.ofNat 32 v)).setPC 0x2928#64
        have hsw2 := step_sw_at codeAt_vfCwGen 17 0x00e5a423#32 rfl .x11 .x14 8#12 rfl (s := u5) rfl
          (by change u3.getReg .x11 + 8#64 = _; rw [hu3_11, bv_ofNat_add]) hu3_14 (by omega) (by omega)
        set u6 := (u5.setWord32 (W (ptr + 8)) (BitVec.ofNat 32 v)).setPC 0x292c#64
        have hsw3 := step_sw_at codeAt_vfCwGen 18 0x00e5a623#32 rfl .x11 .x14 12#12 rfl (s := u6) rfl
          (by change u3.getReg .x11 + 12#64 = _; rw [hu3_11, bv_ofNat_add]) hu3_14 (by omega) (by omega)
        set u7 := (u6.setWord32 (W (ptr + 12)) (BitVec.ofNat 32 v)).setPC 0x2930#64
        have hw4 : FoldGen.Wrote s u7 ptr [v, v, v, v] := by
          have w0 := wrote_sw_pc hu3_mem 0x2924#64 hp (by omega) hv32
          have w1 := w0.append (wrote_sw_pc (p := ptr + 4) (fun _ => rfl) 0x2928#64 (by omega) (by omega) hv32) hp (by simp; omega)
          have w2 := w1.append (wrote_sw_pc (p := ptr + 8) (fun _ => rfl) 0x292c#64 (by omega) (by omega) hv32) hp (by simp; omega)
          exact w2.append (wrote_sw_pc (p := ptr + 12) (fun _ => rfl) 0x2930#64 (by omega) (by omega) hv32) hp (by simp; omega)
        have hcP : CodeAt verifyImage 0x2930#64 cwBPostC := CodeAt.sub codeAt_vfCwGen 19 3 (by decide)
        have hu7_reg (r : Reg) : u7.getReg r = u3.getReg r := rfl
        let u8 := cwBPostB.res.toState u7
        have hrP : Steps verifyImage u7 3 3 u8 := symRun_sound cwBPostB hcP u7 rfl trivial
        have hu8_mem : ∀ q, u8.getMem q = u7.getMem q := SymState.memEq_of_nil rfl u7 _
        have hu8_pres : RegsPreserved [.x11, .x13] u7 u8 := SymState.regsPreserved rfl u7 _
        have hu8_11 : u8.getReg .x11 = W (ptr + 16) := by
          simp only [u8, Result.toState, SymState.toState_getReg, cwBPostB.res, RegFile.get, E.eval, BinOp.eval,
            hu7_reg, hu3_11]; exact bv_ofNat_add _ _
        have hu8_13 : u8.getReg .x13 = W (w - 4) := by
          simp only [u8, Result.toState, SymState.toState_getReg, cwBPostB.res, RegFile.get, E.eval, BinOp.eval,
            hu7_reg, hu3_13]; exact bv_add_neg 4 hwb.1 (by omega) 0xfffffffffffffffc#64 (by decide)
        have hu8_pc : u8.pc = if (W (w - 4) == 0#64) then 0x294c#64 else 0x293c#64 := by
          simp only [u8, Result.toState, SymState.toState_pc, cwBPostB.res, E.eval, CmpOp.eval, BinOp.eval,
            hu7_reg, hu3_13]
          rw [bv_add_neg 4 hwb.1 (by omega) 0xfffffffffffffffc#64 (by decide)]
        have hst_pre : Steps verifyImage s 15 15 u8 :=
          ((((((hrChk.trans hlbu).trans hrV).trans hsw0).trans hsw1).trans hsw2).trans hsw3).trans hrP
        have hpres8 : RegsPreserved [.x10, .x11, .x12, .x13, .x14] s u8 := fun r hr =>
          (hu8_pres r (mem_sub (by decide) hr)).trans
            ((hu7_reg r).trans
              ((hu3_pres r (mem_sub (by decide) hr)).trans
                ((hu2_reg r (fun h => hr (by subst h; decide))).trans
                  (hu1_pres r (mem_sub (by decide) hr)))))
        rw [hs1_val]
        by_cases hw4eq : w = 4
        · rw [hw4eq, Nat.sub_self] at hu8_pc
          have hu8_pc' : u8.pc = 0x294c#64 := hu8_pc
          refine ⟨u8, ?_, hu8_pc', (hu8_pres .x10 (by decide)).trans ((hu7_reg .x10).trans hu3_10), ?_, ?_, hpres8⟩
          · exact Steps.of_eq hst_pre (by dsimp only; omega) (by dsimp only; omega)
          · simp only [List.length_replicate, hw4eq]; exact hu8_11
          · simpa [hw4eq] using hw4.congr hu8_mem
        · have hne : (W (w - 4) == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
          rw [hne, if_neg (by decide)] at hu8_pc
          obtain ⟨u9, stT, u9pc, u9_11, u9w, u9pres⟩ :=
            cw_tail_loop hv32 (w - 4) (ptr + 16) u8 (by omega) (by omega) (by omega)
              hu8_pc hu8_11 hu8_13 ((hu8_pres .x14 (by decide)).trans ((hu7_reg .x14).trans hu3_14))
          have hrep : [v, v, v, v] ++ List.replicate (w - 4) v = List.replicate w v := by
            have : w = 4 + (w - 4) := by omega
            conv_rhs => rw [this, List.replicate_add]
            rfl
          have hwAll : FoldGen.Wrote s u9 ptr (List.replicate w v) := by
            rw [← hrep]
            exact (hw4.congr hu8_mem).append u9w hp (by simp; omega)
          refine ⟨u9, Steps.of_eq (hst_pre.trans stT) (by dsimp only; omega) (by dsimp only; omega), u9pc,
            (u9pres .x10 (by decide)).trans ((hu8_pres .x10 (by decide)).trans ((hu7_reg .x10).trans hu3_10)),
            ?_, hwAll, fun r hr => (u9pres r (mem_sub (by decide) hr)).trans (hpres8 r hr)⟩
          simp only [List.length_replicate]; exact u9_11.trans (congrArg W (by omega))
      · have hs1_inv : s1 = ([], idx, 4) := by simp only [s1, cwBStep, if_neg hval]
        have hult : BitVec.ult (W (e - a) - W b) (W 7) = false := by
          rw [BitVec.ult, BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          apply decide_eq_false
          by_cases hab : b ≤ e - a
          · have : (2 ^ 64 - b + (e - a)) % 2 ^ 64 = e - a - b := by
              have h1 : 2 ^ 64 - b + (e - a) = (e - a - b) + 2 ^ 64 := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this]; omega
          · have : (2 ^ 64 - b + (e - a)) % 2 ^ 64 = 2 ^ 64 - b + (e - a) :=
              Nat.mod_eq_of_lt (by omega)
            rw [this]; omega
        rw [hult, Bool.not_false, if_pos rfl] at hu1_pc_raw
        rw [hs1_inv]
        exact ⟨u1, hrChk, hu1_pc_raw, (hu1_pres .x10 (by decide)).trans h10,
          (hu1_pres .x11 (by decide)).trans h11, (FoldGen.Wrote.nil s ptr).congr hu1_mem,
          fun r hr => hu1_pres r (mem_sub (by decide) hr)⟩
    obtain ⟨u2, st1, u2pc, u2_10, u2_11, u2w, u2pres⟩ := hstep1
    have hs1_st : 2 ≤ s1.2.2 := by unfold s1 cwBStep; split <;> (dsimp only; omega)
    have hcN : CodeAt verifyImage 0x294c#64 cwBNextC := CodeAt.sub codeAt_vfCwGen 26 2 (by decide)
    let u3 := cwBNextB.res.toState u2
    have hrN : Steps verifyImage u2 2 2 u3 := symRun_sound cwBNextB hcN u2 u2pc trivial
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
    have hu3_pres : RegsPreserved [.x7] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_7 : u3.getReg .x7 = W (b + 1) := by
      change u2.getReg .x7 + 1#64 = _; rw [u2pres .x7 (by decide), h7, bv_ofNat_add]
    have hu3_pc : u3.pc = if BitVec.slt (u2.getReg .x7 + 1#64) (u2.getReg .x15) then 0x2900#64 else 0x2954#64 := rfl
    rw [show u2.getReg .x7 + 1#64 = W (b + 1) from hu3_7, u2pres .x15 (by decide), h15] at hu3_pc
    have hslt : BitVec.slt (W (b + 1)) (W 9) = decide (b + 1 < 9) := by
      rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]
      simp only [Int.ofNat_lt]
    rw [hslt] at hu3_pc
    cases rem with
    | zero =>
      rw [show decide (b + 1 < 9) = false by decide, if_neg (by decide)] at hu3_pc
      have hfin : cwBRun e a 1 idx = (s1.1, s1.2.1, s1.2.2) := by
        rw [hrun_eq]; simp [cwBRun]
      rw [hfin]
      exact ⟨u3, Steps.of_eq (st1.trans hrN) (by dsimp only; omega) (by dsimp only; omega), hu3_pc,
        (hu3_pres .x10 (by decide)).trans u2_10, (hu3_pres .x11 (by decide)).trans u2_11,
        u2w.congr hu3_mem,
        fun r hr => (hu3_pres r (mem_sub (by decide) hr)).trans (u2pres r (mem_sub (by decide) hr))⟩
    | succ rem' =>
      rw [show decide (b + 1 < 9) = true from decide_eq_true (by omega), if_pos rfl] at hu3_pc
      have hbytes3 : ∀ i < 89, (u3.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0 := by
        intro i hi
        have hmeq : u3.getByte (W (0xfff470 + i)) = s.getByte (W (0xfff470 + i)) := by
          unfold MachineState.getByte
          rw [hu3_mem, u2w.keys _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        rw [hmeq]; exact hbytes i hi
      have hs1_idx_le : s1.2.1 ≤ 89 := le_trans (cwBRun_idx_le e a (rem' + 1) s1.2.1) hlim'
      obtain ⟨t, st2, tpc, t10, t11, tw, tpres⟩ :=
        ih s1.2.1 (ptr + 4 * s1.1.length) u3 (by omega) (by omega) hlim' hs1_idx_le (by omega) (by omega)
          (by omega) hbytes3 hu3_pc
          ((hu3_pres .x5 (by decide)).trans ((u2pres .x5 (by decide)).trans h5))
          ((hu3_pres .x6 (by decide)).trans ((u2pres .x6 (by decide)).trans h6))
          (by rw [hu3_7]; congr 1; omega)
          ((hu3_pres .x10 (by decide)).trans u2_10)
          ((hu3_pres .x11 (by decide)).trans u2_11)
          ((hu3_pres .x15 (by decide)).trans ((u2pres .x15 (by decide)).trans h15))
          ((hu3_pres .x16 (by decide)).trans ((u2pres .x16 (by decide)).trans h16))
          ((hu3_pres .x17 (by decide)).trans ((u2pres .x17 (by decide)).trans h17))
          ((hu3_pres .x28 (by decide)).trans ((u2pres .x28 (by decide)).trans h28))
      have hwAll : FoldGen.Wrote s t ptr (s1.1 ++ (cwBRun e a (rem' + 1) s1.2.1).1) :=
        (u2w.congr hu3_mem).append tw hp (by omega)
      rw [hrun_eq]
      exact ⟨t, Steps.of_eq ((st1.trans hrN).trans st2) (by dsimp only; omega) (by dsimp only; omega), tpc, t10,
        by rw [t11, List.length_append]; congr 1; omega, hwAll,
        fun r hr => (tpres r hr).trans ((hu3_pres r (mem_sub (by decide) hr)).trans
          (u2pres r (mem_sub (by decide) hr)))⟩

private theorem cw_a_loop {s0 : MachineState} (hwt : DataAt vfCwWt 0xfff470 s0)
    {e : Nat} (he : e = 8 ∨ e = 9) :
    ∀ (rem idx ptr : Nat) (s : MachineState), rem ≤ 9 → 1 ≤ rem →
      (cwARun e rem idx).2.1 ≤ 89 → idx ≤ 89 →
      ptr % 4 = 0 → 0xfe9cc0 ≤ ptr → ptr + 4 * (cwARun e rem idx).1.length ≤ 0xfea4c0 →
      (∀ i < 89, (s.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0) →
      s.pc = 0x28f8#64 → s.getReg .x5 = W e → s.getReg .x6 = W (9 - rem) →
      s.getReg .x10 = W (0xfff470 + idx) → s.getReg .x11 = W ptr →
      s.getReg .x15 = W 9 → s.getReg .x16 = W 7 → s.getReg .x17 = W 10 →
      let r := cwARun e rem idx
      ∃ t, Steps verifyImage s r.2.2 r.2.2 t ∧ t.pc = 0x295c#64 ∧
        t.getReg .x10 = W (0xfff470 + r.2.1) ∧ t.getReg .x11 = W (ptr + 4 * r.1.length) ∧
        FoldGen.Wrote s t ptr r.1 ∧
        RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem ih =>
    intro idx ptr s hrem _ hlim hidx hp hplo hphi hbytes hpc h5 h6 h10 h11 h15 h16 h17
    set a := 9 - (rem + 1)
    have ha9 : a < 9 := by omega
    have hae : a ≤ e := by omega
    -- cwAHeadB (2 steps: x28 = x5 - x6, x7 = 0)
    have hcH : CodeAt verifyImage 0x28f8#64 cwAHeadC := CodeAt.sub codeAt_vfCwGen 5 2 (by decide)
    let u1 := cwAHeadB.res.toState s
    have hrH : Steps verifyImage s 2 2 u1 := symRun_sound cwAHeadB hcH s hpc trivial
    have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu1_pres : RegsPreserved [.x7, .x28] s u1 := SymState.regsPreserved rfl s _
    have hu1_28 : u1.getReg .x28 = W (e - a) := by
      change s.getReg .x5 - s.getReg .x6 = _; rw [h5, h6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      have : 2 ^ 64 - a + e = (e - a) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have harun_eq : cwARun e (rem + 1) idx =
        ((cwBRun e a 9 idx).1 ++ (cwARun e rem (cwBRun e a 9 idx).2.1).1,
         (cwARun e rem (cwBRun e a 9 idx).2.1).2.1,
         2 + (cwBRun e a 9 idx).2.2 + 2 + (cwARun e rem (cwBRun e a 9 idx).2.1).2.2) := by
      rw [cwARun]
    have hlim' : (cwARun e rem (cwBRun e a 9 idx).2.1).2.1 ≤ 89 := by rw [harun_eq] at hlim; exact hlim
    have hidx_b : (cwBRun e a 9 idx).2.1 ≤ 89 := le_trans (cwARun_idx_le e rem _) hlim'
    have hphi_b : ptr + 4 * (cwBRun e a 9 idx).1.length ≤ 0xfea4c0 := by
      rw [harun_eq, List.length_append] at hphi; omega
    obtain ⟨u2, stB, u2pc, u2_10, u2_11, u2w, u2pres⟩ :=
      cw_b_loop hwt he ha9 9 idx ptr u1 (by decide) (by decide) hidx_b hidx hp hplo hphi_b
        (fun i hi => by unfold MachineState.getByte; rw [hu1_mem]; exact hbytes i hi)
        rfl ((hu1_pres .x5 (by decide)).trans h5) ((hu1_pres .x6 (by decide)).trans h6) rfl
        ((hu1_pres .x10 (by decide)).trans h10) ((hu1_pres .x11 (by decide)).trans h11)
        ((hu1_pres .x15 (by decide)).trans h15) ((hu1_pres .x16 (by decide)).trans h16)
        ((hu1_pres .x17 (by decide)).trans h17) hu1_28
    -- cwANextB (2 steps: x6++, blt x6, x15, 0x28f8)
    have hcN : CodeAt verifyImage 0x2954#64 cwANextC := CodeAt.sub codeAt_vfCwGen 28 2 (by decide)
    let u3 := cwANextB.res.toState u2
    have hrN : Steps verifyImage u2 2 2 u3 := symRun_sound cwANextB hcN u2 u2pc trivial
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
    have hu3_pres : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_6 : u3.getReg .x6 = W (a + 1) := by
      change u2.getReg .x6 + 1#64 = _
      rw [u2pres .x6 (by decide), hu1_pres .x6 (by decide), h6, bv_ofNat_add]
    have hu3_pc : u3.pc = if BitVec.slt (u2.getReg .x6 + 1#64) (u2.getReg .x15) then 0x28f8#64 else 0x295c#64 := rfl
    rw [show u2.getReg .x6 + 1#64 = W (a + 1) from hu3_6,
      u2pres .x15 (by decide), hu1_pres .x15 (by decide), h15] at hu3_pc
    have hslt : BitVec.slt (W (a + 1)) (W 9) = decide (a + 1 < 9) := by
      rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]
      simp only [Int.ofNat_lt]
    rw [hslt] at hu3_pc
    have hw13 : FoldGen.Wrote s u3 ptr (cwBRun e a 9 idx).1 :=
      ⟨fun g hg => (FoldGen.w32_congr hu3_mem _).trans (u2w.cells g hg),
       fun q hq1 hq2 hq3 => (FoldGen.w32_congr hu3_mem _).trans ((u2w.out q hq1 hq2 hq3).trans (FoldGen.w32_congr hu1_mem _)),
       fun k hk => (hu3_mem k).trans ((u2w.keys k hk).trans (hu1_mem k))⟩
    cases rem with
    | zero =>
      rw [show decide (a + 1 < 9) = false by decide, if_neg (by decide)] at hu3_pc
      rw [harun_eq]; simp only [cwARun, List.append_nil, Nat.add_zero]
      exact ⟨u3, (hrH.trans stB).trans hrN, hu3_pc,
        (hu3_pres .x10 (by decide)).trans u2_10, (hu3_pres .x11 (by decide)).trans u2_11, hw13,
        fun r hr => (hu3_pres r (mem_sub (by decide) hr)).trans
          ((u2pres r (mem_sub (by decide) hr)).trans (hu1_pres r (mem_sub (by decide) hr)))⟩
    | succ rem' =>
      rw [show decide (a + 1 < 9) = true from decide_eq_true (by omega), if_pos rfl] at hu3_pc
      set rb := cwBRun e a 9 idx
      have hbytes3 : ∀ i < 89, (u3.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0 := by
        intro i hi
        have hmeq : u3.getByte (W (0xfff470 + i)) = s.getByte (W (0xfff470 + i)) := by
          unfold MachineState.getByte
          rw [hw13.keys _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        rw [hmeq]; exact hbytes i hi
      obtain ⟨t, st2, tpc, t10, t11, tw, tpres⟩ :=
        ih rb.2.1 (ptr + 4 * rb.1.length) u3 (by omega) (by omega)
          hlim' hidx_b (by omega) (by omega)
          (by rw [harun_eq, List.length_append] at hphi; omega) hbytes3 hu3_pc
          ((hu3_pres .x5 (by decide)).trans ((u2pres .x5 (by decide)).trans ((hu1_pres .x5 (by decide)).trans h5)))
          (by rw [hu3_6]; congr 1; omega)
          ((hu3_pres .x10 (by decide)).trans u2_10)
          ((hu3_pres .x11 (by decide)).trans u2_11)
          ((hu3_pres .x15 (by decide)).trans ((u2pres .x15 (by decide)).trans ((hu1_pres .x15 (by decide)).trans h15)))
          ((hu3_pres .x16 (by decide)).trans ((u2pres .x16 (by decide)).trans ((hu1_pres .x16 (by decide)).trans h16)))
          ((hu3_pres .x17 (by decide)).trans ((u2pres .x17 (by decide)).trans ((hu1_pres .x17 (by decide)).trans h17)))
      have hwAll := hw13.append tw hp (by rw [harun_eq, List.length_append] at hphi; omega)
      rw [harun_eq]
      exact ⟨t, Steps.of_eq (((hrH.trans stB).trans hrN).trans st2) (by dsimp only) (by dsimp only),
        tpc, t10, by rw [t11, List.length_append]; congr 1; omega, hwAll,
        fun r hr => (tpres r hr).trans ((hu3_pres r (mem_sub (by decide) hr)).trans
          ((u2pres r (mem_sub (by decide) hr)).trans (hu1_pres r (mem_sub (by decide) hr))))⟩

private theorem cw_e_step {s0 : MachineState} (hwt : DataAt vfCwWt 0xfff470 s0)
    {e idx ptr : Nat} (he : e = 8 ∨ e = 9)
    (hlim : (cwARun e 9 idx).2.1 ≤ 89) (hidx : idx ≤ 89)
    (hp : ptr % 4 = 0) (hplo : 0xfe9cc0 ≤ ptr) (hphi : ptr + 4 * (cwARun e 9 idx).1.length ≤ 0xfea4c0)
    (s : MachineState)
    (hbytes : ∀ i < 89, (s.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0)
    (hpc : s.pc = 0x28f4#64) (h5 : s.getReg .x5 = W e)
    (h10 : s.getReg .x10 = W (0xfff470 + idx)) (h11 : s.getReg .x11 = W ptr)
    (h15 : s.getReg .x15 = W 9) (h16 : s.getReg .x16 = W 7) (h17 : s.getReg .x17 = W 10) :
    let r := cwARun e 9 idx
    ∃ t, Steps verifyImage s (1 + r.2.2 + 2) (1 + r.2.2 + 2) t ∧
      t.pc = (if e + 1 < 10 then 0x28f4#64 else 0x2964#64) ∧
      t.getReg .x5 = W (e + 1) ∧
      t.getReg .x10 = W (0xfff470 + r.2.1) ∧ t.getReg .x11 = W (ptr + 4 * r.1.length) ∧
      t.getReg .x15 = W 9 ∧ t.getReg .x16 = W 7 ∧ t.getReg .x17 = W 10 ∧
      FoldGen.Wrote s t ptr r.1 := by
  have hcH : CodeAt verifyImage 0x28f4#64 cwEHeadC := CodeAt.sub codeAt_vfCwGen 4 1 (by decide)
  let u1 := cwEHeadB.res.toState s
  have hrH : Steps verifyImage s 1 1 u1 := symRun_sound cwEHeadB hcH s hpc trivial
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu1_pres : RegsPreserved [.x6] s u1 := SymState.regsPreserved rfl s _
  obtain ⟨u2, stA, u2pc, u2_10, u2_11, u2w, u2pres⟩ :=
    cw_a_loop hwt he 9 idx ptr u1 (by decide) (by decide) hlim hidx hp hplo hphi
      (fun i hi => by unfold MachineState.getByte; rw [hu1_mem]; exact hbytes i hi)
      rfl ((hu1_pres .x5 (by decide)).trans h5) rfl
      ((hu1_pres .x10 (by decide)).trans h10) ((hu1_pres .x11 (by decide)).trans h11)
      ((hu1_pres .x15 (by decide)).trans h15) ((hu1_pres .x16 (by decide)).trans h16)
      ((hu1_pres .x17 (by decide)).trans h17)
  have hcN : CodeAt verifyImage 0x295c#64 cwENextC := CodeAt.sub codeAt_vfCwGen 30 2 (by decide)
  let u3 := cwENextB.res.toState u2
  have hrN : Steps verifyImage u2 2 2 u3 := symRun_sound cwENextB hcN u2 u2pc trivial
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
  have hu3_pres : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_5 : u3.getReg .x5 = W (e + 1) := by
    change u2.getReg .x5 + 1#64 = _
    rw [u2pres .x5 (by decide), hu1_pres .x5 (by decide), h5, bv_ofNat_add]
  have hu3_pc : u3.pc = if BitVec.slt (u2.getReg .x5 + 1#64) (u2.getReg .x17) then 0x28f4#64 else 0x2964#64 := rfl
  rw [show u2.getReg .x5 + 1#64 = W (e + 1) from hu3_5,
    u2pres .x17 (by decide), hu1_pres .x17 (by decide), h17] at hu3_pc
  have hslt : BitVec.slt (W (e + 1)) (W 10) = decide (e + 1 < 10) := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      if_pos (by omega), if_pos (by omega)]
    simp only [Int.ofNat_lt]
  rw [hslt] at hu3_pc
  have hu3_pc' : u3.pc = (if e + 1 < 10 then 0x28f4#64 else 0x2964#64) := by
    rw [hu3_pc]; by_cases hlt : e + 1 < 10 <;> simp [hlt]
  have hw13 : FoldGen.Wrote s u3 ptr (cwARun e 9 idx).1 :=
    ⟨fun g hg => (FoldGen.w32_congr hu3_mem _).trans (u2w.cells g hg),
     fun q hq1 hq2 hq3 => (FoldGen.w32_congr hu3_mem _).trans ((u2w.out q hq1 hq2 hq3).trans (FoldGen.w32_congr hu1_mem _)),
     fun k hk => (hu3_mem k).trans ((u2w.keys k hk).trans (hu1_mem k))⟩
  exact ⟨u3, (hrH.trans stA).trans hrN, hu3_pc', hu3_5,
    (hu3_pres .x10 (by decide)).trans u2_10, (hu3_pres .x11 (by decide)).trans u2_11,
    (hu3_pres .x15 (by decide)).trans ((u2pres .x15 (by decide)).trans ((hu1_pres .x15 (by decide)).trans h15)),
    (hu3_pres .x16 (by decide)).trans ((u2pres .x16 (by decide)).trans ((hu1_pres .x16 (by decide)).trans h16)),
    (hu3_pres .x17 (by decide)).trans ((u2pres .x17 (by decide)).trans ((hu1_pres .x17 (by decide)).trans h17)),
    hw13⟩

private theorem cwGen_run {s : MachineState} (hpc : s.pc = 0x28e4#64)
    (h10 : s.getReg .x10 = W 0xfff470) (h11 : s.getReg .x11 = W 0xfe9cc0)
    (hwt : DataAt vfCwWt 0xfff470 s) :
    ∃ t, Steps verifyImage s 2511 2511 t ∧ t.pc = 0x2964#64 ∧
      t.getReg .x10 = W 0xfff4c9 ∧ t.getReg .x11 = W 0xfea4c0 ∧
      DataAt PairedDisk.dataBytes 0xfe9cc0 t ∧ MemEqOutside [(0xfe9cc0, 0xfea4c0)] s t := by
  have hcS : CodeAt verifyImage 0x28e4#64 cwSetupC := CodeAt.sub codeAt_vfCwGen 0 4 (by decide)
  let u0 := cwSetupB.res.toState s
  have hrS : Steps verifyImage s 4 4 u0 := symRun_sound cwSetupB hcS s hpc trivial
  have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_pres : RegsPreserved [.x5, .x15, .x16, .x17] s u0 := SymState.regsPreserved rfl s _
  have hwt_bytes : ∀ i < 89, (u0.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0 := by
    have hget : ∀ j < 89, (vfCwWt[j]?.getD 0).toNat = cwWts.getD j 0 := by decide +kernel
    intro i hi
    have hb := getByte_of_dataAt (s := u0) (data := vfCwWt) (D := 0xfff470) (by decide)
      (fun j hj => (hu0_mem _).trans (hwt j hj)) i (by rw [vfCwWt_length]; omega) (by omega)
    rw [hb]
    exact hget i hi
  have h8 := cw8_stats
  have h9 := cw9_stats
  obtain ⟨u1, st8, u1pc, u1_5, u1_10, u1_11, u1_15, u1_16, u1_17, tw8⟩ :=
    cw_e_step hwt (e := 8) (idx := 0) (ptr := 0xfe9cc0) (Or.inl rfl)
      (by change cw8.2.1 ≤ 89; omega) (by decide) (by decide) (by decide)
      (by change 0xfe9cc0 + 4 * cw8.1.length ≤ 0xfea4c0; omega) u0 hwt_bytes
      rfl rfl ((hu0_pres .x10 (by decide)).trans h10) ((hu0_pres .x11 (by decide)).trans h11)
      rfl rfl rfl
  have u1_bytes : ∀ i < 89, (u1.getByte (W (0xfff470 + i))).toNat = cwWts.getD i 0 := by
    intro i hi
    have hmeq : u1.getByte (W (0xfff470 + i)) = u0.getByte (W (0xfff470 + i)) := by
      unfold MachineState.getByte
      rw [tw8.keys _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; change _ < _ ∨ 0xfe9cc0 + 4 * cw8.1.length ≤ _; omega)]
    rw [hmeq]; exact hwt_bytes i hi
  obtain ⟨t, st9, tpc, _, t10, t11, _, _, _, tw9⟩ :=
    cw_e_step hwt (e := 9) (idx := 42) (ptr := 0xfea0c0) (Or.inr rfl)
      (by change cw9.2.1 ≤ 89; omega) (by decide) (by decide) (by decide)
      (by change 0xfea0c0 + 4 * cw9.1.length ≤ 0xfea4c0; omega) u1 u1_bytes
      (by rw [u1pc]; decide) u1_5
      (by rw [u1_10]; change W (0xfff470 + cw8.2.1) = _; rw [h8.2.1])
      (by rw [u1_11]; change W (0xfe9cc0 + 4 * cw8.1.length) = _; rw [h8.1])
      u1_15 u1_16 u1_17
  have tw8' : FoldGen.Wrote u0 u1 0xfe9cc0 cw8.1 := tw8
  have tw9' : FoldGen.Wrote u1 t (0xfe9cc0 + 4 * cw8.1.length) cw9.1 := by
    rw [h8.1]; exact tw9
  have tw : FoldGen.Wrote u0 t 0xfe9cc0 (cw8.1 ++ cw9.1) :=
    tw8'.append tw9' (by decide) (by rw [h8.1, h9.1]; decide)
  have hd : DataAt PairedDisk.dataBytes 0xfe9cc0 t := by
    rw [← cwAll_bytes]
    exact FoldGen.dataAt_of_cells tw.cells (by decide)
      (by rw [List.length_append, h8.1, h9.1]; decide)
  have hfr : MemEqOutside [(0xfe9cc0, 0xfea4c0)] s t := fun q hq => by
    have hout := hq (0xfe9cc0, 0xfea4c0) (List.mem_cons_self ..)
    exact (tw.keys q (by rw [List.length_append, h8.1, h9.1]; omega)).trans (hu0_mem q)
  refine ⟨t, Steps.of_eq ((hrS.trans st8).trans st9)
      (by change 4 + (1 + cw8.2.2 + 2) + (1 + cw9.2.2 + 2) = 2511; omega)
      (by change 4 + (1 + cw8.2.2 + 2) + (1 + cw9.2.2 + 2) = 2511; omega),
    by rw [tpc]; decide,
    by rw [t10]; change W (0xfff470 + cw9.2.1) = _; rw [h9.2.1],
    by rw [t11]; change W (0xfea0c0 + 4 * cw9.1.length) = _; rw [h9.1], hd, hfr⟩

/-! ### 3. `vfFoldEven` (`0x39b8..0x3a30`, 30 words, 532 steps) -/

private def feInitC : List (BitVec 32) := (vfFoldEven.drop 0).take 1
private def feHeadC : List (BitVec 32) := (vfFoldEven.drop 1).take 19
private def feRepC  : List (BitVec 32) := (vfFoldEven.drop 20).take 6
private def feTailC : List (BitVec 32) := (vfFoldEven.drop 26).take 4

shrincs_block feInitB := symRun {} feInitC 0x39b8#64 1
shrincs_block feHeadB := symRun { noAlias := true } feHeadC 0x39bc#64 19
shrincs_block feRepB  := symRun { noAlias := true } feRepC  0x3a08#64 6
shrincs_block feTailB := symRun { noAlias := true } feTailC 0x3a20#64 4

private def chunk8 : List Byte → List Word
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    bytesToWordLE [b0, b1, b2, b3, b4, b5, b6, b7] :: chunk8 rest
  | _ => []

private theorem chunk8_getD : ∀ (i : Nat) (bs : List Byte), 8 * i + 8 ≤ bs.length →
    (chunk8 bs).getD i 0#64 = bytesToWordLE ((bs.drop (8 * i)).take 8)
  | 0, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  | i + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, h => by
    simp only [List.length_cons] at h
    exact chunk8_getD i rest (by omega)
  | _, [], h | _, [_], h | _, [_, _], h | _, [_, _, _], h
  | _, [_, _, _, _], h | _, [_, _, _, _, _], h | _, [_, _, _, _, _, _], h
  | _, [_, _, _, _, _, _, _], h => by simp at h

private def expandEvenAll : List Word → List Word
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
    [w0, w1, w2, w3, w4, w5, w6, w7,
     w5, w6, w7, w5, w6, w7, w5, w6, w7, w5, w6, w7, w5, w6, w7, w5, w6, w7, w5] ++ expandEvenAll rest
  | _ => []

private theorem expandEvenAll_len : ∀ (k : Nat) (xs : List Word), xs.length = 8 * k →
    (expandEvenAll xs).length = 27 * k
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, h => by
    simp only [List.length_cons] at h
    have ih := expandEvenAll_len k rest (by omega)
    simp only [expandEvenAll, List.length_append, List.length_cons, List.length_nil, ih]; omega
  | k + 1, [], h | k + 1, [_], h | k + 1, [_, _], h | k + 1, [_, _, _], h
  | k + 1, [_, _, _, _], h | k + 1, [_, _, _, _, _], h | k + 1, [_, _, _, _, _, _], h
  | k + 1, [_, _, _, _, _, _, _], h => by simp at h; try omega

private theorem expandEvenAll_getD : ∀ (k : Nat) (xs : List Word) (r j : Nat),
    xs.length = 8 * k → r < k → j < 27 →
    (expandEvenAll xs).getD (27 * r + j) 0#64 =
      if j < 8 then xs.getD (8 * r + j) 0#64 else xs.getD (8 * r + (5 + (j - 8) % 3)) 0#64
  | 0, _, _, _, _, hr, _ => by omega
  | k + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, 0, j, _, _, hj => by
    simp only [Nat.mul_zero, Nat.zero_add, expandEvenAll, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega)]
    interval_cases j <;> rfl
  | k + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, r + 1, j, hlen, hr, hj => by
    have hrest : rest.length = 8 * k := by simp at hlen; omega
    have ih := expandEvenAll_getD k rest r j hrest (by omega) hj
    simp only [expandEvenAll, List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.getElem?_append_right (by simp; omega)]
    have h1 : 27 * (r + 1) + j - 27 = 27 * r + j := by omega
    have h2 : 8 * (r + 1) + j = 8 * r + j + 8 := by omega
    have h3 : 8 * (r + 1) + (5 + (j - 8) % 3) = 8 * r + (5 + (j - 8) % 3) + 8 := by omega
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, h1, h2, h3]
    exact ih
  | k + 1, [], _, _, hlen, _, _ | k + 1, [_], _, _, hlen, _, _
  | k + 1, [_, _], _, _, hlen, _, _ | k + 1, [_, _, _], _, _, hlen, _, _
  | k + 1, [_, _, _, _], _, _, hlen, _, _ | k + 1, [_, _, _, _, _], _, _, hlen, _, _
  | k + 1, [_, _, _, _, _, _], _, _, hlen, _, _ | k + 1, [_, _, _, _, _, _, _], _, _, hlen, _, _ => by
    simp at hlen; try omega

private def vfFoldOddBytes : List Byte := DpBoot.folds.take 1552
private def vfFoldEvenBytes : List Byte := DpBoot.folds.drop 1552

private theorem vfFoldOddBytes_len : vfFoldOddBytes.length = 1552 := by
  simp [vfFoldOddBytes, DpBoot.folds_len]

private theorem vfFoldEvenBytes_len : vfFoldEvenBytes.length = 1952 := by
  simp [vfFoldEvenBytes, DpBoot.folds_len]

private def fePrefWords : List Word := chunk8 vfFoldEvenPref

private def fePrefWord (r j : Nat) : Word := fePrefWords.getD (8 * r + j) 0#64

private def feRowDword (r j : Nat) : Word :=
  if j < 8 then fePrefWord r j else fePrefWord r (5 + (j - 8) % 3)

private theorem fePrefWords_len : fePrefWords.length = 72 := by decide +kernel

private theorem fe_chunk_eq :
    chunk8 vfFoldEvenBytes = expandEvenAll fePrefWords ++ [0#64] := by
  decide +kernel

private theorem fe_even_eq :
    ∀ i < 243, bytesToWordLE ((vfFoldEvenBytes.drop (8 * i)).take 8) = feRowDword (i / 27) (i % 27) := by
  intro i hi
  rw [← chunk8_getD i vfFoldEvenBytes (by rw [vfFoldEvenBytes_len]; omega), fe_chunk_eq]
  have helen : (expandEvenAll fePrefWords).length = 243 := expandEvenAll_len 9 fePrefWords fePrefWords_len
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [helen]; exact hi), ← List.getD_eq_getElem?_getD]
  have h := expandEvenAll_getD 9 fePrefWords (i / 27) (i % 27) fePrefWords_len (by omega) (by omega)
  rwa [show 27 * (i / 27) + i % 27 = i by omega] at h

private theorem fe_even_last :
    bytesToWordLE ((vfFoldEvenBytes.drop (8 * 243)).take 8) = 0#64 := by
  rw [← chunk8_getD 243 vfFoldEvenBytes (by rw [vfFoldEvenBytes_len]), fe_chunk_eq]
  have helen : (expandEvenAll fePrefWords).length = 243 := expandEvenAll_len 9 fePrefWords fePrefWords_len
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [helen]), helen, Nat.sub_self]
  rfl

private theorem fe_rep_loop (v5 v6 v7 : Word) :
    ∀ (k dst : Nat) (s : MachineState), 1 ≤ k → dst % 8 = 0 → dst + 24 * k ≤ 0xff4a38 →
      s.pc = 0x3a08#64 → s.getReg .x5 = v5 → s.getReg .x6 = v6 → s.getReg .x7 = v7 →
      s.getReg .x11 = W dst → s.getReg .x13 = W k →
      ∃ t, Steps verifyImage s (6 * k) (6 * k) t ∧ t.pc = 0x3a20#64 ∧
        t.getReg .x11 = W (dst + 24 * k) ∧ RegsPreserved [.x11, .x13] s t ∧
        (∀ j < 3 * k, t.getMem (W (dst + 8 * j)) = if j % 3 = 0 then v5 else if j % 3 = 1 then v6 else v7) ∧
        MemEqOutside [(dst, dst + 24 * k)] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro dst s _ hdst hlim hpc h5 h6 h7 h11 h13
    have hcR : CodeAt verifyImage 0x3a08#64 feRepC := CodeAt.sub codeAt_vfFoldEven 20 6 (by decide)
    let u := feRepB.res.toState s
    have hr : Steps verifyImage s 6 6 u := symRun_sound feRepB hcR s hpc (by
      simp only [feRepB.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h11]
      refine ⟨?_, ?_, ?_⟩ <;> (
        apply accessValid_of_nat
        · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hu_pres : RegsPreserved [.x11, .x13] s u := SymState.regsPreserved rfl s _
    have hu_11 : u.getReg .x11 = W (dst + 24) := by
      change s.getReg .x11 + 24#64 = _; rw [h11, bv_ofNat_add]
    have hu_13 : u.getReg .x13 = W k := by
      change s.getReg .x13 + 0xffffffffffffffff#64 = _
      rw [h13]; exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hu_fr : MemEqOutside [(dst, dst + 24)] s u := by
      refine SymState.memEqOutside s _ fun kv hkv a ha he => ?_
      have out := ha _ (List.mem_singleton.mpr rfl)
      simp only [feRepB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        rw [he] at out; simp only [Addr.eval, E.eval, h11, bv_ofNat_add, BitVec.add_zero] at out
        rw [bv_ofNat_toNat_of_lt (by omega)] at out; omega)
    have hne01 : W dst ≠ W (dst + 8) := fun e => by
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hne02 : W dst ≠ W (dst + 16) := fun e => by
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hne12 : W (dst + 8) ≠ W (dst + 16) := fun e => by
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu_m0 : u.getMem (W dst) = v5 := by
      simp only [u, Result.toState, SymState.toState_getMem, feRepB.res, memEval, Addr.eval, E.eval, h11, h5,
        bv_ofNat_add, BitVec.add_zero, if_neg hne02, if_neg hne01, ↓reduceIte]
    have hu_m1 : u.getMem (W (dst + 8)) = v6 := by
      simp only [u, Result.toState, SymState.toState_getMem, feRepB.res, memEval, Addr.eval, E.eval, h11, h6,
        bv_ofNat_add, BitVec.add_zero, if_neg hne12, ↓reduceIte]
    have hu_m2 : u.getMem (W (dst + 16)) = v7 := by
      simp only [u, Result.toState, SymState.toState_getMem, feRepB.res, memEval, Addr.eval, E.eval, h11, h7,
        bv_ofNat_add, BitVec.add_zero, ↓reduceIte]
    have hu_pc : u.pc = if (W k != 0#64) then 0x3a08#64 else 0x3a20#64 := by
      simp only [u, Result.toState, SymState.toState_pc, feRepB.res, E.eval, CmpOp.eval, BinOp.eval, h13]
      rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    cases k with
    | zero =>
      have hu_pc' : u.pc = 0x3a20#64 := hu_pc
      refine ⟨u, hr, hu_pc', hu_11, hu_pres, fun j hj => ?_, hu_fr⟩
      interval_cases j
      · exact hu_m0
      · exact hu_m1
      · exact hu_m2
    | succ k' =>
      have hne : (W (k' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu_pc
      obtain ⟨t, st, tpc, t11, tpres, tm, tfr⟩ :=
        ih (dst + 24) u (by omega) (by omega) (by omega) hu_pc
          ((hu_pres .x5 (by decide)).trans h5) ((hu_pres .x6 (by decide)).trans h6)
          ((hu_pres .x7 (by decide)).trans h7) hu_11 hu_13
      refine ⟨t, Steps.of_eq (hr.trans st) (by omega) (by omega), tpc,
        t11.trans (congrArg W (by omega)), fun r hr => (tpres r hr).trans (hu_pres r hr),
        fun j hj => ?_, fun q hq => by
          have hout := hq (dst, dst + 24 * (k' + 1 + 1)) (List.mem_cons_self ..)
          exact (tfr q (by simp; omega)).trans (hu_fr q (by simp; omega))⟩
      by_cases hj3 : j < 3
      · have hq : t.getMem (W (dst + 8 * j)) = u.getMem (W (dst + 8 * j)) :=
          tfr _ (by simp; omega)
        rw [hq]; interval_cases j
        · exact hu_m0
        · exact hu_m1
        · exact hu_m2
      · have h := tm (j - 3) (by omega)
        rw [show dst + 24 + 8 * (j - 3) = dst + 8 * j by omega,
          show (j - 3) % 3 = j % 3 by omega] at h
        exact h

private theorem fe_row_loop :
    ∀ (rem : Nat) (s : MachineState), rem ≤ 9 → 1 ≤ rem →
      s.pc = 0x39bc#64 → s.getReg .x10 = W (0xfff520 + 64 * (9 - rem)) →
      s.getReg .x11 = W (0xff42a0 + 216 * (9 - rem)) → s.getReg .x12 = W rem →
      (∀ r < 9, ∀ j < 8, s.getMem (W (0xfff520 + 64 * r + 8 * j)) = fePrefWord r j) →
      ∃ t, Steps verifyImage s (59 * rem) (59 * rem) t ∧ t.pc = 0x3a30#64 ∧
        t.getReg .x10 = W 0xfff760 ∧ t.getReg .x11 = W 0xff4a38 ∧
        (∀ r, 9 - rem ≤ r → r < 9 → ∀ j < 27, t.getMem (W (0xff42a0 + 216 * r + 8 * j)) = feRowDword r j) ∧
        MemEqOutside [(0xff42a0 + 216 * (9 - rem), 0xff4a38)] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro s hrem _ hpc h10 h11 h12 hpr
    set r0 := 9 - (rem + 1)
    have hr0 : r0 < 9 := by omega
    set src := 0xfff520 + 64 * r0
    set dst := 0xff42a0 + 216 * r0
    -- feHeadB (19 steps): copies 8 dwords, loads x5=d5, x6=d6, x7=d7, x10+=64, x11+=64, x13=6
    have hcH : CodeAt verifyImage 0x39bc#64 feHeadC := CodeAt.sub codeAt_vfFoldEven 1 19 (by decide)
    let u1 := feHeadB.res.toState s
    have hrH : Steps verifyImage s 19 19 u1 := symRun_sound feHeadB hcH s hpc (by
      simp only [feHeadB.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10, h11]
      repeat' constructor
      all_goals (
        try (apply accessValid_of_nat <;> (rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
        try (intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)))
    have hu1_fr : MemEqOutside [(dst, dst + 64)] s u1 := by
      refine SymState.memEqOutside s _ fun kv hkv a ha he => ?_
      have out := ha _ (List.mem_singleton.mpr rfl)
      simp only [feHeadB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        rw [he] at out; simp only [Addr.eval, E.eval, h11, bv_ofNat_add, BitVec.add_zero] at out
        rw [bv_ofNat_toNat_of_lt (by omega)] at out; omega)
    have hu1_pres : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13] s u1 := SymState.regsPreserved rfl s _
    have hu1_10 : u1.getReg .x10 = W (src + 64) := by change s.getReg .x10 + 64#64 = _; rw [h10, bv_ofNat_add]
    have hu1_11 : u1.getReg .x11 = W (dst + 64) := by change s.getReg .x11 + 64#64 = _; rw [h11, bv_ofNat_add]
    have hu1_5 : u1.getReg .x5 = fePrefWord r0 5 := by
      change s.getMem (s.getReg .x10 + 40#64) = _; rw [h10, bv_ofNat_add]; exact hpr r0 hr0 5 (by decide)
    have hu1_6 : u1.getReg .x6 = fePrefWord r0 6 := by
      change s.getMem (s.getReg .x10 + 48#64) = _; rw [h10, bv_ofNat_add]; exact hpr r0 hr0 6 (by decide)
    have hu1_7 : u1.getReg .x7 = fePrefWord r0 7 := by
      change s.getMem (s.getReg .x10 + 56#64) = _; rw [h10, bv_ofNat_add]; exact hpr r0 hr0 7 (by decide)
    have hu1_m : ∀ j < 8, u1.getMem (W (dst + 8 * j)) = fePrefWord r0 j := by
      intro j hj
      have hpr_j := hpr r0 hr0 j hj
      interval_cases j <;> (
        simp only [u1, Result.toState, SymState.toState_getMem, feHeadB.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h10, h11, bv_ofNat_add, BitVec.add_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
        repeat' (rw [if_neg (by intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)])
        exact hpr_j)
    -- fe_rep_loop 6 (36 steps)
    obtain ⟨u2, stR, u2pc, u2_11, u2pres, u2m, u2fr⟩ :=
      fe_rep_loop (fePrefWord r0 5) (fePrefWord r0 6) (fePrefWord r0 7) 6 (dst + 64) u1
        (by decide) (by omega) (by omega) rfl hu1_5 hu1_6 hu1_7 hu1_11 rfl
    -- feTailB (4 steps: sd x5, 0(x11); x11 += 8; x12 -= 1; bne x12, 0, 0x39bc)
    have hcT : CodeAt verifyImage 0x3a20#64 feTailC := CodeAt.sub codeAt_vfFoldEven 26 4 (by decide)
    let u3 := feTailB.res.toState u2
    have hrT : Steps verifyImage u2 4 4 u3 := symRun_sound feTailB hcT u2 u2pc (by
      simp only [feTailB.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_11, BitVec.add_zero]
      apply accessValid_of_nat <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hu3_fr : MemEqOutside [(dst + 208, dst + 216)] u2 u3 := by
      refine SymState.memEqOutside u2 _ fun kv hkv a ha he => ?_
      have out := ha _ (List.mem_singleton.mpr rfl)
      simp only [feTailB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      rw [he] at out; simp only [Addr.eval, E.eval, u2_11, BitVec.add_zero] at out
      rw [bv_ofNat_toNat_of_lt (by omega)] at out; omega
    have hu3_pres : RegsPreserved [.x11, .x12] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_10 : u3.getReg .x10 = W (src + 64) :=
      (hu3_pres .x10 (by decide)).trans ((u2pres .x10 (by decide)).trans hu1_10)
    have hu3_11 : u3.getReg .x11 = W (dst + 216) := by
      change u2.getReg .x11 + 8#64 = _; rw [u2_11, bv_ofNat_add]
    have hu3_12 : u3.getReg .x12 = W rem := by
      change u2.getReg .x12 + 0xffffffffffffffff#64 = _
      rw [u2pres .x12 (by decide), hu1_pres .x12 (by decide), h12]
      exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hfr_row : MemEqOutside [(dst, dst + 216)] s u3 := fun q hq => by
      have hout := hq (dst, dst + 216) (List.mem_cons_self ..)
      exact (hu3_fr q (by simp; omega)).trans ((u2fr q (by simp; omega)).trans (hu1_fr q (by simp; omega)))
    have hrow_m : ∀ j < 27, u3.getMem (W (dst + 8 * j)) = feRowDword r0 j := by
      intro j hj
      by_cases hj8 : j < 8
      · rw [hu3_fr _ (by simp; omega), u2fr _ (by simp; omega), hu1_m j hj8]
        simp [feRowDword, hj8]
      · by_cases hj26 : j < 26
        · rw [hu3_fr _ (by simp; omega)]
          have h := u2m (j - 8) (by omega)
          rw [show dst + 64 + 8 * (j - 8) = dst + 8 * j by omega] at h
          rw [h]; simp only [feRowDword, if_neg hj8]
          have hm3 : (j - 8) % 3 = 0 ∨ (j - 8) % 3 = 1 ∨ (j - 8) % 3 = 2 := by omega
          rcases hm3 with h0 | h1 | h2 <;> simp [*]
        · have hj_eq : j = 26 := by omega
          subst hj_eq
          have hm26 : u3.getMem (W (dst + 8 * 26)) = fePrefWord r0 5 := by
            simp only [u3, Result.toState, SymState.toState_getMem, feTailB.res, memEval, Addr.eval, E.eval, u2_11,
              u2pres .x5 (by decide), hu1_5, BitVec.add_zero, ↓reduceIte]
          rw [hm26]; rfl
    have hu3_pc : u3.pc = if (W rem != 0#64) then 0x39bc#64 else 0x3a30#64 := by
      simp only [u3, Result.toState, SymState.toState_pc, feTailB.res, E.eval, CmpOp.eval, BinOp.eval,
        u2pres .x12 (by decide), hu1_pres .x12 (by decide), h12]
      rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    cases rem with
    | zero =>
      have hu3_pc' : u3.pc = 0x3a30#64 := hu3_pc
      refine ⟨u3, Steps.of_eq ((hrH.trans stR).trans hrT) (by decide) (by decide), hu3_pc',
        by rw [hu3_10]; rfl, by rw [hu3_11]; rfl, fun r h1 h2 j hj => ?_, hfr_row⟩
      have : r = 8 := by omega
      subst this; exact hrow_m j hj
    | succ rem' =>
      have hne : (W (rem' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu3_pc
      have hpr3 : ∀ r < 9, ∀ j < 8, u3.getMem (W (0xfff520 + 64 * r + 8 * j)) = fePrefWord r j := fun r hr j hj =>
        (hfr_row _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hpr r hr j hj)
      obtain ⟨t, st2, tpc, t10, t11, tm, tfr⟩ :=
        ih u3 (by omega) (by omega) hu3_pc (hu3_10.trans (congrArg W (by omega)))
          (hu3_11.trans (congrArg W (by omega))) hu3_12 hpr3
      refine ⟨t, Steps.of_eq (((hrH.trans stR).trans hrT).trans st2) (by omega) (by omega),
        tpc, t10, t11, fun r h1 h2 j hj => ?_, fun q hq => by
          have hout := hq (0xff42a0 + 216 * (9 - (rem' + 1 + 1)), 0xff4a38) (List.mem_cons_self ..)
          exact (tfr q (by simp; omega)).trans (hfr_row q (by simp; omega))⟩
      by_cases heq : r = r0
      · subst heq
        exact (tfr _ (by simp; omega)).trans (hrow_m j hj)
      · exact tm r (by omega) h2 j hj

private theorem foldEven_run {s : MachineState} (hpc : s.pc = 0x39b8#64)
    (h10 : s.getReg .x10 = W 0xfff520) (h11 : s.getReg .x11 = W 0xff42a0)
    (hpref : DataAt vfFoldEvenPref 0xfff520 s) (hz : s.getMem 0xff4a38#64 = 0#64) :
    ∃ t, Steps verifyImage s 532 532 t ∧ t.pc = 0x3a30#64 ∧
      t.getReg .x10 = W 0xfff760 ∧ DataAt vfFoldEvenBytes 0xff42a0 t ∧
      MemEqOutside [(0xff42a0, 0xff4a38)] s t := by
  have hcI : CodeAt verifyImage 0x39b8#64 feInitC := CodeAt.sub codeAt_vfFoldEven 0 1 (by decide)
  let u0 := feInitB.res.toState s
  have hrI : Steps verifyImage s 1 1 u0 := symRun_sound feInitB hcI s hpc trivial
  have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_pres : RegsPreserved [.x12] s u0 := SymState.regsPreserved rfl s _
  have hpr0 : ∀ r < 9, ∀ j < 8, u0.getMem (W (0xfff520 + 64 * r + 8 * j)) = fePrefWord r j := by
    intro r hr j hj
    rw [hu0_mem, show 0xfff520 + 64 * r + 8 * j = 0xfff520 + 8 * (8 * r + j) by omega]
    have h := hpref (8 * r + j) (by rw [vfFoldEvenPref_length]; omega)
    rw [h, ← chunk8_getD (8 * r + j) vfFoldEvenPref (by rw [vfFoldEvenPref_length]; omega)]; rfl
  obtain ⟨t, stL, tpc, t10, _, tm, tfr⟩ :=
    fe_row_loop 9 u0 (by decide) (by decide) rfl
      ((hu0_pres .x10 (by decide)).trans h10) ((hu0_pres .x11 (by decide)).trans h11) rfl hpr0
  have hd : DataAt vfFoldEvenBytes 0xff42a0 t := by
    intro i hi
    rw [vfFoldEvenBytes_len] at hi
    by_cases hi243 : i < 243
    · rw [fe_even_eq i hi243]
      have h := tm (i / 27) (by omega) (by omega) (i % 27) (by omega)
      rw [show 0xff42a0 + 216 * (i / 27) + 8 * (i % 27) = 0xff42a0 + 8 * i by omega] at h
      exact h
    · have hi_eq : i = 243 := by omega
      subst hi_eq; rw [fe_even_last]
      exact (tfr 0xff4a38#64 (by simp)).trans ((hu0_mem _).trans hz)
  exact ⟨t, Steps.of_eq (hrI.trans stL) (by decide) (by decide), tpc, t10, hd,
    fun q hq => (tfr q hq).trans (hu0_mem q)⟩

/-! ### 4. `vfFoldOdd` (`0x3a38..0x3ac4`, 35 words, 1,063 steps) -/

private def foInitC : List (BitVec 32) := (vfFoldOdd.drop 0).take 1
private def foPInitC : List (BitVec 32) := (vfFoldOdd.drop 1).take 1
private def foPIncC : List (BitVec 32) := (vfFoldOdd.drop 4).take 4
private def foLIncC : List (BitVec 32) := (vfFoldOdd.drop 15).take 2
private def foRIncC : List (BitVec 32) := (vfFoldOdd.drop 24).take 3
private def foTIncC : List (BitVec 32) := (vfFoldOdd.drop 32).take 3

shrincs_block foInitB  := symRun {} foInitC  0x3a38#64 1
shrincs_block foPInitB := symRun {} foPInitC 0x3a3c#64 1
shrincs_block foPIncB  := symRun {} foPIncC  0x3a48#64 4
shrincs_block foLIncB  := symRun {} foLIncC  0x3a74#64 2
shrincs_block foRIncB  := symRun {} foRIncC  0x3a98#64 3
shrincs_block foTIncB  := symRun {} foTIncC  0x3ab8#64 3

private def chunk4 : List Byte → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let w := (bytesToWordLE [b0, b1, b2, b3, b4, b5, b6, b7]).toNat
    (w % 2 ^ 32) :: (w / 2 ^ 32 % 2 ^ 32) :: chunk4 rest
  | _ => []

private theorem chunk4_getD : ∀ (m : Nat) (bs : List Byte), 8 * m + 8 ≤ bs.length →
    (chunk4 bs).getD (2 * m) 0 = (bytesToWordLE ((bs.drop (8 * m)).take 8)).toNat % 2 ^ 32 ∧
    (chunk4 bs).getD (2 * m + 1) 0 = (bytesToWordLE ((bs.drop (8 * m)).take 8)).toNat / 2 ^ 32 % 2 ^ 32
  | 0, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => ⟨rfl, rfl⟩
  | m + 1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, h => by
    simp only [List.length_cons] at h
    exact chunk4_getD m rest (by omega)
  | _, [], h | _, [_], h | _, [_, _], h | _, [_, _, _], h
  | _, [_, _, _, _], h | _, [_, _, _, _, _], h | _, [_, _, _, _, _, _], h
  | _, [_, _, _, _, _, _, _], h => by simp at h

private def expandOddAll : List Nat → List Nat
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 ::
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest =>
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
     b0, b1, b2, b3, b4, b5, b6,
     b0, b1, b2, b3, b4, b5, b6,
     b0, b1, b2, b3, b4, b5, b6,
     b0, b1, b2, b3, b4, b5, b6,
     b0, b1, b2, b3, b4] ++ expandOddAll rest
  | _ => []

private def foRowCellsOf (xs : List Nat) (r : Nat) : List Nat :=
  let p10 := (List.range 10).map (fun j => xs.getD (17 * r + j) 0)
  let p7  := (List.range 7).map (fun j => xs.getD (17 * r + (10 + j)) 0)
  let p5  := (List.range 5).map (fun j => xs.getD (17 * r + (10 + j)) 0)
  p10 ++ p7 ++ p7 ++ p7 ++ p7 ++ p5

private theorem expandOddAll_eq : ∀ (k : Nat) (xs : List Nat), xs.length = 17 * k →
    expandOddAll xs = (List.range k).flatMap (foRowCellsOf xs)
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | k + 1, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 ::
           b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest, hlen => by
    have hrest : rest.length = 17 * k := by simp at hlen; omega
    have ih := expandOddAll_eq k rest hrest
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [expandOddAll]
    apply congrArg₂ (· ++ ·)
    · simp [foRowCellsOf, List.range_succ]
    · rw [ih]; apply List.flatMap_congr; intro r _
      simp only [Function.comp, foRowCellsOf]
      have hget : ∀ j, (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 ::
          b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest).getD (17 * (r + 1) + j) 0 =
          rest.getD (17 * r + j) 0 := fun j => by
        rw [show 17 * (r + 1) + j = 17 * r + j + 17 by omega]; rfl
      simp only [hget]
  | k + 1, [], hlen | k + 1, [_], hlen | k + 1, [_, _], hlen | k + 1, [_, _, _], hlen
  | k + 1, [_, _, _, _], hlen | k + 1, [_, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _], hlen
  | k + 1, [_, _, _, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _, _, _], hlen
  | k + 1, [_, _, _, _, _, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _, _, _, _, _], hlen
  | k + 1, [_, _, _, _, _, _, _, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _, _, _, _, _, _, _], hlen
  | k + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _], hlen
  | k + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], hlen | k + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], hlen => by
    simp at hlen; try omega

private def foPrefWords : List Nat := chunk4 (vfFoldOddPref ++ List.replicate 4 (0#8))

private def foPrefCell (r j : Nat) : Nat := foPrefWords.getD (17 * r + j) 0

private def foRowCells (r : Nat) : List Nat :=
  let p10 := (List.range 10).map (foPrefCell r)
  let p7  := (List.range 7).map (fun j => foPrefCell r (10 + j))
  let p5  := (List.range 5).map (fun j => foPrefCell r (10 + j))
  p10 ++ p7 ++ p7 ++ p7 ++ p7 ++ p5

private def foAllCells : List Nat := (List.range 9).flatMap foRowCells

private theorem foPrefWords_len : foPrefWords.length = 154 := by decide +kernel

private theorem foPrefWords_lt : (foPrefWords.take 153).all (· < 2 ^ 31) = true := by decide +kernel

private theorem foPrefCell_lt : ∀ r < 9, ∀ j < 17, foPrefCell r j < 2 ^ 31 := by
  intro r hr j hj
  have hk : 17 * r + j < 153 := by omega
  have hall := List.all_eq_true.mp foPrefWords_lt
  have hlen : (foPrefWords.take 153).length = 153 := by rw [List.length_take, foPrefWords_len]; decide
  have hmem : (foPrefWords.take 153)[17 * r + j]'(by rw [hlen]; exact hk) ∈ foPrefWords.take 153 :=
    List.getElem_mem _
  have hlt := of_decide_eq_true (hall _ hmem)
  unfold foPrefCell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [foPrefWords_len]; omega), Option.getD_some]
  simpa [List.getElem_take] using hlt

private theorem foAllCells_expand : foAllCells = expandOddAll (foPrefWords.take 153) := by
  rw [expandOddAll_eq 9 (foPrefWords.take 153) (by rw [List.length_take, foPrefWords_len]; decide)]
  apply List.flatMap_congr
  intro r hr
  have hr9 : r < 9 := List.mem_range.mp hr
  have hget : ∀ j < 17, (foPrefWords.take 153).getD (17 * r + j) 0 = foPrefCell r j := fun j hj => by
    simp only [foPrefCell, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 17 * r + j < 153)]
  simp only [foRowCells, foRowCellsOf]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · exact List.map_congr_left fun j hj => (hget j (by have := List.mem_range.mp hj; omega)).symm
  · exact List.map_congr_left fun j hj => (hget (10 + j) (by have := List.mem_range.mp hj; omega)).symm
  · exact List.map_congr_left fun j hj => (hget (10 + j) (by have := List.mem_range.mp hj; omega)).symm
  · exact List.map_congr_left fun j hj => (hget (10 + j) (by have := List.mem_range.mp hj; omega)).symm
  · exact List.map_congr_left fun j hj => (hget (10 + j) (by have := List.mem_range.mp hj; omega)).symm
  · exact List.map_congr_left fun j hj => (hget (10 + j) (by have := List.mem_range.mp hj; omega)).symm

private theorem fo_chunk_eq :
    chunk4 vfFoldOddBytes = expandOddAll (foPrefWords.take 153) ++ [0] := by
  decide +kernel

private theorem foAllCells_len : foAllCells.length = 387 := by
  simp [foAllCells, foRowCells, List.length_flatMap, List.range_succ]

private theorem fo_pref_loop {r0 : Nat} (hr0 : r0 < 9) :
    ∀ (k j dst : Nat) (s : MachineState), 1 ≤ k → j + k = 10 → dst % 4 = 0 → dst + 4 * k ≤ 0xff429c →
      s.pc = 0x3a40#64 → s.getReg .x10 = W (0xfff760 + 68 * r0 + 4 * j) →
      s.getReg .x11 = W dst → s.getReg .x13 = W k →
      (∀ idx < 17, FoldGen.w32 s (0xfff760 + 68 * r0 + 4 * idx) = foPrefCell r0 idx) →
      ∃ t, Steps verifyImage s (6 * k) (6 * k) t ∧ t.pc = 0x3a58#64 ∧
        t.getReg .x10 = W (0xfff760 + 68 * r0 + 40) ∧ t.getReg .x11 = W (dst + 4 * k) ∧
        FoldGen.Wrote s t dst ((List.range k).map fun i => foPrefCell r0 (j + i)) ∧
        RegsPreserved [.x5, .x10, .x11, .x13] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro j dst s _ hjk hdst hlim hpc h10 h11 h13 hw32
    have hlt := foPrefCell_lt r0 hr0 j (by omega)
    have hlw := step_lw codeAt_vfFoldOdd 2 0x00052283#32 rfl .x5 .x10 0#12 rfl hpc
      (by rw [h10]; exact BitVec.add_zero _) (by omega) (by omega) (by rw [hw32 j (by omega)]; exact hlt)
    set u1 := (s.setReg .x5 (W (FoldGen.w32 s (0xfff760 + 68 * r0 + 4 * j)))).setPC 0x3a44#64
    have hu1_5 : u1.getReg .x5 = W (foPrefCell r0 j) := by
      simp only [u1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0), hw32 j (by omega)]
    have hu1_reg (r : Reg) (hr : r ≠ .x5) : u1.getReg r = s.getReg r := by
      simp only [u1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
    have hsw := step_sw_at codeAt_vfFoldOdd 3 0x0055a023#32 rfl .x11 .x5 0#12 rfl (s := u1) rfl
      (by rw [hu1_reg .x11 (by decide), h11]; exact BitVec.add_zero _) hu1_5 hdst (by omega)
    set u2 := (u1.setWord32 (W dst) (BitVec.ofNat 32 (foPrefCell r0 j))).setPC 0x3a48#64
    have hw2 : FoldGen.Wrote s u2 dst [foPrefCell r0 j] := wrote_sw_pc (s := s) (u := u1) (fun _ => rfl) 0x3a48#64 hdst (by omega) (Nat.lt_trans hlt (by decide))
    have hcI : CodeAt verifyImage 0x3a48#64 foPIncC := CodeAt.sub codeAt_vfFoldOdd 4 4 (by decide)
    let u3 := foPIncB.res.toState u2
    have hrI : Steps verifyImage u2 4 4 u3 := symRun_sound foPIncB hcI u2 rfl trivial
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
    have hu3_pres : RegsPreserved [.x10, .x11, .x13] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_10 : u3.getReg .x10 = W (0xfff760 + 68 * r0 + 4 * (j + 1)) := by
      change u2.getReg .x10 + 4#64 = _
      rw [show u2.getReg .x10 = s.getReg .x10 from hu1_reg .x10 (by decide), h10, bv_ofNat_add]
      exact congrArg W (by omega)
    have hu3_11 : u3.getReg .x11 = W (dst + 4) := by
      change u2.getReg .x11 + 4#64 = _
      rw [show u2.getReg .x11 = s.getReg .x11 from hu1_reg .x11 (by decide), h11, bv_ofNat_add]
    have hu3_13 : u3.getReg .x13 = W k := by
      change u2.getReg .x13 + 0xffffffffffffffff#64 = _
      rw [show u2.getReg .x13 = s.getReg .x13 from hu1_reg .x13 (by decide), h13]
      exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hu2_reg (r : Reg) : u2.getReg r = u1.getReg r := rfl
    have hu3_pc : u3.pc = if (W k != 0#64) then 0x3a40#64 else 0x3a58#64 := by
      simp only [u3, Result.toState, SymState.toState_pc, foPIncB.res, E.eval, CmpOp.eval, BinOp.eval,
        hu2_reg, hu1_reg .x13 (by decide), h13]
      rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    have hpres3 : RegsPreserved [.x5, .x10, .x11, .x13] s u3 := fun r hr =>
      (hu3_pres r (mem_sub (by decide) hr)).trans ((hu2_reg r).trans (hu1_reg r (fun h => hr (by subst h; decide))))
    cases k with
    | zero =>
      have hu3_pc' : u3.pc = 0x3a58#64 := hu3_pc
      refine ⟨u3, (hlw.trans hsw).trans hrI, hu3_pc', hu3_10.trans (congrArg W (by omega)), hu3_11,
        hw2.congr hu3_mem, hpres3⟩
    | succ k' =>
      have hne : (W (k' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu3_pc
      have hw32' : ∀ idx < 17, FoldGen.w32 u3 (0xfff760 + 68 * r0 + 4 * idx) = foPrefCell r0 idx := fun idx hidx => by
        rw [FoldGen.w32_congr hu3_mem, hw2.out _ (by omega) (by omega) (Or.inr (by simp; omega))]
        exact hw32 idx hidx
      obtain ⟨t, st, tpc, t10, t11, tw, tpres⟩ :=
        ih (j + 1) (dst + 4) u3 (by omega) (by omega) (by omega) (by omega) hu3_pc hu3_10 hu3_11 hu3_13 hw32'
      have hmap : [foPrefCell r0 j] ++ (List.range (k' + 1)).map (fun i => foPrefCell r0 (j + 1 + i)) =
          (List.range (k' + 1 + 1)).map (fun i => foPrefCell r0 (j + i)) := by
        conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.singleton_append, Function.comp]
        exact congrArg (foPrefCell r0 j :: ·) (List.map_congr_left fun i _ => congrArg (foPrefCell r0) (by omega))
      have hwAll := (hw2.congr hu3_mem).append tw hdst (by simp; omega)
      rw [hmap] at hwAll
      exact ⟨t, Steps.of_eq (((hlw.trans hsw).trans hrI).trans st) (by omega) (by omega),
        tpc, t10, t11.trans (congrArg W (by omega)), hwAll, fun r hr => (tpres r hr).trans (hpres3 r hr)⟩

private theorem fo_rep7_loop {v0 v1 v2 v3 v4 v5 v6 : Nat}
    (h0 : v0 < 2 ^ 32) (h1 : v1 < 2 ^ 32) (h2 : v2 < 2 ^ 32) (h3 : v3 < 2 ^ 32)
    (h4 : v4 < 2 ^ 32) (h5 : v5 < 2 ^ 32) (h6 : v6 < 2 ^ 32) :
    ∀ (k dst : Nat) (s : MachineState), 1 ≤ k → dst % 4 = 0 → dst + 28 * k ≤ 0xff429c →
      s.pc = 0x3a7c#64 → s.getReg .x5 = W v0 → s.getReg .x6 = W v1 → s.getReg .x7 = W v2 →
      s.getReg .x14 = W v3 → s.getReg .x15 = W v4 → s.getReg .x16 = W v5 → s.getReg .x17 = W v6 →
      s.getReg .x11 = W dst → s.getReg .x13 = W k →
      ∃ t, Steps verifyImage s (10 * k) (10 * k) t ∧ t.pc = 0x3aa4#64 ∧
        t.getReg .x11 = W (dst + 28 * k) ∧
        FoldGen.Wrote s t dst ((List.replicate k [v0, v1, v2, v3, v4, v5, v6]).flatten) ∧
        RegsPreserved [.x11, .x13] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro dst s _ hdst hlim hpc r5 r6 r7 r14 r15 r16 r17 h11 h13
    have s0 := step_sw_at codeAt_vfFoldOdd 17 0x0055a023#32 rfl .x11 .x5 0#12 rfl hpc (by rw [h11]; exact BitVec.add_zero _) r5 hdst (by omega)
    set u0 := (s.setWord32 (W dst) (BitVec.ofNat 32 v0)).setPC 0x3a80#64
    have s1 := step_sw_at codeAt_vfFoldOdd 18 0x0065a223#32 rfl .x11 .x6 4#12 rfl (s := u0) rfl (by change s.getReg .x11 + 4#64 = _; rw [h11, bv_ofNat_add]) r6 (by omega) (by omega)
    set u1 := (u0.setWord32 (W (dst + 4)) (BitVec.ofNat 32 v1)).setPC 0x3a84#64
    have s2 := step_sw_at codeAt_vfFoldOdd 19 0x0075a423#32 rfl .x11 .x7 8#12 rfl (s := u1) rfl (by change s.getReg .x11 + 8#64 = _; rw [h11, bv_ofNat_add]) r7 (by omega) (by omega)
    set u2 := (u1.setWord32 (W (dst + 8)) (BitVec.ofNat 32 v2)).setPC 0x3a88#64
    have s3 := step_sw_at codeAt_vfFoldOdd 20 0x00e5a623#32 rfl .x11 .x14 12#12 rfl (s := u2) rfl (by change s.getReg .x11 + 12#64 = _; rw [h11, bv_ofNat_add]) r14 (by omega) (by omega)
    set u3 := (u2.setWord32 (W (dst + 12)) (BitVec.ofNat 32 v3)).setPC 0x3a8c#64
    have s4 := step_sw_at codeAt_vfFoldOdd 21 0x00f5a823#32 rfl .x11 .x15 16#12 rfl (s := u3) rfl (by change s.getReg .x11 + 16#64 = _; rw [h11, bv_ofNat_add]) r15 (by omega) (by omega)
    set u4 := (u3.setWord32 (W (dst + 16)) (BitVec.ofNat 32 v4)).setPC 0x3a90#64
    have s5 := step_sw_at codeAt_vfFoldOdd 22 0x0105aa23#32 rfl .x11 .x16 20#12 rfl (s := u4) rfl (by change s.getReg .x11 + 20#64 = _; rw [h11, bv_ofNat_add]) r16 (by omega) (by omega)
    set u5 := (u4.setWord32 (W (dst + 20)) (BitVec.ofNat 32 v5)).setPC 0x3a94#64
    have s6 := step_sw_at codeAt_vfFoldOdd 23 0x0115ac23#32 rfl .x11 .x17 24#12 rfl (s := u5) rfl (by change s.getReg .x11 + 24#64 = _; rw [h11, bv_ofNat_add]) r17 (by omega) (by omega)
    set u6 := (u5.setWord32 (W (dst + 24)) (BitVec.ofNat 32 v6)).setPC 0x3a98#64
    have hw7 : FoldGen.Wrote s u6 dst [v0, v1, v2, v3, v4, v5, v6] := by
      have w0 := wrote_sw_pc (s := s) (u := s) (fun _ => rfl) 0x3a80#64 hdst (by omega) h0
      have w1 := w0.append (wrote_sw_pc (p := dst + 4) (fun _ => rfl) 0x3a84#64 (by omega) (by omega) h1) hdst (by simp; omega)
      have w2 := w1.append (wrote_sw_pc (p := dst + 8) (fun _ => rfl) 0x3a88#64 (by omega) (by omega) h2) hdst (by simp; omega)
      have w3 := w2.append (wrote_sw_pc (p := dst + 12) (fun _ => rfl) 0x3a8c#64 (by omega) (by omega) h3) hdst (by simp; omega)
      have w4 := w3.append (wrote_sw_pc (p := dst + 16) (fun _ => rfl) 0x3a90#64 (by omega) (by omega) h4) hdst (by simp; omega)
      have w5 := w4.append (wrote_sw_pc (p := dst + 20) (fun _ => rfl) 0x3a94#64 (by omega) (by omega) h5) hdst (by simp; omega)
      exact w5.append (wrote_sw_pc (p := dst + 24) (fun _ => rfl) 0x3a98#64 (by omega) (by omega) h6) hdst (by simp; omega)
    have hu6_reg (r : Reg) : u6.getReg r = s.getReg r := rfl
    have hcI : CodeAt verifyImage 0x3a98#64 foRIncC := CodeAt.sub codeAt_vfFoldOdd 24 3 (by decide)
    let u7 := foRIncB.res.toState u6
    have hrI : Steps verifyImage u6 3 3 u7 := symRun_sound foRIncB hcI u6 rfl trivial
    have hu7_mem : ∀ q, u7.getMem q = u6.getMem q := SymState.memEq_of_nil rfl u6 _
    have hu7_pres : RegsPreserved [.x11, .x13] u6 u7 := SymState.regsPreserved rfl u6 _
    have hu7_11 : u7.getReg .x11 = W (dst + 28) := by
      simp only [u7, Result.toState, SymState.toState_getReg, foRIncB.res, RegFile.get, E.eval, BinOp.eval,
        hu6_reg, h11]; exact bv_ofNat_add _ _
    have hu7_13 : u7.getReg .x13 = W k := by
      simp only [u7, Result.toState, SymState.toState_getReg, foRIncB.res, RegFile.get, E.eval, BinOp.eval,
        hu6_reg, h13]; exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hu7_pc : u7.pc = if (W k != 0#64) then 0x3a7c#64 else 0x3aa4#64 := by
      simp only [u7, Result.toState, SymState.toState_pc, foRIncB.res, E.eval, CmpOp.eval, BinOp.eval,
        hu6_reg, h13]; rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    have hst10 : Steps verifyImage s 10 10 u7 := ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans hrI
    cases k with
    | zero =>
      have hu7_pc' : u7.pc = 0x3aa4#64 := hu7_pc
      exact ⟨u7, hst10, hu7_pc', hu7_11, by simpa using hw7.congr hu7_mem, fun r hr => (hu7_pres r hr).trans (hu6_reg r)⟩
    | succ k' =>
      have hne : (W (k' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu7_pc
      obtain ⟨t, st, tpc, t11, tw, tpres⟩ :=
        ih (dst + 28) u7 (by omega) (by omega) (by omega) hu7_pc
          ((hu7_pres .x5 (by decide)).trans ((hu6_reg .x5).trans r5))
          ((hu7_pres .x6 (by decide)).trans ((hu6_reg .x6).trans r6))
          ((hu7_pres .x7 (by decide)).trans ((hu6_reg .x7).trans r7))
          ((hu7_pres .x14 (by decide)).trans ((hu6_reg .x14).trans r14))
          ((hu7_pres .x15 (by decide)).trans ((hu6_reg .x15).trans r15))
          ((hu7_pres .x16 (by decide)).trans ((hu6_reg .x16).trans r16))
          ((hu7_pres .x17 (by decide)).trans ((hu6_reg .x17).trans r17)) hu7_11 hu7_13
      have hwAll := (hw7.congr hu7_mem).append tw hdst (by simp [List.length_flatten]; omega)
      exact ⟨t, Steps.of_eq (hst10.trans st) (by omega) (by omega), tpc,
        t11.trans (congrArg W (by omega)), by simpa [List.replicate_succ] using hwAll,
        fun r hr => (tpres r hr).trans ((hu7_pres r hr).trans (hu6_reg r))⟩

private theorem fo_row_loop :
    ∀ (rem : Nat) (s : MachineState), rem ≤ 9 → 1 ≤ rem →
      s.pc = 0x3a3c#64 → s.getReg .x10 = W (0xfff760 + 68 * (9 - rem)) →
      s.getReg .x11 = W (0xff3c90 + 172 * (9 - rem)) → s.getReg .x12 = W rem →
      (∀ r < 9, ∀ j < 17, FoldGen.w32 s (0xfff760 + 68 * r + 4 * j) = foPrefCell r j) →
      ∃ t, Steps verifyImage s (118 * rem) (118 * rem) t ∧ t.pc = 0x3ac4#64 ∧
        t.getReg .x10 = W 0xfff9c4 ∧ t.getReg .x11 = W 0xff429c ∧
        FoldGen.Wrote s t (0xff3c90 + 172 * (9 - rem)) (((List.range 9).drop (9 - rem)).flatMap foRowCells) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro s hrem _ hpc h10 h11 h12 hw32
    set r0 := 9 - (rem + 1)
    have hr0 : r0 < 9 := by omega
    set src := 0xfff760 + 68 * r0
    set dst := 0xff3c90 + 172 * r0
    -- 1. foPInitB (1 step: x13 = 10)
    have hcPI : CodeAt verifyImage 0x3a3c#64 foPInitC := CodeAt.sub codeAt_vfFoldOdd 1 1 (by decide)
    let u0 := foPInitB.res.toState s
    have hrPI : Steps verifyImage s 1 1 u0 := symRun_sound foPInitB hcPI s hpc trivial
    have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
    have hu0_pres : RegsPreserved [.x13] s u0 := SymState.regsPreserved rfl s _
    -- 2. fo_pref_loop 10 (60 steps)
    obtain ⟨u1, stP, u1pc, u1_10, u1_11, u1w, u1pres⟩ :=
      fo_pref_loop hr0 10 0 dst u0 (by decide) (by decide) (by omega) (by omega) rfl
        ((hu0_pres .x10 (by decide)).trans h10) ((hu0_pres .x11 (by decide)).trans h11) rfl
        (fun j hj => (FoldGen.w32_congr hu0_mem _).trans (hw32 r0 hr0 j hj))
    have hw32_u1 : ∀ r < 9, ∀ j < 17, FoldGen.w32 u1 (0xfff760 + 68 * r + 4 * j) = foPrefCell r j := fun r hr j hj => by
      rw [u1w.out _ (by omega) (by omega) (Or.inr (by simp; omega)), FoldGen.w32_congr hu0_mem]
      exact hw32 r hr j hj
    -- 3. Load 7 period words (7 steps) + foLIncB (2 steps)
    have hl0 := step_lw codeAt_vfFoldOdd 8 0x00052283#32 rfl .x5 .x10 0#12 rfl u1pc (by rw [u1_10]; exact BitVec.add_zero _) (by omega) (by omega)
      (by rw [show src + 40 = 0xfff760 + 68 * r0 + 4 * 10 by omega, hw32_u1 r0 hr0 10 (by decide)]; exact foPrefCell_lt r0 hr0 10 (by decide))
    set l0 := (u1.setReg .x5 (W (FoldGen.w32 u1 (src + 40)))).setPC 0x3a5c#64
    have hl1 := step_lw codeAt_vfFoldOdd 9 0x00452303#32 rfl .x6 .x10 4#12 rfl (s := l0) rfl (by change u1.getReg .x10 + 4#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 4) < _; rw [show src + 40 + 4 = 0xfff760 + 68 * r0 + 4 * 11 by omega, hw32_u1 r0 hr0 11 (by decide)]; exact foPrefCell_lt r0 hr0 11 (by decide))
    set l1 := (l0.setReg .x6 (W (FoldGen.w32 l0 (src + 40 + 4)))).setPC 0x3a60#64
    have hl2 := step_lw codeAt_vfFoldOdd 10 0x00852383#32 rfl .x7 .x10 8#12 rfl (s := l1) rfl (by change u1.getReg .x10 + 8#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 8) < _; rw [show src + 40 + 8 = 0xfff760 + 68 * r0 + 4 * 12 by omega, hw32_u1 r0 hr0 12 (by decide)]; exact foPrefCell_lt r0 hr0 12 (by decide))
    set l2 := (l1.setReg .x7 (W (FoldGen.w32 l1 (src + 40 + 8)))).setPC 0x3a64#64
    have hl3 := step_lw codeAt_vfFoldOdd 11 0x00c52703#32 rfl .x14 .x10 12#12 rfl (s := l2) rfl (by change u1.getReg .x10 + 12#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 12) < _; rw [show src + 40 + 12 = 0xfff760 + 68 * r0 + 4 * 13 by omega, hw32_u1 r0 hr0 13 (by decide)]; exact foPrefCell_lt r0 hr0 13 (by decide))
    set l3 := (l2.setReg .x14 (W (FoldGen.w32 l2 (src + 40 + 12)))).setPC 0x3a68#64
    have hl4 := step_lw codeAt_vfFoldOdd 12 0x01052783#32 rfl .x15 .x10 16#12 rfl (s := l3) rfl (by change u1.getReg .x10 + 16#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 16) < _; rw [show src + 40 + 16 = 0xfff760 + 68 * r0 + 4 * 14 by omega, hw32_u1 r0 hr0 14 (by decide)]; exact foPrefCell_lt r0 hr0 14 (by decide))
    set l4 := (l3.setReg .x15 (W (FoldGen.w32 l3 (src + 40 + 16)))).setPC 0x3a6c#64
    have hl5 := step_lw codeAt_vfFoldOdd 13 0x01452803#32 rfl .x16 .x10 20#12 rfl (s := l4) rfl (by change u1.getReg .x10 + 20#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 20) < _; rw [show src + 40 + 20 = 0xfff760 + 68 * r0 + 4 * 15 by omega, hw32_u1 r0 hr0 15 (by decide)]; exact foPrefCell_lt r0 hr0 15 (by decide))
    set l5 := (l4.setReg .x16 (W (FoldGen.w32 l4 (src + 40 + 20)))).setPC 0x3a70#64
    have hl6 := step_lw codeAt_vfFoldOdd 14 0x01852883#32 rfl .x17 .x10 24#12 rfl (s := l5) rfl (by change u1.getReg .x10 + 24#64 = _; rw [u1_10, bv_ofNat_add]) (by omega) (by omega)
      (by change FoldGen.w32 u1 (src + 40 + 24) < _; rw [show src + 40 + 24 = 0xfff760 + 68 * r0 + 4 * 16 by omega, hw32_u1 r0 hr0 16 (by decide)]; exact foPrefCell_lt r0 hr0 16 (by decide))
    set l6 := (l5.setReg .x17 (W (FoldGen.w32 l5 (src + 40 + 24)))).setPC 0x3a74#64
    have hcLI : CodeAt verifyImage 0x3a74#64 foLIncC := CodeAt.sub codeAt_vfFoldOdd 15 2 (by decide)
    let u2 := foLIncB.res.toState l6
    have hrLI : Steps verifyImage l6 2 2 u2 := symRun_sound foLIncB hcLI l6 rfl trivial
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl l6 _
    have hu2_pres : RegsPreserved [.x10, .x13] l6 u2 := SymState.regsPreserved rfl l6 _
    have hu2_10 : u2.getReg .x10 = W (src + 68) := by
      change u1.getReg .x10 + 28#64 = _; rw [u1_10, bv_ofNat_add]
    have hu2_11 : u2.getReg .x11 = W (dst + 40) := by
      rw [hu2_pres .x11 (by decide)]; exact u1_11
    have hu2_12 : u2.getReg .x12 = W (rem + 1) := by
      rw [hu2_pres .x12 (by decide)]
      exact (u1pres .x12 (by decide)).trans ((hu0_pres .x12 (by decide)).trans h12)
    have hld5 : u2.getReg .x5 = W (foPrefCell r0 10) := by
      rw [hu2_pres .x5 (by decide)]; change W (FoldGen.w32 u1 (src + 40)) = _; rw [show src + 40 = 0xfff760 + 68 * r0 + 4 * 10 by omega, hw32_u1 r0 hr0 10 (by decide)]
    have hld6 : u2.getReg .x6 = W (foPrefCell r0 11) := by
      rw [hu2_pres .x6 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 4)) = _; rw [show src + 40 + 4 = 0xfff760 + 68 * r0 + 4 * 11 by omega, hw32_u1 r0 hr0 11 (by decide)]
    have hld7 : u2.getReg .x7 = W (foPrefCell r0 12) := by
      rw [hu2_pres .x7 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 8)) = _; rw [show src + 40 + 8 = 0xfff760 + 68 * r0 + 4 * 12 by omega, hw32_u1 r0 hr0 12 (by decide)]
    have hld14 : u2.getReg .x14 = W (foPrefCell r0 13) := by
      rw [hu2_pres .x14 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 12)) = _; rw [show src + 40 + 12 = 0xfff760 + 68 * r0 + 4 * 13 by omega, hw32_u1 r0 hr0 13 (by decide)]
    have hld15 : u2.getReg .x15 = W (foPrefCell r0 14) := by
      rw [hu2_pres .x15 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 16)) = _; rw [show src + 40 + 16 = 0xfff760 + 68 * r0 + 4 * 14 by omega, hw32_u1 r0 hr0 14 (by decide)]
    have hld16 : u2.getReg .x16 = W (foPrefCell r0 15) := by
      rw [hu2_pres .x16 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 20)) = _; rw [show src + 40 + 20 = 0xfff760 + 68 * r0 + 4 * 15 by omega, hw32_u1 r0 hr0 15 (by decide)]
    have hld17 : u2.getReg .x17 = W (foPrefCell r0 16) := by
      rw [hu2_pres .x17 (by decide)]; change W (FoldGen.w32 u1 (src + 40 + 24)) = _; rw [show src + 40 + 24 = 0xfff760 + 68 * r0 + 4 * 16 by omega, hw32_u1 r0 hr0 16 (by decide)]
    -- 4. fo_rep7_loop 4 (40 steps)
    have hlt10 := foPrefCell_lt r0 hr0 10 (by decide)
    have hlt11 := foPrefCell_lt r0 hr0 11 (by decide)
    have hlt12 := foPrefCell_lt r0 hr0 12 (by decide)
    have hlt13 := foPrefCell_lt r0 hr0 13 (by decide)
    have hlt14 := foPrefCell_lt r0 hr0 14 (by decide)
    have hlt15 := foPrefCell_lt r0 hr0 15 (by decide)
    have hlt16 := foPrefCell_lt r0 hr0 16 (by decide)
    obtain ⟨u3, stR7, u3pc, u3_11, u3w, u3pres⟩ :=
      fo_rep7_loop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        4 (dst + 40) u2 (by decide) (by omega) (by omega) rfl
        hld5 hld6 hld7 hld14 hld15 hld16 hld17 hu2_11 rfl
    -- 5. 5 final sw (5 steps) + foTIncB (3 steps)
    have ht0 := step_sw_at codeAt_vfFoldOdd 27 0x0055a023#32 rfl .x11 .x5 0#12 rfl u3pc (by rw [u3_11]; exact BitVec.add_zero _) ((u3pres .x5 (by decide)).trans hld5) (by omega) (by omega)
    set t0 := (u3.setWord32 (W (dst + 152)) (BitVec.ofNat 32 (foPrefCell r0 10))).setPC 0x3aa8#64
    have ht1 := step_sw_at codeAt_vfFoldOdd 28 0x0065a223#32 rfl .x11 .x6 4#12 rfl (s := t0) rfl (by change u3.getReg .x11 + 4#64 = _; rw [u3_11, bv_ofNat_add]) ((u3pres .x6 (by decide)).trans hld6) (by omega) (by omega)
    set t1 := (t0.setWord32 (W (dst + 156)) (BitVec.ofNat 32 (foPrefCell r0 11))).setPC 0x3aac#64
    have ht2 := step_sw_at codeAt_vfFoldOdd 29 0x0075a423#32 rfl .x11 .x7 8#12 rfl (s := t1) rfl (by change u3.getReg .x11 + 8#64 = _; rw [u3_11, bv_ofNat_add]) ((u3pres .x7 (by decide)).trans hld7) (by omega) (by omega)
    set t2 := (t1.setWord32 (W (dst + 160)) (BitVec.ofNat 32 (foPrefCell r0 12))).setPC 0x3ab0#64
    have ht3 := step_sw_at codeAt_vfFoldOdd 30 0x00e5a623#32 rfl .x11 .x14 12#12 rfl (s := t2) rfl (by change u3.getReg .x11 + 12#64 = _; rw [u3_11, bv_ofNat_add]) ((u3pres .x14 (by decide)).trans hld14) (by omega) (by omega)
    set t3 := (t2.setWord32 (W (dst + 164)) (BitVec.ofNat 32 (foPrefCell r0 13))).setPC 0x3ab4#64
    have ht4 := step_sw_at codeAt_vfFoldOdd 31 0x00f5a823#32 rfl .x11 .x15 16#12 rfl (s := t3) rfl (by change u3.getReg .x11 + 16#64 = _; rw [u3_11, bv_ofNat_add]) ((u3pres .x15 (by decide)).trans hld15) (by omega) (by omega)
    set t4 := (t3.setWord32 (W (dst + 168)) (BitVec.ofNat 32 (foPrefCell r0 14))).setPC 0x3ab8#64
    have ht4_reg (r : Reg) : t4.getReg r = u3.getReg r := rfl
    have hcTI : CodeAt verifyImage 0x3ab8#64 foTIncC := CodeAt.sub codeAt_vfFoldOdd 32 3 (by decide)
    let u4 := foTIncB.res.toState t4
    have hrTI : Steps verifyImage t4 3 3 u4 := symRun_sound foTIncB hcTI t4 rfl trivial
    have hu4_mem : ∀ q, u4.getMem q = t4.getMem q := SymState.memEq_of_nil rfl t4 _
    have hu4_pres : RegsPreserved [.x11, .x12] t4 u4 := SymState.regsPreserved rfl t4 _
    have hu4_10 : u4.getReg .x10 = W (src + 68) := (hu4_pres .x10 (by decide)).trans ((ht4_reg .x10).trans ((u3pres .x10 (by decide)).trans hu2_10))
    have hu4_11 : u4.getReg .x11 = W (dst + 172) := by
      simp only [u4, Result.toState, SymState.toState_getReg, foTIncB.res, RegFile.get, E.eval, BinOp.eval,
        ht4_reg, u3_11, bv_ofNat_add]
    have hu4_12 : u4.getReg .x12 = W rem := by
      simp only [u4, Result.toState, SymState.toState_getReg, foTIncB.res, RegFile.get, E.eval, BinOp.eval,
        ht4_reg, u3pres .x12 (by decide), hu2_12]
      exact bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)
    have hu4_pc : u4.pc = if (W rem != 0#64) then 0x3a3c#64 else 0x3ac4#64 := by
      simp only [u4, Result.toState, SymState.toState_pc, foTIncB.res, E.eval, CmpOp.eval, BinOp.eval,
        ht4_reg, u3pres .x12 (by decide), hu2_12]
      rw [bv_add_neg 1 (by omega) (by omega) 0xffffffffffffffff#64 (by decide)]
      simp only [Nat.add_sub_cancel]
    have hw5 : FoldGen.Wrote u3 t4 (dst + 152) [foPrefCell r0 10, foPrefCell r0 11, foPrefCell r0 12, foPrefCell r0 13, foPrefCell r0 14] := by
      have w0 := wrote_sw_pc (s := u3) (u := u3) (p := dst + 152) (fun _ => rfl) 0x3aa8#64 (by omega) (by omega) (Nat.lt_trans hlt10 (by decide))
      have w1 := w0.append (wrote_sw_pc (p := dst + 156) (fun _ => rfl) 0x3aac#64 (by omega) (by omega) (Nat.lt_trans hlt11 (by decide))) (by omega) (by simp; omega)
      have w2 := w1.append (wrote_sw_pc (p := dst + 160) (fun _ => rfl) 0x3ab0#64 (by omega) (by omega) (Nat.lt_trans hlt12 (by decide))) (by omega) (by simp; omega)
      have w3 := w2.append (wrote_sw_pc (p := dst + 164) (fun _ => rfl) 0x3ab4#64 (by omega) (by omega) (Nat.lt_trans hlt13 (by decide))) (by omega) (by simp; omega)
      exact w3.append (wrote_sw_pc (p := dst + 168) (fun _ => rfl) 0x3ab8#64 (by omega) (by omega) (Nat.lt_trans hlt14 (by decide))) (by omega) (by simp; omega)
    have hwRow : FoldGen.Wrote s u4 dst (foRowCells r0) := by
      have wu1 : FoldGen.Wrote s u2 dst ((List.range 10).map (foPrefCell r0)) :=
        ⟨fun g hg => (FoldGen.w32_congr hu2_mem _).trans (by simpa using u1w.cells g hg),
         fun q hq1 hq2 hq3 => (FoldGen.w32_congr hu2_mem _).trans ((u1w.out q hq1 hq2 (by simpa using hq3)).trans (FoldGen.w32_congr hu0_mem _)),
         fun k hk => (hu2_mem k).trans ((u1w.keys k (by simpa using hk)).trans (hu0_mem k))⟩
      have wu3 := wu1.append u3w (by omega) (by simp [List.length_flatten]; omega)
      have wu4 := (wu3.append hw5 (by omega) (by simp [List.length_flatten]; omega)).congr hu4_mem
      have hreq : ((List.range 10).map (foPrefCell r0) ++
          (List.replicate 4 [foPrefCell r0 10, foPrefCell r0 11, foPrefCell r0 12, foPrefCell r0 13, foPrefCell r0 14, foPrefCell r0 15, foPrefCell r0 16]).flatten) ++
          [foPrefCell r0 10, foPrefCell r0 11, foPrefCell r0 12, foPrefCell r0 13, foPrefCell r0 14] = foRowCells r0 := by
        simp [foRowCells, List.range_succ, List.append_assoc]
      rwa [hreq] at wu4
    have hst118 : Steps verifyImage s 118 118 u4 :=
      Steps.of_eq ((((((((((((((hrPI.trans stP).trans hl0).trans hl1).trans hl2).trans hl3).trans hl4).trans hl5).trans hl6).trans hrLI).trans stR7).trans ht0).trans ht1).trans ht2).trans ht3 |>.trans ht4 |>.trans hrTI)
        (by decide) (by decide)
    have hdrop : (List.range 9).drop r0 = r0 :: (List.range 9).drop (r0 + 1) := by
      interval_cases r0 <;> decide
    cases rem with
    | zero =>
      have hu4_pc' : u4.pc = 0x3ac4#64 := hu4_pc
      have hr8 : r0 = 8 := by omega
      have hdrop8 : (List.range 9).drop 8 = [8] := by decide
      refine ⟨u4, hst118, hu4_pc', by rw [hu4_10]; rfl, by rw [hu4_11]; rfl, ?_⟩
      rw [hr8, hdrop8]; simpa [hr8] using hwRow
    | succ rem' =>
      have hne : (W (rem' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      rw [hne, if_pos rfl] at hu4_pc
      have hw32_u4 : ∀ r < 9, ∀ j < 17, FoldGen.w32 u4 (0xfff760 + 68 * r + 4 * j) = foPrefCell r j := fun r hr j hj => by
        rw [hwRow.out _ (by omega) (by omega) (Or.inr (by simp [foRowCells]; omega))]
        exact hw32 r hr j hj
      obtain ⟨t, st2, tpc, t10, t11, tw⟩ :=
        ih u4 (by omega) (by omega) hu4_pc (hu4_10.trans (congrArg W (by omega)))
          (hu4_11.trans (congrArg W (by omega))) hu4_12 hw32_u4
      have hlen_r : (foRowCells r0).length = 43 := by simp [foRowCells]
      have hr_succ : 9 - (rem' + 1) = r0 + 1 := by omega
      have tw' : FoldGen.Wrote u4 t (dst + 4 * (foRowCells r0).length) (((List.range 9).drop (r0 + 1)).flatMap foRowCells) := by
        rw [hlen_r]; simpa [hr_succ, show dst + 4 * 43 = 0xff3c90 + 172 * (r0 + 1) by omega] using tw
      have hwAll := hwRow.append tw' (by omega) (by
        have htail : (((List.range 9).drop (r0 + 1)).flatMap foRowCells).length ≤ 387 := by
          interval_cases r0 <;> simp [foRowCells]
        rw [hlen_r]; omega)
      refine ⟨t, Steps.of_eq (hst118.trans st2) (by omega) (by omega), tpc, t10, t11, ?_⟩
      rwa [hdrop, List.flatMap_cons]

private theorem foldOdd_run {s : MachineState} (hpc : s.pc = 0x3a38#64)
    (h10 : s.getReg .x10 = W 0xfff760) (h11 : s.getReg .x11 = W 0xff3c90)
    (hpref : DataAt (vfFoldOddPref ++ List.replicate 4 (0#8)) 0xfff760 s)
    (hz : s.getMem 0xff4298#64 = s.getMem 0xff4298#64 ∧ FoldGen.w32 s 0xff429c = 0) :
    ∃ t, Steps verifyImage s 1063 1063 t ∧ t.pc = 0x3ac4#64 ∧
      t.getReg .x10 = W 0xfff9c4 ∧ DataAt vfFoldOddBytes 0xff3c90 t ∧
      MemEqOutside [(0xff3c90, 0xff42a0)] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hcI : CodeAt verifyImage 0x3a38#64 foInitC := CodeAt.sub codeAt_vfFoldOdd 0 1 (by decide)
  let u0 := foInitB.res.toState s
  have hrI : Steps verifyImage s 1 1 u0 := symRun_sound foInitB hcI s hpc trivial
  have hu0_mem : ∀ q, u0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hu0_pres : RegsPreserved [.x12] s u0 := SymState.regsPreserved rfl s _
  have hw32_0 : ∀ r < 9, ∀ j < 17, FoldGen.w32 u0 (0xfff760 + 68 * r + 4 * j) = foPrefCell r j := by
    intro r hr j hj
    rw [FoldGen.w32_congr hu0_mem, show 0xfff760 + 68 * r + 4 * j = 0xfff760 + 4 * (17 * r + j) by omega]
    rw [w32_of_dataAt (by decide) hpref (17 * r + j) (by rw [List.length_append, vfFoldOddPref_length, List.length_replicate]; omega) (by omega)]
    have hc4 := chunk4_getD ((17 * r + j) / 2) (vfFoldOddPref ++ List.replicate 4 (0#8))
      (by rw [List.length_append, vfFoldOddPref_length, List.length_replicate]; omega)
    unfold foPrefCell foPrefWords
    by_cases hp : (17 * r + j) % 2 = 0
    · rw [hp, Nat.mul_zero, Nat.pow_zero, Nat.div_one, ← hc4.1, show 2 * ((17 * r + j) / 2) = 17 * r + j by omega]
    · have hp1 : (17 * r + j) % 2 = 1 := by omega
      rw [hp1, Nat.mul_one, ← hc4.2, show 2 * ((17 * r + j) / 2) + 1 = 17 * r + j by omega]
  obtain ⟨t, stL, tpc, t10, _, tw⟩ :=
    fo_row_loop 9 u0 (by decide) (by decide) rfl
      ((hu0_pres .x10 (by decide)).trans h10) ((hu0_pres .x11 (by decide)).trans h11) rfl hw32_0
  have hfo : ((List.range 9).drop (9 - 9)).flatMap foRowCells = foAllCells := rfl
  rw [hfo] at tw
  have hd : DataAt vfFoldOddBytes 0xff3c90 t := by
    have hcells : ∀ g < 388, FoldGen.w32 t (0xff3c90 + 4 * g) = (chunk4 vfFoldOddBytes).getD g 0 := by
      intro g hg
      rw [fo_chunk_eq, ← foAllCells_expand]
      by_cases hlt : g < 387
      · have h1 := tw.cells g (by rw [foAllCells_len]; exact hlt)
        rw [show (0xff3c90 + 172 * (9 - 9) + 4 * g) = 0xff3c90 + 4 * g by omega] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [foAllCells_len]; exact hlt)]
      · have hg_eq : g = 387 := by omega
        subst hg_eq
        have hpad := tw.out (0xff3c90 + 4 * 387) (by decide) (by decide)
          (Or.inr (by rw [foAllCells_len]))
        rw [hpad, FoldGen.w32_congr hu0_mem, show 0xff3c90 + 4 * 387 = 0xff429c by decide, hz.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [foAllCells_len]), foAllCells_len, Nat.sub_self]
        rfl
    intro i hi
    rw [vfFoldOddBytes_len] at hi
    have hc4 := chunk4_getD i vfFoldOddBytes (by rw [vfFoldOddBytes_len]; omega)
    have hlo := hcells (2 * i) (by omega)
    have hhi := hcells (2 * i + 1) (by omega)
    rw [FoldGen.w32_def t (by omega) (by omega), show 0xff3c90 + 4 * (2 * i) - (0xff3c90 + 4 * (2 * i)) % 8 = 0xff3c90 + 8 * i by omega,
      show (0xff3c90 + 4 * (2 * i)) % 8 / 4 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one, hc4.1] at hlo
    rw [FoldGen.w32_def t (by omega) (by omega), show 0xff3c90 + 4 * (2 * i + 1) - (0xff3c90 + 4 * (2 * i + 1)) % 8 = 0xff3c90 + 8 * i by omega,
      show (0xff3c90 + 4 * (2 * i + 1)) % 8 / 4 = 1 by omega, Nat.mul_one, hc4.2] at hhi
    change (t.getMem (W (0xff3c90 + 8 * i))).toNat % 2 ^ 32 = _ at hlo
    change (t.getMem (W (0xff3c90 + 8 * i))).toNat / 2 ^ 32 % 2 ^ 32 = _ at hhi
    apply BitVec.eq_of_toNat_eq
    change (t.getMem (W (0xff3c90 + 8 * i))).toNat = _
    have h1 := (t.getMem (W (0xff3c90 + 8 * i))).isLt
    have h2 := (bytesToWordLE ((vfFoldOddBytes.drop (8 * i)).take 8)).isLt
    omega
  have hfr : MemEqOutside [(0xff3c90, 0xff42a0)] s t := fun q hq => by
    have hout := hq (0xff3c90, 0xff42a0) (List.mem_cons_self ..)
    exact (tw.keys q (by rw [foAllCells_len]; omega)).trans (hu0_mem q)
  exact ⟨t, Steps.of_eq (hrI.trans stL) (by decide) (by decide), tpc, t10, hd, hfr⟩

/-! ### 5. Top-level verifier startup (`verify_start_init`, 105,625 exact steps) -/

private def vfMetaPre : List (BitVec 32) := vfMeta.take 2
private def vfLitPre  : List (BitVec 32) := vfLit.take 3

shrincs_block vfInitBlock     := symRun {} vfInit     0x28d8#64 3
shrincs_block vfMetaPreBlock  := symRun {} vfMetaPre  0x2964#64 2
shrincs_block vfLitPreBlock   := symRun {} vfLitPre   0x2970#64 3
shrincs_block vfToFoldBlock   := symRun {} vfToFold   0x2980#64 3
shrincs_block vfFoldMidBlock  := symRun {} vfFoldMid  0x3a30#64 2
shrincs_block vfFoldEndBlock  := symRun {} vfFoldEnd  0x3ac4#64 4
shrincs_block vfJumpExitBlock := symRun {} vfJumpExit 0x39b4#64 1
shrincs_block vfExitBlock     := symRun {} vfExit     0x298c#64 4

private theorem split_verifyDisk {s : MachineState} (h : DataAt verifyDisk packedBase s) :
    DataAt vfCwWt 0xfff470 s ∧
    DataAt PairedDisk.metadata 0xfff4d0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfff4f0 s ∧
    DataAt vfFoldEvenPref 0xfff520 s ∧
    DataAt (vfFoldOddPref ++ List.replicate 4 (0#8)) 0xfff760 s ∧
    DataAt dpDesc 0xfff9c8 s ∧
    DataAt RankBoot.sgCompact 0xfffb20 s := by
  have hm : PairedDisk.metadata.length = 32 := by rw [PairedDisk.metadata, wordsLE_length]; rfl
  have hlc : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := by
    rw [List.length_append, PairedDisk.literals, PairedDisk.constants, wordsLE_length, wordsLE_length]; rfl
  have hod : (vfFoldOddPref ++ List.replicate 4 (0#8)).length = 616 := by
    rw [List.length_append, vfFoldOddPref_length, List.length_replicate]
  change DataAt ((vfCwWt ++ PairedDisk.metadata) ++
    ((PairedDisk.literals ++ PairedDisk.constants) ++
      ((vfFoldEvenPref ++ (vfFoldOddPref ++ List.replicate 4 (0#8))) ++
        (vfDpDesc ++ vfSgCompact)))) 0xfff470 s at h
  rw [List.append_assoc vfCwWt, List.append_assoc vfFoldEvenPref] at h
  obtain ⟨d0, r0⟩ := DpBoot.split_data (b := 0xfff4d0) h (by rw [vfCwWt_length]) (by rw [vfCwWt_length])
  obtain ⟨d1, r1⟩ := DpBoot.split_data (b := 0xfff4f0) r0 (by rw [hm]) (by rw [hm])
  obtain ⟨d2, r2⟩ := DpBoot.split_data (b := 0xfff520) r1 (by rw [hlc]) (by rw [hlc])
  obtain ⟨d3, r3⟩ := DpBoot.split_data (b := 0xfff760) r2 (by rw [vfFoldEvenPref_length]) (by rw [vfFoldEvenPref_length])
  obtain ⟨d4, r4⟩ := DpBoot.split_data (b := 0xfff9c8) r3 (by rw [hod]) (by rw [hod])
  obtain ⟨d5, d6⟩ := DpBoot.split_data (b := 0xfffb20) r4 (by rw [vfDpDesc_eq, PairedDpGen.dpDesc_length])
    (by rw [vfDpDesc_eq, PairedDpGen.dpDesc_length])
  rw [vfDpDesc_eq] at d5
  rw [vfSgCompact_eq] at d6
  exact ⟨d0, d1, d2, d3, d4, d5, d6⟩

private theorem folds_eq_parts : DpBoot.folds = vfFoldOddBytes ++ vfFoldEvenBytes :=
  (List.take_append_drop 1552 DpBoot.folds).symm

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 105625 105625 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  set s0 := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨hpc0, hx20, hpk0, hmsg0, hsig0, hdisk0, hzero0⟩ := verify_init msg pk sig
  obtain ⟨hd_wt0, hd_md0, hd_lc0, hd_fe0, hd_fo0, hd_dp0, hd_rk0⟩ := split_verifyDisk hdisk0
  -- Step 1: entry jump 0x1000 -> 0x28d8 (1 step)
  let u0 := surviveEntry.res.toState s0
  have st0 : Steps verifyImage s0 1 1 u0 := symRun_sound surviveEntry codeAt_entry s0 hpc0 trivial
  have hu0_mem : ∀ a, u0.getMem a = s0.getMem a := SymState.memEq_of_nil rfl s0 _
  -- Step 2: vfInit (3 steps) -> x10 = 0xfff470, x11 = 0xfe9cc0, pc = 0x28e4
  let u1 := vfInitBlock.res.toState u0
  have st1 : Steps verifyImage u0 3 3 u1 := symRun_sound vfInitBlock codeAt_vfInit u0 rfl trivial
  have hu1_mem : ∀ a, u1.getMem a = s0.getMem a := fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (hu0_mem a)
  have hu1_10 : u1.getReg .x10 = W 0xfff470 := hx20
  -- Step 3: inline vfCwGen (2,511 steps) -> writes PairedDisk.dataBytes at 0xfe9cc0..0xfea4c0, x10 = 0xfff4c9, x11 = 0xfea4c0, pc = 0x2964
  obtain ⟨u2, st2, hu2_pc, hu2_10, hu2_11, hd_db2, hu2_fr⟩ :=
    cwGen_run rfl hu1_10 rfl (fun i hi => (hu1_mem _).trans (hd_wt0 i hi))
  -- Step 4: vfMetaPre (2 steps) + jal copyLoop (1 step) + copyLoop 4 (29 steps) -> copies metadata 0xfff4d0 -> 0xfea4c0
  have hcMP : CodeAt verifyImage 0x2964#64 vfMetaPre := by simpa [vfMetaPre] using CodeAt.sub codeAt_vfMeta 0 2 (by decide)
  let u2b := vfMetaPreBlock.res.toState u2
  have st3a : Steps verifyImage u2 2 2 u2b := symRun_sound vfMetaPreBlock hcMP u2 hu2_pc trivial
  have hu2b_mem : ∀ a, u2b.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu2b_10 : u2b.getReg .x10 = W 0xfff4d0 := by change u2.getReg .x10 + 7#64 = _; rw [hu2_10]; decide
  have hu2b_11 : u2b.getReg .x11 = W 0xfea4c0 := (SymState.regsPreserved (clob := [.x10, .x12]) rfl u2 _ .x11 (by decide)).trans hu2_11
  have st3j := step_jal_at codeAt_vfMeta (idx := 2) (w := 0x369000ef#32) rfl (off := 0xb68#21) rfl (s := u2b) rfl (tgt := 0x34d4#64) rfl
  set u2c := (u2b.setReg .x1 0x2970#64).setPC 0x34d4#64
  have hu2c_reg (r : Reg) (hr : r ≠ .x1) : u2c.getReg r = u2b.getReg r := by
    simp only [u2c, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  obtain ⟨u3, st3b, hu3_pc, hu3_10, _, _, hu3_fr, hu3_cp⟩ :=
    copyLoop_run codeAt_vfDp (s := u2c) (src := 0xfff4d0) (dst := 0xfea4c0) (n := 4) rfl
      ((hu2c_reg .x10 (by decide)).trans hu2b_10) ((hu2c_reg .x11 (by decide)).trans hu2b_11)
      ((hu2c_reg .x12 (by decide)).trans rfl) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hu3_pc' : u3.pc = 0x2970#64 := by
    rw [hu3_pc, show u2c.getReg .x1 = 0x2970#64 by simp only [u2c, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]
    decide
  -- Step 5: vfLitPre (3 steps) + jal copyLoop (1 step) + copyLoop 6 (41 steps) -> copies lit+const 0xfff4f0 -> 0xff2568
  have hcLP : CodeAt verifyImage 0x2970#64 vfLitPre := by simpa [vfLitPre] using CodeAt.sub codeAt_vfLit 0 3 (by decide)
  let u3b := vfLitPreBlock.res.toState u3
  have st4a : Steps verifyImage u3 3 3 u3b := symRun_sound vfLitPreBlock hcLP u3 hu3_pc' trivial
  have hu3b_mem : ∀ a, u3b.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu3b_10 : u3b.getReg .x10 = W 0xfff4f0 := (SymState.regsPreserved (clob := [.x11, .x12]) rfl u3 _ .x10 (by decide)).trans hu3_10
  have st4j := step_jal_at codeAt_vfLit (idx := 3) (w := 0x359000ef#32) rfl (off := 0xb58#21) rfl (s := u3b) rfl (tgt := 0x34d4#64) rfl
  set u3c := (u3b.setReg .x1 0x2980#64).setPC 0x34d4#64
  have hu3c_reg (r : Reg) (hr : r ≠ .x1) : u3c.getReg r = u3b.getReg r := by
    simp only [u3c, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  obtain ⟨u4, st4b, hu4_pc, hu4_10, _, _, hu4_fr, hu4_cp⟩ :=
    copyLoop_run codeAt_vfDp (s := u3c) (src := 0xfff4f0) (dst := 0xff2568) (n := 6) rfl
      ((hu3c_reg .x10 (by decide)).trans hu3b_10) ((hu3c_reg .x11 (by decide)).trans rfl)
      ((hu3c_reg .x12 (by decide)).trans rfl) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hu4_pc' : u4.pc = 0x2980#64 := by
    rw [hu4_pc, show u3c.getReg .x1 = 0x2980#64 by simp only [u3c, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]
    decide
  -- Step 6: vfToFold (3 steps) -> x11 = 0xff42a0, pc = 0x39b8
  let u4b := vfToFoldBlock.res.toState u4
  have st5 : Steps verifyImage u4 3 3 u4b := symRun_sound vfToFoldBlock codeAt_vfToFold u4 hu4_pc' trivial
  have hu4b_mem : ∀ a, u4b.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have hu4b_10 : u4b.getReg .x10 = W 0xfff520 := (SymState.regsPreserved (clob := [.x11]) rfl u4 _ .x10 (by decide)).trans hu4_10
  have hfr_u4b : MemEqOutside [(0xfe9cc0, 0xfea4e0), (0xff2568, 0xff2598)] s0 u4b := fun a ha => by
    have h1 := ha (0xfe9cc0, 0xfea4e0) (by simp)
    have h2 := ha (0xff2568, 0xff2598) (by simp)
    exact (hu4b_mem a).trans ((hu4_fr a (by simp; exact h2)).trans ((hu3b_mem a).trans
      ((hu3_fr a (by simp; omega)).trans ((hu2b_mem a).trans ((hu2_fr a (by simp; omega)).trans (hu1_mem a))))))
  -- Step 7: foldEven_run (532 steps) -> writes hexBytes fold_even at 0xff42a0, x10 = 0xfff760, pc = 0x3a30
  have hd_fe4b : DataAt vfFoldEvenPref 0xfff520 u4b :=
    keep_dataAt hd_fe0 hfr_u4b (by rw [vfFoldEvenPref_length]; decide)
      (by intro r hr; simp at hr; rw [vfFoldEvenPref_length]; rcases hr with rfl | rfl <;> decide)
  have hz_fe : u4b.getMem 0xff4a38#64 = 0#64 :=
    (hfr_u4b 0xff4a38#64 (by simp)).trans (hzero0 0xff4a38#64 (by decide) (by unfold packedBase; decide))
  obtain ⟨u5, st6, hu5_pc, hu5_10, hd_even5, hu5_fr⟩ := foldEven_run rfl hu4b_10 rfl hd_fe4b hz_fe
  -- Step 8: vfFoldMid (2 steps) -> x11 = 0xff3c90, pc = 0x3a38
  let u5b := vfFoldMidBlock.res.toState u5
  have st7 : Steps verifyImage u5 2 2 u5b := symRun_sound vfFoldMidBlock codeAt_vfFoldMid u5 hu5_pc trivial
  have hu5b_mem : ∀ a, u5b.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5b_10 : u5b.getReg .x10 = W 0xfff760 := (SymState.regsPreserved (clob := [.x11]) rfl u5 _ .x10 (by decide)).trans hu5_10
  -- Step 9: foldOdd_run (1,063 steps) -> writes hexBytes fold_odd at 0xff3c90, x10 = 0xfff9c4, pc = 0x3ac4
  have hd_fo5b : DataAt (vfFoldOddPref ++ List.replicate 4 (0#8)) 0xfff760 u5b := by
    have hlen : (vfFoldOddPref ++ List.replicate 4 (0#8)).length = 616 := by
      rw [List.length_append, vfFoldOddPref_length, List.length_replicate]
    have h4b := keep_dataAt hd_fo0 hfr_u4b (by rw [hlen]; decide)
      (by intro r hr; simp at hr; rw [hlen]; rcases hr with rfl | rfl <;> decide)
    have h5 := keep_dataAt h4b hu5_fr (by rw [hlen]; decide)
      (by intro r hr; simp at hr; rw [hlen]; rcases hr with rfl; decide)
    exact fun i hi => (hu5b_mem _).trans (h5 i hi)
  have hz_fo : u5b.getMem 0xff4298#64 = u5b.getMem 0xff4298#64 ∧ FoldGen.w32 u5b 0xff429c = 0 := by
    refine ⟨rfl, ?_⟩
    rw [FoldGen.w32_def u5b (by decide) (by decide)]
    have hz0 : u5b.getMem 0xff4298#64 = 0#64 :=
      (hu5b_mem _).trans ((hu5_fr _ (by simp)).trans ((hfr_u4b _ (by simp)).trans
        (hzero0 _ (by decide) (by unfold packedBase; decide))))
    change (u5b.getMem 0xff4298#64).toNat / 2 ^ (32 * 1) % 2 ^ 32 = 0
    rw [hz0]; rfl
  obtain ⟨u6, st8, hu6_pc, hu6_10, hd_odd6, hu6_fr⟩ := foldOdd_run rfl hu5b_10 rfl hd_fo5b hz_fo
  -- Step 10: vfFoldEnd (4 steps) -> x20 = 0xfff9c8, x21 = 0x37e0, pc = 0x3688
  let u7 := vfFoldEndBlock.res.toState u6
  have st9 : Steps verifyImage u6 4 4 u7 := symRun_sound vfFoldEndBlock codeAt_vfFoldEnd u6 hu6_pc trivial
  have hu7_mem : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
  have hu7_20 : u7.getReg .x20 = W 0xfff9c8 := by change u6.getReg .x10 + 4#64 = _; rw [hu6_10]; decide
  -- Combined frame before dpGen: only wrote [0xfe9cc0, 0xfea4e0), [0xff2568, 0xff2598), [0xff3c90, 0xff4a40)
  have hfr_pre : MemEqOutside [(0xfe9cc0, 0xfea4e0), (0xff2568, 0xff2598), (0xff3c90, 0xff4a40)] s0 u7 := by
    intro a ha
    have h1 := ha (0xfe9cc0, 0xfea4e0) (by simp)
    have h2 := ha (0xff2568, 0xff2598) (by simp)
    have h3 := ha (0xff3c90, 0xff4a40) (by simp)
    exact (hu7_mem a).trans ((hu6_fr a (by simp; omega)).trans ((hu5b_mem a).trans
      ((hu5_fr a (by simp; omega)).trans (hfr_u4b a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)))))
  -- Step 11: dpGen_run (77,057 steps) -> pc = 0x37e0
  have hd_dp7 : DataAt dpDesc 0xfff9c8 u7 :=
    keep_dataAt hd_dp0 hfr_pre (by rw [PairedDpGen.dpDesc_length]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  have hscr7 : ∀ a : Word, 0xfe0600 ≤ a.toNat → a.toNat < 0xfe9600 → u7.getMem a = 0#64 := fun a h1 h2 =>
    (hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)).trans
      (hzero0 a (by omega) (by unfold packedBase; omega))
  obtain ⟨u8, st10, hu8_pc, hd_pd8, hd_ro8, hu8_fr⟩ :=
    dpGen_run codeAt_vfDp (s := u7) (descAddr := 0xfff9c8) (retPC := 0x37e0#64)
      rfl hu7_20 rfl rfl (by decide) (by decide) (by decide) hd_dp7 hscr7
  -- Step 12: RankBoot.sg_install (24,367 steps) at 0x37e0 -> pc = 0x39b4
  have hd_rk8 : DataAt RankBoot.sgCompact 0xfffb20 u8 := by
    have hd_rk7 := keep_dataAt hd_rk0 hfr_pre (by rw [RankBoot.sgCompact_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
    exact keep_dataAt hd_rk7 hu8_fr (by rw [RankBoot.sgCompact_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> decide)
  obtain ⟨u9, st11, hu9_pc, hd_fix9, hu9_fr⟩ :=
    RankBoot.sg_install codeAt_vfRank hu8_pc hd_rk8
  -- Step 13: vfJumpExit (1 step at 0x39b4 -> 0x298c) + vfExit (4 steps at 0x298c -> VF_PC_unpack_sig)
  let u9b := vfJumpExitBlock.res.toState u9
  have st12 : Steps verifyImage u9 1 1 u9b := symRun_sound vfJumpExitBlock codeAt_vfJumpExit u9 hu9_pc trivial
  have hu9b_mem : ∀ a, u9b.getMem a = u9.getMem a := SymState.memEq_of_nil rfl u9 _
  let t := vfExitBlock.res.toState u9b
  have st13 : Steps verifyImage u9b 4 4 t := symRun_sound vfExitBlock codeAt_vfExit u9b rfl trivial
  have ht_mem : ∀ a, t.getMem a = u9.getMem a := fun a => (SymState.memEq_of_nil rfl u9b _ a).trans (hu9b_mem a)
  -- Overall frame from s0 to t: only wrote [0xfe0600, 0x1000000)
  have hfr_all : MemEqOutside [(0xfe0600, 0x1000000)] s0 t := by
    intro a ha
    have hout := ha (0xfe0600, 0x1000000) (List.mem_cons_self ..)
    exact (ht_mem a).trans ((hu9_fr a (by simp; omega)).trans ((hu8_fr a (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> omega)).trans
      (hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega))))
  -- Reconstruct PairedDisk.pool at 0xfe9cc0 and RodataAt at 0xff3c90
  have hmd_len : PairedDisk.metadata.length = 32 := by rw [PairedDisk.metadata, wordsLE_length]; rfl
  have hlc_len : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := by
    rw [List.length_append, PairedDisk.literals, PairedDisk.constants, wordsLE_length, wordsLE_length]; rfl
  have hdm_len : (PairedDisk.dataBytes ++ PairedDisk.metadata).length = 2080 := by
    rw [List.length_append, PairedDisk.dataBytes_length, hmd_len]
  have hd_db3 : DataAt PairedDisk.dataBytes 0xfe9cc0 u3 :=
    keep_dataAt (fun i hi => (hu2b_mem _).trans (hd_db2 i hi)) hu3_fr (by rw [PairedDisk.dataBytes_length]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [PairedDisk.dataBytes_length]; decide)
  have hd_md3 : DataAt PairedDisk.metadata 0xfea4c0 u3 := by
    have hs2 : DataAt PairedDisk.metadata 0xfff4d0 u2b := fun i hi =>
      (hu2b_mem _).trans ((hu2_fr _ (by rw [hmd_len] at hi; simp; omega)).trans ((hu1_mem _).trans (hd_md0 i hi)))
    exact copied_dataAt (by rw [hmd_len]) hs2 hu3_cp
  have hd_dm3 : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 u3 :=
    joinData hd_db3 hd_md3 (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
  have hd_dm_t : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 t := by
    have h4 := keep_dataAt (fun i hi => (hu3b_mem _).trans (hd_dm3 i hi)) hu4_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    have h5 := keep_dataAt (fun i hi => (hu4b_mem _).trans (h4 i hi)) hu5_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    have h6 := keep_dataAt (fun i hi => (hu5b_mem _).trans (h5 i hi)) hu6_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    have h8 := keep_dataAt (fun i hi => (hu7_mem _).trans (h6 i hi)) hu8_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [hdm_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_blk_t : DataAt PairedDisk.block 0xfea4e0 t := by
    have h9 := keep_dataAt hd_pd8 hu9_fr (by rw [PairedDisk.block_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [PairedDisk.block_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_lc4 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 u4 := by
    have hs3 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xfff4f0 u3b := fun i hi =>
      (hu3b_mem _).trans ((hu3_fr _ (by rw [hlc_len] at hi; simp; omega)).trans ((hu2b_mem _).trans
        ((hu2_fr _ (by rw [hlc_len] at hi; simp; omega)).trans ((hu1_mem _).trans (hd_lc0 i hi)))))
    exact copied_dataAt (by rw [hlc_len]) hs3 hu4_cp
  have hd_lc_t : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 t := by
    have h5 := keep_dataAt (fun i hi => (hu4b_mem _).trans (hd_lc4 i hi)) hu5_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
    have h6 := keep_dataAt (fun i hi => (hu5b_mem _).trans (h5 i hi)) hu6_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
    have h8 := keep_dataAt (fun i hi => (hu7_mem _).trans (h6 i hi)) hu8_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [hlc_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_z984_t : DataAt (List.replicate 984 (0#8)) 0xff2598 t :=
    zero_dataAt (base := 0xff2598) (n := 123) (s := t) (by decide) fun a h1 h2 => by
      rw [ht_mem, hu9_fr a (by simp; omega),
        hu8_fr a (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> omega),
        hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)]
      exact hzero0 a (by omega) (by unfold packedBase; omega)
  have hd_pool_t : DataAt PairedDisk.pool diskBase t := by
    have hpool_eq : PairedDisk.pool =
        (PairedDisk.dataBytes ++ PairedDisk.metadata) ++
        (PairedDisk.block ++ ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8))) := by
      simp [PairedDisk.pool, PairedDisk.tables, List.append_assoc]
    rw [hpool_eq]
    have htail1 := joinData hd_lc_t hd_z984_t (by rw [hlc_len]) (by rw [hlc_len])
    have htail2 := joinData hd_blk_t htail1 (by rw [PairedDisk.block_len]) (by rw [PairedDisk.block_len])
    exact joinData hd_dm_t htail2 (by rw [hdm_len]) (by rw [hdm_len])
  have hd_fl6 : DataAt DpBoot.folds 0xff3c90 u6 := by
    rw [folds_eq_parts]
    have hev6 : DataAt vfFoldEvenBytes 0xff42a0 u6 :=
      keep_dataAt (fun i hi => (hu5b_mem _).trans (hd_even5 i hi)) hu6_fr (by rw [vfFoldEvenBytes_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [vfFoldEvenBytes_len]; decide)
    exact joinData hd_odd6 hev6 (by rw [vfFoldOddBytes_len]) (by rw [vfFoldOddBytes_len])
  have hd_fl_t : DataAt DpBoot.folds 0xff3c90 t := by
    have h8 := keep_dataAt (fun i hi => (hu7_mem _).trans (hd_fl6 i hi)) hu8_fr (by rw [DpBoot.folds_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [DpBoot.folds_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [DpBoot.folds_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.folds_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_tab_t : DataAt DpBoot.tables 0xff4a40 t := by
    have h9 := keep_dataAt hd_ro8 hu9_fr (by rw [DpBoot.table_bytes]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.table_bytes]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_fix_t : DataAt DpBoot.fixedTail 0xffcf70 t := fun i hi => (ht_mem _).trans (hd_fix9 i hi)
  have hro_t : RodataAt t := by
    change DataAt verifyData RO_FOLD_ODD t
    rw [DpBoot.original]
    have hft := joinData hd_fl_t hd_tab_t (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len])
    exact joinData hft hd_fix_t (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
  have htot : Steps verifyImage s0 105625 105625 t := by
    have hc0 : copySteps 4 = 29 := by decide
    have hc1 : copySteps 6 = 41 := by decide
    exact Steps.of_eq
      (((((((((((((((st0.trans st1).trans st2).trans st3a).trans st3j).trans st3b).trans st4a).trans st4j).trans st4b).trans st5).trans st6).trans st7).trans st8).trans st9).trans st10).trans st11 |>.trans st12 |>.trans st13)
      (by rw [hc0, hc1]) (by rw [hc0, hc1])
  have hpk_t : PkInMem t pk := by
    refine ⟨(hfr_all 32#64 (by decide)).trans hpk0.1, (hfr_all 40#64 (by decide)).trans hpk0.2⟩
  have hmsg_t : MsgInMem t msg := fun i hi =>
    (hfr_all _ (by simp; omega)).trans (hmsg0 i hi)
  have hsig_t : readBuffer t 80 2753 = sig := by
    refine Eq.trans ?_ hsig0
    unfold readBuffer
    apply congrArg (BitVec.ofNat (8 * 2753))
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfr_all.getByte (by decide)]
    intro rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    subst hrng
    have hj' := Finset.mem_range.mp hj
    rw [bv_ofNat_toNat_of_lt (by omega)]
    left; omega
  have hzero_t : ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := fun a lo hi =>
    (hfr_all a (by simp; omega)).trans (hzero0 a lo (by unfold packedBase; omega))
  exact ⟨t, htot, rfl, rfl, rfl, hpk_t, hmsg_t, hsig_t, hro_t, hd_pool_t, hzero_t⟩

end Survive
end ShrincsGolfCandidate.S2769.Machine
