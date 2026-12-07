import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

/-!
# `M167_2832` L3 WOTS+C Leaf Skip Proof (`SgHtLeafSkipProof.lean`)

Proves `htLeafSkip_spec` (`CODE_ht_leaf_skip`, 101 insns at `SG_PC_ht_leaf_skip = 0x2b70`),
matching `Scheme.htLeafSkipM skSeed 3 0 lf digs` for L3 signing (`L = 22, W = 43, nPairs = 11`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Reusable Symbolic Helpers -/

theorem sg_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec])

theorem sg_bv_add_ne (x a b : Word) (h : a ≠ b) : x + a ≠ x + b := by
  intro heq; apply h; have := congrArg (· - x) heq
  simpa [BitVec.add_comm x] using this

theorem sg_sh_1  : (1#64  : Word).toNat % 64 = 1  := rfl
theorem sg_sh_3  : (3#64  : Word).toNat % 64 = 3  := rfl
theorem sg_sh_5  : (5#64  : Word).toNat % 64 = 5  := rfl
theorem sg_sh_12 : (12#64 : Word).toNat % 64 = 12 := rfl
theorem sg_sh_16 : (16#64 : Word).toNat % 64 = 16 := rfl
theorem sg_sh_28 : (28#64 : Word).toNat % 64 = 28 := rfl

theorem sg_writeHash_memEqOutside (s : MachineState) (ans : BitVec 256) (h12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1000, 0x1060)] s (writeHash s ans) := fun a ha => by
  have h0 := ha (0x1000, 0x1060) (List.mem_cons_self ..)
  exact writeHash_getMem_ne s ans a
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    (by rw [h12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)

/-! ### Code Bundle & Symbolic Basic Blocks -/

structure HtLeafSkipCode (image : Image) : Prop where
  rc  : CodeAt image SG_PC_run_chain CODE_run_chain
  hls : CodeAt image SG_PC_ht_leaf_skip CODE_ht_leaf_skip

theorem htLeafSkipCode_SG : HtLeafSkipCode signImage :=
  ⟨codeAt_SG_run_chain, codeAt_SG_ht_leaf_skip⟩

private def hlsProA  : List (BitVec 32) := CODE_ht_leaf_skip.take 5
private def hlsProB  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 5).take 6
private def hlsPrf   : List (BitVec 32) := (CODE_ht_leaf_skip.drop 11).take 22
private def hlsC0Pre : List (BitVec 32) := (CODE_ht_leaf_skip.drop 34).take 21
private def hlsC0St  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 56).take 7
private def hlsC1Pre : List (BitVec 32) := (CODE_ht_leaf_skip.drop 63).take 19
private def hlsC1St  : List (BitVec 32) := (CODE_ht_leaf_skip.drop 83).take 9
private def hlsEp    : List (BitVec 32) := (CODE_ht_leaf_skip.drop 92).take 8

shrincs_block hlsProASym  := symRun {} hlsProA  0x1000#64 8
shrincs_block hlsProBSym  := symRun {} hlsProB  0x1000#64 10
shrincs_block hlsPrfSym   := symRun {} hlsPrf   0x1000#64 26
shrincs_block hlsC0PreSym := symRun {} hlsC0Pre 0x1000#64 26
shrincs_block hlsC0StSym  := symRun {} hlsC0St  0x1000#64 10
shrincs_block hlsC1PreSym := symRun {} hlsC1Pre 0x1000#64 24
shrincs_block hlsC1StSym  := symRun {} hlsC1St  0x1000#64 12
shrincs_block hlsEpSym    := symRun {} hlsEp    0x1000#64 12

private theorem hlsIndepProA  : allPcIndep hlsProA  = true := rfl
private theorem hlsIndepProB  : allPcIndep hlsProB  = true := rfl
private theorem hlsIndepPrf   : allPcIndep hlsPrf   = true := rfl
private theorem hlsIndepC0Pre : allPcIndep hlsC0Pre = true := rfl
private theorem hlsIndepC0St  : allPcIndep hlsC0St  = true := rfl
private theorem hlsIndepC1Pre : allPcIndep hlsC1Pre = true := rfl
private theorem hlsIndepC1St  : allPcIndep hlsC1St  = true := rfl
private theorem hlsIndepEp    : allPcIndep hlsEp    = true := rfl

private def hlsLoopClob : List Reg := .x9 :: .x19 :: .x20 :: .x21 :: callerClob

private theorem hlsPresProA  : regFilePreserved [.x2] hlsProASym.res.st.regs = true := rfl
private theorem hlsPresProB  : regFilePreserved [.x8, .x9, .x18] hlsProBSym.res.st.regs = true := rfl
private theorem hlsPresPrf   : regFilePreserved callerClob hlsPrfSym.res.st.regs = true := rfl
private theorem hlsPresC0Pre : regFilePreserved (.x19 :: .x20 :: .x21 :: callerClob) hlsC0PreSym.res.st.regs = true := rfl
private theorem hlsPresC0St  : regFilePreserved [.x5, .x6] hlsC0StSym.res.st.regs = true := rfl
private theorem hlsPresC1Pre : regFilePreserved (.x21 :: callerClob) hlsC1PreSym.res.st.regs = true := rfl
private theorem hlsPresC1St  : regFilePreserved [.x5, .x6, .x9] hlsC1StSym.res.st.regs = true := rfl
private theorem hlsPresEp    : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] hlsEpSym.res.st.regs = true := rfl

private theorem hlsMemC0Pre : hlsC0PreSym.res.st.mem = [] := rfl
private theorem hlsMemC1Pre : hlsC1PreSym.res.st.mem = [] := rfl
private theorem hlsMemEp    : hlsEpSym.res.st.mem = [] := rfl

/-- Memory ranges written by `ht_leaf_skip`: `HBUF/HOUT`, `ADDR_SG_CHAINS[0..21]`, and 64 B stack frame. -/
def hlsRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x5c800, 0x5cac0), (sp.toNat - 64, sp.toNat)]

/-! ### BitVec & Arithmetic Helpers -/

private theorem bv_sub42 (d : Nat) (hd : d ≤ 42) :
    42#64 - BitVec.ofNat 64 d = BitVec.ofNat 64 (42 - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (42#64 : Word).toNat = 42 from rfl,
    bv_ofNat_toNat_of_lt (by omega : d < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 42 - d < 2 ^ 64)]
  omega

private theorem bv_wotsDigs_addr (ch : Nat) (hch : ch < 22) :
    (BitVec.ofNat 64 ch <<< 3) + 0x1260#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch) := by
  rw [BitVec.add_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_sgChains_off (ch off : Nat) (_hch : ch < 22) (_hoff : off ≤ 16) :
    (BitVec.ofNat 64 ch <<< 5) + BitVec.ofNat 64 (0x5c800 + off) =
      ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_SG_CHAINS, Nat.shiftLeft_eq]; omega

private theorem bv_sgChains_0 (ch : Nat) (hch : ch < 22) :
    (BitVec.ofNat 64 ch <<< 5) + 0x5c800#64 = ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) := by
  simpa using bv_sgChains_off ch 0 hch (by omega)

private theorem bv_sgChains_toNat (ch off : Nat) (hch : ch < 22) (hoff : off ≤ 16) :
    (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * ch) + BitVec.ofNat 64 off).toNat = 0x5c800 + 32 * ch + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega

private theorem bv_wotsDigs_toNat (ch : Nat) (hch : ch < 22) :
    (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * ch)).toNat = 0x1260 + 8 * ch := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WOTS_DIGS]; omega

private theorem hls_packHdr0_prf3 (lf pair : Nat) (hlf : lf < 512) (hp : pair < 11) :
    ((0x3001#64 ||| (BitVec.ofNat 64 lf <<< 16)) ||| (BitVec.ofNat 64 pair <<< 28)) =
      packHdr0 TAG_PRF 0 3 lf pair 0 0 := by
  have h := packHdr0_prfHt 3 lf pair (by decide) (by omega) (by omega)
  simpa [show (1#64 ||| (BitVec.ofNat 64 3 <<< 12) : Word) = 0x3001#64 from by decide] using h

private theorem hls_packHdr0_f3 (lf ch : Nat) (hlf : lf < 512) (hch : ch < 22) :
    ((0x3000#64 ||| (BitVec.ofNat 64 lf <<< 16)) ||| (BitVec.ofNat 64 ch <<< 28)) =
      packHdr0 0 KIND_F_HT 3 lf ch 0 0 := by
  have h := packHdr0_fHt 3 lf ch (by decide) (by omega) (by omega)
  simpa [show (BitVec.ofNat 64 3 <<< 12 : Word) = 0x3000#64 from by decide] using h

private theorem sgChains_append_one {s : MachineState} {xs : List Node} {nd : Node}
    (hxs : SgChainsInMem s xs) (hnd : NodeAt s (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * xs.length)) nd) :
    SgChainsInMem s (xs ++ [nd]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact hxs j hlt
  · have hjeq : j = xs.length := by omega
    subst hjeq
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    simpa using hnd

private theorem sgChains_of_memEq {s t : MachineState} {xs : List Node} {ranges : List (Nat × Nat)}
    (hxs : SgChainsInMem s xs) (hm : MemEqOutside ranges s t) (hlen : xs.length ≤ 22)
    (hout : ∀ j < xs.length, ∀ r ∈ ranges,
      0x5c800 + 32 * j + 16 < r.1 ∨ r.2 ≤ 0x5c800 + 32 * j) :
    SgChainsInMem t xs := fun j hj => by
  have hnd := hxs j hj
  have h0 : (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j)).toNat = 0x5c800 + 32 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega
  have h8 := bv_sgChains_toNat j 8 (by omega) (by omega)
  have h16 := bv_sgChains_toNat j 16 (by omega) (by omega)
  exact hnd.of_memEqOutside hm
    (fun r hr => by have := hout j hj r hr; rw [h0]; omega)
    (fun r hr => by have := hout j hj r hr; rw [h8]; omega)
    (fun r hr => by have := hout j hj r hr; rw [h16]; omega)

private theorem hls_sp64_off (sp : Word) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (off : Nat) (hoff : off ≤ 56) :
    (sp + 0xffffffffffffffc0#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have hsp' : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64) :=
    bv_add_neg_const sp 0xffffffffffffffc0#64 64 hspHi (by omega) (by decide)
  rw [hsp', BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ### Pair Loop Invariant (`11..91`) -/

private theorem hls_loop_spec {image : Image} (hc : HtLeafSkipCode image)
    (skSeed : BitVec 128) (lf : Nat) (digs : WotsDigits)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat digs c ≤ 42) :
    ∀ (rem : Nat) (midsAcc : List Node),
      rem ≤ 11 → midsAcc.length = 2 * (11 - rem) →
      ∀ (s : MachineState),
        s.pc = SG_PC_ht_leaf_skip + (if rem = 0 then 0x170#64 else 0x2c#64) →
        SkSeedInMem s skSeed →
        WotsDigsInMem s digs 22 →
        SgChainsInMem s midsAcc.reverse →
        s.getReg .x8 = BitVec.ofNat 64 lf →
        s.getReg .x9 = BitVec.ofNat 64 (11 - rem) →
        s.getReg .x18 = 11#64 →
        SimRun image s (htLeafSkipPairsM skSeed 3 0 lf 11 digs rem midsAcc) (rem * 1760)
          (fun t res c =>
            t.pc = SG_PC_ht_leaf_skip + 0x170#64 ∧
            res.length = 22 ∧
            SgChainsInMem t res ∧
            RegsPreserved hlsLoopClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * (11 - rem), 0x5cac0)] s t ∧
            c.steps ≤ rem * 1760 ∧
            c.cycles ≤ rem * (1960 + 85 * ORACLE_QUERY_RISCV_CYCLES)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_leaf_skip
  intro rem
  induction rem with
  | zero =>
    intro midsAcc _ hlen s hpc _ _ hch _ _ _
    simp only [Nat.sub_zero, ↓reduceIte, Nat.zero_mul] at hpc hlen ⊢
    exact (SimRun.of_steps_val midsAcc.reverse (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, by simp [hlen], hch, fun _ _ => rfl, fun _ _ => rfl, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro midsAcc hrem hlen s hpc hsk hdigs hch h8 h9 h18
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set pair := 11 - (rem' + 1)
    have hpair11 : pair < 11 := by omega
    have hc0_lt : 2 * pair < 22 := by omega
    have hc1_lt : 2 * pair + 1 < 22 := by omega
    -- 1. PRF setup (`11..32`, 22 insns) + ecall (`33`)
    have hstPrf := symRun_reloc hlsPrfSym hlsIndepPrf (CodeAt.sub hc.hls 11 22 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, hlsPrfSym.res, Oblig.holds, Addr.eval, E.eval])
    set s1 := hlsPrfSym.res.st.toState s (hlsPrfSym.res.pc.eval s + ((base + 0x2c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x84#64 := by
      rw [SymState.toState_pc]; dsimp only [hlsPrfSym.res, E.eval]
      exact bv_reloc_off base 0x2c#64 0x1058#64 0x84#64 (by decide)
    have hs1pr : RegsPreserved callerClob s s1 := regsPreserved_of_sym hlsPresPrf s _
    have hs1m : MemEqOutside [(0x1000, 0x1060)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsPrfSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this
        have h0 := ha (0x1000, 0x1060) (List.mem_cons_self ..); omega)
    have hs1_5 : s1.getReg .x5 = 0#64 := by rw [SymState.toState_getReg]; rfl
    have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [SymState.toState_getReg]; rfl
    have hs1_11 : s1.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
    have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by rw [SymState.toState_getReg]; rfl
    have hf_ec : fetch image s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at hc.hls 33 0x00000073#32 rfl s1 (by rw [hs1pc]), decode_ecall]
    have hv_ec : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq_ec : hashInput s1 = wirePrfHt 3 0 lf pair skSeed := by
      unfold wirePrfHt wirePrf
      apply hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl _ hs1_10 hs1_11 (by decide) (by decide)
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
        dsimp only [E.eval, BinOp.eval]
        rw [sg_sh_16, sg_sh_28, h8, h9]; exact hls_packHdr0_prf3 lf pair hlf hpair11
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]; rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
        dsimp only [E.eval]; exact hsk.1
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (3 : Nat) ≠ 0 from by decide, show (3 : Nat) ≠ 1 from by decide,
          show (3 : Nat) ≠ 2 from by decide, ↓reduceIte]
        dsimp only [E.eval]; exact hsk.2
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (4 : Nat) ≠ 0 from by decide, show (4 : Nat) ≠ 1 from by decide,
          show (4 : Nat) ≠ 2 from by decide, show (4 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (5 : Nat) ≠ 0 from by decide, show (5 : Nat) ≠ 1 from by decide,
          show (5 : Nat) ≠ 2 from by decide, show (5 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (6 : Nat) ≠ 0 from by decide, show (6 : Nat) ≠ 1 from by decide,
          show (6 : Nat) ≠ 2 from by decide, show (6 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide, SymState.toState_getMem]
        dsimp only [hlsPrfSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, show (7 : Nat) ≠ 0 from by decide, show (7 : Nat) ≠ 1 from by decide,
          show (7 : Nat) ≠ 2 from by decide, show (7 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
    have hhash := SimRun.steps_then hstPrf (SimRun.of_hash hf_ec hs1_5 hv_ec hq_ec)
    -- Unfold `htLeafSkipPairsM`
    have hskipEq : htLeafSkipPairsM skSeed 3 0 lf 11 digs (rem' + 1) midsAcc =
      (do let prf ← hQuery (wirePrfHt 3 0 lf pair skSeed)
          let m0 ← htChainM 3 0 lf (2 * pair) 0 (42 - wotsNat digs (2 * pair)) (seedNode (prf.extractLsb' 0 128))
          let m1 ← htChainM 3 0 lf (2 * pair + 1) 0 (42 - wotsNat digs (2 * pair + 1)) (seedNode (prf.extractLsb' 128 128))
          htLeafSkipPairsM skSeed 3 0 lf 11 digs rem' (m1 :: m0 :: midsAcc)) := by
      simp only [htLeafSkipPairsM, show htL 3 = 22 from rfl, show htW 3 - 1 = 42 from rfl,
        show 11 - (rem' + 1) = pair from rfl, hc0_lt, hc1_lt, ↓reduceIte, bind_assoc, pure_bind]
    rw [hskipEq]
    have hbindPrf := hhash.bind
      (ideal₂ := fun prf => do
        let m0 ← htChainM 3 0 lf (2 * pair) 0 (42 - wotsNat digs (2 * pair)) (seedNode (prf.extractLsb' 0 128))
        let m1 ← htChainM 3 0 lf (2 * pair + 1) 0 (42 - wotsNat digs (2 * pair + 1)) (seedNode (prf.extractLsb' 128 128))
        htLeafSkipPairsM skSeed 3 0 lf 11 digs rem' (m1 :: m0 :: midsAcc))
      (m₂ := 1735 + rem' * 1760)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x170#64 ∧
        res.length = 22 ∧
        SgChainsInMem t res ∧
        RegsPreserved hlsLoopClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * pair, 0x5cac0)] s t ∧
        c2.steps ≤ 1735 + rem' * 1760 ∧
        c2.cycles ≤ 1935 + 84 * ORACLE_QUERY_RISCV_CYCLES + rem' * (1960 + 85 * ORACLE_QUERY_RISCV_CYCLES))
      (fun s2 prf _ hP2 _ => by
        obtain ⟨c2', ⟨hs2eq, _⟩, _, rfl⟩ := hP2
        subst hs2eq
        have hs2pc : (writeHash s1 prf).pc = base + 0x88#64 := by
          rw [writeHash_pc, hs1pc]; decide
        have hs2_8 : (writeHash s1 prf).getReg .x8 = BitVec.ofNat 64 lf := by
          rw [writeHash_getReg, hs1pr .x8 (by decide), h8]
        have hs2_9 : (writeHash s1 prf).getReg .x9 = BitVec.ofNat 64 pair := by
          rw [writeHash_getReg, hs1pr .x9 (by decide), h9]
        have hs2_12 : (writeHash s1 prf).getReg .x12 = ADDR_HOUT := by
          rw [writeHash_getReg]; exact hs1_12
        have hs2m_s : MemEqOutside [(0x1000, 0x1060)] s (writeHash s1 prf) :=
          hs1m.trans (sg_writeHash_memEqOutside s1 prf hs1_12)
        obtain ⟨hw0, hw8, hw16, hw24⟩ := writeHash_getMem_words s1 prf
        rw [hs1_12] at hw0 hw8 hw16 hw24
        have hs2_digs : WotsDigsInMem (writeHash s1 prf) digs 22 :=
          hdigs.of_memEqOutside hs2m_s (fun c hc' r hr => by
            simp at hr; subst hr; right; rw [bv_wotsDigs_toNat c hc']; omega)
        have h2p_eq : BitVec.ofNat 64 pair <<< 1 = BitVec.ofNat 64 (2 * pair) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hwd0_eq : (BitVec.ofNat 64 (2 * pair) <<< 3) + 0x1260#64 =
            ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (2 * pair)) := bv_wotsDigs_addr (2 * pair) hc0_lt
        -- 2. c0 setup (`34..54`, 21 insns) + jal `run_chain` (`55`)
        have hblkC0 := symRun_reloc hlsC0PreSym hlsIndepC0Pre (CodeAt.sub hc.hls 34 21 (by decide)) (writeHash s1 prf) hs2pc
          (by dsimp only [Result.obligs, Oblig.all, hlsC0PreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [sg_sh_1, sg_sh_3, hs2_9, hs2_12, h2p_eq, hwd0_eq]
              refine ⟨bgsAccessValid8 (by rw [bv_wotsDigs_toNat (2 * pair) hc0_lt]; omega)
                                      (by rw [bv_wotsDigs_toNat (2 * pair) hc0_lt]; omega),
                      by decide, by decide, by decide, by decide⟩)
        set s3 := hlsC0PreSym.res.st.toState (writeHash s1 prf)
          (hlsC0PreSym.res.pc.eval (writeHash s1 prf) + ((base + 0x88#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0xdc#64 := by
          rw [SymState.toState_pc]; dsimp only [hlsC0PreSym.res, E.eval]
          exact bv_reloc_off base 0x88#64 0x1054#64 0xdc#64 (by decide)
        have hs3pr2 : RegsPreserved (.x19 :: .x20 :: .x21 :: callerClob) (writeHash s1 prf) s3 :=
          regsPreserved_of_sym hlsPresC0Pre (writeHash s1 prf) _
        have hs3m2 : MemEqOutside [] (writeHash s1 prf) s3 := memEqOutside_of_sym_empty hlsMemC0Pre _ _
        have hjal0 := sg_jal hc.hls 55 0xf40fe0ef#32 0x1fe740#21 rfl rfl s3 hs3pc
        set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1fe740#21)
        have hs4pc : s4.pc = SG_PC_run_chain := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
        have hs4_ra : s4.getReg .x1 = base + 0xe0#64 := by
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
        obtain ⟨hs0_0, hs0_1, hs0_2⟩ := seedNode_extract256_lo prf
        obtain ⟨hs1_0, hs1_1, hs1_2⟩ := seedNode_extract256_hi prf
        have hwd0_mem := hs2_digs (2 * pair) hc0_lt
        have hd0_le : wotsNat digs (2 * pair) ≤ 42 := hdigB (2 * pair) hc0_lt
        have hrc0 := runChain_spec hc.rc s4 hs4pc KIND_F_HT 3 lf (2 * pair) 0 0 (42 - wotsNat digs (2 * pair)) true
          (seedNode (prf.extractLsb' 0 128)) (by omega)
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, Addr.eval]
              rw [hs2_12, hw0, hs0_0])
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [hs2_12, hw8, hs0_1])
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval]; rw [hs0_2])
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [sg_sh_1, sg_sh_16, sg_sh_28, hs2_8, hs2_9, h2p_eq]; exact hls_packHdr0_f3 lf (2 * pair) hlf hc0_lt)
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; rfl)
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; rfl)
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
              rw [sg_sh_1, sg_sh_3, hs2_9, h2p_eq, hwd0_eq, hwd0_mem]; exact bv_sub42 _ hd0_le)
          (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                SymState.toState_getReg]; rfl)
        rw [chainIdeal_eq_htChainM] at hrc0
        have hs3_19 : s3.getReg .x19 = nodeLo0 (seedNode (prf.extractLsb' 128 128)) := by
          rw [SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [hs2_12, hw16, hs1_0]
        have hs3_20 : s3.getReg .x20 = nodeLo1 (seedNode (prf.extractLsb' 128 128)) := by
          rw [SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [hs2_12, hw24, hs1_1]
        have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (2 * pair) := by
          rw [SymState.toState_getReg]; dsimp only [hlsC0PreSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sg_sh_1, hs2_9, h2p_eq]
        have hrunC0 := SimRun.steps_then (hblkC0.trans hjal0) hrc0
        have hbindC0 := hrunC0.bind
          (ideal₂ := fun m0 => do
            let m1 ← htChainM 3 0 lf (2 * pair + 1) 0 (42 - wotsNat digs (2 * pair + 1)) (seedNode (prf.extractLsb' 128 128))
            htLeafSkipPairsM skSeed 3 0 lf 11 digs rem' (m1 :: m0 :: midsAcc))
          (m₂ := 860 + rem' * 1760)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = base + 0x170#64 ∧
            res.length = 22 ∧
            SgChainsInMem t res ∧
            RegsPreserved hlsLoopClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * pair, 0x5cac0)] s t ∧
            c2.steps ≤ 860 + rem' * 1760 ∧
            c2.cycles ≤ 960 + 42 * ORACLE_QUERY_RISCV_CYCLES + rem' * (1960 + 85 * ORACLE_QUERY_RISCV_CYCLES))
          (fun s5 m0 _ hP5 _ => by
            obtain ⟨c5', ⟨hs5pc, hm0_0, hm0_1, hm0_2, hs5pr4, hs5m4, _, _, _, _⟩, _, rfl⟩ := hP5
            have hs5pc' : s5.pc = base + 0xe0#64 := by rw [hs5pc, hs4_ra]; decide
            have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (2 * pair) := by
              rw [hs5pr4 .x21 (by decide)]; dsimp only [s4]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_21]
            have hch0_0 := bv_sgChains_0 (2 * pair) hc0_lt
            have hch0_8 := bv_sgChains_off (2 * pair) 8 hc0_lt (by omega)
            have hch0_16 := bv_sgChains_off (2 * pair) 16 hc0_lt (by omega)
            -- 3. Store m0 (`56..62`, 7 insns) + c1 setup (`63..81`, 19 insns) + jal `run_chain` (`82`)
            have hblkSt0 := symRun_reloc hlsC0StSym hlsIndepC0St (CodeAt.sub hc.hls 56 7 (by decide)) s5 hs5pc'
              (by dsimp only [Result.obligs, Oblig.all, hlsC0StSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
                  rw [sg_sh_5, hs5_21, hch0_16, hch0_8, hch0_0]
                  refine ⟨bgsAccessValid8 (by rw [bv_sgChains_toNat (2 * pair) 16 hc0_lt (by omega)]; omega)
                                          (by rw [bv_sgChains_toNat (2 * pair) 16 hc0_lt (by omega)]; omega),
                          bgsAccessValid8 (by rw [bv_sgChains_toNat (2 * pair) 8 hc0_lt (by omega)]; omega)
                                          (by rw [bv_sgChains_toNat (2 * pair) 8 hc0_lt (by omega)]; omega),
                          bgsAccessValid8 (by rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair))).toNat = 0x5c800 + 32 * (2 * pair) by
                                                    simpa using bv_sgChains_toNat (2 * pair) 0 hc0_lt (by omega)]; omega)
                                          (by rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair))).toNat = 0x5c800 + 32 * (2 * pair) by
                                                    simpa using bv_sgChains_toNat (2 * pair) 0 hc0_lt (by omega)]; omega)⟩)
            set s6 := hlsC0StSym.res.st.toState s5 (hlsC0StSym.res.pc.eval s5 + ((base + 0xe0#64) - 0x1000#64))
            have hs6pc : s6.pc = base + 0xfc#64 := by
              rw [SymState.toState_pc]; dsimp only [hlsC0StSym.res, E.eval]
              exact bv_reloc_off base 0xe0#64 0x101c#64 0xfc#64 (by decide)
            have hs6pr5 : RegsPreserved [.x5, .x6] s5 s6 := regsPreserved_of_sym hlsPresC0St s5 _
            have hs6m5 : MemEqOutside [(0x5c800 + 64 * pair, 0x5c800 + 64 * pair + 24)] s5 s6 := by
              apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsC0StSym.res] at hkv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl <;> (
                dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21]
                (first | rw [hch0_16] | rw [hch0_8] | rw [hch0_0]); intro heq; subst heq
                rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                  dsimp only at h
                  (first | rw [bv_sgChains_toNat (2 * pair) 16 hc0_lt (by omega)] at h
                         | rw [bv_sgChains_toNat (2 * pair) 8 hc0_lt (by omega)] at h
                         | rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair))).toNat = 0x5c800 + 32 * (2 * pair) by
                                 simpa using bv_sgChains_toNat (2 * pair) 0 hc0_lt (by omega)] at h)
                  omega))
            have hs5m_s : MemEqOutside [(0x1000, 0x1060)] s s5 := fun a ha => by
              rw [hs5m4 a ha]; dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                hs3m2 a (by simp), hs2m_s a ha]
            have hs6m_s : MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * pair, 0x5c800 + 64 * pair + 24)] s s6 :=
              (hs5m_s.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
                (hs6m5.sgWeaken (by intro r hr; simp at hr; subst hr
                                    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
            have hs6_m0 : NodeAt s6 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair))) m0 := by
              have hne := sg_bv_add_ne (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair)))
              refine ⟨?_, ?_, ?_⟩
              · rw [SymState.toState_getMem]; dsimp only [hlsC0StSym.res]
                rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_16]
                                          have h := hne 0#64 16#64 (by decide); simpa using h),
                    sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_8]
                                          have h := hne 0#64 8#64 (by decide); simpa using h),
                    sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_0])]
                exact hm0_0
              · rw [SymState.toState_getMem]; dsimp only [hlsC0StSym.res]
                rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_16]
                                          exact hne 8#64 16#64 (by decide)),
                    sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_8])]
                exact hm0_1
              · rw [SymState.toState_getMem]; dsimp only [hlsC0StSym.res]
                rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs5_21, hch0_16])]
                exact hm0_2
            have hs6_ch : SgChainsInMem s6 (m0 :: midsAcc).reverse := by
              rw [List.reverse_cons]
              have hold := sgChains_of_memEq hch hs6m_s (by simp [hlen]; omega) (fun j hj r hr => by
                simp only [List.length_reverse] at hj
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> omega)
              exact sgChains_append_one hold (by simpa [hlen] using hs6_m0)
            have hs6_digs : WotsDigsInMem s6 digs 22 :=
              hdigs.of_memEqOutside hs6m_s (fun c hc' r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> (rw [bv_wotsDigs_toNat c hc']; omega))
            have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 lf := by
              rw [hs6pr5 .x8 (by simp), hs5pr4 .x8 (by decide)]; dsimp only [s4]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hs3pr2 .x8 (by decide), hs2_8]
            have hs6_19 : s6.getReg .x19 = nodeLo0 (seedNode (prf.extractLsb' 128 128)) := by
              rw [hs6pr5 .x19 (by simp), hs5pr4 .x19 (by decide)]; dsimp only [s4]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_19]
            have hs6_20 : s6.getReg .x20 = nodeLo1 (seedNode (prf.extractLsb' 128 128)) := by
              rw [hs6pr5 .x20 (by simp), hs5pr4 .x20 (by decide)]; dsimp only [s4]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_20]
            have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 (2 * pair) := (hs6pr5 .x21 (by simp)).trans hs5_21
            have hc1_bv : BitVec.ofNat 64 (2 * pair) + 1#64 = BitVec.ofNat 64 (2 * pair + 1) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hwd1_eq : (BitVec.ofNat 64 (2 * pair + 1) <<< 3) + 0x1260#64 =
                ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (2 * pair + 1)) := bv_wotsDigs_addr (2 * pair + 1) hc1_lt
            have hblkC1 := symRun_reloc hlsC1PreSym hlsIndepC1Pre (CodeAt.sub hc.hls 63 19 (by decide)) s6 hs6pc
              (by dsimp only [Result.obligs, Oblig.all, hlsC1PreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
                  rw [sg_sh_3, hs6_21, hc1_bv, hwd1_eq]
                  exact bgsAccessValid8 (by rw [bv_wotsDigs_toNat (2 * pair + 1) hc1_lt]; omega)
                                        (by rw [bv_wotsDigs_toNat (2 * pair + 1) hc1_lt]; omega))
            set s7 := hlsC1PreSym.res.st.toState s6 (hlsC1PreSym.res.pc.eval s6 + ((base + 0xfc#64) - 0x1000#64))
            have hs7pc : s7.pc = base + 0x148#64 := by
              rw [SymState.toState_pc]; dsimp only [hlsC1PreSym.res, E.eval]
              exact bv_reloc_off base 0xfc#64 0x104c#64 0x148#64 (by decide)
            have hs7pr6 : RegsPreserved (.x21 :: callerClob) s6 s7 := regsPreserved_of_sym hlsPresC1Pre s6 _
            have hs7m6 : MemEqOutside [] s6 s7 := memEqOutside_of_sym_empty hlsMemC1Pre s6 _
            have hjal1 := sg_jal hc.hls 82 0xed4fe0ef#32 0x1fe6d4#21 rfl rfl s7 hs7pc
            set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x1fe6d4#21)
            have hs8pc : s8.pc = SG_PC_run_chain := by dsimp only [s8, MachineState.setPC]; rw [hs7pc]; decide
            have hs8_ra : s8.getReg .x1 = base + 0x14c#64 := by
              dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs7pc]; decide
            have hwd1_mem := hs6_digs (2 * pair + 1) hc1_lt
            have hd1_le : wotsNat digs (2 * pair + 1) ≤ 42 := hdigB (2 * pair + 1) hc1_lt
            have hrc1 := runChain_spec hc.rc s8 hs8pc KIND_F_HT 3 lf (2 * pair + 1) 0 0 (42 - wotsNat digs (2 * pair + 1)) true
              (seedNode (prf.extractLsb' 128 128)) (by omega)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval]; exact hs6_19)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval]; exact hs6_20)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval]; rw [hs1_2])
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval, BinOp.eval]
                  rw [sg_sh_16, sg_sh_28, hs6_8, hs6_21, hc1_bv]; exact hls_packHdr0_f3 lf (2 * pair + 1) hlf hc1_lt)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; rfl)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; rfl)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
                  rw [sg_sh_3, hs6_21, hc1_bv, hwd1_eq, hwd1_mem]; exact bv_sub42 _ hd1_le)
              (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    SymState.toState_getReg]; rfl)
            rw [chainIdeal_eq_htChainM] at hrc1
            have hs7_21 : s7.getReg .x21 = BitVec.ofNat 64 (2 * pair + 1) := by
              rw [SymState.toState_getReg]; dsimp only [hlsC1PreSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs6_21, hc1_bv]
            have hrunC1 := SimRun.steps_then ((hblkSt0.trans hblkC1).trans hjal1) hrc1
            have hbindC1 := hrunC1.bind
              (ideal₂ := fun m1 => htLeafSkipPairsM skSeed 3 0 lf 11 digs rem' (m1 :: m0 :: midsAcc))
              (m₂ := 9 + rem' * 1760)
              (P₂ := fun _ _ _ t res c2 =>
                t.pc = base + 0x170#64 ∧
                res.length = 22 ∧
                SgChainsInMem t res ∧
                RegsPreserved hlsLoopClob s t ∧
                MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * pair, 0x5cac0)] s t ∧
                c2.steps ≤ 9 + rem' * 1760 ∧
                c2.cycles ≤ 9 + rem' * (1960 + 85 * ORACLE_QUERY_RISCV_CYCLES))
              (fun s9 m1 _ hP9 _ => by
                obtain ⟨c9', ⟨hs9pc, hm1_0, hm1_1, hm1_2, hs9pr8, hs9m8, _, _, _, _⟩, _, rfl⟩ := hP9
                have hs9pc' : s9.pc = base + 0x14c#64 := by rw [hs9pc, hs8_ra]; decide
                have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (2 * pair + 1) := by
                  rw [hs9pr8 .x21 (by decide)]; dsimp only [s8]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_21]
                have hs9pr_s : RegsPreserved hlsLoopClob s s9 := by
                  intro r hr
                  have hr' : r ≠ .x1 ∧ r ≠ .x9 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ∉ callerClob := by
                    simp only [hlsLoopClob, List.mem_cons, not_or] at hr; exact ⟨fun h => hr.2.2.2.2 (h ▸ by decide), hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
                  have hrRC : r ∉ runChainClob := fun h => hr'.2.2.2.2.2 (by revert h; cases r <;> decide)
                  rw [hs9pr8 r hrRC]; dsimp only [s8]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm,
                    hs7pr6 r (by simp [hr'.2.2.2.2.1, hr'.2.2.2.2.2]),
                    hs6pr5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                 exact ⟨fun h => hr'.2.2.2.2.2 (h ▸ by decide), fun h => hr'.2.2.2.2.2 (h ▸ by decide)⟩),
                    hs5pr4 r hrRC]; dsimp only [s4]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm,
                    hs3pr2 r (by simp [hr'.2.2.1, hr'.2.2.2.1, hr'.2.2.2.2.1, hr'.2.2.2.2.2]),
                    writeHash_getReg, hs1pr r hr'.2.2.2.2.2]
                have hs9_9 : s9.getReg .x9 = BitVec.ofNat 64 pair := by
                  rw [hs9pr8 .x9 (by decide)]; dsimp only [s8]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    hs7pr6 .x9 (by decide), hs6pr5 .x9 (by decide), hs5pr4 .x9 (by decide)]
                  dsimp only [s4]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    hs3pr2 .x9 (by decide), hs2_9]
                have hs9_18 : s9.getReg .x18 = 11#64 := (hs9pr_s .x18 (by decide)).trans h18
                have hch1_0 := bv_sgChains_0 (2 * pair + 1) hc1_lt
                have hch1_8 := bv_sgChains_off (2 * pair + 1) 8 hc1_lt (by omega)
                have hch1_16 := bv_sgChains_off (2 * pair + 1) 16 hc1_lt (by omega)
                -- 4. Store m1 + loop branch (`83..91`, 9 insns)
                have hblkSt1 := symRun_reloc hlsC1StSym hlsIndepC1St (CodeAt.sub hc.hls 83 9 (by decide)) s9 hs9pc'
                  (by dsimp only [Result.obligs, Oblig.all, hlsC1StSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
                      rw [sg_sh_5, hs9_21, hch1_16, hch1_8, hch1_0]
                      refine ⟨bgsAccessValid8 (by rw [bv_sgChains_toNat (2 * pair + 1) 16 hc1_lt (by omega)]; omega)
                                              (by rw [bv_sgChains_toNat (2 * pair + 1) 16 hc1_lt (by omega)]; omega),
                              bgsAccessValid8 (by rw [bv_sgChains_toNat (2 * pair + 1) 8 hc1_lt (by omega)]; omega)
                                              (by rw [bv_sgChains_toNat (2 * pair + 1) 8 hc1_lt (by omega)]; omega),
                              bgsAccessValid8 (by rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair + 1))).toNat = 0x5c800 + 32 * (2 * pair + 1) by
                                                        simpa using bv_sgChains_toNat (2 * pair + 1) 0 hc1_lt (by omega)]; omega)
                                              (by rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair + 1))).toNat = 0x5c800 + 32 * (2 * pair + 1) by
                                                        simpa using bv_sgChains_toNat (2 * pair + 1) 0 hc1_lt (by omega)]; omega)⟩)
                set s10 := hlsC1StSym.res.st.toState s9 (hlsC1StSym.res.pc.eval s9 + ((base + 0x14c#64) - 0x1000#64))
                have hs10pr9 : RegsPreserved [.x5, .x6, .x9] s9 s10 := regsPreserved_of_sym hlsPresC1St s9 _
                have hs10pr_s : RegsPreserved hlsLoopClob s s10 := hs9pr_s.sgComp (hs10pr9.sgWeaken (by decide))
                have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 (11 - rem') := by
                  rw [SymState.toState_getReg]; dsimp only [hlsC1StSym.res, RegFile.get, E.eval, BinOp.eval]
                  rw [hs9_9]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hs10pc : s10.pc = base + (if rem' = 0 then 0x170#64 else 0x2c#64) := by
                  rw [SymState.toState_pc]; dsimp only [hlsC1StSym.res]
                  by_cases hr0 : rem' = 0
                  · rw [if_pos hr0, sgEval_ite_false (by
                      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs9_9, hs9_18]
                      have : (BitVec.ofNat 64 pair + 1#64).toNat = 11 := by
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      simp [BitVec.ult, this])]
                    dsimp only [E.eval]; exact bv_reloc_off base 0x14c#64 0x1024#64 0x170#64 (by decide)
                  · rw [if_neg hr0, sgEval_ite_true (by
                      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs9_9, hs9_18]
                      have : (BitVec.ofNat 64 pair + 1#64).toNat = pair + 1 := by
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      simp [BitVec.ult, this]; omega)]
                    dsimp only [E.eval]; exact bv_reloc_off base 0x14c#64 0x0ee0#64 0x2c#64 (by decide)
                have hs10m9 : MemEqOutside [(0x5c800 + 64 * pair + 32, 0x5c800 + 64 * pair + 56)] s9 s10 := by
                  apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsC1StSym.res] at hkv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
                  rcases hkv with rfl | rfl | rfl <;> (
                    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21]
                    (first | rw [hch1_16] | rw [hch1_8] | rw [hch1_0]); intro heq; subst heq
                    rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                      dsimp only at h
                      (first | rw [bv_sgChains_toNat (2 * pair + 1) 16 hc1_lt (by omega)] at h
                             | rw [bv_sgChains_toNat (2 * pair + 1) 8 hc1_lt (by omega)] at h
                             | rw [show (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair + 1))).toNat = 0x5c800 + 32 * (2 * pair + 1) by
                                     simpa using bv_sgChains_toNat (2 * pair + 1) 0 hc1_lt (by omega)] at h)
                      omega))
                have hs9m6 : MemEqOutside [(0x1000, 0x1060)] s6 s9 := fun a ha => by
                  rw [hs9m8 a ha]; dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    hs7m6 a (by simp)]
                have hs10m_one : MemEqOutside [(0x1000, 0x1060), (0x5c800 + 64 * pair, 0x5c800 + 64 * (pair + 1))] s s10 :=
                  (hs6m_s.sgWeaken (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                       rcases hr with rfl | rfl
                                       · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                                       · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
                  ((hs9m6.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
                    (hs10m9.sgWeaken (by intro r hr; simp at hr; subst hr
                                         exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩)))
                have hs10_m1 : NodeAt s10 (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair + 1))) m1 := by
                  have hne := sg_bv_add_ne (ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * (2 * pair + 1)))
                  refine ⟨?_, ?_, ?_⟩
                  · rw [SymState.toState_getMem]; dsimp only [hlsC1StSym.res]
                    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_16]
                                              have h := hne 0#64 16#64 (by decide); simpa using h),
                        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_8]
                                              have h := hne 0#64 8#64 (by decide); simpa using h),
                        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_0])]
                    exact hm1_0
                  · rw [SymState.toState_getMem]; dsimp only [hlsC1StSym.res]
                    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_16]
                                              exact hne 8#64 16#64 (by decide)),
                        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_8])]
                    exact hm1_1
                  · rw [SymState.toState_getMem]; dsimp only [hlsC1StSym.res]
                    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sg_sh_5, hs9_21, hch1_16])]
                    exact hm1_2
                have hs10_ch : SgChainsInMem s10 (m1 :: m0 :: midsAcc).reverse := by
                  rw [List.reverse_cons]
                  have hs9_ch := sgChains_of_memEq hs6_ch hs9m6 (by simp [hlen]; omega) (fun j hj r hr => by
                    simp at hr; subst hr; omega)
                  have hold := sgChains_of_memEq hs9_ch hs10m9 (by simp [hlen]; omega) (fun j hj r hr => by
                    simp only [List.length_reverse, List.length_cons] at hj
                    simp at hr; subst hr; omega)
                  exact sgChains_append_one hold (by simpa [hlen] using hs10_m1)
                have hrec := ih (m1 :: m0 :: midsAcc) (by omega) (by simp [hlen]; omega) s10 hs10pc
                  (hsk.of_memEqOutside hs10m_one
                    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
                    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega))
                  (hdigs.of_memEqOutside hs10m_one (fun c hc' r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl <;> (rw [bv_wotsDigs_toNat c hc']; omega)))
                  hs10_ch ((hs10pr_s .x8 (by decide)).trans h8) hs10_9 ((hs10pr_s .x18 (by decide)).trans h18)
                exact (SimRun.steps_then hblkSt1 hrec).conseq (by dsimp only [hlsC1StSym.res]; omega) (by
                  rintro t res c ⟨c', ⟨htpc, htlen, htch, htpr, htm, hst', hcyc'⟩, _, rfl⟩ _
                  exact ⟨htpc, htlen, htch, hs10pr_s.sgComp htpr,
                    (hs10m_one.sgWeaken (by
                      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl
                      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
                    (htm.sgWeaken (by
                      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl
                      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)),
                    by dsimp only [ExecCost.add, hlsC1StSym.res] at *; omega,
                    by dsimp only [ExecCost.add, hlsC1StSym.res] at *; omega⟩))
            refine hbindC1.conseq (m₂ := 860 + rem' * 1760)
              (by dsimp only [hlsC0StSym.res, hlsC1PreSym.res]; omega) ?_
            rintro t res c ⟨_, m1, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
              ⟨htpc, htlen, htch, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
            have hmul1 : (21 + ORACLE_QUERY_RISCV_CYCLES) * (42 - wotsNat digs (2 * pair + 1)) ≤
                882 + 42 * ORACLE_QUERY_RISCV_CYCLES := by
              calc (21 + ORACLE_QUERY_RISCV_CYCLES) * (42 - wotsNat digs (2 * pair + 1))
                  ≤ (21 + ORACLE_QUERY_RISCV_CYCLES) * 42 := Nat.mul_le_mul_left _ (by omega)
                _ = 882 + 42 * ORACLE_QUERY_RISCV_CYCLES := by ring
            exact ⟨htpc, htlen, htch, htpr, htm,
              by dsimp only [ExecCost.add, hlsC0StSym.res, hlsC1PreSym.res] at *; omega,
              by dsimp only [ExecCost.add, hlsC0StSym.res, hlsC1PreSym.res] at *; omega⟩)
        refine hbindC0.conseq (m₂ := 1735 + rem' * 1760)
          (by dsimp only [hlsC0PreSym.res]; omega) ?_
        rintro t res c ⟨_, m0, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
          ⟨htpc, htlen, htch, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
        have hmul0 : (21 + ORACLE_QUERY_RISCV_CYCLES) * (42 - wotsNat digs (2 * pair)) ≤
            882 + 42 * ORACLE_QUERY_RISCV_CYCLES := by
          calc (21 + ORACLE_QUERY_RISCV_CYCLES) * (42 - wotsNat digs (2 * pair))
              ≤ (21 + ORACLE_QUERY_RISCV_CYCLES) * 42 := Nat.mul_le_mul_left _ (by omega)
            _ = 882 + 42 * ORACLE_QUERY_RISCV_CYCLES := by ring
        exact ⟨htpc, htlen, htch, htpr, htm,
          by dsimp only [ExecCost.add, hlsC0PreSym.res] at *; omega,
          by dsimp only [ExecCost.add, hlsC0PreSym.res] at *; omega⟩)
    refine hbindPrf.conseq (m₂ := (rem' + 1) * 1760) (by dsimp only [hlsPrfSym.res]; omega) ?_
    rintro t res c ⟨_, prf, c1, c2, ⟨c1', ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htpc, htlen, htch, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
    have hblks : (wirePrfHt 3 0 lf pair skSeed).blocks = 1 := by
      unfold wirePrfHt wirePrf; exact mkQuery_blocks ..
    exact ⟨htpc, htlen, htch, htpr, htm,
      by dsimp only [ExecCost.add, hlsPrfSym.res] at *; omega,
      by dsimp only [ExecCost.add, hlsPrfSym.res] at *; rw [hblks, Nat.add_mul, Nat.one_mul] at *; omega⟩

/-! ### Full `ht_leaf_skip` Specification -/

private theorem htLeafSkipM_unfold (skSeed : BitVec 128) (lf : Nat) (digs : WotsDigits) :
    htLeafSkipM skSeed 3 0 lf digs = htLeafSkipPairsM skSeed 3 0 lf 11 digs 11 [] := by
  unfold htLeafSkipM; dsimp only
  have h11 : (htL 3 + 1) / 2 = 11 := rfl
  rw [h11]

private theorem hls_prologue {image : Image} (hc : HtLeafSkipCode image)
    (lf : Nat) (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf_skip)
    (hsp : s.getReg .x2 = sp) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf) :
    let sp' := sp + 0xffffffffffffffc0#64
    ∃ s2 : MachineState,
      Steps image s 11 11 s2 ∧
      s2.pc = SG_PC_ht_leaf_skip + 0x2c#64 ∧
      s2.getReg .x2 = sp' ∧
      s2.getReg .x8 = BitVec.ofNat 64 lf ∧
      s2.getReg .x9 = 0#64 ∧
      s2.getReg .x18 = 11#64 ∧
      RegsPreserved [.x2, .x8, .x9, .x18] s s2 ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s s2 ∧
      s2.getMem sp' = s.getReg .x1 ∧
      s2.getMem (sp' + 8#64) = s.getReg .x8 ∧
      s2.getMem (sp' + 16#64) = s.getReg .x9 ∧
      s2.getMem (sp' + 24#64) = s.getReg .x18 ∧
      s2.getMem (sp' + 32#64) = s.getReg .x19 ∧
      s2.getMem (sp' + 40#64) = s.getReg .x20 ∧
      s2.getMem (sp' + 48#64) = s.getReg .x21 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_leaf_skip
  set sp' := sp + 0xffffffffffffffc0#64
  have hsp'_n : sp'.toNat = sp.toNat - 64 := by
    have h := hls_sp64_off sp hspLo hspHi 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp'_off : ∀ off : Nat, off ≤ 56 → (sp' + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hls_sp64_off sp hspLo hspHi off ho
  have hsp_m40 : sp + 0xffffffffffffffd8#64 = sp' + 24#64 := by dsimp only [sp']; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m48 : sp + 0xffffffffffffffd0#64 = sp' + 16#64 := by dsimp only [sp']; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m56 : sp + 0xffffffffffffffc8#64 = sp' + 8#64  := by dsimp only [sp']; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m64 : sp + 0xffffffffffffffc0#64 = sp'         := rfl
  have hsubA : CodeAt image base hlsProA := by simpa [hlsProA] using CodeAt.sub hc.hls 0 5 (by decide)
  have hblkA := symRun_reloc hlsProASym hlsIndepProA hsubA s hpc
    (by dsimp only [Result.obligs, Oblig.all, hlsProASym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp, hsp_m40, hsp_m48, hsp_m56, hsp_m64]
        refine ⟨bgsAccessValid8 (by rw [hsp'_off 24 (by omega)]; omega) (by rw [hsp'_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 16 (by omega)]; omega) (by rw [hsp'_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 8 (by omega)]; omega) (by rw [hsp'_off 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_n]; omega) (by rw [hsp'_n]; omega)⟩)
  set s1 := hlsProASym.res.st.toState s (hlsProASym.res.pc.eval s + (base - 0x1000#64))
  have hs1pc : s1.pc = base + 0x14#64 := by
    rw [SymState.toState_pc]; dsimp only [hlsProASym.res, E.eval]
    exact bv_reloc_eq base 0x1014#64 0x14#64 (by decide)
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym hlsPresProA s _
  have hs1_2 : s1.getReg .x2 = sp' := by
    rw [SymState.toState_getReg]; dsimp only [hlsProASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs1m : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsProASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp]
      (first | rw [hsp_m40] | rw [hsp_m48] | rw [hsp_m56] | rw [hsp_m64]); intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp'_off 24 (by omega)] at h | rw [hsp'_off 16 (by omega)] at h
               | rw [hsp'_off 8 (by omega)] at h | rw [hsp'_n] at h)
        omega))
  have hsubB : CodeAt image (base + 0x14#64) hlsProB := by simpa [hlsProB] using CodeAt.sub hc.hls 5 6 (by decide)
  have hblkB := symRun_reloc hlsProBSym hlsIndepProB hsubB s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, hlsProBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_2]
        refine ⟨bgsAccessValid8 (by rw [hsp'_off 48 (by omega)]; omega) (by rw [hsp'_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 40 (by omega)]; omega) (by rw [hsp'_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 32 (by omega)]; omega) (by rw [hsp'_off 32 (by omega)]; omega)⟩)
  set s2 := hlsProBSym.res.st.toState s1 (hlsProBSym.res.pc.eval s1 + ((base + 0x14#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x2c#64 := by
    rw [SymState.toState_pc]; dsimp only [hlsProBSym.res, E.eval]
    exact bv_reloc_off base 0x14#64 0x1018#64 0x2c#64 (by decide)
  have hs2pr1 : RegsPreserved [.x8, .x9, .x18] s1 s2 := regsPreserved_of_sym hlsPresProB s1 _
  have hs2m1 : MemEqOutside [(sp.toNat - 64, sp.toNat)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [hlsProBSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs1_2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp'_off 48 (by omega)] at h | rw [hsp'_off 40 (by omega)] at h
               | rw [hsp'_off 32 (by omega)] at h)
        omega))
  have hne := sg_bv_add_ne sp'
  have hsp's1 : s1.getMem sp' = s.getReg .x1 ∧ s1.getMem (sp' + 8#64) = s.getReg .x8 ∧
      s1.getMem (sp' + 16#64) = s.getReg .x9 ∧ s1.getMem (sp' + 24#64) = s.getReg .x18 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [hlsProASym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m40]; simp [hne 0#64 24#64 (by decide)]),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m48]; simp [hne 0#64 16#64 (by decide)]),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m56]; simp [hne 0#64 8#64 (by decide)]),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m64])]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hlsProASym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m40]; exact hne 8#64 24#64 (by decide)),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m48]; exact hne 8#64 16#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m56])]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hlsProASym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m40]; exact hne 16#64 24#64 (by decide)),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m48])]; rfl
    · rw [SymState.toState_getMem]; dsimp only [hlsProASym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp, hsp_m40])]; rfl
  have hlow : ∀ off : Nat, off ≤ 24 → s2.getMem (sp' + BitVec.ofNat 64 off) = s1.getMem (sp' + BitVec.ofNat 64 off) := by
    intro off ho; rw [SymState.toState_getMem]; dsimp only [hlsProBSym.res]
    have hneO : ∀ c : Nat, c = 32 ∨ c = 40 ∨ c = 48 →
        sp' + BitVec.ofNat 64 off ≠ sp' + BitVec.ofNat 64 c := fun c hc' h => by
      have := congrArg BitVec.toNat h
      rw [hsp'_off off (by omega), hsp'_off c (by omega)] at this; omega
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hneO 48 (by omega)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hneO 40 (by omega)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hneO 32 (by omega))]; rfl
  have hlow0 : s2.getMem sp' = s1.getMem sp' := by simpa using hlow 0 (by omega)
  refine ⟨s2, Steps.of_eq (hblkA.trans hblkB) (by dsimp only [hlsProASym.res, hlsProBSym.res])
      (by dsimp only [hlsProASym.res, hlsProBSym.res]), hs2pc, (hs2pr1 .x2 (by simp)).trans hs1_2,
    by rw [SymState.toState_getReg]; dsimp only [hlsProBSym.res, RegFile.get, E.eval]; rw [hs1pr .x10 (by simp), ha0],
    by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl,
    (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide)), hs1m.trans hs2m1,
    hlow0.trans hsp's1.1, (hlow 8 (by omega)).trans hsp's1.2.1,
    (hlow 16 (by omega)).trans hsp's1.2.2.1, (hlow 24 (by omega)).trans hsp's1.2.2.2, ?_, ?_, ?_⟩
  · rw [SymState.toState_getMem]; dsimp only [hlsProBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hne 32#64 48#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hne 32#64 40#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_2])]
    exact hs1pr .x19 (by simp)
  · rw [SymState.toState_getMem]; dsimp only [hlsProBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_2]; exact hne 40#64 48#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_2])]
    exact hs1pr .x20 (by simp)
  · rw [SymState.toState_getMem]; dsimp only [hlsProBSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_2])]
    exact hs1pr .x21 (by simp)

private theorem hls_epilogue {image : Image} (hc : HtLeafSkipCode image)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s0 s3 : MachineState) (hsp0 : s0.getReg .x2 = sp)
    (hpc : s3.pc = SG_PC_ht_leaf_skip + 0x170#64)
    (hsp3 : s3.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (hpr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: callerClob) s0 s3)
    (hfr0 : s3.getMem (sp + 0xffffffffffffffc0#64) = s0.getReg .x1)
    (hfr8 : s3.getMem (sp + 0xffffffffffffffc0#64 + 8#64) = s0.getReg .x8)
    (hfr16 : s3.getMem (sp + 0xffffffffffffffc0#64 + 16#64) = s0.getReg .x9)
    (hfr24 : s3.getMem (sp + 0xffffffffffffffc0#64 + 24#64) = s0.getReg .x18)
    (hfr32 : s3.getMem (sp + 0xffffffffffffffc0#64 + 32#64) = s0.getReg .x19)
    (hfr40 : s3.getMem (sp + 0xffffffffffffffc0#64 + 40#64) = s0.getReg .x20)
    (hfr48 : s3.getMem (sp + 0xffffffffffffffc0#64 + 48#64) = s0.getReg .x21) :
    ∃ t : MachineState,
      Steps image s3 9 9 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s3.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_ht_leaf_skip
  set sp' := sp + 0xffffffffffffffc0#64
  have hsp'_n : sp'.toNat = sp.toNat - 64 := by
    have h := hls_sp64_off sp hspLo hspHi 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp'_off : ∀ off : Nat, off ≤ 56 → (sp' + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hls_sp64_off sp hspLo hspHi off ho
  have hsp'_back : sp' + 64#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp'_n, show (64#64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsubEp : CodeAt image (base + 0x170#64) hlsEp := by simpa [hlsEp] using CodeAt.sub hc.hls 92 8 (by decide)
  have hblkEp := symRun_reloc hlsEpSym hlsIndepEp hsubEp s3 hpc
    (by dsimp only [Result.obligs, Oblig.all, hlsEpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp3]
        refine ⟨bgsAccessValid8 (by rw [hsp'_off 48 (by omega)]; omega) (by rw [hsp'_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 40 (by omega)]; omega) (by rw [hsp'_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 32 (by omega)]; omega) (by rw [hsp'_off 32 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 24 (by omega)]; omega) (by rw [hsp'_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 16 (by omega)]; omega) (by rw [hsp'_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 8 (by omega)]; omega) (by rw [hsp'_off 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp'_off 0 (by omega)]; omega) (by rw [hsp'_off 0 (by omega)]; omega)⟩)
  set s4 := hlsEpSym.res.st.toState s3 (hlsEpSym.res.pc.eval s3 + ((base + 0x170#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x190#64 := by
    rw [SymState.toState_pc]; dsimp only [hlsEpSym.res, E.eval]
    exact bv_reloc_off base 0x170#64 0x1020#64 0x190#64 (by decide)
  have hret := Steps.of_ret hc.hls 100 rfl s4 (by rw [hs4pc])
  have hs4pr3 : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s3 s4 :=
    regsPreserved_of_sym hlsPresEp s3 _
  have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hlsMemEp s3 _
  refine ⟨s4.setPC (s4.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hblkEp.trans hret) (by dsimp only [hlsEpSym.res]) (by dsimp only [hlsEpSym.res]), ?_, ?_,
    fun a => (MachineState.getMem_setPC ..).trans (hs4m3 a)⟩
  · change s4.getReg .x1 &&& ~~~1#64 = s0.getReg .x1 &&& ~~~1#64
    exact congrArg (· &&& ~~~1#64) (by
      rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval]
      rw [hsp3]; exact hfr0)
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hsaved : r ∈ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsaved
      rcases hsaved with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp3, hsp'_back, hsp0]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr8]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr16]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr24]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr32]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr40]
      · rw [SymState.toState_getReg]; dsimp only [hlsEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hsp3, hfr48]
    · have h1 : r ∉ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] := by revert hr hsaved; cases r <;> decide
      have h2 : r ∉ (.x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: callerClob) := by revert hr hsaved; cases r <;> decide
      exact (hs4pr3 r h1).trans (hpr r h2)

theorem htLeafSkip_spec {image : Image} (hc : HtLeafSkipCode image)
    (skSeed : BitVec 128) (lf : Nat) (digs : WotsDigits)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat digs c ≤ 42)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = SG_PC_ht_leaf_skip)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (hsk : SkSeedInMem s skSeed)
    (hdigs : WotsDigsInMem s digs 22) :
    SimRun image s (htLeafSkipM skSeed 3 0 lf digs) 19400
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.length = 22 ∧
        SgChainsInMem t res ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (hlsRange sp) s t ∧
        c.steps ≤ 19400 ∧
        c.cycles ≤ 21600 + 935 * ORACLE_QUERY_RISCV_CYCLES) := by
  set sp' := sp + 0xffffffffffffffc0#64
  have hsp'_off : ∀ off : Nat, off ≤ 56 → (sp' + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hls_sp64_off sp hspLo hspHi off ho
  obtain ⟨s2, hstPro, hs2pc, hs2_2, hs2_8, hs2_9, hs2_18, hs2pr, hs2m,
    hfr0, hfr8, hfr16, hfr24, hfr32, hfr40, hfr48⟩ := hls_prologue hc lf sp hsp8 hspLo hspHi s hpc hsp ha0
  rw [htLeafSkipM_unfold]
  have hloop := hls_loop_spec hc skSeed lf digs hlf hdigB 11 [] le_rfl rfl s2
    (by simpa using hs2pc)
    (hsk.of_memEqOutside hs2m (fun r hr => by simp at hr; subst hr; omega)
      (fun r hr => by simp at hr; subst hr; omega))
    (hdigs.of_memEqOutside hs2m (fun c hc' r hr => by
      simp at hr; subst hr; left; rw [bv_wotsDigs_toNat c hc']; omega))
    (fun j hj => by simp at hj) hs2_8 hs2_9 hs2_18
  have hcomb := SimRun.then_exists_steps (SimRun.steps_then hstPro hloop) (k := 9)
    (Q := fun t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      res.length = 22 ∧
      SgChainsInMem t res ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (hlsRange sp) s t ∧
      c.steps ≤ 19400 ∧
      c.cycles ≤ 21600 + 935 * ORACLE_QUERY_RISCV_CYCLES)
    (fun s3 res c3 hP3 _ => by
      obtain ⟨c3', ⟨hs3pc, hresLen, hs3ch, hs3pr2, hs3m2, hst3, hcyc3⟩, _, rfl⟩ := hP3
      have hfr3 : ∀ off : Nat, off ≤ 48 → s3.getMem (sp' + BitVec.ofNat 64 off) = s2.getMem (sp' + BitVec.ofNat 64 off) :=
        fun off ho => hs3m2 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (right; rw [hsp'_off off (by omega)]; omega))
      have hfr3_0 : s3.getMem sp' = s2.getMem sp' := by simpa using hfr3 0 (by omega)
      obtain ⟨t, hstEp, htpc, htpr, htm3⟩ := hls_epilogue hc sp hsp8 hspLo hspHi s s3 hsp hs3pc
        ((hs3pr2 .x2 (by decide)).trans hs2_2)
        ((hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide)))
        (hfr3_0.trans hfr0) ((hfr3 8 (by omega)).trans hfr8) ((hfr3 16 (by omega)).trans hfr16)
        ((hfr3 24 (by omega)).trans hfr24) ((hfr3 32 (by omega)).trans hfr32)
        ((hfr3 40 (by omega)).trans hfr40) ((hfr3 48 (by omega)).trans hfr48)
      refine ⟨t, 9, 9, le_rfl, hstEp, htpc, hresLen, ?_, htpr, ?_,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩
      · intro j hj; have hnd := hs3ch j hj
        exact ⟨(htm3 _).trans hnd.1, (htm3 _).trans hnd.2.1, (htm3 _).trans hnd.2.2⟩
      · intro a ha; rw [htm3 a]
        have ha1 := ha (0x1000, 0x1060) (by simp [hlsRange])
        have ha2 := ha (0x5c800, 0x5cac0) (by simp [hlsRange])
        have ha3 := ha (sp.toNat - 64, sp.toNat) (by simp [hlsRange])
        rw [hs3m2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha1
          · omega)]
        exact hs2m a (fun r hr => by simp at hr; subst hr; exact ha3))
  exact hcomb.conseq (by omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
