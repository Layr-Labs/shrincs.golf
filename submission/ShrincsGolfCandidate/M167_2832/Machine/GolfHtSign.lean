import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignLayer
import ShrincsGolfCandidate.M167_2832.Machine.HtSignProof

/-!
# Compact Drop-In HT Signing (`GolfHtSign.lean`)

Drop-in RV64IM replacement `CODE_golf_ht_sign` (`165` insns = `660 B`, saving `91` insns = `364 B`
vs `CODE_ht_sign`'s `256` insns = `1,024 B`) at the exact same address `SG_PC_ht_sign = 0x2d04#64`:
- All earlier helper addresses (`hout_nodem`, `hash_merge_m`, `run_chain`, `ht_leaf`,
  `divmod_144_nhtx`, `divmod_128_64`, `unrank_wots_mitm`, `ht_subtree`, `ht_leaf_skip`) are unchanged.
- Exact lockstep `SimRun` refinement `golfHtSign_spec` matching `HtSignProof.htSign_spec` against
  `HtSignProof.signHtAllM skSeed l3Heap gd bgsL bgsR`.
- Worst-case steps `≤ 365_000_000`, worst-case cycles `≤ 1_560_000_000`.
- Zero `sorry`, standard Lean axioms only.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSign

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer
open ShrincsGolfCandidate.M167_2832.Machine.HtSignProof
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignBody
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignLayer

export GolfHtSignHelpers (CODE_golf_ht_sign CODE_golf_ht_sign_length GolfHtSignCode)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Blocks for Prologue (`0..23`) and Epilogue Prefix (`156`) -/

private def ghsProA  : List (BitVec 32) := CODE_golf_ht_sign.take 8
private def ghsProB  : List (BitVec 32) := (CODE_golf_ht_sign.drop 8).take 7
private def ghsProC1 : List (BitVec 32) := (CODE_golf_ht_sign.drop 16).take 3
private def ghsProC2 : List (BitVec 32) := (CODE_golf_ht_sign.drop 19).take 5
private def ghsEpPre : List (BitVec 32) := (CODE_golf_ht_sign.drop 156).take 1

shrincs_block ghsProASym  := symRun {} ghsProA  0x1000#64 12
shrincs_block ghsProBSym  := symRun {} ghsProB  0x1000#64 12
shrincs_block ghsProC1Sym := symRun {} ghsProC1 0x1000#64 6
shrincs_block ghsProC2Sym := symRun {} ghsProC2 0x1000#64 8
shrincs_block ghsEpPreSym := symRun {} ghsEpPre 0x1000#64 4

private theorem ghsIndepProA  : allPcIndep ghsProA  = true := rfl
private theorem ghsIndepProB  : allPcIndep ghsProB  = true := rfl
private theorem ghsIndepProC1 : allPcIndep ghsProC1 = true := rfl
private theorem ghsIndepProC2 : allPcIndep ghsProC2 = true := rfl
private theorem ghsIndepEpPre : allPcIndep ghsEpPre = true := rfl

private theorem ghsPresProA  : regFilePreserved [.x2] ghsProASym.res.st.regs = true := rfl
private theorem ghsPresProB  : regFilePreserved [.x6] ghsProBSym.res.st.regs = true := rfl
private theorem ghsPresProC1 : regFilePreserved [] ghsProC1Sym.res.st.regs = true := rfl
private theorem ghsPresProC2 : regFilePreserved [.x19, .x20, .x21, .x27] ghsProC2Sym.res.st.regs = true := rfl
private theorem ghsPresEpPre : regFilePreserved [.x2] ghsEpPreSym.res.st.regs = true := rfl
private theorem ghsMemProC2  : ghsProC2Sym.res.st.mem = [] := rfl
private theorem ghsMemEpPre  : ghsEpPreSym.res.st.mem = [] := rfl

/-! ### Environment, Layer-Output Preservation & Range Containment -/

private structure GhsEnv (s0 s : MachineState) (skSeed : BitVec 128) (l3Heap : L3Heap) (sp : Word) : Prop where
  ro  : RodataAt s
  sk  : SkSeedInMem s skSeed
  l3  : L3HeapInMem s l3Heap
  dpA : Dp0TableAt s ADDR_DP0_A 11 43 419
  dpB : Dp0TableAt s ADDR_DP0_B 11 53 471
  cum : CumATableAt s
  fr  : GhsSavedSlots112 s0 s (sp + 0xffffffffffffff90#64)

private structure GhsLayerOut (s : MachineState) (ly rCtr a0Rem : Nat)
    (s1Nd : Node) (restChs midAuth : List Node) : Prop where
  ctrLt : rCtr < htMaxCtr ly
  ctrM  : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 rCtr
  rem0  : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64)
  rem8  : s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64)
  s1M   : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd
  chsM  : NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs
  mkM   : NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth

private theorem ghsEnv_of_layer {s0 s t : MachineState} {skSeed : BitVec 128} {l3Heap : L3Heap}
    {sp : Word} {ly : Nat} (hly : ly < 4)
    (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (he : GhsEnv s0 s skSeed l3Heap sp)
    (hm : MemEqOutside (ghsLayerRange ly (sp + 0xffffffffffffff50#64)) s t) :
    GhsEnv s0 t skSeed l3Heap sp := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hsp176_n : (sp + 0xffffffffffffff50#64).toNat = sp.toNat - 176 := by
    have h := hts_sp_off sp 176 0xffffffffffffff50#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp112_n : (sp + 0xffffffffffffff90#64).toNat = sp.toNat - 112 := by
    have h := hts_sp_off sp 112 0xffffffffffffff90#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hch : 51 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 1 ≤ 134 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmk : 138 ≤ htMerkleNarrOff ly ∧ htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hdisj : ∀ a : Nat,
      (a < 0x1000 ∨ (0x10000 ≤ a ∧ a < 0x5c600) ∨ RODATA_LO ≤ a) →
      ∀ r ∈ ghsLayerRange ly (sp + 0xffffffffffffff50#64), a < r.1 ∨ r.2 ≤ a := fun a ha r hr => by
    simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdpA_n : ADDR_DP0_A.toNat = 0x10000 := rfl
  have hdpB_n : ADDR_DP0_B.toNat = 0x28000 := rfl
  refine ⟨he.ro.of_memEqOutside hm (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    he.sk.of_memEqOutside hm (fun r hr => by have := hdisj 0x10 (by omega) r hr; omega)
      (fun r hr => by have := hdisj 0x18 (by omega) r hr; omega),
    ⟨he.l3.1, fun lv hlv => ⟨(he.l3.2 lv hlv).1, fun idx hidx =>
      have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
      ((he.l3.2 lv hlv).2 idx hidx).of_memEqOutside hm
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)
        (fun r hr => hdisj _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega) r hr)⟩⟩,
    he.dpA.of_memEqOutside hm (by decide) (by decide) (by rw [hdpA_n, hms]; omega) (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hdpA_n]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    he.dpB.of_memEqOutside hm (by decide) (by decide) (by rw [hdpB_n, hms]; omega) (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hdpB_n]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    he.cum.of_memEqOutside hm (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    ghsSavedSlots112_of_memEqOutside (by rw [hsp112_n]; omega) he.fr hm (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)⟩

private theorem ghsLayerOut_of_layer {s t : MachineState} {sp176 : Word}
    {ly1 ly2 rCtr a0Rem : Nat} {s1Nd : Node} {restChs midAuth : List Node}
    (hlt : ly1 < ly2) (hly2 : ly2 < 4) (hspLo : 0x100000 + 768 ≤ sp176.toNat)
    (ho : GhsLayerOut s ly1 rCtr a0Rem s1Nd restChs midAuth)
    (hm : MemEqOutside (ghsLayerRange ly2 sp176) s t) :
    GhsLayerOut t ly1 rCtr a0Rem s1Nd restChs midAuth := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hsep :
      51 ≤ htChainNarrOff ly1 ∧ 1 ≤ htL ly1 ∧ htChainNarrOff ly1 + htL ly1 - 1 ≤ htChainNarrOff ly2 ∧
      1 ≤ htL ly2 ∧ htChainNarrOff ly2 + htL ly2 - 1 ≤ htMerkleNarrOff ly1 ∧
      htMerkleNarrOff ly1 + hsLayerMerkleLen ly1 ≤ htMerkleNarrOff ly2 ∧
      htMerkleNarrOff ly2 + hsLayerMerkleLen ly2 ≤ 171 := by
    rcases (show ly1 = 0 ∨ ly1 = 1 ∨ ly1 = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show ly2 = 1 ∨ ly2 = 2 ∨ ly2 = 3 by omega) with rfl | rfl | rfl <;>
    first | omega | decide
  have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly1)).toNat = 0x1070 + 8 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
  have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly1)).toNat = 0x10a0 + 16 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly1) + 8#64).toNat = 0x10a8 + 16 * ly1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
  have hs1N : ∀ off : Nat, off ≤ 16 → (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly1)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (1 + ly1) + off :=
    fun off hoff => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hs1N0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly1))).toNat = 0x2000 + 32 * (1 + ly1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
  have hchk : ∀ a : Nat,
      (a = 0x1070 + 8 * ly1 ∨ a = 0x10a0 + 16 * ly1 ∨ a = 0x10a8 + 16 * ly1 ∨
       (0x2000 + 32 * (1 + ly1) ≤ a ∧ a ≤ 0x2000 + 32 * (1 + ly1) + 16)) →
      ∀ r ∈ ghsLayerRange ly2 sp176, a < r.1 ∨ r.2 ≤ a := fun a ha r hr => by
    simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨ho.ctrLt,
    (hm _ (by rw [hctrN]; exact hchk _ (Or.inl rfl))).trans ho.ctrM,
    (hm _ (by rw [hcr0N]; exact hchk _ (Or.inr (Or.inl rfl)))).trans ho.rem0,
    (hm _ (by rw [hcr8N]; exact hchk _ (Or.inr (Or.inr (Or.inl rfl))))).trans ho.rem8,
    ho.s1M.of_memEqOutside hm
      (by rw [hs1N0]; exact hchk _ (by omega))
      (by rw [hs1N 8 (by omega)]; exact hchk _ (by omega))
      (by rw [hs1N 16 (by omega)]; exact hchk _ (by omega)),
    ho.chsM.of_memEqOutside hm (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)),
    ho.mkM.of_memEqOutside hm (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega) (fun r hr => by
      simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega))⟩

private theorem ghs_layerRange_sub {ly : Nat} {sp : Word} (hly : ly < 4)
    (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) :
    ∀ r ∈ ghsLayerRange ly (sp + 0xffffffffffffff50#64), ∃ r' ∈ htSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hsp176_n : (sp + 0xffffffffffffff50#64).toNat = sp.toNat - 176 := by
    have h := hts_sp_off sp 176 0xffffffffffffff50#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hch : 51 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 1 ≤ 134 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmk : 138 ≤ htMerkleNarrOff ly ∧ htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  intro r hr
  simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1060), List.mem_cons_self .., le_rfl, le_rfl⟩
  · exact ⟨(0x1070, 0x1090), List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
  · exact ⟨(0x10a0, 0x10e0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
  · exact ⟨(0x1260, 0x1318), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
  · exact ⟨(0x1360, 0x1378), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
  · exact ⟨(0x1600, 0x1780), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩
  · exact ⟨(0x2020, 0x20a0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, by omega⟩
  · exact ⟨(0x2660, 0x30c0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))), by omega, by omega⟩
  · exact ⟨(0x3140, 0x3560), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))), by omega, by omega⟩
  · exact ⟨(0x5c600, 0x5cac0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))), le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 960, sp.toNat), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))), by rw [hsp176_n]; omega, by rw [hsp176_n]; omega⟩

private theorem ghsSignOkMem_of_4 {t : MachineState}
    {r0 a0 r1 a1 r2 a2 r3 a3 : Nat} {s0 s1 s2 s3 : Node} {c0 m0 c1 m1 c2 m2 c3 m3 : List Node}
    (ho0 : GhsLayerOut t 0 r0 a0 s0 c0 m0) (ho1 : GhsLayerOut t 1 r1 a1 s1 c1 m1)
    (ho2 : GhsLayerOut t 2 r2 a2 s2 c2 m2) (ho3 : GhsLayerOut t 3 r3 a3 s3 c3 m3) :
    HtSignOkMem t [r0, r1, r2, r3] [a0, a1, a2, a3] [s0, s1, s2, s3]
      (c0 ++ c1 ++ c2 ++ c3) (m0 ++ m1 ++ m2 ++ m3) := by
  have hc0 : c0.length = 21 := ho0.chsM.1
  have hc1 : c1.length = 21 := ho1.chsM.1
  have hc2 : c2.length = 20 := ho2.chsM.1
  have hc3 : c3.length = 21 := ho3.chsM.1
  have hm0 : m0.length = 9  := ho0.mkM.1
  have hm1 : m1.length = 9  := ho1.mkM.1
  have hm2 : m2.length = 8  := ho2.mkM.1
  have hm3 : m3.length = 7  := ho3.mkM.1
  have hs1Arr : NodeArrayAt t (ADDR_NARR + 32#64) 4 [s0, s1, s2, s3] := by
    refine ⟨rfl, fun j hj => ?_⟩
    rcases j with _ | _ | _ | _ | k
    · simpa using ho0.s1M
    · simpa [BitVec.add_assoc] using ho1.s1M
    · simpa [BitVec.add_assoc] using ho2.s1M
    · simpa [BitVec.add_assoc] using ho3.s1M
    · omega
  have hchArr : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 51)) 83 (c0 ++ c1 ++ c2 ++ c3) := by
    have h01 := nodeArrayAt_append ho0.chsM (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho1.chsM)
    have h012 := nodeArrayAt_append h01 (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho2.chsM)
    have h0123 := nodeArrayAt_append h012 (by simpa [BitVec.add_assoc, htChainNarrOff, htL] using ho3.chsM)
    simpa [htChainNarrOff, htL] using h0123
  have hmkArr : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 138)) 33 (m0 ++ m1 ++ m2 ++ m3) := by
    have h01 := nodeArrayAt_append ho0.mkM (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho1.mkM)
    have h012 := nodeArrayAt_append h01 (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho2.mkM)
    have h0123 := nodeArrayAt_append h012 (by simpa [BitVec.add_assoc, htMerkleNarrOff, hsLayerMerkleLen, htHeight] using ho3.mkM)
    simpa [htMerkleNarrOff, hsLayerMerkleLen, htHeight] using h0123
  refine ⟨rfl, rfl, rfl, by simp [hc0, hc1, hc2, hc3], by simp [hm0, hm1, hm2, hm3], ?_, ?_, hs1Arr, hchArr, hmkArr⟩
  · intro l hl; rcases l with _ | _ | _ | _ | k
    · exact ⟨ho0.ctrLt, ho0.ctrM⟩
    · exact ⟨ho1.ctrLt, ho1.ctrM⟩
    · exact ⟨ho2.ctrLt, ho2.ctrM⟩
    · exact ⟨ho3.ctrLt, ho3.ctrM⟩
    · omega
  · intro l hl; rcases l with _ | _ | _ | _ | k
    · exact ⟨ho0.rem0, ho0.rem8⟩
    · exact ⟨ho1.rem0, ho1.rem8⟩
    · exact ⟨ho2.rem0, ho2.rem8⟩
    · exact ⟨ho3.rem0, ho3.rem8⟩
    · omega

private theorem ghsSignOkMem_of_memEq {s t : MachineState} {rHts a0Rems : List Nat} {s1s htChs htMks : List Node}
    (h : HtSignOkMem s rHts a0Rems s1s htChs htMks) (hm : ∀ a, t.getMem a = s.getMem a) :
    HtSignOkMem t rHts a0Rems s1s htChs htMks :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   fun l hl => ⟨(h.2.2.2.2.2.1 l hl).1, (hm _).trans (h.2.2.2.2.2.1 l hl).2⟩,
   fun l hl => ⟨(hm _).trans (h.2.2.2.2.2.2.1 l hl).1, (hm _).trans (h.2.2.2.2.2.2.1 l hl).2⟩,
   ⟨h.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
   ⟨h.2.2.2.2.2.2.2.2.1.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.2.1.2 j hj).2.2⟩⟩,
   ⟨h.2.2.2.2.2.2.2.2.2.1, fun j hj => ⟨(hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).1, (hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).2.1, (hm _).trans (h.2.2.2.2.2.2.2.2.2.2 j hj).2.2⟩⟩⟩

/-! ### Prologue (`0..23`, 29 steps) & Epilogue (`156..157` + `0x2234`, 17 steps) -/

private theorem ghs_prologue {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (gd : GoodDigest) (carry : Word) (bgsL bgsR : Node) (sp : Word)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign)
    (hgd : DecodedHMsgAt s gd carry)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = nodeLo0 bgsL) (ha1 : s.getReg .x11 = nodeLo1 bgsL)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (ha3 : s.getReg .x13 = nodeLo0 bgsR) (ha4 : s.getReg .x14 = nodeLo1 bgsR)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp176 := sp + 0xffffffffffffff50#64
    ∃ s1, Steps image s 29 29 s1 ∧
      s1.pc = SG_PC_ht_sign + 0x60#64 ∧
      s1.getReg .x2  = sp176 ∧
      s1.getReg .x19 = 0x1000#64 ∧
      s1.getReg .x20 = 0#64 ∧
      s1.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd 0) ∧
      s1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * 0) ∧
      RegsPreserved [.x2, .x6, .x19, .x20, .x21, .x27, .x31] s s1 ∧
      MemEqOutside [(sp.toNat - 176, sp.toNat)] s s1 ∧
      GhsSavedSlots112 s s1 (sp + 0xffffffffffffff90#64) ∧
      ghsCurPair s1 sp176 bgsL bgsR := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set base := SG_PC_ht_sign
  set sp176 := sp + 0xffffffffffffff50#64
  set sp112 := sp + 0xffffffffffffff90#64
  have hoffN : ∀ off : Nat, off ≤ 176 → (sp176 + BitVec.ofNat 64 off).toNat = sp.toNat - 176 + off :=
    fun off ho => hts_sp_off sp 176 0xffffffffffffff50#64 (by omega) (by omega) (by decide) off ho
  have hspN : sp176.toNat = sp.toNat - 176 := by
    have h := hoffN 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hadd : ∀ (c : Word) (off : Nat), off ≤ 168 → c = 0xffffffffffffff50#64 + BitVec.ofNat 64 off →
      sp + c = sp176 + BitVec.ofNat 64 off := by
    intro c off _ hceq; rw [hceq, ← BitVec.add_assoc]
  have hspSub : ∀ (c : Word) (k' : Nat), k' ≤ 176 → c.toNat + k' = 2 ^ 64 → sp + c = BitVec.ofNat 64 (sp.toNat - k') :=
    fun c k' hk hc' => bv_add_neg_const sp c k' (by omega) (by omega) hc'
  have hspOffEq : ∀ off : Nat, off ≤ 168 → sp176 + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (176 - off)) := fun off ho => by
    apply BitVec.eq_of_toNat_eq; rw [hoffN off (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsp112Off : ∀ off : Nat, off ≤ 96 → sp112 + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (112 - off)) := fun off ho => by
    have h := hts_sp_off sp 112 0xffffffffffffff90#64 (by omega) (by omega) (by decide) off (by omega)
    apply BitVec.eq_of_toNat_eq; rw [h, bv_ofNat_toNat_of_lt (by omega)]; omega
  -- 1. Block A (`0..7`): `addi sp,-176; sd ra,64; sd s0..s5,72..112`
  have hstA := symRun_reloc ghsProASym ghsIndepProA (CodeAt.sub hs 0 8 (by decide)) s (by simpa using hpc)
    (by dsimp only [Result.obligs, Oblig.all, ghsProASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hsp,
          hadd 0xffffffffffffffc0#64 112 (by omega) (by decide),
          hadd 0xffffffffffffffb8#64 104 (by omega) (by decide),
          hadd 0xffffffffffffffb0#64 96 (by omega) (by decide),
          hadd 0xffffffffffffffa8#64 88 (by omega) (by decide),
          hadd 0xffffffffffffffa0#64 80 (by omega) (by decide),
          hadd 0xffffffffffffff98#64 72 (by omega) (by decide),
          hadd 0xffffffffffffff90#64 64 (by omega) (by decide)]
        refine ⟨bgsAccessValid8 (by rw [hoffN 112 (by omega)]; omega) (by rw [hoffN 112 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 104 (by omega)]; omega) (by rw [hoffN 104 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 96 (by omega)]; omega) (by rw [hoffN 96 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 88 (by omega)]; omega) (by rw [hoffN 88 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 80 (by omega)]; omega) (by rw [hoffN 80 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 72 (by omega)]; omega) (by rw [hoffN 72 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 64 (by omega)]; omega) (by rw [hoffN 64 (by omega)]; omega)⟩)
  set s0 := ghsProASym.res.st.toState s (ghsProASym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x20#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsProASym.res, E.eval]
    exact bv_reloc_off base 0#64 0x1020#64 0x20#64 (by decide)
  have hs0_2 : s0.getReg .x2 = sp176 := by
    rw [SymState.toState_getReg]; dsimp only [ghsProASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs0pr : RegsPreserved [.x2] s s0 := regsPreserved_of_sym ghsPresProA s _
  have hs0m : MemEqOutside [(sp.toNat - 112, sp.toNat - 56)] s s0 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [ghsProASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hsp]
      (first | rw [hadd 0xffffffffffffffc0#64 112 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffffb8#64 104 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffffb0#64 96 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffffa8#64 88 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffffa0#64 80 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff98#64 72 (by omega) (by decide)]
             | rw [hadd 0xffffffffffffff90#64 64 (by omega) (by decide)])
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 112 (by omega)] at h | rw [hoffN 104 (by omega)] at h
               | rw [hoffN 96 (by omega)] at h  | rw [hoffN 88 (by omega)] at h
               | rw [hoffN 80 (by omega)] at h  | rw [hoffN 72 (by omega)] at h
               | rw [hoffN 64 (by omega)] at h)
        omega))
  have hslotA : ∀ k v, (k, v) ∈ [(64, s.getReg .x21), (72, s.getReg .x20), (80, s.getReg .x19),
      (88, s.getReg .x18), (96, s.getReg .x9), (104, s.getReg .x8), (112, s.getReg .x1)] →
      s0.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons])
      (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [ghsProASym.res, List.map, Addr.eval, E.eval]; rw [hsp]
    rw [hspSub 0xffffffffffffffc0#64 64 (by omega) (by decide), hspSub 0xffffffffffffffb8#64 72 (by omega) (by decide),
        hspSub 0xffffffffffffffb0#64 80 (by omega) (by decide), hspSub 0xffffffffffffffa8#64 88 (by omega) (by decide),
        hspSub 0xffffffffffffffa0#64 96 (by omega) (by decide), hspSub 0xffffffffffffff98#64 104 (by omega) (by decide),
        hspSub 0xffffffffffffff90#64 112 (by omega) (by decide)]
  -- 2. Block B (`8..14`): `sd s6..s11, 120..160(sp176); addi t1, sp176, 32`
  have hstB := symRun_reloc ghsProBSym ghsIndepProB (CodeAt.sub hs 8 7 (by decide)) s0 hs0pc
    (by dsimp only [Result.obligs, Oblig.all, ghsProBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs0_2]
        refine ⟨bgsAccessValid8 (by rw [hoffN 160 (by omega)]; omega) (by rw [hoffN 160 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 152 (by omega)]; omega) (by rw [hoffN 152 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 144 (by omega)]; omega) (by rw [hoffN 144 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 136 (by omega)]; omega) (by rw [hoffN 136 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 128 (by omega)]; omega) (by rw [hoffN 128 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 120 (by omega)]; omega) (by rw [hoffN 120 (by omega)]; omega)⟩)
  set s1 := ghsProBSym.res.st.toState s0 (ghsProBSym.res.pc.eval s0 + ((base + 0x20#64) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by
    rw [SymState.toState_pc]; dsimp only [ghsProBSym.res, E.eval]
    exact bv_reloc_off base 0x20#64 0x101c#64 (BitVec.ofNat 64 (4 * 15)) (by decide)
  have hs1pr : RegsPreserved [.x6] s0 s1 := regsPreserved_of_sym ghsPresProB s0 _
  have hs1m : MemEqOutside [(sp.toNat - 56, sp.toNat - 8)] s0 s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [ghsProBSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs0_2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 160 (by omega)] at h | rw [hoffN 152 (by omega)] at h
               | rw [hoffN 144 (by omega)] at h | rw [hoffN 136 (by omega)] at h
               | rw [hoffN 128 (by omega)] at h | rw [hoffN 120 (by omega)] at h)
        omega))
  have hslotB : ∀ k v, (k, v) ∈ [(16, s0.getReg .x27), (24, s0.getReg .x26), (32, s0.getReg .x25),
      (40, s0.getReg .x24), (48, s0.getReg .x23), (56, s0.getReg .x22)] →
      s1.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons])
      (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [ghsProBSym.res, List.map, Addr.eval, E.eval]; rw [hs0_2]
    rw [hspOffEq 160 (by omega), hspOffEq 152 (by omega), hspOffEq 144 (by omega),
        hspOffEq 136 (by omega), hspOffEq 128 (by omega), hspOffEq 120 (by omega)]
  have hs1sav : GhsSavedSlots112 s s1 sp112 := by
    have hA : ∀ off : Nat, off ≤ 48 → s1.getMem (sp112 + BitVec.ofNat 64 off) = s0.getMem (BitVec.ofNat 64 (sp.toNat - (112 - off))) :=
      fun off ho => by
        rw [hsp112Off off (by omega)]
        exact hs1m _ (fun r hr => by simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hA0 : s1.getMem sp112 = s0.getMem (BitVec.ofNat 64 (sp.toNat - 112)) := by
      have h := hA 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] at h; exact h
    exact ⟨hA0.trans (hslotA 112 _ (by simp)),
      (hA 8 (by omega)).trans (hslotA 104 _ (by simp)),
      (hA 16 (by omega)).trans (hslotA 96 _ (by simp)),
      (hA 24 (by omega)).trans (hslotA 88 _ (by simp)),
      (hA 32 (by omega)).trans (hslotA 80 _ (by simp)),
      (hA 40 (by omega)).trans (hslotA 72 _ (by simp)),
      (hA 48 (by omega)).trans (hslotA 64 _ (by simp)),
      by rw [hsp112Off 56 (by omega)]; exact (hslotB 56 _ (by simp)).trans (hs0pr .x22 (by simp)),
      by rw [hsp112Off 64 (by omega)]; exact (hslotB 48 _ (by simp)).trans (hs0pr .x23 (by simp)),
      by rw [hsp112Off 72 (by omega)]; exact (hslotB 40 _ (by simp)).trans (hs0pr .x24 (by simp)),
      by rw [hsp112Off 80 (by omega)]; exact (hslotB 32 _ (by simp)).trans (hs0pr .x25 (by simp)),
      by rw [hsp112Off 88 (by omega)]; exact (hslotB 24 _ (by simp)).trans (hs0pr .x26 (by simp)),
      by rw [hsp112Off 96 (by omega)]; exact (hslotB 16 _ (by simp)).trans (hs0pr .x27 (by simp))⟩
  -- 3. `15`: `jal t6, store_node` + `store_node` (`5` steps) -> writes `bgsL` at `sp176 + 32..48`
  have hjalT6 := ghs_jal_t6 hs 15 0x24400fef#32 0x244#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x31 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x244#21)
  have hs2pc : s2.pc = base + 0x280#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_31 : s2.getReg .x31 = base + 0x40#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_6 : s2.getReg .x6 = sp176 + 32#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, ghsProBSym.res, RegFile.get, E.eval, BinOp.eval, hs0_2]
  have hs2pr1 : RegsPreserved [.x31] s1 s2 := fun r hr => by
    have h31 : r ≠ .x31 := fun h => hr (h ▸ by simp)
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm]
  have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s3, hstSN, hs3pc, _, hs3pr2, hs3m2, hs3l0, hs3l8, hs3l16⟩ :=
    ghs_storeNode_spec hs (sp176 + 32#64) (by rw [hoffN 32 (by omega)]; omega) (by rw [hoffN 32 (by omega)]; omega) s2 hs2pc hs2_6
  have hs3pc' : s3.pc = base + 0x40#64 := by rw [hs3pc, hs2_31]; decide
  have hs3pr_s : RegsPreserved [.x2, .x6, .x31] s s3 :=
    (((hs0pr.sgWeaken (by decide)).sgComp (hs1pr.sgWeaken (by decide))).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
      (hs3pr2.sgWeaken (by decide))
  have hs3_2 : s3.getReg .x2 = sp176 := (hs3pr2 .x2 (by decide)).trans ((hs2pr1 .x2 (by decide)).trans ((hs1pr .x2 (by decide)).trans hs0_2))
  have hs3m2' : MemEqOutside [(sp.toNat - 144, sp.toNat - 120)] s1 s3 := fun a ha => by
    rw [hs3m2 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rw [hoffN 32 (by omega)]
      have h0 := ha (sp.toNat - 144, sp.toNat - 120) (List.mem_cons_self ..)
      dsimp only at h0; omega), hs2m1]
  have hs3l : NodeAt s3 (sp176 + 32#64) bgsL :=
    ⟨hs3l0.trans ((hs2pr1 .x10 (by decide)).trans ((hs1pr .x10 (by decide)).trans ((hs0pr .x10 (by decide)).trans ha0))),
     hs3l8.trans ((hs2pr1 .x11 (by decide)).trans ((hs1pr .x11 (by decide)).trans ((hs0pr .x11 (by decide)).trans ha1))),
     hs3l16.trans ((hs2pr1 .x12 (by decide)).trans ((hs1pr .x12 (by decide)).trans ((hs0pr .x12 (by decide)).trans ha2)))⟩
  -- 4. Block C1 (`16..18`): `sd a3..a5, 0..16(sp176)` + Block C2 (`19..23`): `s4=0; s3=0x1000; s11=DATA_BASE; ld s5, 224(s3)`
  have hstC1 := symRun_reloc ghsProC1Sym ghsIndepProC1 (CodeAt.sub hs 16 3 (by decide)) s3 hs3pc'
    (by dsimp only [Result.obligs, Oblig.all, ghsProC1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_2]
        refine ⟨bgsAccessValid8 (by rw [hoffN 16 (by omega)]; omega) (by rw [hoffN 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hoffN 8 (by omega)]; omega) (by rw [hoffN 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [BitVec.add_zero, hspN]; omega) (by rw [BitVec.add_zero, hspN]; omega)⟩)
  set s3b := ghsProC1Sym.res.st.toState s3 (ghsProC1Sym.res.pc.eval s3 + ((base + 0x40#64) - 0x1000#64))
  have hs3bpc : s3b.pc = base + 0x4c#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsProC1Sym.res, E.eval]
    exact bv_reloc_off base 0x40#64 0x100c#64 0x4c#64 (by decide)
  have hs3bpr3 : RegsPreserved [] s3 s3b := regsPreserved_of_sym ghsPresProC1 s3 _
  have hs3bm3 : MemEqOutside [(sp.toNat - 176, sp.toNat - 152)] s3 s3b := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [ghsProC1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs3_2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hoffN 16 (by omega)] at h | rw [hoffN 8 (by omega)] at h | rw [BitVec.add_zero, hspN] at h)
        omega))
  have hslotC : ∀ k v, (k, v) ∈ [(160, s3.getReg .x15), (168, s3.getReg .x14), (176, s3.getReg .x13)] →
      s3b.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [SymState.toState_getMem]
    refine memEval_sp_slot (by omega) (by omega) ?_ (by simp [List.nodup_cons])
      (by intro q hq; simp at hq; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hmem
    dsimp only [ghsProC1Sym.res, List.map, Addr.eval, E.eval]; rw [hs3_2, BitVec.add_zero]
    rw [hspOffEq 16 (by omega), hspOffEq 8 (by omega), show sp176 = BitVec.ofNat 64 (sp.toNat - 176) by
      have h := hspOffEq 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] at h; exact h]
  have hstC2 := symRun_reloc ghsProC2Sym ghsIndepProC2 (CodeAt.sub hs 19 5 (by decide)) s3b hs3bpc
    (by dsimp only [Result.obligs, Oblig.all, ghsProC2Sym.res, Oblig.holds, Addr.eval, E.eval])
  set s4 := ghsProC2Sym.res.st.toState s3b (ghsProC2Sym.res.pc.eval s3b + ((base + 0x4c#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x60#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsProC2Sym.res, E.eval]
    exact bv_reloc_off base 0x4c#64 0x1014#64 0x60#64 (by decide)
  have hs4pr3b : RegsPreserved [.x19, .x20, .x21, .x27] s3b s4 := regsPreserved_of_sym ghsPresProC2 s3b _
  have hs4m3b : ∀ a, s4.getMem a = s3b.getMem a := SymState.memEq_of_nil ghsMemProC2 s3b _
  have hs4m3 : MemEqOutside [(sp.toNat - 176, sp.toNat - 152)] s3 s4 := fun a ha => (hs4m3b a).trans (hs3bm3 a ha)
  have hs4m_s : MemEqOutside [(sp.toNat - 176, sp.toNat)] s s4 :=
    ((hs0m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)).trans
     ((hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)).trans
      (hs3m2'.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩)))).trans
    (hs4m3.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
  have hs3b_pos : s3b.getMem ADDR_POS = BitVec.ofNat 64 gd.posNat := by
    have hposN : ADDR_POS.toNat = 0x10e0 := rfl
    rw [hs3bm3 _ (fun r hr => by simp at hr; subst hr; left; omega),
        hs3m2' _ (fun r hr => by simp at hr; subst hr; left; omega),
        hs1m _ (fun r hr => by simp at hr; subst hr; left; omega),
        hs0m _ (fun r hr => by simp at hr; subst hr; left; omega)]
    exact hgd.1
  have hsp112N : sp112.toNat = sp.toNat - 112 := by
    have h := hts_sp_off sp 112 0xffffffffffffff90#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  refine ⟨s4, Steps.of_eq (((((hstA.trans hstB).trans hjalT6).trans hstSN).trans hstC1).trans hstC2)
      (by dsimp only [ghsProASym.res, ghsProBSym.res, ghsProC1Sym.res, ghsProC2Sym.res])
      (by dsimp only [ghsProASym.res, ghsProBSym.res, ghsProC1Sym.res, ghsProC2Sym.res]),
    hs4pc,
    (hs4pr3b .x2 (by decide)).trans ((hs3bpr3 .x2 (by simp)).trans hs3_2),
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    ?_,
    by rw [SymState.toState_getReg]; dsimp only [ghsProC2Sym.res, RegFile.get, E.eval]; decide,
    (hs3pr_s.sgWeaken (by decide)).sgComp ((hs3bpr3.sgWeaken (by decide)).sgComp (hs4pr3b.sgWeaken (by decide))),
    hs4m_s,
    ghsSavedSlots112_of_memEqOutside (by rw [hsp112N]; omega)
      (ghsSavedSlots112_of_memEqOutside (by rw [hsp112N]; omega) hs1sav hs3m2'
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; rw [hsp112N]; omega))
      hs4m3 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; rw [hsp112N]; omega),
    ?_, ?_⟩
  · rw [SymState.toState_getReg]; dsimp only [ghsProC2Sym.res, RegFile.get, E.eval, Addr.eval]
    rw [show (4320#64 : Word) = ADDR_POS from rfl, hs3b_pos, ghsPosRem_zero]
  · have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by rw [BitVec.add_assoc]; rfl
    have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨(hs4m3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; rw [hoffN 32 (by omega)]; omega)).trans hs3l.1,
      by rw [h40]; exact (hs4m3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; rw [hoffN 40 (by omega)]; omega)).trans (by rw [← h40]; exact hs3l.2.1),
      by rw [h48]; exact (hs4m3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; rw [hoffN 48 (by omega)]; omega)).trans (by rw [← h48]; exact hs3l.2.2)⟩
  · have h0 : sp176 = BitVec.ofNat 64 (sp.toNat - 176) := by
      have h := hspOffEq 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] at h; exact h
    exact ⟨by rw [hs4m3b, h0]; exact (hslotC 176 _ (by simp)).trans ((hs3pr_s .x13 (by decide)).trans ha3),
      by rw [hs4m3b, hspOffEq 8 (by omega)]; exact (hslotC 168 _ (by simp)).trans ((hs3pr_s .x14 (by decide)).trans ha4),
      by rw [hs4m3b, hspOffEq 16 (by omega)]; exact (hslotC 160 _ (by simp)).trans ((hs3pr_s .x15 (by decide)).trans ha5)⟩

private theorem ghs_epilogue {image : Image} (hc : GolfHtSignCode image)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s0 s : MachineState) (hsp0 : s0.getReg .x2 = sp)
    (hpc : s.pc = SG_PC_ht_sign + 0x270#64) (hsp : s.getReg .x2 = sp + 0xffffffffffffff50#64)
    (hfr : GhsSavedSlots112 s0 s (sp + 0xffffffffffffff90#64))
    (hpr : RegsPreserved ghsAllClob s0 s) :
    ∃ t, Steps image s 17 17 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getReg .x10 ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst1 := symRun_reloc ghsEpPreSym ghsIndepEpPre (CodeAt.sub hc.hs 156 1 (by decide)) s hpc (by trivial)
  set s1 := ghsEpPreSym.res.st.toState s (ghsEpPreSym.res.pc.eval s + ((SG_PC_ht_sign + 0x270#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 157) := by
    rw [SymState.toState_pc]; dsimp only [ghsEpPreSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x270#64 0x1004#64 (BitVec.ofNat 64 (4 * 157)) (by decide)
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym ghsPresEpPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemEpPre s _
  have hs1_2 : s1.getReg .x2 = sp + 0xffffffffffffff90#64 := by
    simp only [s1, SymState.toState_getReg, ghsEpPreSym.res, RegFile.get, E.eval, BinOp.eval, hsp]
    rw [BitVec.add_assoc]; congr 1
  have hj := hts_j hc.hs 157 0xabcff06f#32 0x1ff2bc#21 rfl rfl s1 hs1pc
  set s2 := s1.setPC (s1.pc + signExtend21 0x1ff2bc#21)
  have hs2pc : s2.pc = SG_PC_unrank_wots_mitm + BitVec.ofNat 64 (4 * 227) := by
    dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, hs1m]
  have hs2fr : GhsSavedSlots112 s0 s2 (sp + 0xffffffffffffff90#64) :=
    ⟨(hs2m _).trans hfr.1, (hs2m _).trans hfr.2.1, (hs2m _).trans hfr.2.2.1,
     (hs2m _).trans hfr.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.2.1,
     (hs2m _).trans hfr.2.2.2.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.2.2.2.2.1,
     (hs2m _).trans hfr.2.2.2.2.2.2.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.2.2.2.2.2.2.1,
     (hs2m _).trans hfr.2.2.2.2.2.2.2.2.2.2.2.1, (hs2m _).trans hfr.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hs2pr : RegsPreserved ghsAllClob s0 s2 :=
    hpr.sgComp (fun r hr => by
      dsimp only [s2]; rw [MachineState.getReg_setPC]
      exact hs1pr r (by revert hr; cases r <;> decide))
  obtain ⟨t, hstR, htpc, ht10, htpr, htmR⟩ :=
    ghs_uwmRestore_spec hc.uwm hsp8 hspLo hspHi s0 s2 hsp0
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, hs1_2]) hs2fr hs2pr hs2pc
  refine ⟨t, Steps.of_eq ((hst1.trans hj).trans hstR) (by simp [ghsEpPreSym.res]) (by simp [ghsEpPreSym.res]),
    htpc,
    by rw [ht10]; dsimp only [s2]; rw [MachineState.getReg_setPC, hs1pr .x10 (by decide)],
    htpr,
    fun a => (htmR a).trans (hs2m a)⟩

/-! ### Top-Level Specification `golfHtSign_spec` (`SG_PC_ht_sign`) -/

theorem golfHtSign_spec {image : Image} (hc : GolfHtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (bgsL bgsR : Node) (sp : Word)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 419) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = nodeLo0 bgsL) (ha1 : s.getReg .x11 = nodeLo1 bgsL)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (ha3 : s.getReg .x13 = nodeLo0 bgsR) (ha4 : s.getReg .x14 = nodeLo1 bgsR)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun image s (signHtAllM skSeed l3Heap gd bgsL bgsR) 365000000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | Sum.inl fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
         | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 365000000 ∧
        c.cycles ≤ 1560000000) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set sp176 := sp + 0xffffffffffffff50#64
  have hsp176_n : sp176.toNat = sp.toNat - 176 := by
    have h := hts_sp_off sp 176 0xffffffffffffff50#64 (by omega) (by omega) (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp176_8 : sp176.toNat % 8 = 0 := by omega
  have hsp176_Lo : 0x100000 + 768 ≤ sp176.toNat := by omega
  have hsp176_Hi : sp176.toNat + 176 ≤ RODATA_LO := by omega
  -- Helper: finish via epilogue at `SG_PC_ht_sign + 0x270` (`17` steps)
  have hfinishFail : ∀ (fl : Nat) (sF : MachineState), fl < 4 →
      sF.pc = SG_PC_ht_sign + 0x270#64 → sF.getReg .x2 = sp176 → sF.getReg .x10 = BitVec.ofNat 64 fl →
      GhsSavedSlots112 s sF (sp + 0xffffffffffffff90#64) → RegsPreserved ghsAllClob s sF →
      MemEqOutside (htSignRange sp) s sF →
      SimRun image sF (pure (Sum.inl fl)) 17 (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | Sum.inl fl' => fl' < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl'
         | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 17 ∧ c.cycles ≤ 17) := by
    intro fl sF hfl hpcF hspF h10F hfrF hprF hmF
    obtain ⟨t, hstE, htpc, ht10, htpr, htmE⟩ := ghs_epilogue hc sp hsp8 hspLo hspHi s sF hsp hpcF hspF hfrF hprF
    refine (SimRun.of_steps_val (Sum.inl fl) hstE).conseq le_rfl ?_
    rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
    exact ⟨htpc, htpr, fun a ha => (htmE a).trans (hmF a ha), ⟨hfl, ht10.trans h10F⟩, le_rfl, le_rfl⟩
  -- 1. Prologue (`0..23`, 29 steps)
  obtain ⟨s0, hstPro, hs0pc, hs0_2, hs0_19, hs0_20, hs0_21, hs0_27, hs0pr, hs0m, hs0fr, hs0cur⟩ :=
    ghs_prologue hc.hs gd carry bgsL bgsR sp hsp8 hspLo hspHi s hpc hgd hsp ha0 ha1 ha2 ha3 ha4 ha5
  have hs0m_ht : MemEqOutside (htSignRange sp) s s0 :=
    hs0m.sgWeaken (fun r hr => by
      simp at hr; subst hr
      exact ⟨(sp.toNat - 960, sp.toNat),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))),
        by omega, le_rfl⟩)
  have hs0env : GhsEnv s s0 skSeed l3Heap sp :=
    ⟨hro.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; omega),
     hsk.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega),
     ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
       have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
       ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs0m
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)
         (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega)⟩⟩,
     hdpA.of_memEqOutside hs0m (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_DP0_A]; omega),
     hdpB.of_memEqOutside hs0m (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_DP0_B]; omega),
     hcum.of_memEqOutside hs0m (fun r hr => by simp at hr; subst hr; left; omega),
     hs0fr⟩
  have hs0pr_all : RegsPreserved ghsAllClob s s0 := hs0pr.sgWeaken (by decide)
  -- 2. Layer 0
  unfold signHtAllM
  have hly0 := SimRun.steps_then hstPro
    (ghs_one_layer_spec hc skSeed l3Heap gd 0 bgsL bgsR sp176 (by decide) hL3Lt
      hsp176_8 hsp176_Lo hsp176_Hi s0 hs0pc hs0env.ro hs0env.sk hs0env.l3
      hs0env.dpA hs0env.dpB hs0env.cum hs0_2 hs0_19 hs0_20 hs0_21 hs0_27 hs0cur)
  have hbind0 := hly0.bind
    (ideal₂ := fun res0 => do
      match res0 with
      | none => pure (Sum.inl 0)
      | some (r0, a0, s0n, c0, m0, l0, r0n) =>
        match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
        | none => pure (Sum.inl 1)
        | some (r1, a1, s1n, c1, m1, l1, r1n) =>
          match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
          | none => pure (Sum.inl 2)
          | some (r2, a2, s2n, c2, m2, l2, r2n) =>
            match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
            | none => pure (Sum.inl 3)
            | some (r3, a3, s3n, c3, m3, _, _) =>
              pure (Sum.inr ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n, s2n, s3n],
                c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
    (m₂ := 298500000)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
      (match res with
       | Sum.inl fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
       | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
         t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
      c2.steps ≤ 298500000 ∧ c2.cycles ≤ 1243000000)
    (fun s1 res0 _ hP1 _ => by
      obtain ⟨c1', ⟨hs1pr0, hs1m0, hs1match, _, _⟩, _, rfl⟩ := hP1
      have hs1pr_all : RegsPreserved ghsAllClob s s1 := hs0pr_all.sgComp (hs1pr0.sgWeaken (by decide))
      have hs1m_ht : MemEqOutside (htSignRange sp) s s1 := hs0m_ht.trans (hs1m0.sgWeaken (ghs_layerRange_sub (by decide) hspLo hspHi))
      have hs1env := ghsEnv_of_layer (by decide) hspLo hspHi hs0env hs1m0
      have hs1_2 : s1.getReg .x2 = sp176 := (hs1pr0 .x2 (by decide)).trans hs0_2
      have hs1_19 : s1.getReg .x19 = 0x1000#64 := (hs1pr0 .x19 (by decide)).trans hs0_19
      cases res0 with
      | none =>
        exact (hfinishFail 0 s1 (by decide) hs1match.1 hs1_2 hs1match.2 hs1env.fr hs1pr_all hs1m_ht).conseq (by omega)
          (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
      | some v0 =>
        rcases v0 with ⟨r0, a0, s0n, c0, m0, l0, r0n⟩
        obtain ⟨h0ctrLt, h0ctrM, h0rem0, h0rem8, h0s1M, h0chsM, h0mkM, h0lt3, _⟩ := hs1match
        obtain ⟨hs1pc, hs1_20, hs1_21, hs1_27, hs1cur⟩ := h0lt3 (by decide)
        have ho0 : GhsLayerOut s1 0 r0 a0 s0n c0 m0 := ⟨h0ctrLt, h0ctrM, h0rem0, h0rem8, h0s1M, h0chsM, h0mkM⟩
        -- 3. Layer 1
        have hly1 := ghs_one_layer_spec hc skSeed l3Heap gd 1 l0 r0n sp176 (by decide) hL3Lt
          hsp176_8 hsp176_Lo hsp176_Hi s1 hs1pc hs1env.ro hs1env.sk hs1env.l3
          hs1env.dpA hs1env.dpB hs1env.cum hs1_2 hs1_19 hs1_20 hs1_21 hs1_27 hs1cur
        have hbind1 := hly1.bind
          (ideal₂ := fun res1 => do
            match res1 with
            | none => pure (Sum.inl 1)
            | some (r1, a1, s1n', c1, m1, l1, r1n) =>
              match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
              | none => pure (Sum.inl 2)
              | some (r2, a2, s2n, c2, m2, l2, r2n) =>
                match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
                | none => pure (Sum.inl 3)
                | some (r3, a3, s3n, c3, m3, _, _) =>
                  pure (Sum.inr ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n, s3n],
                    c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
          (m₂ := 232200000)
          (P₂ := fun _ _ _ t res c3 =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
            (match res with
             | Sum.inl fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
             | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
               t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
            c3.steps ≤ 232200000 ∧ c3.cycles ≤ 926000000)
          (fun s2 res1 _ hP2 _ => by
            obtain ⟨hs2pr1, hs2m1, hs2match, _, _⟩ := hP2
            have hs2pr_all : RegsPreserved ghsAllClob s s2 := hs1pr_all.sgComp (hs2pr1.sgWeaken (by decide))
            have hs2m_ht : MemEqOutside (htSignRange sp) s s2 := hs1m_ht.trans (hs2m1.sgWeaken (ghs_layerRange_sub (by decide) hspLo hspHi))
            have hs2env := ghsEnv_of_layer (by decide) hspLo hspHi hs1env hs2m1
            have hs2_2 : s2.getReg .x2 = sp176 := (hs2pr1 .x2 (by decide)).trans hs1_2
            have hs2_19 : s2.getReg .x19 = 0x1000#64 := (hs2pr1 .x19 (by decide)).trans hs1_19
            cases res1 with
            | none =>
              exact (hfinishFail 1 s2 (by decide) hs2match.1 hs2_2 hs2match.2 hs2env.fr hs2pr_all hs2m_ht).conseq (by omega)
                (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
            | some v1 =>
              rcases v1 with ⟨r1, a1, s1n', c1, m1, l1, r1n⟩
              obtain ⟨h1ctrLt, h1ctrM, h1rem0, h1rem8, h1s1M, h1chsM, h1mkM, h1lt3, _⟩ := hs2match
              obtain ⟨hs2pc, hs2_20, hs2_21, hs2_27, hs2cur⟩ := h1lt3 (by decide)
              have ho0_2 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho0 hs2m1
              have ho1_2 : GhsLayerOut s2 1 r1 a1 s1n' c1 m1 := ⟨h1ctrLt, h1ctrM, h1rem0, h1rem8, h1s1M, h1chsM, h1mkM⟩
              -- 4. Layer 2
              have hly2 := ghs_one_layer_spec hc skSeed l3Heap gd 2 l1 r1n sp176 (by decide) hL3Lt
                hsp176_8 hsp176_Lo hsp176_Hi s2 hs2pc hs2env.ro hs2env.sk hs2env.l3
                hs2env.dpA hs2env.dpB hs2env.cum hs2_2 hs2_19 hs2_20 hs2_21 hs2_27 hs2cur
              have hbind2 := hly2.bind
                (ideal₂ := fun res2 => do
                  match res2 with
                  | none => pure (Sum.inl 2)
                  | some (r2, a2, s2n', c2, m2, l2, r2n) =>
                    match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
                    | none => pure (Sum.inl 3)
                    | some (r3, a3, s3n, c3, m3, _, _) =>
                      pure (Sum.inr ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n],
                        c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
                (m₂ := 171100000)
                (P₂ := fun _ _ _ t res c4 =>
                  t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
                  (match res with
                   | Sum.inl fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
                   | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
                     t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
                  c4.steps ≤ 171100000 ∧ c4.cycles ≤ 653000000)
                (fun s3 res2 _ hP3 _ => by
                  obtain ⟨hs3pr2, hs3m2, hs3match, _, _⟩ := hP3
                  have hs3pr_all : RegsPreserved ghsAllClob s s3 := hs2pr_all.sgComp (hs3pr2.sgWeaken (by decide))
                  have hs3m_ht : MemEqOutside (htSignRange sp) s s3 := hs2m_ht.trans (hs3m2.sgWeaken (ghs_layerRange_sub (by decide) hspLo hspHi))
                  have hs3env := ghsEnv_of_layer (by decide) hspLo hspHi hs2env hs3m2
                  have hs3_2 : s3.getReg .x2 = sp176 := (hs3pr2 .x2 (by decide)).trans hs2_2
                  have hs3_19 : s3.getReg .x19 = 0x1000#64 := (hs3pr2 .x19 (by decide)).trans hs2_19
                  cases res2 with
                  | none =>
                    exact (hfinishFail 2 s3 (by decide) hs3match.1 hs3_2 hs3match.2 hs3env.fr hs3pr_all hs3m_ht).conseq (by omega)
                      (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, by omega, by omega⟩)
                  | some v2 =>
                    rcases v2 with ⟨r2, a2, s2n', c2, m2, l2, r2n⟩
                    obtain ⟨h2ctrLt, h2ctrM, h2rem0, h2rem8, h2s1M, h2chsM, h2mkM, h2lt3, _⟩ := hs3match
                    obtain ⟨hs3pc, hs3_20, hs3_21, hs3_27, hs3cur⟩ := h2lt3 (by decide)
                    have ho0_3 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho0_2 hs3m2
                    have ho1_3 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho1_2 hs3m2
                    have ho2_3 : GhsLayerOut s3 2 r2 a2 s2n' c2 m2 := ⟨h2ctrLt, h2ctrM, h2rem0, h2rem8, h2s1M, h2chsM, h2mkM⟩
                    -- 5. Layer 3
                    have hly3 := ghs_one_layer_spec hc skSeed l3Heap gd 3 l2 r2n sp176 (by decide) hL3Lt
                      hsp176_8 hsp176_Lo hsp176_Hi s3 hs3pc hs3env.ro hs3env.sk hs3env.l3
                      hs3env.dpA hs3env.dpB hs3env.cum hs3_2 hs3_19 hs3_20 hs3_21 hs3_27 hs3cur
                    have hbind3 := hly3.bind
                      (ideal₂ := fun res3 =>
                        match res3 with
                        | none => pure (Sum.inl 3)
                        | some (r3, a3, s3n', c3, m3, _, _) =>
                          pure (Sum.inr ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n'],
                            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)))
                      (m₂ := 17)
                      (P₂ := fun _ _ _ t res c5 =>
                        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ MemEqOutside (htSignRange sp) s t ∧
                        (match res with
                         | Sum.inl fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
                         | Sum.inr (rHts, a0Rems, s1s, htChs, htMks) =>
                           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
                        c5.steps ≤ 17 ∧ c5.cycles ≤ 17)
                      (fun s4 res3 _ hP4 _ => by
                        obtain ⟨hs4pr3, hs4m3, hs4match, _, _⟩ := hP4
                        have hs4pr_all : RegsPreserved ghsAllClob s s4 := hs3pr_all.sgComp (hs4pr3.sgWeaken (by decide))
                        have hs4m_ht : MemEqOutside (htSignRange sp) s s4 := hs3m_ht.trans (hs4m3.sgWeaken (ghs_layerRange_sub (by decide) hspLo hspHi))
                        have hs4env := ghsEnv_of_layer (by decide) hspLo hspHi hs3env hs4m3
                        have hs4_2 : s4.getReg .x2 = sp176 := (hs4pr3 .x2 (by decide)).trans hs3_2
                        cases res3 with
                        | none =>
                          exact (hfinishFail 3 s4 (by decide) hs4match.1 hs4_2 hs4match.2 hs4env.fr hs4pr_all hs4m_ht).conseq le_rfl
                            (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => ⟨h1, h2, h3, h4, h5, h6⟩)
                        | some v3 =>
                          rcases v3 with ⟨r3, a3, s3n', c3, m3, _, _⟩
                          obtain ⟨h3ctrLt, h3ctrM, h3rem0, h3rem8, h3s1M, h3chsM, h3mkM, _, h3eq3⟩ := hs4match
                          obtain ⟨hs4pc, hs4_10⟩ := h3eq3 rfl
                          have ho0_4 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho0_3 hs4m3
                          have ho1_4 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho1_3 hs4m3
                          have ho2_4 := ghsLayerOut_of_layer (by decide) (by decide) hsp176_Lo ho2_3 hs4m3
                          have ho3_4 : GhsLayerOut s4 3 r3 a3 s3n' c3 m3 := ⟨h3ctrLt, h3ctrM, h3rem0, h3rem8, h3s1M, h3chsM, h3mkM⟩
                          obtain ⟨t, hstE, htpc, ht10, htpr, htmE⟩ :=
                            ghs_epilogue hc sp hsp8 hspLo hspHi s s4 hsp hs4pc hs4_2 hs4env.fr hs4pr_all
                          refine (SimRun.of_steps_val (Sum.inr ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0n, s1n', s2n', s3n'],
                            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3)) hstE).conseq le_rfl ?_
                          rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
                          exact ⟨htpc, htpr, fun a ha => (htmE a).trans (hs4m_ht a ha),
                            ⟨ht10.trans hs4_10, ghsSignOkMem_of_memEq (ghsSignOkMem_of_4 ho0_4 ho1_4 ho2_4 ho3_4) htmE⟩,
                            le_rfl, le_rfl⟩)
                    apply hbind3.conseq (by change 171000000 + 17 ≤ _; omega)
                    rintro t res c ⟨_, res3, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
                    change _ ≤ 171000000 at hst1; change _ ≤ 652000000 at hcyc1
                    exact ⟨h1, h2, h3, h4,
                      by dsimp only [ExecCost.add] at *; omega,
                      by dsimp only [ExecCost.add] at *; omega⟩)
              apply hbind2.conseq (by change 61000000 + 171100000 ≤ _; omega)
              rintro t res c ⟨_, res2, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
              change _ ≤ 61000000 at hst1; change _ ≤ 272000000 at hcyc1
              exact ⟨h1, h2, h3, h4,
                by dsimp only [ExecCost.add] at *; omega,
                by dsimp only [ExecCost.add] at *; omega⟩)
        apply hbind1.conseq (by change 66000000 + 232200000 ≤ _; omega)
        rintro t res c ⟨_, res1, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
        change _ ≤ 66000000 at hst1; change _ ≤ 316000000 at hcyc1
        exact ⟨h1, h2, h3, h4,
          by dsimp only [ExecCost.add] at *; omega,
          by dsimp only [ExecCost.add] at *; omega⟩)
  apply hbind0.conseq (by change 29 + 66000000 + 298500000 ≤ _; omega)
  rintro t res c ⟨_, res0, c1, c2, ⟨c1', ⟨_, _, _, hst1, hcyc1⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, hst2, hcyc2⟩, _, rfl⟩ _
  change _ ≤ 66000000 at hst1; change _ ≤ 316000000 at hcyc1
  exact ⟨h1, h2, h3, h4,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSign
